.odp <- function(name, ...) .Call(C_odp_r_call, name, list(...))
.require <- function(x) {
    if (is.null(x)) stop("OpenDP native operation failed", call. = FALSE)
    x
}
.call <- function(name, ...) .require(.odp(name, ...))
.word <- function(x, signed = FALSE) .odp("encode_words", x, signed, TRUE)
.bits <- function(x, single = FALSE) .odp("encode_float_words", x, single, TRUE)
.unword <- function(x, kind = 0L) .odp("decode_word", x, kind)
.status <- function(name, ...) .unword(.call(name, ...))
.flag <- function(x) {
    if (!is.logical(x) || length(x) != 1L || is.na(x)) stop("expected Boolean")
    x
}
.tag <- function(name, ...) as.integer(.status(name, ...))
.wrap <- function(h, kind, finish = NULL, space = NULL) {
    h <- .require(h)
    if (kind %in% c("odp_transformation", "odp_measurement", "odp_odometer", "odp_queryable", "odp_user_queryable"))
        return(.callable(h, kind, finish, space))
    structure(list(handle = h), class = kind)
}
.h <- function(x, kind) {
    if (!inherits(x, kind)) stop("expected ", kind, call. = FALSE)
    x$handle
}
.domain <- function(h) .wrap(h, "odp_domain")
.space <- function(h) .wrap(h, "odp_space")
.trans <- function(h) .wrap(h, "odp_transformation")
.measure <- function(h, finish = NULL) .wrap(h, "odp_measurement", finish = finish)
.guarantee <- function(h) .wrap(h, "odp_guarantee")
.value <- function(x) .h(x, "odp_guarantee")
.bounds <- function(bounds, encode) {
    if (is.null(bounds)) bounds <- list(NULL, NULL)
    if (length(bounds) != 2L) stop("expected two bounds")
    list(as.integer(!is.null(bounds[[1L]])) + 2L * as.integer(!is.null(bounds[[2L]])),
         encode(if (is.null(bounds[[1L]])) 0 else bounds[[1L]]),
         encode(if (is.null(bounds[[2L]])) 0 else bounds[[2L]]))
}
int_domain <- function(T = "i32", bounds = NULL) {
    T <- match.arg(T, c("i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "Nat"))
    signed <- startsWith(T, "i")
    width <- if (T == "Nat") 0L else as.integer(substring(T, 2L))
    b <- .bounds(bounds, function(x) .word(x, signed))
    .domain(.call(if (signed) "domain_int" else "domain_nat", width, b[[1]], b[[2]], b[[3]]))
}
float_domain <- function(T = "f64", bounds = NULL, nan = FALSE) {
    T <- match.arg(T, c("f64", "f32"))
    single <- T == "f32"
    b <- .bounds(bounds, function(x) .bits(x, single))
    .domain(.call(if (single) "domain_float32" else "domain_float",
                  b[[1]], .flag(nan), b[[2]], b[[3]]))
}
bool_domain <- function() .domain(.call("domain_bool"))
atom_domain <- function(T = "i32", bounds = NULL, nan = FALSE) {
    if (T %in% c("f64", "f32")) return(float_domain(T, bounds, nan))
    if (.flag(nan) || (T == "bool" && !is.null(bounds))) stop("unsupported atom parameters")
    if (T == "bool") bool_domain() else int_domain(T, bounds)
}
vector_domain <- function(element_domain, size = NULL)
    .domain(.call("domain_vector", .h(element_domain, "odp_domain"),
                  !is.null(size), .word(if (is.null(size)) 0 else size)))
map_domain <- function(key_domain, value_domain)
    .domain(.call("domain_map", .h(key_domain, "odp_domain"), .h(value_domain, "odp_domain")))

.metric <- function(name) {
    if (!name %in% names(odp_metrics)) stop("unsupported metric: ", name)
    structure(unname(odp_metrics[[name]]), class = "odp_metric")
}
.metric_typed <- function(prefix, T, default = "", suffix = "") {
    types <- c("Nat" = "", "u64" = "", "f64" = "_FLOAT", "f32" = "_FLOAT32",
               "i8" = "_I8", "i16" = "_I16", "i32" = "_I32", "i64" = "_I64",
               "u8" = "_U8", "u16" = "_U16", "u32" = "_U32")
    if (is.null(T)) return(.metric(paste0(prefix, default, suffix)))
    if (!T %in% names(types)) stop("unsupported distance dtype")
    s <- types[[T]]
    if (prefix == "L2" && T == "f64") s <- ""
    if (prefix == "L2" && T %in% c("Nat", "u64")) s <- "_NAT"
    .metric(paste0(prefix, s, suffix))
}
absolute_distance <- function(T = NULL) .metric_typed("ABSOLUTE", T)
directional_distance <- function() .metric("DIRECTIONAL")
length_distance <- function() .metric("LENGTH")
symmetric_distance <- function() .metric("SYMMETRIC")
discrete_distance <- function() .metric("DISCRETE")
l1_distance <- function(T = NULL) .metric_typed("L1", T)
l2_distance <- function(T = NULL) .metric_typed("L2", T)
linf_distance <- function(T = NULL, monotonic = FALSE)
    .metric_typed("LINF", T, suffix = if (.flag(monotonic)) "_MONOTONIC" else "")
l01inf_distance <- function(T = NULL) .metric_typed("L01INF", T)
l02inf_distance <- function(T = "f64") .metric_typed("L02INF", T)
.host_descriptor <- function(identifier, descriptor) {
    if (!is.character(identifier) || length(identifier) != 1L || is.na(identifier))
        stop("expected identifier", call. = FALSE)
    .encode(odp_tags[["host"]], list(identifier, descriptor))
}
.user_metric <- function(h)
    structure(list(handle = h), class = c("odp_user_metric", "odp_metric"))
user_domain <- function(identifier, member, descriptor = NULL) {
    assert_features("honest-but-curious")
    d <- .host_descriptor(identifier, descriptor)
    .domain(.call("user_domain", d, .adapt(member, odp_tags[["bool"]])))
}
.user_compare <- function(le) {
    if (!is.function(le)) stop("expected distance comparison", call. = FALSE)
    force(le)
    function(v) {
        pair <- .decode(v)
        .encode(odp_tags[["bool"]], le(pair[[1L]], pair[[2L]]))
    }
}
user_distance <- function(identifier, descriptor = NULL, le = function(a, b) a <= b) {
    assert_features("honest-but-curious")
    d <- .host_descriptor(identifier, descriptor)
    .user_metric(.call("user_metric", d, .user_compare(le)))
}
domain_descriptor <- function(domain)
    .decode(.call("user_domain_descriptor", .h(domain, "odp_domain")))[[2L]]
metric_descriptor <- function(metric)
    .decode(.call("user_metric_descriptor", .h(metric, "odp_user_metric")))[[2L]]
make_space <- function(domain, metric) {
    d <- .h(domain, "odp_domain")
    if (inherits(metric, "odp_user_metric"))
        return(.space(.call("user_space_new", d, metric$handle)))
    if (!inherits(metric, "odp_metric")) stop("expected metric")
    .space(.call("space_new", d, unclass(metric)))
}
.as_space <- function(domain, metric = NULL) {
    if (inherits(domain, "odp_space") && is.null(metric)) domain else make_space(domain, metric)
}
space_equal <- function(a, b) as.logical(.status("space_equal", .h(a, "odp_space"), .h(b, "odp_space")))
space_domain <- function(space) .domain(.call("space_domain", .h(space, "odp_space")))
space_metric <- function(space) {
    s <- .h(space, "odp_space")
    if (.tag("space_distance_tag", s) == odp_tags[["host"]])
        return(.user_metric(.call("space_user_metric", s)))
    structure(.tag("space_metric_tag", s), class = "odp_metric")
}

# All tags and actual compatibility are determined by the native descriptors.
.domain_code <- function(d) {
    tag <- .tag("domain_carrier_tag", d)
    if (tag == odp_tags[["map"]]) c(tag, .domain_code(.call("domain_map_key", d)), .domain_code(.call("domain_map_value", d)))
    else tag
}
.carrier <- function(s) {
    tag <- .tag("space_carrier_tag", s)
    if (tag == odp_tags[["map"]]) .domain_code(.call("space_domain", s)) else tag
}
.distance <- function(s) {
    tag <- .tag("space_distance_tag", s)
    if (tag != odp_tags[["partition"]]) return(tag)
    m <- .tag("space_metric_tag", s)
    name <- names(odp_metrics)[match(m, odp_metrics)]
    c(tag, odp_partition[[name]])
}
.encode_distance <- function(s, x) {
    code <- .distance(s)
    if (code[[1L]] != odp_tags[["momentBounds"]]) return(.encode(code, x))
    # Bounds are read against the table's key columns.
    v <- .odp("value_moment_bounds", s, .call("encode_words", .moment_bound_words(x), FALSE, FALSE))
    if (is.null(v)) stop("bounds must group by key columns of the table")
    v
}
.encode <- function(code, x) {
    tag <- code[[1L]]
    if (tag == odp_tags[["map"]]) {
        x <- .map_pairs(x)
        entry <- function(pair) {
            .call("value_pair", .encode(code[[2L]], pair[[1L]]), .encode(code[[3L]], pair[[2L]]))
        }
        result <- .call("value_map_empty", entry(list(0, 0)))
        for (i in rev(seq_along(x))) result <- .call("value_map_cons", entry(x[[i]]), result)
        return(result)
    }
    if (tag == odp_tags[["partition"]]) {
        if (length(x) != 3L) stop("expected partition distance (l0, lp, linf)")
        return(.call("value_partition", .encode(odp_tags[["nat"]], x[[1L]]),
                     .encode(code[[2L]], x[[2L]]), .encode(code[[2L]], x[[3L]])))
    }
    switch(names(odp_tags)[match(tag, odp_tags)],
        nat = .call("value_nat", .word(x)),
        int = .call("value_int64_bits", .word(x, TRUE)),
        bool = .call("value_bool", .flag(x)),
        host = .call("host_object", 2L, x),
        hostQueryable = .h(x, "odp_user_queryable"),
        f64Array = .call("encode_float_words", x, FALSE, FALSE),
        natList = .call("encode_words", x, FALSE, FALSE),
        intList = .call("encode_words", x, TRUE, FALSE),
        pair = {
            if (length(x) != 2L) stop("expected directional distance")
            .call("value_pair", .encode(odp_tags[["nat"]], x[[1L]]), .encode(odp_tags[["nat"]], x[[2L]]))
        },
        radius = .call("value_radius", .bits(x)),
        float = .call("value_float_bits", .bits(x)),
        float32 = .call("value_float32_bits", .bits(x, TRUE)),
        f32List = .call("encode_float_words", x, TRUE, FALSE),
        stop("unsupported input carrier: ", tag))
}
.decode <- function(v) {
    if (is.null(v)) return(NULL)
    tag <- .tag("value_tag", v)
    switch(names(odp_tags)[match(tag, odp_tags)],
        nat = .unword(.call("value_as_nat", v)),
        int = .unword(.call("value_as_int64_bits", v), 1L),
        bool = as.logical(.status("value_as_bool", v)),
        host = .odp("decode_host", v),
        hostQueryable = .wrap(v, "odp_user_queryable"),
        momentRows = .decode(.call("value_as_moment_rows", v)),
        momentSharedGroups = .decode(.call("value_as_moment_shared_groups", v)),
        f64Array = .call("decode_array", v, 2L),
        natList = .call("decode_array", v, 0L),
        intList = .call("decode_array", v, 1L),
        guarantee = .guarantee(v),
        pair = list(.decode(.call("value_first", v)), .decode(.call("value_second", v))),
        radius = .unword(.call("value_as_radius", v), 2L),
        float = .unword(.call("value_as_float_bits", v), 2L),
        float32 = .unword(.call("value_as_float32_bits", v), 3L),
        f32List = .call("decode_array", v, 3L),
        list = lapply(seq_len(.status("value_list_len", v)), function(i)
            .decode(.call("value_list_get", v, .word(i - 1)))),
        optional = .decode(.odp("value_option_get", v)),
        queryable = .wrap(v, "odp_queryable"),
        map = .decode(.call("value_map_to_list", v)),
        partition = {
            pair <- .decode(.call("value_second", v))
            c(list(.decode(.call("value_first", v))), pair)
        },
        stop("unsupported output carrier: ", tag))
}
member <- function(domain, value) {
    d <- .h(domain, "odp_domain")
    code <- .domain_code(d)
    v <- tryCatch({
        if (code[[1L]] == odp_tags[["momentRows"]]) {
            if (is.data.frame(value) && !is.null(domain$columns)) value <- value[domain$columns]
            value <- .lm_factor_records(value, domain)
            .encode_in_space(make_space(domain, symmetric_distance())$handle, value)
        } else if (code[[1L]] == odp_tags[["momentBatch"]]) {
            .encode_in_space(make_space(domain, symmetric_distance())$handle,
                             .lm_factor_records(value, domain), domain)
        } else if (code[[1L]] == odp_tags[["momentSharedGroups"]]) {
            .encode_in_space(make_space(domain, symmetric_distance())$handle, value)
        } else .encode(code, value)
    }, error = function(e) NULL)
    if (is.null(v)) return(FALSE)
    as.logical(.status("domain_member", d, v))
}
domain_bounds <- function(domain) {
    d <- .h(domain, "odp_domain")
    list(.decode(.odp("domain_lower", d)), .decode(.odp("domain_upper", d)))
}
.prefix <- function(x) {
    if (inherits(x, "odp_transformation")) "dyn"
    else if (inherits(x, "odp_measurement")) "measure"
    else stop("expected computation")
}
input_space <- function(x) {
    if (inherits(x, "odp_odometer")) return(x$space)
    .space(.call(paste0(.prefix(x), "_input_space"), x$handle))
}
output_space <- function(x) .space(.call("dyn_output_space", .h(x, "odp_transformation")))
input_domain <- function(x) {
    space <- input_space(x)
    domain <- space_domain(space)
    if (!is.null(x$factor_domain) && .carrier(space$handle)[[1L]] == odp_tags[["momentBatch"]]) {
        domain$factor <- x$factor_domain$factor
        domain$columns <- x$factor_domain$columns
    }
    domain
}
input_metric <- function(x) space_metric(input_space(x))
output_domain <- function(x) space_domain(output_space(x))
output_metric <- function(x) space_metric(output_space(x))
.finish <- function(fun, release) {
    force(release)
    if (is.null(fun)) release else fun(release)
}
.encode_in_space <- function(s, data, domain = NULL) {
    code <- .carrier(s)
    if (code[[1L]] == odp_tags[["momentBatch"]]) return(.encode_moment_batch(s, data, domain))
    if (code[[1L]] == odp_tags[["momentSharedGroups"]]) {
        if (!is.list(data) || is.data.frame(data) || !all(vapply(data, is.list, TRUE)))
            stop("expected a list of complete person records")
        rows <- unlist(data, recursive = FALSE)
        if (!all(vapply(rows, function(row) is.list(row) && length(row) == 2L, TRUE)))
            stop("expected key vectors and bounded fields in each row")
        keys <- lapply(rows, `[[`, 1L)
        return(.call("value_moment_shared_groups", .fit_encode("natList", lengths(data)),
                     .fit_encode("natList", lengths(keys)),
                     .fit_encode("natList", as.numeric(unlist(keys, use.names = FALSE))),
                     .encode_moment_rows(s, lapply(rows, `[[`, 2L))))
    }
    if (code[[1L]] != odp_tags[["momentRows"]]) return(.encode(code, data))
    .encode_moment_rows(s, data)
}
.encode_moment_batch <- function(s, data, domain) {
    schema <- .odp("space_moment_batch_schema", s)
    # A moment table packs as an unsegmented batch.
    schema <- .decode(if (is.null(schema)) .call("space_moment_table_schema", s) else schema)
    widths <- schema[[2L]][[1L]]
    roles <- schema[[2L]][[2L]][[1L]]
    factor_slots <- schema[[2L]][[2L]][[2L]]
    pack <- function(words) .odp("pack_signed_words", if (!length(words)) integer() else words)
    factor_fields <- factor_slots + 1L
    if (length(factor_fields) != sum(roles == 2L)) stop("missing bounded factor fields")
    columns <- rep(list(raw()), length(roles))
    offsets <- NULL
    if (schema[[1L]]) {
        if (!is.list(data) || is.data.frame(data) || !all(vapply(data, is.list, TRUE)))
            stop("expected a list of complete person records")
        offsets <- pack(c(0, cumsum(as.double(lengths(data)))))
        rows <- unlist(data, recursive = FALSE)
        if (!all(vapply(rows, function(row) is.list(row) && length(row) == 2L &&
                        (!sum(roles != 2L) || length(row[[1L]]) == sum(roles != 2L)), TRUE)))
            stop("expected one key per declared discrete column and bounded fields in each row")
        key_rows <- lapply(rows, `[[`, 1L)
        columns[roles != 2L] <- lapply(seq_len(sum(roles != 2L)), function(j)
            pack(unlist(lapply(key_rows, `[[`, j), use.names = FALSE)))
        data <- lapply(rows, `[[`, 2L)
    }
    pack_factor <- function(levels) {
        levels[!is.finite(levels) | levels != trunc(levels) | abs(levels) > 2^53 - 1] <- -1
        pack(levels)
    }
    if (is.data.frame(data)) {
        if (ncol(data) != length(widths) || any(widths[setdiff(seq_along(widths), factor_fields)] != 1L) ||
            !all(vapply(data, is.numeric, TRUE)))
            stop("expected numeric data frame columns in the declared field order")
        n <- nrow(data)
        columns[roles == 2L] <- lapply(data[factor_fields], pack_factor)
        if (length(factor_fields)) data <- data[-factor_fields]
        numbers <- as.vector(t(as.matrix(data)))
    } else {
        logical_widths <- widths
        logical_widths[factor_fields] <- 1L
        if (!is.list(data) || !all(vapply(data, function(row)
            is.list(row) && length(row) == length(widths) && all(lengths(row) == logical_widths) &&
            all(vapply(row, is.numeric, TRUE)), TRUE))) stop("invalid bounded row layout")
        n <- length(data)
        columns[roles == 2L] <- lapply(factor_fields, function(j)
            pack_factor(unlist(lapply(data, `[[`, j), use.names = FALSE)))
        if (length(factor_fields)) data <- lapply(data, function(row) row[-factor_fields])
        numbers <- as.numeric(unlist(data, use.names = FALSE))
    }
    .moment_batch_value(n, widths, roles, numbers, do.call(c, c(list(raw()), columns)), offsets, factor_slots)
}
.encode_moment_rows <- function(s, data) {
    widths <- .decode(.call("space_moment_widths", s))
    if (is.data.frame(data)) {
        if (ncol(data) != length(widths) || any(widths != 1L) || !all(vapply(data, is.numeric, TRUE)))
            stop("expected numeric data frame columns in the declared field order")
        return(.call("value_moment_rows", .encode(odp_tags[["natList"]], widths),
                     .encode(odp_tags[["f64Array"]], as.vector(t(as.matrix(data)))), .word(nrow(data))))
    }
    if (!is.list(data) || !all(vapply(data, function(row)
        is.list(row) && length(row) == length(widths) && all(lengths(row) == widths) &&
        all(vapply(row, is.numeric, TRUE)), TRUE))) stop("invalid bounded row layout")
    .call("value_moment_rows", .encode(odp_tags[["natList"]], widths),
          .encode(odp_tags[["f64Array"]], as.numeric(unlist(data, use.names = FALSE))), .word(length(data)))
}
invoke <- function(x, data) {
    if (inherits(x, "odp_odometer")) {
        v <- .encode_in_space(x$space$handle, .lm_factor_records(data, x$factor_domain), x$factor_domain)
        return(.wrap(.call("odometer_invoke", x$handle, v), "odp_queryable", space = x$space))
    }
    s <- input_space(x)$handle
    v <- .encode_in_space(s, .lm_factor_records(data, x$factor_domain), x$factor_domain)
    .finish(x$finish, .decode(.call(paste0(.prefix(x), "_invoke"), x$handle, v)))
}
map <- function(x, distance) {
    s <- input_space(x)$handle
    .decode(.call(paste0(.prefix(x), "_map"), x$handle, .encode_distance(s, distance)))
}
check <- function(x, d_in, d_out) {
    if (inherits(x, "odp_measurement")) return(allows(map(x, d_in), d_out))
    a <- .encode_distance(input_space(x)$handle, d_in)
    b <- .encode_distance(output_space(x)$handle, d_out)
    as.logical(.status("dyn_check", x$handle, a, b))
}
.construct <- function(name, domain, metric, ..., transformation = FALSE) {
    if (name %in% c("make_laplace", "make_gaussian")) {
        scale <- .unword(list(...)[[1L]], 2L)
        if (!is.finite(scale) || scale < 0) stop("MakeTransformation: noise scale must be finite and nonnegative", call. = FALSE)
    }
    s <- .as_space(domain, metric)
    h <- .call(name, s$handle, ...)
    if (transformation) .trans(h) else .measure(h)
}
.make_threshold <- function(name, input_domain, input_metric, scale, threshold) {
    s <- .as_space(input_domain, input_metric)$handle
    code <- .carrier(s)
    if (code[[1L]] == odp_tags[["map"]] && code[[3L]] %in% odp_tags[c("float", "float32")]) {
        threshold_code <- code[[3L]]
    } else {
        signed <- if (is.character(threshold)) startsWith(threshold, "-") else threshold < 0
        threshold_code <- odp_tags[[if (signed) "int" else "nat"]]
    }
    .measure(.call(name, s, .bits(scale), .encode(threshold_code, threshold)))
}
.algorithm <- function(x) match(match.arg(x, c("exponential", "permute_and_flip")), c("exponential", "permute_and_flip")) - 1L
.partial <- function(constructor, ...) {
    args <- list(...)
    force(constructor)
    structure(function(space) do.call(constructor, c(list(space), args)),
              class = c("odp_partial", "function"), constructor = constructor, arguments = args)
}
chain <- function(left, right) {
    force(left)
    force(right)
    if (inherits(left, "opendp_query")) return(.query_append(left, right))
    if (inherits(left, "odp_partial")) {
        f <- function(space) chain(left(space), right)
        return(structure(f, class = c("odp_partial", "function")))
    }
    if (inherits(left, "odp_space") && inherits(right, "odp_partial")) return(right(left))
    if (inherits(left, "odp_measurement") && is.function(right) &&
        !inherits(right, c("odp_partial", "odp_callable")))
        return(postprocess(left, right))
    a <- .h(left, "odp_transformation")
    if (inherits(right, "odp_partial")) right <- right(output_space(left))
    if (inherits(right, "odp_transformation"))
        return(.lm_with_domain(.trans(.call("dyn_chain", a, right$handle)), left$factor_domain))
    .lm_with_domain(.measure(.call("then_measurement", a, .h(right, "odp_measurement")), right$finish),
                    left$factor_domain)
}
make_chain_tt <- function(transformation1, transformation0) chain(transformation0, transformation1)
make_chain_mt <- function(measurement1, transformation0) chain(transformation0, measurement1)
postprocess <- function(measurement, fun) {
    if (!is.function(fun)) stop("expected function")
    h <- .h(measurement, "odp_measurement")
    .lm_with_domain(.measure(h, .chain_finish(measurement$finish, fun)), measurement$factor_domain)
}
.chain_finish <- function(previous, fun) {
    force(previous)
    force(fun)
    if (is.null(previous)) return(fun)
    function(x) {
        value <- previous(x)
        fun(value)
    }
}
make_chain_pm <- function(fun, measurement) postprocess(measurement, fun)
make_composition <- function(measurements) {
    h <- .call("measure_compose", lapply(measurements, .h, kind = "odp_measurement"))
    .measure(h, .finish_all(lapply(measurements, function(x) x$finish)))
}
.finish_all <- function(functions) {
    if (all(vapply(functions, is.null, logical(1)))) return(NULL)
    function(xs) Map(.finish, functions, xs)
}
pair <- function(left, right) {
    h <- .call("measure_pair", .h(left, "odp_measurement"), .h(right, "odp_measurement"))
    .measure(h, .finish_all(list(left$finish, right$finish)))
}
make_poisson <- function(measurement, sampling_probability)
    .measure(.call("make_poisson", .h(measurement, "odp_measurement"), .bits(sampling_probability)), measurement$finish)

.scored_callback <- function(finish) {
    force(finish)
    function(v) {
        value <- tryCatch(finish(.decode(v)), error = function(e) NULL)
        # Invalid candidates are rejected by native selection, not by the callback.
        if (!is.list(value) || length(value) != 2L)
            return(.call("value_float_bits", .bits(NaN)))
        score <- tryCatch(.bits(value[[1L]]), error = function(e) NULL)
        if (is.null(score))
            return(.call("value_float_bits", .bits(NaN)))
        .call("value_pair", .call("value_float_bits", score), .encode(odp_tags[["host"]], value[[2L]]))
    }
}
.select_private_candidate <- function(measurement, mean_repetitions, min_score, distribution, eta) {
    h <- .h(measurement, "odp_measurement")
    distribution <- match(distribution, c("negative_binomial", "poisson")) - 1L
    if (is.na(distribution)) stop("unsupported repetition distribution")
    if (distribution == 1L && !is.null(eta)) stop("eta must be omitted for Poisson repetitions")
    if (is.null(eta)) eta <- 1
    if (!is.null(measurement$finish))
        h <- .call("measure_postprocess", h, .scored_callback(measurement$finish))
    if (is.null(min_score))
        .measure(.call("make_select_private_candidate_best", h, .bits(mean_repetitions), .bits(eta), distribution))
    else
        .measure(.call("make_select_private_candidate_at_least", h, .bits(mean_repetitions),
                       .bits(min_score), .bits(eta), distribution))
}
make_select_private_candidate_best <- function(measurement, mean_repetitions,
                                               distribution = "negative_binomial", eta = NULL)
    .select_private_candidate(measurement, mean_repetitions, NULL, distribution, eta)
make_select_private_candidate_at_least <- function(measurement, mean_repetitions, min_score,
                                                   distribution = "negative_binomial", eta = NULL)
    .select_private_candidate(measurement, mean_repetitions, min_score, distribution, eta)

privacy_budget <- function(approx_dp = NULL, zCDP = NULL, renyiDP = NULL) {
    choices <- Filter(Negate(is.null), list(approx_dp = approx_dp, zCDP = zCDP, renyiDP = renyiDP))
    if (length(choices) != 1L) stop("expected one privacy budget")
    kind <- names(choices)[1L]
    p <- choices[[1L]]
    if (is.object(p) || !is.numeric(p) || length(p) != (if (kind == "renyiDP") 3L else 2L))
        stop("invalid budget parameters")
    if (any(!is.finite(p)) || p[length(p)-1L] < 0 || p[length(p)] < 0 || p[length(p)] > 1 ||
        (kind == "renyiDP" && p[1L] <= 1)) stop("invalid budget")
    structure(list(kind = kind, parameters = p), class = "odp_budget")
}
.as_budget <- function(x, delta = 0) {
    if (inherits(x, "odp_budget")) return(x)
    if (is.object(x) || is.object(delta)) stop("invalid budget parameters")
    privacy_budget(approx_dp = if (length(x) == 1L) c(x, delta) else x)
}
allows <- function(guarantee, epsilon, delta = 0) {
    g <- .value(guarantee)
    b <- .as_budget(epsilon, delta)
    name <- switch(b$kind, approx_dp = "guarantee_allows_f64", zCDP = "guarantee_allows_approx_zcdp",
                   renyiDP = "guarantee_allows_renyi")
    as.logical(do.call(.status, c(list(name, g), lapply(b$parameters, .bits))))
}
allows_zcdp <- function(guarantee, rho) {
    if (is.object(rho)) stop("invalid budget parameters")
    allows(guarantee, privacy_budget(zCDP = c(rho, 0)))
}
.report <- function(name, guarantee, xs, direction = "both") {
    d <- match(match.arg(direction, c("both", "forward", "reverse")), c("both", "forward", "reverse")) - 1L
    .decode(.call(name, .value(guarantee), .encode(odp_tags[["f64Array"]], xs), d))
}
delta <- function(guarantee, epsilon, direction = "both") .report("guarantee_delta_batch", guarantee, epsilon, direction)
log_delta <- function(guarantee, epsilon, direction = "both") .report("guarantee_log_delta_batch", guarantee, epsilon, direction)
epsilon <- function(guarantee, delta, direction = "both") .report("guarantee_epsilon_probability_batch", guarantee, delta, direction)
epsilon_from_log_delta <- function(guarantee, log_delta, direction = "both") .report("guarantee_epsilon_batch", guarantee, log_delta, direction)
beta <- function(guarantee, alpha, direction = "both") .report("guarantee_tradeoff_batch", guarantee, alpha, direction)
.features <- new.env(parent = emptyenv())
enable_features <- function(...) {
    for (f in c(...)) {
        if (!f %in% c("honest-but-curious", "unproven")) stop("unknown feature: ", f)
        .features[[f]] <- TRUE
    }
    invisible(NULL)
}
disable_features <- function(...) {
    for (f in c(...)) .features[[f]] <- FALSE
    invisible(NULL)
}
assert_features <- function(...) {
    for (f in c(...)) if (!isTRUE(.features[[f]])) stop("requires feature: ", f)
    invisible(NULL)
}
privacy_guarantee <- function() .guarantee(.call("guarantee_new"))
with_approx_dp <- function(guarantee, epsilon, delta) {
    assert_features("honest-but-curious")
    .guarantee(.call("guarantee_with_approx_dp", .value(guarantee), .bits(epsilon), .bits(delta)))
}
with_zCDP <- function(guarantee, rho, delta = 0) {
    assert_features("honest-but-curious")
    .guarantee(.call("guarantee_with_zcdp", .value(guarantee), .bits(rho), .bits(delta)))
}
privacy_accountant <- function(guarantee, orders) {
    a <- new.env(parent = emptyenv())
    a$handle <- .call("accountant_new", .value(guarantee), .encode(odp_tags[["f64Array"]], orders))
    class(a) <- "odp_accountant"
    a
}
accountant_add <- function(accountant, guarantee) {
    if (!inherits(accountant, "odp_accountant")) stop("expected accountant")
    if (isTRUE(accountant$updating)) stop("accountant update already in progress", call. = FALSE)
    accountant$updating <- TRUE
    on.exit(accountant$updating <- FALSE)
    accountant$handle <- .call("accountant_add", accountant$handle, .value(guarantee))
    invisible(accountant)
}
accountant_guarantee <- function(accountant) .decode(.call("accountant_guarantee", .h(accountant, "odp_accountant")))
query <- function(queryable, measurement, ...) {
    if (inherits(queryable, "opendp_context")) {
        if (!missing(measurement)) stop("supply query privacy arguments by name", call. = FALSE)
        return(.context_query(queryable, ...))
    }
    if (length(list(...))) stop("unexpected query arguments", call. = FALSE)
    if (inherits(queryable, "odp_user_queryable"))
        return(.decode(.call("user_queryable_eval", queryable$handle,
                             .encode(odp_tags[["host"]], measurement))))
    .finish(measurement$finish, .queryable_eval(queryable, measurement))
}
.queryable_eval <- function(queryable, measurement) {
    .decode(.call("queryable_eval", .h(queryable, "odp_queryable"), .h(measurement, "odp_measurement")))
}
.adapt_transition <- function(transition) {
    if (!is.function(transition)) stop("expected a transition function", call. = FALSE)
    force(transition)
    .adapt(function(q) transition(q, FALSE), odp_tags[["host"]])
}
new_queryable <- function(transition) {
    assert_features("honest-but-curious")
    .wrap(.call("new_user_queryable", .adapt_transition(transition)), "odp_user_queryable")
}
make_adaptive_composition <- function(input_domain, input_metric = NULL, d_in, d_mids) {
    s <- .as_space(input_domain, input_metric)$handle
    d <- .encode_distance(s, d_in)
    budgets <- lapply(d_mids, .as_budget)
    kinds <- vapply(budgets, function(b) b$kind, character(1))
    if (length(unique(kinds)) > 1L) stop("expected homogeneous budgets")
    p <- lapply(budgets, function(b) b$parameters)
    bounds <- .encode(odp_tags[["f64Array"]], vapply(p, function(x) x[length(x)-1L], numeric(1)))
    deltas <- .encode(odp_tags[["f64Array"]], vapply(p, function(x) x[length(x)], numeric(1)))
    if (length(kinds) && kinds[1L] == "renyiDP") {
        orders <- vapply(p, function(x) x[1L], numeric(1))
        if (length(unique(orders)) != 1L) stop("expected common Renyi order")
        return(.measure(.call("make_adaptive_renyi", s, d, bounds, deltas, .bits(orders[1L]))))
    }
    .measure(.call("make_adaptive_composition", s, d, bounds, deltas, length(kinds) > 0 && kinds[1L] == "zCDP"))
}
make_fully_adaptive_composition <- function(input_domain, input_metric = NULL, d_in = NULL) {
    space <- .as_space(input_domain, input_metric)
    h <- if (is.null(d_in)) .call("make_odometer", space$handle)
        else .call("make_odometer_at", space$handle, .encode_distance(space$handle, d_in))
    .wrap(h, "odp_odometer", space = space)
}
make_privacy_filter <- function(odometer, d_in, d_out) {
    o <- .h(odometer, "odp_odometer")
    s <- odometer$space$handle
    d <- .encode_distance(s, d_in)
    b <- .as_budget(d_out)
    p <- b$parameters
    h <- if (b$kind == "renyiDP") .call("make_exact_rdp_filter", o, d, .encode(odp_tags[["f64Array"]], p[1L]),
                                       .encode(odp_tags[["f64Array"]], p[2L]), .bits(p[3L]))
        else .call("make_scalar_privacy_filter", o, d, .bits(p[1L]), .bits(p[2L]), b$kind == "zCDP")
    .measure(h, .attach_space(odometer$space))
}
.attach_space <- function(space) {
    force(space)
    function(q) .wrap(.h(q, "odp_queryable"), "odp_queryable", space = space)
}
privacy_loss <- function(queryable, d_in) {
    h <- .h(queryable, "odp_queryable")
    if (is.null(queryable$space)) stop("expected an odometer queryable", call. = FALSE)
    d <- .encode_distance(queryable$space$handle, d_in)
    .wrap(.call("odometer_privacy_loss", h, d), "odp_realized_loss")
}
.loss <- function(loss, kind, order = 0)
    .unword(.call("realized_loss_cost", .h(loss, "odp_realized_loss"), kind, .bits(order)), 2L)
pure_dp <- function(loss) .loss(loss, 0L)
approx_dp <- function(loss) c(.loss(loss, 3L), .loss(loss, 4L))
zcdp <- function(loss) .loss(loss, 1L)
approx_zcdp <- function(loss) c(.loss(loss, 5L), .loss(loss, 6L))
renyi_dp <- function(loss, order) .loss(loss, 2L, order)
approx_renyi_dp <- function(loss, order) c(.loss(loss, 7L, order), .loss(loss, 8L, order))
fits <- function(loss, budget) {
    b <- .as_budget(budget)
    p <- b$parameters
    tag <- match(b$kind, c("approx_dp", "zCDP", "renyiDP")) - 1L
    as.logical(.status("realized_loss_fits", .h(loss, "odp_realized_loss"), tag,
                       .bits(if (tag == 2L) p[1L] else 0), .bits(p[length(p)-1L]), .bits(p[length(p)])))
}


# Explicitly trusted callbacks. Evaluate only through the native callback ABI,
# and return an owned native value or a failure, never a certificate on error.
.adapt <- function(fun, code) {
    if (!is.function(fun)) stop("expected a function")
    force(code)
    force(fun)
    function(v) {
        input <- .decode(v)
        .encode(code, fun(input))
    }
}
.extrinsic_transformation <- function(input_domain, input_metric, output_domain, output_metric,
                                      function_, stability_map, feature) {
    assert_features(feature)
    a <- make_space(input_domain, input_metric)$handle
    b <- make_space(output_domain, output_metric)$handle
    .trans(.call("make_extrinsic_transformation", a, b,
                 .adapt(function_, .carrier(b)), .adapt(stability_map, .distance(b))))
}
make_user_transformation <- function(input_domain, input_metric, output_domain, output_metric,
                                     function_, stability_map)
    .extrinsic_transformation(input_domain, input_metric, output_domain, output_metric,
                              function_, stability_map, "honest-but-curious")
.make_user_transformation <- function(input_domain, input_metric, output_domain, output_metric,
                                      function_, stability_map)
    .extrinsic_transformation(input_domain, input_metric, output_domain, output_metric,
                              function_, stability_map, "unproven")
.extrinsic_measurement <- function(input_domain, input_metric, function_, privacy_map, TO) {
    assert_features("honest-but-curious")
    s <- make_space(input_domain, input_metric)$handle
    codes <- setNames(odp_tags[c("int", "nat", "bool", "float", "float32",
                                 "intList", "natList", "f64Array", "f32List", "host", "hostQueryable")],
                      c("int", "Nat", "bool", "f64", "f32", "Vec<int>", "Vec<Nat>", "Vec<f64>", "Vec<f32>", "ExtrinsicObject", "UserQueryable"))
    if (!TO %in% names(codes) || !is.function(privacy_map)) stop("invalid release type or map")
    name <- if (TO == UserQueryable) "make_extrinsic_queryable_measurement" else "make_extrinsic_measurement"
    .measure(.call(name, s, .adapt(function_, codes[[TO]]), .adapt_privacy_map(privacy_map)),
             if (TO == ExtrinsicObject) identity else NULL)
}
.adapt_privacy_map <- function(fun) {
    force(fun)
    function(v) {
        distance <- .decode(v)
        .value(fun(distance))
    }
}
make_user_measurement <- function(input_domain, input_metric, function_, privacy_map, TO)
    .extrinsic_measurement(input_domain, input_metric, function_, privacy_map, TO)
.make_user_measurement <- make_user_measurement
.with_curve <- function(guarantee, curve, delta, profile) {
    assert_features("honest-but-curious")
    if (!is.function(curve)) stop("expected a curve function")
    .guarantee(.call("guarantee_with_curve", .value(guarantee), .adapt_curve(curve), .bits(delta), profile))
}
.adapt_curve <- function(curve) {
    force(curve)
    function(v) {
        xs <- .decode(v)
        i <- order(xs)
        ys <- curve(xs[i])
        if (is.object(ys) || !is.numeric(ys) || length(ys) != length(xs)) stop("invalid curve result")
        result <- numeric(length(xs))
        result[i] <- ys
        .encode(odp_tags[["f64Array"]], result)
    }
}
with_renyiDP <- function(guarantee, curve, delta = 0) .with_curve(guarantee, curve, delta, FALSE)
with_log_profile <- function(guarantee, log_delta, delta_slack = 0)
    .with_curve(guarantee, log_delta, delta_slack, TRUE)
