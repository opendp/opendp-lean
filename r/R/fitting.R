.fit_encode <- function(tag, value) .encode(odp_tags[[tag]], value)
.fit_pair <- function(left, right) .call("value_pair", left, right)
.fit_tuple <- function(values) {
    result <- .fit_encode("nat", 0)
    for (value in rev(c(list(.fit_encode("nat", length(values))), values)))
        result <- .fit_pair(value, result)
    result
}
.fit_terms <- function(terms) .fit_tuple(lapply(terms, function(term) .fit_encode("natList", term)))
.fit_design <- function(flags, responses, terms)
    .fit_pair(.fit_encode("natList", flags),
              .fit_pair(.fit_encode("natList", responses), .fit_terms(terms)))

moments_domain <- function(bounds, max_rows, fixed = TRUE, nonnegative = character()) {
    columns <- names(bounds)
    if (!is.numeric(bounds) || is.null(columns) || anyNA(columns) || any(!nzchar(columns)) ||
        anyDuplicated(columns) || !all(nonnegative %in% columns))
        stop("expected named numeric bounds and declared nonnegative columns")
    d <- .domain(.call("domain_moments", .fit_encode("natList", rep(1, length(bounds))),
                       .fit_encode("f64Array", bounds),
                       .fit_encode("natList", as.integer(columns %in% nonnegative)),
                       .word(max_rows), .flag(fixed)))
    d$columns <- columns
    d
}

.lm_formula <- function(formula) {
    if (!inherits(formula, "formula") || length(formula) != 3L)
        stop("expected a two-sided numeric formula")
    lhs <- formula[[2L]]
    responses <- if (is.call(lhs) && identical(lhs[[1L]], quote(cbind))) as.list(lhs)[-1L] else list(lhs)
    if (!length(responses) || !all(vapply(responses, is.symbol, TRUE)))
        stop("responses must be column names or cbind of column names")
    intercept <- TRUE
    terms <- list()
    add <- function(expr) {
        if (is.symbol(expr)) {
            terms[[length(terms)+1L]] <<- as.character(expr)
        } else if (is.numeric(expr) && length(expr) == 1L && !is.na(expr) && expr %in% c(0, 1)) {
            intercept <<- as.logical(expr)
        } else if (is.call(expr) && length(expr) == 3L && identical(expr[[1L]], quote(`+`))) {
            add(expr[[2L]])
            add(expr[[3L]])
        } else if (is.call(expr) && length(expr) == 3L && identical(expr[[1L]], quote(`-`)) &&
                   is.numeric(expr[[3L]]) && identical(as.double(expr[[3L]]), 1)) {
            add(expr[[2L]])
            intercept <<- FALSE
        } else if (is.call(expr) && length(expr) == 3L && is.symbol(expr[[2L]]) &&
                   is.symbol(expr[[3L]]) && (identical(expr[[1L]], quote(`*`)) ||
                                             identical(expr[[1L]], quote(`:`)))) {
            a <- as.character(expr[[2L]])
            b <- as.character(expr[[3L]])
            if (identical(expr[[1L]], quote(`*`))) terms <<- c(terms, list(a, b))
            terms[[length(terms)+1L]] <<- c(a, b)
        } else {
            stop("unsupported numeric formula term")
        }
    }
    add(formula[[3L]])
    list(responses = vapply(responses, as.character, ""), terms = terms, intercept = intercept)
}

.lm_refs <- function(columns, names) {
    if (!is.character(names) || anyNA(names)) stop("expected named numeric columns")
    ids <- match(names, columns)
    if (anyNA(ids)) stop("unknown public column: ", paste(names[is.na(ids)], collapse = ", "))
    as.vector(rbind(ids - 1L, rep(0L, length(ids))))
}
.lm_term_refs <- function(columns, terms) {
    if (!is.list(terms)) stop("expected a list of numeric product terms")
    lapply(terms, function(term) {
        if (is.matrix(term) && ncol(term) == 2L && is.numeric(term))
            as.vector(t(term))
        else .lm_refs(columns, term)
    })
}

.fit_design_clip <- function(spec) {
    allowed <- c("radius", "center", "scale")
    if (!is.list(spec) || is.null(names(spec)) || anyDuplicated(names(spec)) ||
        !all(names(spec) %in% allowed) || !is.numeric(spec$radius) || length(spec$radius) != 1L)
        stop("design_clip needs a radius and optional ordered center and scale vectors")
    vector <- function(value) {
        if (is.null(value)) return(.fit_encode("nat", 0L))
        if (!is.numeric(value) || !is.null(dim(value)) || !is.null(names(value)))
            stop("design_clip center and scale must follow the normalized predictor order")
        .fit_encode("f64Array", value)
    }
    .fit_pair(.fit_encode("float", spec$radius),
              .fit_pair(vector(spec$center), vector(spec$scale)))
}
.lm_alpha <- function(alpha) {
    if (!is.numeric(alpha) || length(alpha) != 1L || !is.finite(alpha) || alpha < 0)
        stop("alpha must be finite and nonnegative")
    .fit_encode("f64Array", alpha)
}

dp_moment_workload <- function(domain, terms, input_metric = symmetric_distance()) {
    space <- make_space(domain, input_metric)
    .trans(.call("make_row_monomials", space$handle, .fit_terms(.lm_term_refs(domain$columns, terms))))
}

dp_moment_view <- function(transformation, release, domain, terms) {
    space <- make_space(domain, input_metric(transformation))
    if (!space_equal(space, input_space(transformation))) stop("expected the workload's declared domain")
    result <- .call("decode_row_monomials", .h(transformation, "odp_transformation"),
                    .fit_terms(.lm_term_refs(domain$columns, terms)), .fit_encode("f64Array", release))
    setNames(.decode(result), names(terms))
}

dp_lm_plan <- function(formula, domain, alpha = 0, weight = NULL, input_metric = symmetric_distance(),
                       transformation = NULL, extra = list(), response_gram = FALSE,
                       design_clip = NULL, design_rows = NULL) {
    .lm_alpha(alpha)
    columns <- domain$columns
    if (is.null(columns)) stop("expected a named moments domain")
    parsed <- .lm_formula(formula)
    if (!is.null(weight) && length(weight) != 1L) stop("expected one scalar weight column")
    flags <- c(as.integer(parsed$intercept), .lm_refs(columns, if (is.null(weight)) character() else weight),
               if (.flag(response_gram)) 1L)
    spec <- .fit_design(flags, .lm_refs(columns, parsed$responses), .lm_term_refs(columns, parsed$terms))
    space <- make_space(domain, input_metric)
    config <- .fit_encode("float", alpha)
    if (!is.null(design_clip)) config <- .fit_pair(config, .fit_design_clip(design_clip))
    requests <- .fit_pair(.fit_encode("natList", c(0, 0, as.integer(response_gram))),
                          .fit_pair(.fit_tuple(list()), .fit_tuple(list(.fit_pair(spec, config)))))
    info <- .call("fit_plan_info", space$handle, requests, .flag(FALSE))
    schema <- .call("value_first", info)
    tag <- .decode(schema)
    mapped <- tag[[1L]][[1L]] == 3
    source <- if (mapped) tag[[2L]][[1L]] else tag
    design <- source[[2L]][[2L]]
    if (is.null(transformation)) {
        if (!is.null(design_rows)) stop("supply design_rows when binding an existing mapped workload")
        bound <- .call("make_fit_layout", space$handle, schema, .fit_terms(.lm_term_refs(columns, extra)))
        transformation <- .trans(bound)
        if (mapped) design_rows <- .trans(.call("make_design_rows", space$handle, schema))
    } else {
        if (length(extra)) stop("include all extra terms when compiling the existing workload")
        if (mapped != !is.null(design_rows)) stop("a configured formula requires its certified design_rows for binding")
        if (mapped) {
            bound <- .call("bind_mapped_fit_layout", .h(design_rows, "odp_transformation"),
                           .h(transformation, "odp_transformation"), schema)
            transformation <- .trans(bound)
        } else {
            if (!space_equal(space, input_space(transformation))) stop("incompatible workload input space")
            bound <- .call("bind_fit_layout", .h(transformation, "odp_transformation"), schema)
        }
    }
    terms <- design[[2L]][[2L]]
    term_columns <- lapply(terms, function(term) columns[term[seq(1, length(term), by = 2)]+1L])
    list(transformation = transformation, bound = bound, alpha = alpha, columns = columns,
         terms = terms, term_columns = term_columns, responses = parsed$responses, intercept = parsed$intercept,
         design_rows = design_rows)
}

.lm_state <- function(plan, value) {
    coefficients <- do.call(cbind, value[[2L]][[2L]])
    intercept <- value[[2L]][[1L]]
    labels <- vapply(plan$term_columns, paste, "", collapse = ":")
    if (plan$intercept) {
        coefficients <- rbind(intercept, coefficients)
        labels <- c("(Intercept)", labels)
    }
    dimnames(coefficients) <- list(labels, plan$responses)
    structure(list(coefficients = coefficients, rank = value[[1L]], native = value,
                   columns = plan$columns, terms = plan$terms, term_columns = plan$term_columns),
              class = "odp_linear_state")
}

coef.odp_linear_state <- function(object, ...) {
    if (ncol(object$coefficients) == 1L)
        setNames(as.vector(object$coefficients), rownames(object$coefficients))
    else object$coefficients
}

predict.odp_linear_state <- function(object, newdata, ...) {
    used <- unique(unlist(object$term_columns))
    if (!is.data.frame(newdata) || !all(used %in% names(newdata)) ||
        !all(vapply(newdata[used], is.numeric, TRUE))) stop("expected public numeric predictor columns")
    fields <- lapply(object$columns, function(col) if (col %in% used) newdata[[col]] else NULL)
    rows <- lapply(seq_len(nrow(newdata)), function(i) .fit_tuple(lapply(fields, function(field)
        .fit_encode("f64Array", if (is.null(field)) numeric() else field[[i]]))))
    state <- .fit_pair(.fit_encode("nat", object$rank), .fit_pair(
        .fit_encode("f64Array", object$native[[2L]][[1L]]),
        .fit_tuple(lapply(object$native[[2L]][[2L]], function(b) .fit_encode("f64Array", b)))))
    values <- .decode(.call("apply_linear_fit", state, .fit_terms(object$terms), .fit_tuple(rows)))
    out <- matrix(as.numeric(unlist(values)), nrow = nrow(newdata), ncol = ncol(object$coefficients), byrow = TRUE,
                  dimnames = list(NULL, colnames(object$coefficients)))
    if (ncol(out) == 1L) out[, 1L] else out
}

.lm_scale <- function(scale) {
    if (!is.numeric(scale) || length(scale) != 1L || !is.finite(scale) || scale < 0)
        stop("Gaussian scale must be finite and nonnegative")
    as.double(scale)
}

.lm_fit_noise <- function(plan, scale) {
    views <- .call("moment_views", plan$bound)
    rows <- .call("value_second", views)
    first <- function(x) .call("value_first", x)
    second <- function(x) .call("value_second", x)
    map_values <- function(xs, f) lapply(seq_len(.status("value_list_len", xs)), function(i)
        f(.call("value_list_get", xs, .word(i - 1L))))
    entries <- map_values(rows, function(row) map_values(row, function(entry) {
        ratio <- second(entry)
        parts <- .decode(.call("value_radius_parts", second(ratio)))
        list(index = .decode(first(entry)), negative = .decode(first(ratio)),
             numerator = parts[[1L]], denominator = parts[[2L]])
    }))
    width <- .decode(.call("space_size", output_space(.trans(plan$bound))$handle))
    list(size = width, rows = entries, scale = scale)
}

.lm_released <- function(plan, value, scale) {
    summary <- .decode(.call("fit_moment_summary", .lm_tagged(value)))
    as_matrix <- function(rows) {
        if (is.null(rows)) return(NULL)
        if (!length(rows)) return(matrix(numeric(), 0L, 0L))
        do.call(rbind, rows)
    }
    summary[c(5L, 7L, 8L)] <- lapply(summary[c(5L, 7L, 8L)], as_matrix)
    names(summary) <- c("mass", "mass_is_public", "feature_sums", "feature_squares",
                        "feature_gram", "response_sums", "feature_response", "response_gram")
    names(value) <- c("schema", "statistics")
    coordinates <- if (value$schema[[1L]][[1L]] == 3) "mapped" else "original"
    structure(c(value, list(summary = summary, noise = .lm_fit_noise(plan, scale),
                            coordinate_system = coordinates)), class = "odp_linear_moments")
}

dp_lm_measurement <- function(plan, scale, retain_moments = FALSE) {
    retain_moments <- .flag(retain_moments)
    scale <- .lm_scale(scale)
    .measure(.call("make_linear_fit", plan$bound, .lm_alpha(plan$alpha), .bits(scale), retain_moments),
             function(value) {
                 if (is.null(value)) stop("linear reconstruction failed after release")
                 if (retain_moments) {
                     list(model = .lm_state(plan, value[[1L]][[1L]]),
                          moments = .lm_released(plan, value[[2L]], scale))
                 } else .lm_state(plan, value[[1L]])
             })
}

unit_of <- function(contributions = NULL, changes = NULL, absolute = NULL, l1 = NULL, l2 = NULL,
                    local = NULL, identifier = NULL, ordered = FALSE, U = NULL) {
    values <- list(contributions, changes, absolute, l1, l2, local)
    if (sum(!vapply(values, is.null, logical(1))) != 1L) stop("specify exactly one distance")
    if (!is.null(identifier) || isTRUE(ordered)) stop("identifier and ordered metrics are not supported")
    if (!is.null(contributions) || !is.null(changes)) {
        if (!is.null(U)) stop("U is only supported for numeric distances")
        count <- if (is.null(changes)) contributions else changes
        if (!is.numeric(count) || length(count) != 1L || !is.finite(count) ||
            count < 0 || count != trunc(count)) stop("expected a nonnegative row count")
        distance <- if (is.null(changes)) count else 2*count
        .word(distance)
        return(list(metric = symmetric_distance(), distance = distance))
    }
    if (!is.null(local)) {
        if (!is.logical(local) || length(local) != 1L || is.na(local) || !is.null(U))
            stop("local must be a Boolean and the only parameter")
        return(list(metric = discrete_distance(), distance = as.integer(local)))
    }
    value <- Filter(Negate(is.null), list(absolute, l1, l2))[[1L]]
    if (!is.numeric(value) || length(value) != 1L || !is.finite(value) || value < 0)
        stop("expected a finite nonnegative distance")
    type <- if (!is.null(U)) U else if (is.integer(value)) "Nat" else "f64"
    constructor <- if (!is.null(absolute)) absolute_distance else if (!is.null(l1)) l1_distance else l2_distance
    list(metric = constructor(type), distance = value)
}

loss_of <- function(epsilon = NULL, delta = NULL, rho = NULL) {
    if (is.null(epsilon) == is.null(rho)) stop("specify exactly one of epsilon and rho")
    value <- if (is.null(epsilon)) rho else epsilon
    kind <- if (is.null(epsilon)) "zCDP" else "approx_dp"
    if (length(value) == 1L && is.numeric(value) && is.infinite(value) && value > 0 &&
        (is.null(delta) || identical(as.double(delta), 0)))
        return(structure(list(kind = kind), class = "odp_unbounded_budget"))
    do.call(privacy_budget, setNames(list(c(value, if (is.null(delta)) 0 else delta)), kind))
}

dp_lm <- function(formula, data, privacy_unit, privacy_loss, domain = NULL,
                  bounds = NULL, max_rows = NULL, alpha = 0, weight = NULL, design_clip = NULL) {
    unit <- unit_of(contributions = privacy_unit$distance)
    if (!identical(privacy_unit$metric, unit$metric)) stop("expected symmetric distance")
    distance <- unit$distance
    budget <- privacy_loss
    if (!inherits(budget, "odp_budget") || !budget$kind %in% c("approx_dp", "zCDP"))
        stop("expected an approximate DP or zCDP allowance")
    if (budget$kind == "approx_dp" && budget$parameters[2L] == 0)
        stop("Gaussian fitting requires positive delta for epsilon-DP")
    if (is.null(domain)) {
        if (is.null(bounds) || is.null(max_rows)) stop("supply a domain or public bounds and max_rows")
        domain <- moments_domain(bounds, max_rows, fixed = FALSE,
                                 nonnegative = if (is.null(weight)) character() else weight)
    } else if (!is.null(bounds) || !is.null(max_rows)) stop("supply a domain or bounds and max_rows")
    space <- make_space(domain, unit$metric)
    if (!is.null(.odp("space_size", space$handle)) && distance %% 2 != 0)
        stop("fixed-size row replacement requires an even edit distance")
    plan <- dp_lm_plan(formula, domain, alpha, weight, unit$metric, design_clip = design_clip)
    make <- function(scale) dp_lm_measurement(plan, scale)
    measurement <- make(0)
    if (!check(measurement, distance, budget)) {
        if (all(budget$parameters == 0)) stop("the declared allowance cannot cover this fitting measurement")
        measurement <- binary_search_chain(make, distance, budget)
    }
    if (!check(measurement, distance, budget)) stop("fitting measurement exceeds the privacy allowance")
    if (is.data.frame(data)) data <- data[plan$columns]
    invoke(measurement, data)
}

dp_lm_moments <- function(plan, release, scale = NULL) {
    if (!is.null(scale)) scale <- .lm_scale(scale)
    value <- .decode(.call("decode_fit_moment_release", plan$bound, .fit_encode("f64Array", release)))
    .lm_released(plan, value, scale)
}

.lm_schema_value <- function(schema) {
    header <- .fit_encode("natList", schema[[1L]])
    payload <- schema[[2L]]
    if (schema[[1L]][[1L]] == 3) {
        clip <- payload[[2L]]
        config <- list(radius = clip[[1L]], center = clip[[2L]][[1L]], scale = clip[[2L]][[2L]])
        return(.fit_pair(header, .fit_pair(.lm_schema_value(payload[[1L]]), .fit_design_clip(config))))
    }
    fields <- .fit_tuple(lapply(payload[[1L]], function(field)
        .fit_pair(.fit_encode("natList", field[[1L]]), .fit_encode("radius", field[[2L]]))))
    design <- payload[[2L]]
    .fit_pair(header, .fit_pair(fields, .fit_design(design[[1L]], design[[2L]][[1L]], design[[2L]][[2L]])))
}

.lm_tagged <- function(moments) {
    .fit_pair(.lm_schema_value(moments[[1L]]), .fit_encode("f64Array", moments[[2L]]))
}

dp_lm_refit <- function(plan, moments, alpha = plan$alpha) {
    if (!inherits(moments, "odp_linear_moments")) stop("expected tagged linear moments")
    result <- .decode(.call("refit_linear", plan$bound, .lm_tagged(moments), .lm_alpha(alpha)))
    .lm_state(plan, result[[1L]])
}
