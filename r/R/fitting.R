.fit_encode <- function(tag, value) .encode(odp_tags[[tag]], value)

.moment_batch_value <- function(n, fields, roles, numeric, keys, offsets=NULL, factors=integer()) {
    roles <- .fit_encode("natList", roles)
    if (length(factors)) roles <- .fit_pair(roles, .fit_encode("natList", factors))
    schema <- .fit_pair(.fit_encode("natList", fields), roles)
    .call("value_moment_batch",.word(n),schema,.fit_encode("f64Array",numeric),.odp("encode_bytes",keys),
          if (is.null(offsets)) .fit_encode("nat",0) else .odp("encode_bytes",offsets))
}
.moment_batch_space <- function(space, metric, roles = integer(), factors = integer()) {
    native <- .call("space_domain", space$handle)
    schema <- .fit_encode("natList", c(roles, rep.int(2L, length(factors))))
    if (length(factors)) schema <- .fit_pair(schema, .fit_encode("natList", factors))
    make_space(.domain(.call("domain_moment_batch", native, schema)), metric)
}
# Contribution bounds as in OpenDP Polars: a list of (grouping, L0, L-inf)
# pairs, each a list with `by` (zero-based key lanes) and optional
# `num_groups` (L0) and `per_group` (L-inf). Total rows is `per_group` on `by=c()`.
# `exclusive=TRUE` declares that each group holds one individual's rows only.
.moment_bound_words <- function(bounds) {
    words <- length(bounds)
    for (bound in bounds) {
        lanes <- as.numeric(bound$by)
        words <- c(words, length(lanes), lanes)
        for (key in c("num_groups", "per_group"))
            words <- c(words, if (is.null(bound[[key]])) 0 else c(1, bound[[key]]))
        words <- c(words, if (isTRUE(bound$exclusive)) 1 else 0)
    }
    words
}
# Public facts about a grouping: `by`, an optional `key_range` (one exclusive
# bound per index lane), optional `lengths`, a list of list(key, count), and an
# optional `max_length` (no group has more rows).
.moment_invariant_words <- function(invariants) {
    dec <- function(x) format(x, scientific = FALSE, trim = TRUE)
    words <- dec(length(invariants))
    for (invariant in invariants) {
        lanes <- as.numeric(invariant$by)
        words <- c(words, dec(length(lanes)), dec(lanes))
        words <- c(words, if (is.null(invariant$key_range)) "0" else c("1", dec(invariant$key_range)))
        if (is.null(invariant$lengths)) words <- c(words, "0") else {
            words <- c(words, "1", dec(length(invariant$lengths)))
            for (entry in invariant$lengths)
                words <- c(words, vapply(entry[[1L]], function(k) dec(.unword(.word(k, TRUE), 0L)), ""), dec(entry[[2L]]))
        }
        words <- c(words, if (is.null(invariant$max_length)) "0" else c("1", dec(invariant$max_length)))
    }
    words
}
# A moment table over a row space's fields, with a bounds distance. The row
# domain's cap and fixed size carry over; `invariants` add more.
.moment_table_space <- function(space, roles = integer(), factors = integer(), invariants = list()) {
    native <- .call("space_domain", space$handle)
    schema <- .fit_encode("natList", c(roles, rep.int(2L, length(factors))))
    if (length(factors)) schema <- .fit_pair(schema, .fit_encode("natList", factors))
    declared <- .call("encode_words", .moment_invariant_words(invariants), FALSE, FALSE)
    make_space(.domain(.call("domain_moment_table", native, schema, declared)), .metric("MOMENT_BOUNDS"))
}
# The table as row data (an oracle bridge to the row stack).
.moment_table_rows <- function(space) .trans(.call("make_moment_table_rows", space$handle))
.lm_factor_slots <- function(tag) {
    if (identical(as.integer(tag[[1L]]), c(6L, 4L)))
        return(sort(unique(unlist(lapply(tag[[2L]], .lm_factor_slots)))))
    if (identical(as.integer(tag[[1L]]), c(6L, 3L))) {
        map <- tag[[2L]][[1L]]
        if (!map[[1L]][[4L]]) return(integer())
        factors <- map[[2L]][[2L]][[2L]]
    } else {
        if (tag[[1L]][[1L]] != 4L) return(integer())
        factors <- tag[[2L]][[2L]]
    }
    if (identical(as.integer(factors[[1L]]), 7L))
        return(vapply(factors[[2L]], function(f) f[[1L]][[1L]], 0))
    factors[[1L]][[1L]]
}
.lm_workload_space <- function(domain, metric, transformation) {
    space <- make_space(domain, metric)
    if (!is.null(transformation)) {
        input <- input_space(transformation)$handle
        if (.carrier(input)[[1L]] == odp_tags[["momentBatch"]]) {
            schema <- .decode(.call("space_moment_batch_schema", input))[[2L]]
            roles <- schema[[2L]][[1L]]
            return(.moment_batch_space(space, metric, roles[roles != 2L], schema[[2L]][[2L]]))
        }
    }
    space
}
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

moments_domain <- function(bounds, max_rows, fixed = TRUE, nonnegative = character(), schema = NULL) {
    columns <- names(bounds)
    if (!is.numeric(bounds) || is.null(columns) || anyNA(columns) || any(!nzchar(columns)) ||
        anyDuplicated(columns) || !all(nonnegative %in% columns))
        stop("expected named numeric bounds and declared nonnegative columns")
    factor <- NULL
    if (!is.null(schema)) {
        if (!is.list(schema) || !length(schema) || is.null(names(schema)) ||
            any(!nzchar(names(schema))) || anyDuplicated(names(schema)) || !all(names(schema) %in% columns))
            stop("expected named public factor schemas")
        factors <- list()
        for (name in columns[columns %in% names(schema)]) {
            column <- match(name, columns)
            spec <- schema[[name]]
            if (!is.na(bounds[column]) || !is.list(spec) || anyDuplicated(names(spec)) ||
                !all(names(spec) %in% c("levels", "reference", "other")))
                stop("declare the factor bound as NA and supply levels, reference (optional) and other")
            levels <- spec[["levels"]]
            if (!is.character(levels) || !length(levels) || anyNA(levels))
                stop("expected distinct public string levels")
            levels <- enc2utf8(levels)
            if (anyDuplicated(levels)) stop("expected distinct public string levels")
            lookup <- function(label) {
                if (!is.character(label) || length(label) != 1L || is.na(label) || !(label %in% levels))
                    stop("reference and fallback must be public levels")
                match(label, levels) - 1L
            }
            reference <- if (is.null(spec[["reference"]])) 0L else lookup(spec[["reference"]])
            factors[[length(factors)+1L]] <- list(shape = c(column - 1L, reference, lookup(spec[["other"]])),
                                                   name = columns[column], levels = levels)
            bounds[column] <- length(levels) - 1
            nonnegative <- union(nonnegative, columns[column])
        }
        factor <- if (length(factors) == 1L) factors[[1L]] else structure(factors, class = "odp_factor_set")
    }
    d <- .domain(.call("domain_moments", .fit_encode("natList", rep(1, length(bounds))),
                       .fit_encode("f64Array", bounds),
                       .fit_encode("natList", as.integer(columns %in% nonnegative)),
                       .word(max_rows), .flag(fixed)))
    d$columns <- columns
    d$factor <- factor
    d
}

.lm_factors <- function(factor) {
    if (is.null(factor)) list() else if (inherits(factor, "odp_factor_set")) unclass(factor) else list(factor)
}

grouped_moments_domain <- function(bounds, max_units, max_rows_per_unit,
                                   nonnegative = character(), schema = NULL, slots = NULL) {
    rows <- moments_domain(bounds, max_units, fixed = FALSE, nonnegative, schema)
    handle <- .call("domain_shared_grouped_moments", rows$handle, .word(max_rows_per_unit))
    if (!is.null(slots)) handle <- .call("domain_moment_time_axis", handle, .word(0L), .word(slots))
    domain <- .domain(handle)
    domain$slots <- slots
    domain$columns <- rows$columns
    domain$factor <- rows$factor
    domain$grouped <- TRUE
    domain$bounds <- bounds
    domain$max_units <- max_units
    domain$max_rows_per_unit <- max_rows_per_unit
    domain$nonnegative <- nonnegative
    domain
}

.lm_lag_label <- function(name, k) paste0('lag(', name, ', ', sprintf('%.0f', k), ')')

.lm_lag_ref <- function(name) {
    if (!startsWith(name, 'lag(')) return(list(field=name, offset=0))
    capture <- regmatches(name, regexec('^lag\\((.*), ([0-9]+)\\)$', name))[[1L]]
    list(field=capture[[2L]], offset=as.numeric(capture[[3L]]))
}

.lm_formula <- function(formula) {
    if (!inherits(formula, "formula") || length(formula) != 3L)
        stop("expected a two-sided linear formula")
    lhs <- formula[[2L]]
    responses <- if (is.call(lhs) && identical(lhs[[1L]], quote(cbind))) as.list(lhs)[-1L] else list(lhs)
    if (!length(responses) || !all(vapply(responses, is.symbol, TRUE)))
        stop("responses must be column names or cbind of column names")
    intercept <- TRUE
    terms <- list()
    random <- list()
    iv <- NULL
    offset <- NULL
    numeric_ref <- function(expr) {
        if (is.symbol(expr)) return(as.character(expr))
        if (is.call(expr) && length(expr) == 3L && identical(expr[[1L]], quote(lag)) &&
            is.null(names(as.list(expr))) && is.symbol(expr[[2L]])) {
            k <- expr[[3L]]
            if (is.numeric(k) && is.finite(k) && k > 0 && k == trunc(k))
                return(.lm_lag_label(as.character(expr[[2L]]), k))
        }
        stop('expected a numeric column or lag(column, positive integer)')
    }
    product <- function(expr) {
        if (is.symbol(expr) || (is.call(expr) && identical(expr[[1L]], quote(lag))))
            return(list(numeric_ref(expr)))
        if (is.call(expr) && length(expr) == 2L && identical(expr[[1L]], quote(`(`)))
            return(product(expr[[2L]]))
        if (is.call(expr) && length(expr) == 2L && identical(expr[[1L]], quote(factor)) &&
            is.null(names(as.list(expr))))
            return(list(list(factor = numeric_ref(expr[[2L]]))))
        if (is.call(expr) && length(expr) == 3L && identical(expr[[1L]], quote(`:`)))
            return(c(product(expr[[2L]]), product(expr[[3L]])))
        stop("expected a column, factor(column), or an explicit product")
    }
    star_terms <- function(expr) {
        if (is.call(expr) && length(expr) == 2L && identical(expr[[1L]], quote(`(`)))
            return(star_terms(expr[[2L]]))
        if (is.call(expr) && length(expr) == 3L && identical(expr[[1L]], quote(`*`))) {
            a <- star_terms(expr[[2L]])
            b <- star_terms(expr[[3L]])
            return(c(a, b, unlist(lapply(a, function(x) lapply(b, function(y) c(x, y))), recursive=FALSE)))
        }
        list(product(expr))
    }
    random_block <- function(design, group) {
        keys <- product(group)
        if (any(vapply(keys, is.list, TRUE)) || anyDuplicated(keys))
            stop("expected grouping column names without repetition")
        axes <- list()
        has_intercept <- TRUE
        collect <- function(expr) {
            if (is.numeric(expr) && length(expr) == 1L && expr %in% c(0,1))
                has_intercept <<- expr == 1
            else if (is.call(expr) && length(expr) == 3L && identical(expr[[1L]], quote(`+`))) {
                collect(expr[[2L]])
                collect(expr[[3L]])
            } else if (is.call(expr) && length(expr) == 3L && identical(expr[[1L]], quote(`-`)) &&
                       is.numeric(expr[[3L]]) && identical(as.double(expr[[3L]]), 1)) {
                collect(expr[[2L]])
                has_intercept <<- FALSE
            } else axes <<- c(axes, star_terms(expr))
        }
        collect(design)
        if (any(vapply(unlist(axes, recursive=FALSE), function(x) is.list(x) || startsWith(x, 'lag('), TRUE)))
            stop('expected contemporaneous numeric random terms')
        axes <- lapply(axes, unlist)
        if (has_intercept) axes <- c(list(character()), axes)
        if (!length(axes)) stop("expected a nonempty random block")
        list(keys=unlist(keys), axes=axes)
    }
    add <- function(expr) {
        if (is.call(expr) && length(expr) == 2L && identical(expr[[1L]], quote(`(`))) {
            add(expr[[2L]])
        } else if (is.call(expr) && identical(expr[[1L]], quote(offset))) {
            if (!is.null(offset) || length(expr) != 2L || !is.symbol(expr[[2L]])) stop("expected one named offset column")
            offset <<- as.character(expr[[2L]])
        } else if (is.call(expr) && identical(expr[[1L]], quote(iv))) {
            if (!is.null(iv) || length(expr) != 3L) stop("expected one IV term")
            roles <- function(node) {
                if (is.call(node) && length(node) == 3L && identical(node[[1L]], quote(`+`)))
                    return(c(roles(node[[2L]]), roles(node[[3L]])))
                numeric_ref(node)
            }
            iv <<- list(endogenous=roles(expr[[2L]]), instruments=roles(expr[[3L]]))
        } else if (is.call(expr) && length(expr) == 3L && identical(expr[[1L]], quote(`|`))) {
            random[[length(random)+1L]] <<- random_block(expr[[2L]],expr[[3L]])
        } else if (is.numeric(expr) && length(expr) == 1L && !is.na(expr) && expr %in% c(0, 1)) {
            intercept <<- as.logical(expr)
        } else if (is.call(expr) && length(expr) == 3L && identical(expr[[1L]], quote(`+`))) {
            add(expr[[2L]])
            add(expr[[3L]])
        } else if (is.call(expr) && length(expr) == 3L && identical(expr[[1L]], quote(`-`)) &&
                   is.numeric(expr[[3L]]) && identical(as.double(expr[[3L]]), 1)) {
            add(expr[[2L]])
            intercept <<- FALSE
        } else if (is.call(expr) && length(expr) == 3L && identical(expr[[1L]], quote(`*`))) {
            terms <<- c(terms, star_terms(expr))
        } else {
            terms[[length(terms)+1L]] <<- product(expr)
        }
    }
    add(formula[[3L]])
    responses <- vapply(responses, as.character, "")
    if (!is.null(iv)) {
        controls <- unlist(lapply(terms, function(term) vapply(term, function(node)
            if (is.list(node)) node$factor else node, "")), use.names=FALSE)
        if (length(responses) != 1L || length(random) || !length(iv$instruments) ||
            anyDuplicated(c(responses, iv$endogenous, iv$instruments)) ||
            any(c(iv$endogenous, iv$instruments) %in% controls)) stop("IV roles must be distinct numeric columns")
        if (length(iv$instruments) < length(iv$endogenous))
            stop("IV needs at least as many instruments as endogenous columns")
    }
    if (!is.null(offset) && (length(responses) != 1L || !is.null(iv) || length(random)))
        stop("an offset requires an ordinary single-response least-squares fit")
    list(responses=responses, terms=terms, intercept=intercept, random=random, iv=iv, offset=offset)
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

.fit_factor_wire <- function(shape, levels)
    .fit_pair(.fit_encode("natList", shape),
              .fit_tuple(lapply(levels, function(label) .fit_encode("natList", label))))

.fit_factor <- function(factor) {
    if (inherits(factor, "odp_factor_set"))
        return(.fit_pair(.fit_encode("natList", 7L), .fit_tuple(lapply(.lm_factors(factor), .fit_factor))))
    .fit_factor_wire(factor$shape, lapply(c(factor$name, factor$levels), function(label)
        as.integer(charToRaw(enc2utf8(label)))))
}

.lm_codes <- function(x, factor) {
    code <- if (is.character(x) || is.factor(x)) match(as.character(x), factor$levels) - 1L
            else rep(NA_integer_, length(x))
    code[is.na(code)] <- factor$shape[3L]
    code
}

.lm_factor_records <- function(data, domain) {
    if (!is.null(domain$factor) && is.data.frame(data)) {
        data <- data[domain$columns]
        for (factor in .lm_factors(domain$factor)) {
            slot <- factor$shape[1L] + 1L
            data[[slot]] <- .lm_codes(data[[slot]], factor)
        }
    }
    data
}

.lm_with_domain <- function(computation, domain) {
    if (!is.null(domain$factor)) attr(computation, "factor_domain") <- domain
    computation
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

# Native row request tags match the planner's public field/polynomial
# descriptions. All indices, widths and aliases are checked in Lean.
.lm_request <- function(request) {
    blocks <- request[[1L]]
    if (length(blocks)) {
        shapes <- lapply(blocks, `[[`, 1L)
        off <- vapply(blocks, `[[`, numeric(1), 2L)
        n <- length(blocks)
        args <- list(.fit_encode("f64Array", rep(1, n)),
                     .fit_encode("natList", lengths(shapes) - 1L),
                     .fit_encode("natList", unlist(lapply(shapes, tail, -1L))),
                     .fit_encode("natList", vapply(shapes, `[[`, numeric(1), 1L)),
                     .fit_encode("f64Array", off), .fit_encode("f64Array", rep(0, n)),
                     .fit_encode("f64Array", rep(0, n)))
        .fit_pair(.fit_encode("nat", 0L), .fit_arguments(args))
    } else .lm_polynomial_request(request[[2L]])
}

.fit_arguments <- function(args) {
    result <- .fit_encode("nat", 0L)
    for (arg in rev(args)) result <- .fit_pair(arg, result)
    result
}

.lm_polynomial_request <- function(terms) {
    .fit_pair(.fit_encode("nat", 1L), .fit_arguments(list(
        .fit_encode("natList", rep(1L, length(terms))),
        .fit_encode("f64Array", rep(1, length(terms))),
        .fit_encode("natList", lengths(terms) / 2L),
        .fit_encode("natList", unlist(terms, use.names = FALSE)))))
}

dp_moment_workload <- function(domain, terms = list(), input_metric = symmetric_distance(), requests = NULL) {
    space <- make_space(domain, input_metric)
    refs <- .lm_term_refs(domain$columns, terms)
    packed <- lapply(requests, .lm_request)
    if (length(refs)) packed <- c(packed, list(.lm_polynomial_request(refs)))
    .trans(.call("compile_row_moment_views", space$handle, .fit_tuple(packed)))
}

dp_moment_view <- function(transformation, release, domain, terms) {
    space <- .lm_workload_space(domain, input_metric(transformation), transformation)
    if (!space_equal(space, input_space(transformation))) stop("expected the workload's declared domain")
    request <- .lm_polynomial_request(.lm_term_refs(domain$columns, terms))
    result <- .call("decode_row_moment_request", .h(transformation, "odp_transformation"),
                    request, .fit_encode("f64Array", release))
    setNames(.decode(result), names(terms))
}

.lm_prepare <- function(parsed, domain, alpha, weight, response_gram, person) {
    columns <- domain$columns
    if (is.null(columns)) stop("expected a named moments domain")
    grouped <- isTRUE(domain$grouped)
    if (length(parsed$random)) stop("use a mixed plan for covariance")
    if (grouped && (!is.character(person) || length(person) != 1L || is.na(person) || !nzchar(person) ||
                    person %in% columns)) stop("declare a distinct protected person column")
    if (!grouped && !is.null(person)) stop("use a whole-person domain with a declared protected person")
    if (!is.null(weight) && length(weight) != 1L) stop("expected one scalar weight column")
    factors <- .lm_factors(domain$factor)
    factor_name <- vapply(factors, `[[`, "", "name")
    iv_fields <- c(parsed$iv$endogenous, parsed$iv$instruments)
    if (any(c(parsed$responses, weight, iv_fields, parsed$offset) %in% factor_name))
        stop("the factor column cannot be a response, weight or IV role")
    used_factor <- character()
    normalize <- function(term) vapply(term, function(node) {
        if (is.list(node)) {
            if (!(node$factor %in% factor_name)) stop("factor() requires its declared public vocabulary")
            used_factor <<- union(used_factor, node$factor)
            return(node$factor)
        }
        if (node %in% factor_name) stop("the declared factor column requires factor()")
        node
    }, "")
    terms <- lapply(parsed$terms, normalize)
    factors <- Filter(function(f) f$name %in% used_factor, factors)
    factor <- if (!length(factors)) NULL else if (length(factors) == 1L) factors[[1L]] else
        structure(factors, class="odp_factor_set")
    flags <- c(as.integer(parsed$intercept), .lm_refs(columns, if (is.null(weight)) character() else weight),
               if (.flag(response_gram)) 1L)
    spec <- .fit_design(flags, .lm_refs(columns, parsed$responses), .lm_term_refs(columns, terms))
    if (length(factors)) spec <- .fit_pair(spec, .fit_factor(factor))
    config <- .fit_encode("float", alpha)
    list(columns=columns, domain=domain, grouped=grouped,
         factors=factors, factor=factor, spec=spec, config=config)
}

.lm_adapter <- function(prepared, design) {
    columns <- prepared$columns
    factor <- prepared$factor
    factors <- .lm_factors(factor)
    response_refs <- design[[2L]][[1L]]
    encoded_factor <- length(factors) > 0L
    terms <- design[[2L]][[2L]]
    term_columns <- lapply(terms, function(term) {
        ids <- term[seq(1, length(term), by = 2)] + 1L
        labels <- columns[ids]
        if (encoded_factor && any(ids > length(columns))) {
            j <- which(ids > length(columns))
            for (k in j) {
                f <- factors[[ids[k] - length(columns)]]
                labels[k] <- paste0("factor(", f$name, ")[", f$levels[term[2L*k] + 1L], "]")
            }
        }
        labels
    })
    list(columns=columns, domain=prepared$domain, factor=if (encoded_factor) factor else NULL,
         terms=terms, term_columns=term_columns, responses=columns[response_refs[seq(1, length(response_refs), by=2)] + 1L],
         intercept=design[[1L]][[1L]] == 1L, offset=prepared$offset)
}

.lm_tag_adapter <- function(prepared, tag) {
    base <- if (tag[[1L]][[1L]] == 4) tag[[2L]][[1L]] else tag
    source <- if (base[[1L]][[1L]] == 3) base[[2L]][[1L]] else base
    c(.lm_adapter(prepared, source[[2L]][[2L]]), list(schema=tag, input_metric=prepared$input_metric, ols=prepared$ols))
}

.lm_consumer_request <- function(prepared, allow_unavailable, gram = FALSE) {
    .fit_pair(.fit_encode('natList', c(0,0,as.integer(gram),if (allow_unavailable) 1L)),
              .fit_pair(.fit_tuple(list()), .fit_tuple(lapply(prepared, function(p) .fit_pair(p$spec,p$config)))))
}

.lm_consumer_adapters <- function(prepared, tags) {
    Map(function(p,t) .lm_tag_adapter(p,t[[2L]]), prepared, tags)
}

.lm_window_refs <- function(labels, domain) {
    fields <- lapply(labels, .lm_lag_ref)
    ids <- match(vapply(fields, `[[`, '', 'field'), domain$columns)
    hs <- vapply(fields, `[[`, 0, 'offset')
    if (anyNA(ids)) stop('unknown temporal column')
    data.frame(label=labels, field=ids, offset=hs)
}

.lm_window_header <- function(table, horizons, raw = FALSE) {
    .fit_pair(if (raw) .fit_encode('nat',0) else .fit_encode('natList', horizons),
              .fit_encode('natList', as.vector(rbind(table$field-1, table$offset))))
}

.lm_window_domain <- function(domain, table) {
    factors <- .lm_factors(domain$factor)
    ids <- vapply(factors, function(f) f$shape[1L] + 1L, 0)
    local <- match(table$field, ids)
    at <- which(!is.na(local))
    schema <- if (length(at)) setNames(lapply(factors[local[at]], function(f)
        list(levels=f$levels, reference=f$levels[f$shape[2L]+1L], other=f$levels[f$shape[3L]+1L])), table$label[at])
    cols <- domain$columns[table$field]
    moments_domain(setNames(domain$bounds[table$field], table$label), domain$max_units, fixed=FALSE,
                   nonnegative=table$label[cols %in% domain$nonnegative], schema=schema)
}

.lm_uses_lag <- function(terms) {
    any(vapply(unlist(terms), function(n) .lm_lag_ref(n)$offset > 0, TRUE))
}

.lm_grouped_settings <- function(person, columns, panel) {
    bytes <- function(name) .fit_encode('natList', as.integer(charToRaw(enc2utf8(name))))
    labels <- .fit_pair(bytes(person), .fit_tuple(lapply(columns, bytes)))
    mode <- .fit_encode('nat',sum(2^(match(panel,.lm_panel_effects)-1L)))
    .fit_pair(mode,labels)
}

.lm_mixed_plan <- function(parsed, formula, domain, metric, person, time, slots, source = NULL, pooled_gain = 1, panel = NULL,
                           batch_roles = NULL, lag = !is.null(time), panel_formula = NULL, response_gram = FALSE) {
    blocks <- parsed$random
    parsed$random <- list()
    window <- header <- horizons <- NULL
    factor_slots <- NULL
    if (!is.null(time) && !lag) {
        random <- unlist(lapply(blocks, `[[`, 'axes'), recursive=FALSE)
        if (!is.null(parsed$iv) || !is.null(parsed$offset) ||
            .lm_uses_lag(random) || .lm_uses_lag(list(parsed$responses)))
            stop('lagged covariance requires current responses and current numeric random terms')
        table <- .lm_window_refs(unique(c(parsed$responses, unlist(parsed$terms), unlist(random))), domain)
        table <- table[order(table$field, table$offset), , drop=FALSE]
        horizons <- sort(unique(table$offset[table$offset>0]))
        if (!length(horizons)) stop('lagged covariance requires a complete lag window')
        window <- as.vector(rbind(table$field-1, table$offset))
        header <- .lm_window_header(table, horizons)
        prepared <- .lm_prepare(parsed,.lm_window_domain(domain,table),0,NULL,TRUE,NULL)
        factor_slots <- unique(table$field[vapply(prepared$factors, function(f) f$shape[1L]+1L, 0)]-1L)
    } else prepared <- .lm_prepare(parsed,domain,0,NULL,TRUE,person)
    if (!isTRUE(domain$grouped) || !is.character(person) || length(person) != 1L || is.na(person) ||
        !nzchar(person) || length(parsed$responses) != 1L)
        stop("composed covariance requires protected people and one numeric response")
    if (is.null(source) && !identical(as.double(domain$slots),as.double(slots))) stop("incompatible calendar slot count")
    groups <- lapply(blocks,function(b) sort(b$keys,method="radix"))
    private <- vapply(groups, identical, TRUE, person)
    external <- unique(groups[!private])
    if (any(c(person,time,unlist(external)) %in% domain$columns) || any(unlist(external) %in% c(person,time)))
        stop("grouping and time roles must be distinct from design fields")
    roster <- if (is.null(source)) external else source$groups
    if (length(roster) > 1L) {
        padded <- lapply(seq_len(max(lengths(roster))),function(i)
            vapply(roster,function(keys) if (length(keys) >= i) enc2utf8(keys[[i]]) else "", ""))
        roster <- roster[do.call(order,c(padded,list(method="radix")))]
    }
    projected <- if (is.null(source)) is.null(batch_roles) else source$projected_keys
    block_refs <- lapply(seq_along(blocks), function(i) {
        axes <- blocks[[i]]$axes
        if (any(unlist(axes) %in% vapply(.lm_factors(prepared$domain$factor), `[[`, "", "name")))
            stop("expected numeric random terms")
        slot <- if (private[[i]]) 0L else {
            j <- which(vapply(roster,identical,TRUE,groups[[i]]))
            if (length(j) != 1L) stop("the mixed release does not cover this grouping role")
            j
        }
        .fit_pair(.fit_encode("nat",slot),.fit_terms(.lm_term_refs(prepared$columns,axes)))
    })
    specs <- .fit_tuple(block_refs)
    if (!is.null(source)) {
        source$target <- .fit_tuple(c(list(prepared$spec,specs,.fit_encode("bool",lag)), if (!is.null(header)) list(header)))
        source$blocks <- blocks
        source$time <- time
        source$lag <- lag
        source$formula <- formula
        source$prepared <- prepared
        source$panel <- NULL
        source$raw_panel <- NULL
        source$selected <- TRUE
        return(source)
    }
    space <- make_space(domain,metric)
    key_columns <- unique(unlist(roster, use.names = FALSE))
    if (projected) {
        key_columns <- c(time, key_columns)
        batch_roles <- if (is.null(time)) integer(length(key_columns)) else c(1L, integer(length(key_columns)-1L))
        key_slots <- lapply(roster, function(group) match(group, key_columns)-1L)
    } else {
        key_slots <- as.list(seq_along(roster) - as.integer(is.null(domain$slots)))
    }
    request <- list(specs, .fit_tuple(lapply(key_slots, function(lanes) .fit_encode("natList", lanes))))
    raw_panel <- NULL
    if (is.null(factor_slots)) factor_slots <- vapply(prepared$factors, function(f) f$shape[1L], 0)
    if (!is.null(panel_formula)) {
        p <- .lm_formula(panel_formula)
        if (is.null(header) || !length(panel) || length(p$random) || !is.null(p$offset) ||
            !is.null(p$iv) || .lm_uses_lag(c(p$terms,list(p$responses))))
            stop('panel_formula needs raw unweighted OLS alongside windowed covariance')
        raw_panel <- .lm_prepare(p,domain,0,NULL,response_gram,person)
        raw_panel$ols <- FALSE
        factor_slots <- sort(unique(c(factor_slots,vapply(raw_panel$factors,function(f) f$shape[1L],0))))
    }
    if (!is.null(batch_roles)) space <- .moment_batch_space(space, metric, batch_roles,
        if (projected) factor_slots else integer())
    if (!is.null(header)) request[[3L]] <- header
    if (!is.null(raw_panel)) request[[4L]] <- .fit_pair(raw_panel$spec,
        .lm_grouped_settings(person,domain$columns,panel))
    mode <- as.integer(lag) + if (is.null(raw_panel)) sum(2^match(panel,.lm_panel_effects)) else 0
    bound <- .call("make_mixed_fit_layout",space$handle,prepared$spec,.fit_tuple(request),
                   .fit_encode("float",pooled_gain),mode)
    list(columns=domain$columns,domain=domain,bound=bound,alpha=0,person=person,time=time,slots=slots,
         formula=formula,mixed=TRUE,groups=roster,blocks=blocks,prepared=prepared,metric=metric,panel=panel,raw_panel=raw_panel,
         projected_keys=projected,key_columns=key_columns,lag=lag,window=window,horizons=horizons,
         target=.fit_encode("nat",0L),transformation=.lm_with_domain(.trans(bound),domain))
}

.lm_packed_keys <- function(data, names) {
    if (!all(names %in% colnames(data)) || anyNA(data[names]))
        stop("expected nonmissing grouping keys and time")
    lapply(names, function(name) {
        col <- data[[name]]
        if (is.numeric(col)) return(col)
        if (is.character(col) && all(grepl("^(0|-?[1-9][0-9]*)$", col))) return(col)
        stop("grouping keys and time must be exact signed 64-bit integers")
    })
}

dp_equation <- function(formula, alpha = 0, response_gram = FALSE, penalty_matrix = NULL,
                        weight = NULL, design_clip = NULL, sample = NULL) {
    if (!inherits(formula, "formula")) stop("expected one formula")
    if (!is.null(sample) && !identical(sample,'rows') && !identical(sample,'windows'))
        stop("sample must be 'rows' or 'windows'")
    .lm_alpha(alpha)
    inherit_weight <- missing(weight)
    inherit_clip <- missing(design_clip)
    structure(list(formula=formula, alpha=alpha, response_gram=.flag(response_gram),
                   penalty_matrix=penalty_matrix, weight=weight, inherit_weight=inherit_weight,
                   design_clip=design_clip, inherit_clip=inherit_clip, sample=sample), class="odp_equation")
}

.lm_equation_weight <- function(e, shared) {
    if (inherits(e, 'odp_equation') && identical(e$inherit_weight,FALSE)) e$weight else shared
}

.lm_configured <- function(parsed, domain, alpha, weight, gram, matrix, person, design_clip, input_metric) {
    if (!is.null(parsed$iv) && (!is.null(weight) || alpha != 0 || !is.null(design_clip) || !is.null(matrix)))
        stop('IV requires unweighted unpenalized rows without design clipping')
    .lm_alpha(alpha)
    p <- .lm_prepare(parsed, domain, alpha, weight, gram, person)
    if (!is.null(matrix)) {
        if (alpha != 0) stop('supply either alpha or a penalty matrix')
        if (!is.matrix(matrix) || !is.numeric(matrix) || nrow(matrix) != ncol(matrix) || any(!is.finite(matrix)))
            stop('expected a finite square penalty matrix')
        rows <- lapply(seq_len(nrow(matrix)), function(i) .fit_encode('f64Array', matrix[i,]))
        p$config <- .fit_pair(.fit_encode('natList', 9L), .fit_tuple(rows))
    }
    if (!is.null(parsed$iv)) {
        refs <- .lm_refs(domain$columns, c(parsed$iv$endogenous, parsed$iv$instruments))
        n <- length(parsed$iv$endogenous)
        p$config <- .fit_pair(.fit_encode('natList', c(8L,n)), .fit_encode('natList', refs))
    } else if (!is.null(design_clip)) p$config <- .fit_pair(p$config, .fit_design_clip(design_clip))
    if (!is.null(parsed$offset)) {
        p$offset <- parsed$offset
        ref <- .fit_encode('natList', .lm_refs(domain$columns, parsed$offset))
        p$config <- .fit_pair(.fit_encode('natList',10L), .fit_pair(ref,p$config))
    }
    p$ols <- alpha == 0 && is.null(matrix) && is.null(parsed$iv) && is.null(weight) && is.null(design_clip)
    p$input_metric <- input_metric
    p
}

.lm_configured_equation <- function(e, parsed, domain, alpha, weight, gram, matrix, person, design_clip, metric) {
    if (inherits(e, 'odp_equation')) {
        alpha <- e$alpha
        gram <- e$response_gram
        matrix <- e$penalty_matrix
        if (identical(e$inherit_clip,FALSE)) design_clip <- e$design_clip
    }
    .lm_configured(parsed, domain, alpha, .lm_equation_weight(e, weight), gram, matrix, person, design_clip, metric)
}

.lm_temporal_plan <- function(formula, named, domain, alpha, weight, metric, gram, person, matrix, time, slots,
                              projection = FALSE) {
    if (!isTRUE(domain$grouped) || !identical(as.double(domain$slots), as.double(slots)) ||
        !is.character(person) || length(person) != 1L || is.na(person) ||
        !nzchar(person) || any(c(person,time) %in% domain$columns))
        stop('temporal formulas need a matched timed person domain')
    factors <- .lm_factors(domain$factor)
    factor_ids <- vapply(factors, function(f) f$shape[1L] + 1L, 0)
    equations <- if (named) formula else list(single=formula)
    if (any(vapply(equations, function(e) inherits(e,'odp_equation') && !is.null(e$design_clip), TRUE)))
        stop('temporal formulas do not use design clipping')
    parsed <- lapply(equations, function(e) .lm_formula(if (inherits(e, 'odp_equation')) e$formula else e))
    refs <- Map(function(p, e) {
        w <- .lm_equation_weight(e, weight)
        if (!is.null(w) && (!is.character(w) || length(w) != 1L || !w %in% domain$columns))
            stop('temporal weights need a named contemporaneous field')
        terms <- unlist(p$terms, recursive=FALSE)
        if (length(p$random)) stop('temporal predictors do not support random effects')
        labels <- unique(c(p$responses, unlist(terms), p$iv$endogenous, p$iv$instruments, p$offset, w))
        .lm_window_refs(labels, domain)
    }, parsed, equations)
    raw <- vapply(equations, function(e) inherits(e,'odp_equation') && identical(e$sample,'rows'), TRUE)
    lagged <- vapply(refs, function(r) any(r$offset>0), TRUE)
    if (any(raw & lagged)) stop("sample='rows' does not support lagged terms")
    keys <- ifelse(raw, '-', vapply(refs, function(r)
        paste0('+',paste(sprintf('%020.0f', sort(unique(r$offset[r$offset>0]))), collapse=':')), ''))
    order_keys <- c(unique(keys[raw]),sort(unique(keys[!raw]), method='radix'))
    groups <- lapply(order_keys, function(k) which(keys == k))
    adapters <- vector('list', length(equations))
    wire <- lapply(groups, function(indices) {
        table <- unique(do.call(rbind, refs[indices]))
        table <- table[order(table$field, table$offset), , drop=FALSE]
        horizons <- sort(unique(table$offset[table$offset>0]))
        flat <- .lm_window_domain(domain, table)
        prepared <- lapply(indices, function(i)
            .lm_configured_equation(equations[[i]], parsed[[i]], flat, alpha, weight, gram, matrix, NULL, NULL, metric))
        args <- .lm_consumer_request(prepared, TRUE)
        adapters[indices] <<- lapply(prepared, function(p) {
            p$temporal_offsets <- c(0,horizons)
            p$ols <- FALSE
            p
        })
        .fit_pair(.lm_window_header(table, horizons, raw[[indices[[1L]]]]), args)
    })
    logical_space <- make_space(domain, metric)
    partitions <- .fit_tuple(wire)
    if (length(factors)) partitions <- .fit_pair(.fit_factor(domain$factor), partitions)
    bound <- if (!projection) {
        space <- .moment_batch_space(logical_space, metric, 1L, factors=factor_ids-1L)
        .call('make_temporal_fit_layout', space$handle, partitions)
    }
    list(temporal=TRUE, bound=bound, transformation=if (!projection) .lm_with_domain(.trans(bound), domain),
         logical_space=logical_space, partitions=partitions,
         columns=domain$columns, domain=domain, alpha=alpha, weight=weight, person=person,
         input_metric=metric, time=time, slots=slots, response_gram=gram, penalty_matrix=matrix,
         formula=formula, special_single=!named, joint=setNames(adapters,names(equations)), order=unlist(groups))
}

dp_lm_plan <- function(formula, domain, alpha = 0, weight = NULL, input_metric = symmetric_distance(),
                       transformation = NULL, extra = list(), response_gram = FALSE,
                       design_clip = NULL, design_rows = NULL, person = NULL, panel = NULL, penalty_matrix = NULL,
                       time = NULL, slots = NULL, residual_covariance = NULL, pooled_gain = 1, panel_formula = NULL) {
    .lm_plan(formula, domain, alpha, weight, input_metric, transformation, extra, response_gram,
             design_clip, design_rows, person, panel, penalty_matrix, time, slots, residual_covariance, pooled_gain,
             panel_formula=panel_formula)
}

# Bind the same checked row workload for single and named formula consumers.
.lm_bind_row_fit <- function(space, metric, domain, args, prepared, transformation, design_rows, extra) {
    info <- tryCatch(.call("fit_plan_info", space$handle, args, 2L), error=function(e) {
        if (any(vapply(prepared, function(p) length(p$factors) > 1L, TRUE)))
            stop("invalid fit plan; multiple factors require an intercept and hierarchical interactions")
        stop(e)
    })
    schema <- .call("value_first",info)
    tag <- .decode(schema)
    blockwise <- identical(as.integer(tag[[1L]]), c(6L,4L))
    if (blockwise && (!is.null(transformation) || length(extra)))
        stop('multiple row maps require a compiled plan without unscoped extra terms')
    mapped <- tag[[1L]][[1L]] %in% c(3L,4L) ||
        (tag[[1L]][[1L]] == 6L && length(tag[[1L]]) == 2L && tag[[1L]][[2L]] == 3L)
    if (is.null(transformation)) {
        if (!is.null(design_rows)) stop("supply design_rows when binding an existing mapped workload")
        fit_space <- .moment_batch_space(space, metric, factors=.lm_factor_slots(tag))
        bound <- .call("make_fit_layout",fit_space$handle,schema,.fit_terms(.lm_term_refs(domain$columns,extra)))
        if (mapped) design_rows <- .lm_with_domain(.trans(.call("make_design_rows",fit_space$handle,schema)),domain)
    } else {
        if (length(extra)) stop("include all extra terms when compiling the existing workload")
        tx <- .h(transformation,"odp_transformation")
        if (mapped) {
            if (is.null(design_rows)) stop("supply the certified design_rows transformation")
            bound <- .call("bind_mapped_fit_layout",.h(design_rows,"odp_transformation"),tx,schema)
        } else {
            if (!is.null(design_rows)) stop("this formula does not use mapped design rows")
            if (!space_equal(space,input_space(transformation))) stop("incompatible workload input space")
            bound <- .call("bind_fit_layout",tx,schema)
        }
    }
    details <- .call("value_second",info)
    list(bound=bound, design_rows=design_rows, tag=tag, details=details,
         mapped_requests=.decode(.call("value_second",details)))
}

.lm_plan <- function(formula, domain, alpha, weight, input_metric, transformation = NULL, extra = list(),
                     response_gram = FALSE, design_clip = NULL, design_rows = NULL, person = NULL,
                     panel = NULL, penalty_matrix = NULL, time = NULL, slots = NULL,
                     residual_covariance = NULL, pooled_gain = 1, projection = FALSE, refit = FALSE,
                     panel_formula = NULL) {
    .lm_alpha(alpha)
    if (!is.numeric(pooled_gain) || length(pooled_gain) != 1L || !is.finite(pooled_gain) ||
        pooled_gain < 2^-32 || pooled_gain > 2^32) stop("pooled_gain must be a number in [2^-32, 2^32]")
    if (!is.null(panel)) {
        if (!isTRUE(domain$grouped) || !is.character(panel) || !length(panel) || anyNA(panel) ||
            anyDuplicated(panel) || any(!panel %in% .lm_panel_effects) || alpha != 0)
            stop("panel fits need distinct pooled, within or between selections and unpenalized grouped OLS")
        panel <- .lm_panel_effects[.lm_panel_effects %in% panel]
    }
    named <- is.list(formula) && !inherits(formula, "formula") && !inherits(formula, "odp_equation")
    if (named && (!length(formula) || is.null(names(formula)) || anyNA(names(formula)) ||
                  any(!nzchar(names(formula))) || anyDuplicated(names(formula))))
        stop("expected a named list of equations")
    if (!named && inherits(formula, "odp_equation")) stop("use dp_equation inside a named list")
    parsed <- if (!named) .lm_formula(formula)
    windowed <- length(parsed$random) && .lm_uses_lag(parsed$terms)
    if (!is.null(panel_formula) && !(inherits(panel_formula,'formula') && !is.null(time) &&
        windowed && length(panel) && is.null(residual_covariance)))
        stop('panel_formula requires a windowed mixed model and panel effects')
    if ((!is.null(residual_covariance) && (!identical(residual_covariance,'lag_one') ||
        is.null(time) || !length(parsed$random) || windowed)) ||
        (length(parsed$random) && !is.null(time) && is.null(residual_covariance) && !windowed))
        stop("timed random effects require lagged predictors or residual_covariance='lag_one', not both")
    if (xor(is.null(time),is.null(slots)) || (!is.null(time) && (
        !is.character(time) || length(time) != 1L || is.na(time) || !nzchar(time) || identical(person,time) ||
        !is.numeric(slots) || length(slots) != 1L || !is.finite(slots) || slots != trunc(slots) || slots < 2)))
        stop('timed fits require a distinct time column and at least two public slots')
    if (!is.null(time) && is.null(residual_covariance) && !length(parsed$random)) {
        if (!is.null(panel) || !is.null(design_clip) || !is.null(design_rows) || !is.null(transformation) ||
            length(extra) || pooled_gain != 1) stop('temporal formulas use one checked sample plan')
        return(.lm_temporal_plan(formula,named,domain,alpha,weight,input_metric,response_gram,person,
                                 penalty_matrix,time,slots,projection))
    }
    if (named && any(vapply(formula, function(e) inherits(e,'odp_equation') && !is.null(e$sample), TRUE)))
        stop('sample is only available on timed fixed-effect equations')
    if (length(parsed$random)) {
        if (projection) stop('select a grouped linear target on a grouped linear release')
        if (!is.null(weight) || !is.null(design_clip) || !is.null(design_rows) ||
            !is.null(transformation) || length(extra) || !is.null(penalty_matrix) || alpha != 0)
            stop("composed covariance uses one checked unweighted OLS plan")
        return(.lm_mixed_plan(parsed,formula,domain,input_metric,person,time,slots,pooled_gain=pooled_gain,
                              panel=panel,lag=!is.null(residual_covariance),panel_formula=panel_formula,
                              response_gram=response_gram))
    }
    if (pooled_gain != 1) stop("pooled_gain is only available on composed covariance fits")
    single_iv <- !named && !is.null(parsed$iv)
    special_single <- !named && (single_iv || !is.null(parsed$offset) || !is.null(penalty_matrix))
    joint <- named || special_single
    grouped <- isTRUE(domain$grouped)
    if (joint && (grouped || !is.null(person)))
        stop("named and IV formula plans require an ordinary row domain")
    if (!grouped) {
        equations <- if (named) formula else list(single=formula)
        configured <- vapply(equations, inherits, TRUE, "odp_equation")
        prepared <- Map(function(e, has_options) {
            p <- if (!named) parsed else .lm_formula(if (has_options) e$formula else e)
            .lm_configured_equation(e, p, domain, alpha, weight, response_gram, penalty_matrix,
                                    person, design_clip, input_metric)
        }, equations, configured)
        args <- .lm_consumer_request(prepared, named, gram = !joint && response_gram)
        space <- .lm_workload_space(domain, input_metric, transformation)
        if (projection && !refit)
            return(list(columns=domain$columns, projection_target=.call('fit_projection_target',space$handle,args,0L)))
        if (refit)
            return(list(columns=domain$columns, alpha=alpha, joint=prepared,
                        requests=args, refit_space=space, configured=any(configured), special_single=!named,
                        iv_single=single_iv, scalar_path=!joint, response_gram=response_gram))
        fit <- .lm_bind_row_fit(space,input_metric,domain,args,prepared,transformation,design_rows,extra)
        bound <- fit$bound
        if (!joint) {
            adapter <- .lm_tag_adapter(prepared[[1L]], fit$tag)
            return(list(transformation=.lm_with_domain(.trans(bound), domain), bound=bound, alpha=alpha, formula=formula,
                        columns=domain$columns, domain=domain, factor=adapter$factor,
                        terms=adapter$terms, term_columns=adapter$term_columns, responses=parsed$responses,
                        intercept=parsed$intercept,
                        design_rows=if (!is.null(fit$design_rows)) .lm_with_domain(fit$design_rows, domain),
                        mapped_requests=fit$mapped_requests,
                        person=person, weight=weight, panel=panel, ols=adapter$ols,
                        design_clip=design_clip, response_gram=response_gram,
                        request=.fit_pair(prepared[[1L]]$spec, prepared[[1L]]$config)))
        }
        checked <- .decode(.call("value_first",fit$details))
        results <- .lm_consumer_adapters(prepared, checked)
        return(list(bound=bound, transformation=.lm_with_domain(.trans(bound), domain),
                    columns=domain$columns, domain=domain, alpha=alpha, weight=weight, person=person,
                    design_clip=design_clip, response_gram=response_gram, joint=results, requests=args,
                    configured=any(configured), formula=formula, penalty_matrix=penalty_matrix,
                    design_rows=fit$design_rows, mapped_requests=fit$mapped_requests, special_single=special_single,
                    iv_single=single_iv, iv_reduced=if (single_iv)
                        .lm_tag_adapter(prepared[[1L]], checked[[1L]][[1L]]) else NULL))
    }
    if (!is.null(design_clip) || !is.null(design_rows) || !is.null(transformation) || length(extra))
        stop("grouped formula plans use the checked equality workload directly")
    prepared <- .lm_prepare(parsed, domain, alpha, weight, response_gram, person)
    settings <- .lm_grouped_settings(person,prepared$columns,panel)
    space <- .lm_workload_space(domain, input_metric, transformation)
    prepared$ols <- FALSE
    plan <- list(prepared=prepared, columns=prepared$columns, domain=domain, alpha=alpha, formula=formula,
                 mapped_requests=list(), person=person, weight=weight, panel=panel,
                 response_gram=response_gram)
    if (projection) {
        plan$projection_target <- .call('grouped_projection_target',space$handle,prepared$spec,settings)
    } else {
        space <- .moment_batch_space(space, input_metric, factors=vapply(prepared$factors, function(f) f$shape[1L], 0))
        request <- .fit_pair(.fit_encode('nat',1), settings)
        plan$bound <- .call('make_grouped_linear_layout',space$handle,prepared$spec,request)
        plan$transformation <- .lm_with_domain(.trans(plan$bound), domain)
    }
    plan
}

.lm_state <- function(plan, value) {
    schema <- value[[1L]]
    value <- value[[2L]]
    coefficients <- do.call(cbind, value[[2L]][[2L]])
    intercept <- value[[2L]][[1L]]
    labels <- vapply(plan$term_columns, paste, "", collapse = ":")
    if (plan$intercept) {
        coefficients <- rbind(intercept, coefficients)
        labels <- c("(Intercept)", labels)
    }
    dimnames(coefficients) <- list(labels, plan$responses)
    structure(list(coefficients = coefficients, rank = value[[1L]], native = value, schema = schema,
                   columns = plan$columns, terms = plan$terms, term_columns = plan$term_columns,
                   factor = plan$factor, offset = plan$offset, ols = plan$ols),
              class = "odp_linear_state")
}

coef.odp_linear_state <- function(object, ...) {
    if (ncol(object$coefficients) == 1L)
        setNames(as.vector(object$coefficients), rownames(object$coefficients))
    else object$coefficients
}

.lm_native_state <- function(object) {
    .fit_pair(.fit_encode("nat", object$rank), .fit_pair(
        .fit_encode("f64Array", object$native[[2L]][[1L]]),
        .fit_tuple(lapply(object$native[[2L]][[2L]], function(b) .fit_encode("f64Array", b)))))
}

dp_lm_predict_rows <- function(object, domain, input_metric = symmetric_distance()) {
    if (!inherits(object, "odp_linear_state")) stop("expected a released linear state")
    if (!is.null(object$temporal_slots) || !is.null(object$offset) || isTRUE(object$mixed) ||
        isTRUE(object$panel_effect %in% c("within","between")))
        stop("this fit does not support certified rowwise level prediction")
    terms <- object$terms
    factor <- object$factor
    if (!is.null(factor)) {
        used <- unique(unlist(lapply(terms, function(term) term[seq(1, length(term), by = 2)] + 1L)))
        used <- used[used <= length(object$columns)]
        declared <- .lm_factors(domain$factor)
        if (!all(vapply(.lm_factors(factor), function(f) any(vapply(declared, identical, TRUE, f)), TRUE)) ||
            !identical(domain$columns[used], object$columns[used]))
            stop("prediction requires the fitted factor vocabulary and predictor positions")
        terms <- lapply(terms, function(term) {
            fields <- seq(1, length(term), by = 2)
            mapped <- fields[term[fields] >= length(object$columns)]
            term[mapped] <- term[mapped] - length(object$columns) + length(domain$columns)
            term
        })
    }
    value <- .fit_terms(terms)
    if (!is.null(factor)) value <- .fit_pair(value, .fit_factor(factor))
    space <- make_space(domain, input_metric)
    .lm_with_domain(.trans(.call("make_estimator_inference", space$handle, .fit_encode("natList", 2L),
                                 .lm_native_state(object), value)), domain)
}

predict.odp_linear_state <- function(object, newdata, ...) {
    if (!is.null(object$temporal_slots)) stop('use dp_lm_predict_temporal with targets and public history')
    if (identical(object$panel_effect,"within")) stop("use dp_lm_predict_change for within-person changes")
    if (identical(object$panel_effect,"between")) stop("use dp_lm_predict_group_means with expanded design means")
    factor <- object$factor
    used <- unique(unlist(lapply(object$terms, function(term) term[seq(1, length(term), by = 2)] + 1L)))
    used <- object$columns[used[used <= length(object$columns)]]
    if (!is.data.frame(newdata) || !all(used %in% names(newdata)) ||
        !all(vapply(newdata[used], is.numeric, TRUE))) stop("expected public numeric predictor columns")
    fields <- lapply(object$columns, function(col) if (col %in% used) newdata[[col]] else NULL)
    if (!is.null(factor)) {
        for (f in .lm_factors(factor)) {
            slot <- f$shape[1L] + 1L
            col <- object$columns[slot]
            if (!(col %in% names(newdata))) stop("expected the declared factor predictor column")
            fields[[slot]] <- .lm_codes(newdata[[col]], f)
        }
    }
    rows <- lapply(seq_len(nrow(newdata)), function(i) .fit_tuple(lapply(fields, function(field)
        .fit_encode("f64Array", if (is.null(field)) numeric() else field[[i]]))))
    state <- .lm_native_state(object)
    terms <- .fit_terms(object$terms)
    if (!is.null(factor)) terms <- .fit_pair(terms, .fit_factor(factor))
    values <- .decode(.call("apply_linear_fit", state, terms, .fit_tuple(rows)))
    out <- matrix(as.numeric(unlist(values)), nrow = nrow(newdata), ncol = ncol(object$coefficients), byrow = TRUE,
                  dimnames = list(NULL, colnames(object$coefficients)))
    if (!is.null(object$offset)) {
        o <- newdata[[object$offset]]
        if (is.null(o) || !is.numeric(o) || any(!is.finite(o))) stop("expected a finite public offset column")
        out[,1L] <- out[,1L] + o
    }
    if (ncol(out) == 1L) out[, 1L] else out
}

dp_lm_predict_change <- function(object, newdata, reference) {
    if (!identical(object$panel_effect,"within")) stop("expected a within-person state")
    if (nrow(newdata) != nrow(reference)) stop("expected paired rows")
    object$panel_effect <- NULL
    predict(object,newdata) - predict(object,reference)
}

dp_lm_predict_group_means <- function(object, design_means) {
    if (!identical(object$panel_effect,"between")) stop("expected a between-person state")
    if (!is.matrix(design_means) || !is.numeric(design_means) || ncol(design_means) != length(object$terms))
        stop("supply means of the expanded design columns as a matrix")
    terms <- .fit_terms(lapply(seq_len(ncol(design_means))-1L, function(i) c(0L,i)))
    rows <- .fit_tuple(lapply(seq_len(nrow(design_means)), function(i)
        .fit_tuple(list(.fit_encode("f64Array", design_means[i,])))))
    unlist(.decode(.call("apply_linear_fit", .lm_native_state(object), terms, rows)))
}

dp_lm_predict_temporal <- function(object, targets, history, recursive = FALSE, equation = NULL) {
    if (inherits(object, 'odp_retained_linear_fit')) object <- object$model
    if (is.list(object) && !inherits(object, 'odp_linear_state')) {
        if (length(equation) != 1L || !equation %in% names(object)) stop('select a fitted temporal equation')
        object <- object[[equation]]
    } else if (!is.null(equation)) stop('a single fit has no equation name')
    if (is.null(object)) return(rep(list(list(value=NULL, reason='unavailable fit')), nrow(targets)))
    slots <- object$temporal_slots
    if (is.null(slots)) stop('expected a temporal fit')
    time <- object$temporal_time
    check <- function(data) {
        if (!is.data.frame(data) || anyDuplicated(names(data)) || !time %in% names(data))
            stop('expected a public data frame with a time column')
        t <- data[[time]]
        if (!is.numeric(t) || any(!is.finite(t) | t != trunc(t) | t < 0 | t >= slots))
            stop('expected integer times in the public calendar')
        t
    }
    ts <- check(targets)
    hs <- check(history)
    person <- object$temporal_person
    people <- lapply(list(targets, history), function(data) {
        if (!person %in% names(data)) return(list())
        ids <- data[[person]]
        if (!is.atomic(ids) || !is.null(dim(ids)) || anyNA(ids))
            stop('expected nonmissing scalar public person identifiers')
        if (is.factor(ids)) ids <- as.character(ids)
        if (is.integer(ids)) ids <- as.double(ids)
        as.list(unique(ids))
    })
    if (length(unique(c(people[[1L]], people[[2L]]))) > 1L)
        stop('temporal prediction requires a single person per call')
    recursive <- .flag(recursive)
    seen <- split(seq_along(hs), sprintf('%.0f', hs))
    forecast <- list()
    responses <- colnames(object$coefficients)
    first <- if (length(ts)) min(ts) else Inf
    if (recursive) {
        if (anyDuplicated(ts) || any(startsWith(responses,'lag(')))
            stop('recursive forecasts need distinct slots and current-slot response equations')
        seen[sprintf('%.0f', ts)] <- NULL
    }
    categorical <- vapply(.lm_factors(object$factor), `[[`, '', 'name')
    used <- unique(unlist(lapply(object$terms, function(term) term[seq(1, length(term), by=2)] + 1L)))
    labels <- unique(c(object$columns[used[used <= length(object$columns)]], categorical, object$offset))
    refs <- lapply(labels, .lm_lag_ref)
    evaluator <- object
    evaluator$temporal_slots <- NULL
    out <- vector('list', length(ts))
    for (i in if (recursive) order(ts) else seq_along(ts)) {
        t <- ts[i]
        row <- targets[i, FALSE, drop=FALSE]
        reason <- NULL
        for (j in seq_along(refs)) {
            ref <- refs[[j]]
            slot <- t-ref$offset
            key <- sprintf('%.0f', slot)
            if (ref$offset == 0) source <- targets[i,,drop=FALSE]
            else if (!is.null(forecast[[key]])) source <- forecast[[key]]
            else {
                at <- seen[[key]]
                if (length(at) > 1L) {
                    reason <- paste('ambiguous history at slot', slot)
                    break
                }
                source <- if (length(at) && !(recursive && slot >= first && ref$field %in% responses))
                    history[at,,drop=FALSE] else NULL
            }
            x <- source[[ref$field]]
            if (is.null(x)) reason <- paste('missing',ref$field,'at slot',slot)
            else if (!labels[j] %in% categorical && (!is.numeric(x) || !is.finite(x)))
                reason <- paste('nonfinite',ref$field,'at slot',slot)
            if (!is.null(reason)) break
            row[[labels[j]]] <- x
        }
        value <- if (is.null(reason)) predict(evaluator,row)
        out[[i]] <- list(value=value, reason=reason)
        if (recursive) {
            fields <- as.list(targets[i,setdiff(names(targets),responses),drop=FALSE])
            if (is.null(reason)) fields[responses] <- as.list(as.numeric(value))
            forecast[[sprintf('%.0f',t)]] <- fields
        }
    }
    out
}

.lm_scale <- function(scale) {
    if (!is.numeric(scale) || length(scale) != 1L || !is.finite(scale) || scale < 0)
        stop("Gaussian scale must be finite and nonnegative")
    as.double(scale)
}

.lm_decoder_rows <- function(rows) {
    first <- function(x) .call("value_first", x)
    second <- function(x) .call("value_second", x)
    map_values <- function(xs, f) lapply(seq_len(.status("value_list_len", xs)), function(i)
        f(.call("value_list_get", xs, .word(i - 1L))))
    map_values(rows, function(row) map_values(row, function(entry) {
        ratio <- second(entry)
        parts <- .decode(.call("value_radius_parts", second(ratio)))
        list(index = .decode(first(entry)), negative = .decode(first(ratio)),
             numerator = parts[[1L]], denominator = parts[[2L]])
    }))
}

.lm_noise_with_rows <- function(noise, rows) {
    noise$rows <- rows
    noise
}

.lm_fit_noise <- function(plan, scale, measured = FALSE, draw = NULL) {
    # The native measurement/import constructor checked the physical draw.
    width <- length(draw)
    scale_source <- if (!is.null(scale)) if (measured) "measurement" else "external"
    identity <- new.env(parent = emptyenv())
    identity$physical <- draw
    lockEnvironment(identity, bindings = TRUE)
    rows <- .lm_decoder_rows(.call("value_second", .call("moment_views", plan$bound)))
    list(size = width, rows = rows, scale = scale, scale_source = scale_source, draw_identity = identity)
}

.lm_retained <- function(plan, retained, scale) {
    noise <- .lm_fit_noise(plan, scale, measured = TRUE, draw = retained[[2L]])
    .lm_retained_view(plan, retained[[1L]], noise)
}

.lm_retained_view <- function(plan, cache, noise) {
    if (!is.null(cache)) return(.lm_released(cache, noise, plan$columns))
    view <- list(noise$draw_identity$physical, source=plan, plan=plan, noise=noise)
    names(view)[1L] <- if (isTRUE(plan$temporal)) 'draw' else 'statistics'
    structure(view, class=if (isTRUE(plan$temporal)) 'odp_temporal_moments' else 'odp_mixed_moments')
}

.lm_physical_draw <- function(moments) moments$noise$draw_identity$physical

.lm_released <- function(value, noise, columns) {
    joint <- value[[1L]][[1L]][[1L]] == 6
    # Partial releases remain usable for refits even without a complete summary.
    summary <- if (joint || anyNA(value[[2L]])) NULL else .decode(.call("fit_moment_summary", .lm_tagged(value)))
    as_matrix <- function(rows) {
        if (is.null(rows)) return(NULL)
        if (!length(rows)) return(matrix(numeric(), 0L, 0L))
        do.call(rbind, rows)
    }
    if (!is.null(summary)) {
        summary[c(5L, 7L, 8L)] <- lapply(summary[c(5L, 7L, 8L)], as_matrix)
        names(summary) <- c("mass", "mass_is_public", "feature_sums", "feature_squares",
                            "feature_gram", "response_sums", "feature_response", "response_gram")
    }
    names(value) <- c("schema", "statistics")
    base <- value$schema
    if (base[[1L]][[1L]] == 15) base <- base[[2L]][[2L]]
    if (base[[1L]][[1L]] == 4) base <- base[[2L]][[1L]]
    clipped <- base[[1L]][[1L]] == 3 ||
        (identical(as.integer(base[[1L]]), c(6L,3L)) && base[[2L]][[1L]][[1L]][[3L]] == 1)
    coordinates <- if (identical(as.integer(base[[1L]]), c(6L,4L))) "blockwise"
                   else if (clipped) "mapped" else "original"
    structure(c(value, list(summary = summary, noise = noise,
                            coordinate_system = coordinates, columns = columns)), class = "odp_linear_moments")
}

.lm_temporal_check_roles <- function(plan, moments) {
    if (!inherits(moments,'odp_temporal_moments') || !all(vapply(c('columns','person','time','slots'),
        function(key) identical(plan[[key]], moments$plan[[key]]), TRUE)))
        stop('expected compatible protected person, time and numeric roles')
}

.lm_retained_native <- function(visible, target, kind = 0L, source = NULL, space = NULL,
                                data = NULL, scale = NULL, mode = NULL) {
    if (is.null(mode)) return(.call('project_retained_fit', source, space, visible, target, kind))
    .call('refit_retained_fit', source, space, visible, target, data,
          .bits(if (is.null(scale)) -1 else scale), kind, mode)
}

.lm_read_retained <- function(plan, moments, mode = NULL, penalties = NULL) {
    kind <- .lm_fit_kind(plan)
    temporal <- kind == 3L
    if (temporal) .lm_temporal_check_roles(plan, moments)
    space <- if (temporal) plan$logical_space$handle
    tag <- if (temporal) 'partitions' else 'target'
    read <- function() {
        draw <- if (!is.null(mode)) .fit_encode('f64Array', .lm_physical_draw(moments))
        if (!is.null(penalties)) draw <- .fit_pair(draw,.fit_encode('f64Array',penalties))
        .lm_retained_native(moments$plan[[tag]], plan[[tag]], kind, source=moments$source$bound,
                            space=space, data=draw, scale=moments$noise$scale, mode=mode)
    }
    if (temporal) tryCatch(read(), error=function(e) stop('the release does not cover this temporal sample and design'))
    else read()
}

.lm_project_retained <- function(plan, moments) {
    rows <- .lm_read_retained(plan, moments)
    moments$noise <- .lm_noise_with_rows(moments$noise, .lm_decoder_rows(rows))
    moments$plan <- plan
    moments
}

.lm_refit_physical <- function(plan, moments, mode, penalties = NULL) {
    value <- .decode(.lm_read_retained(plan, moments, mode=mode, penalties=penalties))
    if (.lm_fit_kind(plan) == 2L) return(.lm_mixed_states(plan, value))
    adapt <- function(x) .lm_temporal_models(plan, x)
    if (is.null(penalties)) adapt(value) else lapply(value, adapt)
}

.lm_temporal_models <- function(plan, native) {
    states <- do.call(c, native)[order(plan$order)]
    models <- Map(function(p, item) {
        if (is.null(item[[1L]])) return(NULL)
        model <- .lm_state(.lm_tag_adapter(p, item[[1L]][[1L]]), item[[1L]])
        model$temporal_slots <- plan$slots
        model$temporal_time <- plan$time
        model$temporal_offsets <- p$temporal_offsets
        model$temporal_person <- plan$person
        model$temporal_invalid_mass <- item[[2L]][[1L]]
        model$temporal_diagnostics <- item[[2L]][[2L]]
        model
    }, plan$joint, states)
    if (plan$special_single) models[[1L]] else models
}

# The wire kind selects a result decoder, not a separate measurement path.
.lm_fit_kind <- function(plan) {
    if (isTRUE(plan$temporal)) 3L else if (isTRUE(plan$mixed)) 2L
    else if (!is.null(plan$joint)) 0L else 1L
}

.lm_joint_result <- function(plan, value) .lm_joint_states(plan, value[[2L]])

dp_lm_measurement <- function(plan, scale, retain_moments = FALSE) {
    if (isTRUE(plan$selected)) stop("a retained projection does not define a new measurement")
    retain_moments <- .flag(retain_moments)
    scale <- .lm_scale(scale)
    kind <- .lm_fit_kind(plan)
    specification <- switch(kind + 1L, plan$requests, .lm_alpha(plan$alpha), .fit_encode('nat', 0), .fit_encode('nat', 0))
    states <- switch(kind + 1L, .lm_joint_result, .lm_grouped_states, .lm_mixed_states, .lm_temporal_models)
    handle <- .call('make_checked_fit', plan$bound, specification, .bits(scale), retain_moments, kind)
    .lm_with_domain(.measure(handle, function(value) {
        if (is.null(value) && kind != 2L) stop('model reconstruction failed after release')
        if (!retain_moments) return(states(plan, value))
        list(model=states(plan, value[[1L]]), moments=.lm_retained(plan, value[[2L]], scale))
    }), plan$domain)
}

.lm_mixed_state <- function(plan, value) {
    if (is.null(value)) return(NULL)
    model <- .lm_state(.lm_tag_adapter(plan$prepared,value[[1L]][[1L]]),value[[1L]])
    parts <- value[[2L]]
    model$mixed_diagnostics <- parts[[8L]]
    model$fixed_status <- c("invalid_mass","fixed_rank")[c(parts[[6L]],parts[[7L]])]
    if (!is.null(plan$window)) {
        model$temporal_slots <- plan$slots
        model$temporal_time <- plan$time
        model$temporal_person <- plan$person
        model$temporal_offsets <- c(0,plan$horizons)
    }
    if (!length(plan$blocks) && !isTRUE(plan$lag)) return(model)
    model$mixed <- TRUE
    variance <- list(status=c("fixed_rank","component_rank","nonconvergence","boundary","interior","noise_dominated",
                             "unavailable_counts","invalid_mass")[parts[[1L]]+1L],
                     rank=parts[[2L]],condition=parts[[3L]],noise_ratio=parts[[4L]])
    parameters <- parts[[5L]]
    if (!is.null(parameters)) {
        offset <- 0L
        variance$blocks <- lapply(plan$blocks,function(block) {
            labels <- vapply(block$axes,function(term) if (length(term)) paste(term,collapse=":") else "(Intercept)","")
            n <- length(labels)
            m <- matrix(0,n,n,dimnames=list(labels,labels))
            for (i in seq_len(n)) for (j in seq.int(i,n)) {
                offset <<- offset+1L
                m[i,j] <- m[j,i] <- parameters[[offset]]
            }
            m
        })
        groups <- lapply(plan$blocks,function(b) sort(b$keys,method="radix"))
        names(variance$blocks) <- vapply(seq_along(groups),function(i) {
            label <- paste(plan$blocks[[i]]$keys,collapse=":")
            if (sum(vapply(groups,identical,TRUE,groups[[i]])) > 1L)
                paste0(label,"[",paste(rownames(variance$blocks[[i]]),collapse=","),"]") else label
        },"")
        variance$correlations <- lapply(variance$blocks,function(m) {
            sd <- sqrt(pmax(0,diag(m)))
            denom <- outer(sd,sd)
            denom[denom == 0] <- NA_real_
            m/denom
        })
        variance$residual <- parameters[[offset+1L]]
        if (isTRUE(plan$lag)) variance$lag_one <- parameters[[offset+2L]]
    }
    model$variance_components <- variance
    model
}

.lm_mixed_states <- function(plan, value) {
    if (!length(plan$panel)) return(.lm_mixed_state(plan,value))
    panels <- if (is.null(value[[2L]])) rep(list(NULL),length(plan$panel)) else value[[2L]]
    c(list(mixed=.lm_mixed_state(plan,value[[1L]])),.lm_mixed_panel_states(plan,panels))
}

.lm_mixed_panel_states <- function(plan, states) {
    prepared <- if (is.null(plan$raw_panel)) plan$prepared else plan$raw_panel
    .lm_grouped_states(plan, states, prepared)
}

.lm_panel_effects <- c("pooled", "within", "between")

.lm_grouped_state <- function(plan, state, prepared = plan$prepared, effect = NULL) {
    if (is.null(state)) return(NULL)
    p <- plan
    if (!is.null(prepared)) {
        schema <- state[[1L]]
        p <- .lm_tag_adapter(prepared, schema[[2L]][[2L]])
        p$columns <- plan$columns
    }
    if (identical(effect, 'within')) p$intercept <- FALSE
    model <- .lm_state(p,state)
    model$panel_effect <- effect
    model
}

.lm_grouped_states <- function(plan, states, prepared = plan$prepared) {
    if (!length(plan$panel)) return(.lm_grouped_state(plan, states[[1L]], prepared))
    if (is.null(states)) states <- rep(list(NULL), length(plan$panel))
    setNames(Map(function(effect, state) .lm_grouped_state(plan, state, prepared, effect),
                 plan$panel,states),plan$panel)
}

.lm_joint_states <- function(plan, states) {
    if (is.null(states)) states <- rep(list(NULL), length(plan$joint))
    models <- Map(function(p, value) {
        if (is.null(value)) return(NULL)
        if (!is.null(plan$refit_space)) p <- .lm_tag_adapter(p, value[[1L]])
        .lm_state(p, value)
    }, plan$joint, states)
    if (isTRUE(plan$special_single)) models[[1L]] else models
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
                  bounds = NULL, max_rows = NULL, alpha = 0, weight = NULL, design_clip = NULL, schema = NULL,
                  person = NULL, max_units = NULL, max_rows_per_unit = NULL, response_gram = FALSE,
                  retain_moments = FALSE, panel = NULL, penalty_matrix = NULL, time = NULL, slots = NULL,
                  residual_covariance = NULL, pooled_gain = 1, panel_formula = NULL) {
    unit <- unit_of(contributions = privacy_unit$distance)
    if (!identical(privacy_unit$metric, unit$metric)) stop("expected symmetric distance")
    distance <- unit$distance
    budget <- privacy_loss
    if (!inherits(budget, "odp_budget") || !budget$kind %in% c("approx_dp", "zCDP"))
        stop("expected an approximate DP or zCDP allowance")
    if (budget$kind == "approx_dp" && budget$parameters[2L] == 0)
        stop("Gaussian fitting requires positive delta for epsilon-DP")
    if (is.null(domain)) {
        if (is.null(bounds)) stop("supply a domain or public bounds")
        equations <- if (is.list(formula) && !inherits(formula,'odp_equation')) formula else list(formula)
        nonnegative <- unique(c(character(),unlist(lapply(equations,.lm_equation_weight,shared=weight),use.names=FALSE)))
        if (is.null(person)) {
            if (is.null(max_rows) || !is.null(max_units) || !is.null(max_rows_per_unit))
                stop("supply max_rows for a row fit")
            domain <- moments_domain(bounds, max_rows, fixed = FALSE, nonnegative = nonnegative, schema = schema)
        } else {
            if (!is.null(max_rows) || is.null(max_units) || is.null(max_rows_per_unit))
                stop("supply public max_units and max_rows_per_unit for protected people")
            domain <- grouped_moments_domain(bounds, max_units, max_rows_per_unit, nonnegative, schema, slots)
        }
    } else if (!is.null(bounds) || !is.null(max_rows) || !is.null(schema) ||
               !is.null(max_units) || !is.null(max_rows_per_unit)) stop("supply a domain or public bounds and caps")
    space <- make_space(domain, unit$metric)
    if (!is.null(.odp("space_size", space$handle)) && distance %% 2 != 0)
        stop("fixed-size row replacement requires an even edit distance")
    plan <- dp_lm_plan(formula, domain, alpha, weight, unit$metric, response_gram = response_gram,
                       design_clip = design_clip, person = person, panel = panel, penalty_matrix = penalty_matrix,
                       time = time, slots = slots, residual_covariance = residual_covariance, pooled_gain = pooled_gain,
                       panel_formula = panel_formula)
    make <- function(scale) dp_lm_measurement(plan, scale, retain_moments)
    measurement <- make(0)
    if (!check(measurement, distance, budget)) {
        if (all(budget$parameters == 0)) stop("the declared allowance cannot cover this fitting measurement")
        measurement <- binary_search_chain(make, distance, budget)
    }
    if (!check(measurement, distance, budget)) stop("fitting measurement exceeds the privacy allowance")
    if (is.data.frame(data)) {
        if (!all(plan$columns %in% names(data)) || anyDuplicated(names(data)))
            stop("expected distinct declared design columns")
        if (isTRUE(domain$grouped)) {
            if (!(person %in% names(data)) || anyNA(data[[person]]))
                stop("expected a nonmissing protected person column")
            groups <- split(seq_len(nrow(data)), match(data[[person]], unique(data[[person]])))
            rows <- .lm_factor_records(data[plan$columns], domain)
            keys <- if (isTRUE(plan$projected_keys) || isTRUE(plan$temporal)) {
                .lm_packed_keys(data, if (isTRUE(plan$temporal)) plan$time else plan$key_columns)
            } else list()
            data <- lapply(groups, function(group) lapply(group, function(i)
                list(lapply(keys, `[[`, i), as.list(rows[i, , drop = FALSE]))))
        } else data <- data[plan$columns]
    }
    result <- invoke(measurement, data)
    if (.flag(retain_moments)) {
        result$plan <- plan
        class(result) <- "odp_retained_linear_fit"
    }
    result
}

dp_lm_moments <- function(plan, release, scale = NULL) {
    if (!is.null(scale)) scale <- .lm_scale(scale)
    if (isTRUE(plan$mixed) && isTRUE(plan$selected)) stop('import a physical draw using the original mixed plan')
    retained <- .decode(.call("decode_fit_moment_release", plan$bound, .fit_encode("f64Array", release)))
    .lm_retained_view(plan, retained[[1L]], .lm_fit_noise(plan, scale, draw = retained[[2L]]))
}

.lm_schema_fields <- function(fields) .fit_tuple(lapply(fields, function(field)
    .fit_pair(.fit_encode("natList", field[[1L]]), .fit_encode("radius", field[[2L]]))))

.lm_schema_factors <- function(factor) {
    if (identical(as.integer(factor[[1L]]), 7L))
        return(.fit_pair(.fit_encode("natList", 7L), .fit_tuple(lapply(factor[[2L]], function(f)
            .fit_factor_wire(f[[1L]], f[[2L]])))))
    .fit_factor_wire(factor[[1L]], factor[[2L]])
}

.lm_schema_clip <- function(clip)
    .fit_design_clip(list(radius=clip[[1L]], center=clip[[2L]][[1L]], scale=clip[[2L]][[2L]]))

.lm_row_map_schema <- function(map) {
    header <- map[[1L]]
    payload <- map[[2L]]
    clip <- payload[[2L]][[1L]]
    factors <- payload[[2L]][[2L]]
    zero <- .fit_encode("nat", 0)
    clip <- if (header[[3L]]) .fit_pair(.fit_terms(clip[[1L]]), .lm_schema_clip(clip[[2L]])) else zero
    factors <- if (header[[4L]]) .lm_schema_factors(factors) else zero
    .fit_pair(.fit_encode("natList", header),
              .fit_pair(.lm_schema_fields(payload[[1L]]), .fit_pair(clip, factors)))
}

.lm_schema_value <- function(schema) {
    header <- .fit_encode("natList", schema[[1L]])
    payload <- schema[[2L]]
    if (identical(as.integer(schema[[1L]]), c(6L,3L)))
        return(.fit_pair(header, .fit_pair(.lm_row_map_schema(payload[[1L]]),
                                          .fit_tuple(lapply(payload[[2L]], .lm_schema_value)))))
    if (schema[[1L]][[1L]] == 6)
        return(.fit_pair(header, .fit_tuple(lapply(payload, .lm_schema_value))))
    if (schema[[1L]][[1L]] == 15) {
        names <- .fit_pair(.fit_encode("natList", payload[[1L]][[1L]]),
                           .fit_tuple(lapply(payload[[1L]][[2L]], function(name) .fit_encode("natList", name))))
        return(.fit_pair(header, .fit_pair(names, .lm_schema_value(payload[[2L]]))))
    }
    if (schema[[1L]][[1L]] == 4)
        return(.fit_pair(header, .fit_pair(.lm_schema_value(payload[[1L]]), .lm_schema_factors(payload[[2L]]))))
    if (schema[[1L]][[1L]] == 3)
        return(.fit_pair(header, .fit_pair(.lm_schema_value(payload[[1L]]), .lm_schema_clip(payload[[2L]]))))
    fields <- .lm_schema_fields(payload[[1L]])
    design <- payload[[2L]]
    .fit_pair(header, .fit_pair(fields, .fit_design(design[[1L]], design[[2L]][[1L]], design[[2L]][[2L]])))
}

.lm_tagged <- function(moments) {
    .fit_pair(.lm_schema_value(moments[[1L]]), .fit_encode("f64Array", moments[[2L]]))
}

.lm_refit_values <- function(schema, moments, alpha)
    .decode(.lm_retained_native(moments, schema, data=.fit_encode('f64Array', alpha), mode=0L))

.lm_mixed_panel <- function(moments,effects,fit) {
    if (isTRUE(moments$plan$selected)) stop("select panel effects from the original mixed release")
    plan <- moments$source
    plan$panel <- effects
    mask <- sum(2^(match(effects,.lm_panel_effects)-1L))
    draw <- .fit_encode('f64Array',.lm_physical_draw(moments))
    if (fit) {
        root <- plan$target
        panels <- .lm_retained_native(root, root, kind=4L, source=plan$bound, data=draw, mode=mask)
        return(.lm_mixed_panel_states(plan,.decode(panels)))
    }
    out <- .call('mixed_panel_projection',plan$bound,draw,mask)
    tagged <- .call('value_first',out)
    .lm_released(.decode(tagged),
                 .lm_noise_with_rows(moments$noise, .lm_decoder_rows(.call("value_second",out))),plan$columns)
}

dp_lm_panel_moments <- function(moments, effect) {
    effect <- match(effect,.lm_panel_effects)
    if (length(effect) != 1L || is.na(effect)) stop("expected pooled, within or between")
    if (inherits(moments,"odp_mixed_moments")) moments <- .lm_mixed_panel(moments,.lm_panel_effects[effect],fit=FALSE)
    if (!inherits(moments,"odp_linear_moments")) stop("expected tagged linear moments")
    .lm_statistic_view(moments,.call("grouped_panel_moments", .lm_tagged(moments), effect-1L))
}

dp_lm_offset_moments <- function(moments, model) {
    if (!inherits(moments,"odp_linear_moments") || !inherits(model,"odp_linear_state") ||
        is.null(model$offset) || !identical(moments$columns,model$columns)) stop("expected a compatible offset fit")
    tag <- .lm_schema_value(model$schema)
    ref <- .fit_encode("natList",.lm_refs(model$columns,model$offset))
    .lm_statistic_view(moments,.call("linear_offset_moments",.lm_tagged(moments),tag,ref))
}

.lm_statistic_view <- function(moments, value) {
    values <- .decode(value)
    noise <- moments$noise
    if (!is.null(noise)) {
        # Preserve the factored sparse decoder as well as its numeric display.
        noise$source_rows <- noise$rows
        noise$logical_rows <- values[[2L]]
        noise$rows <- lapply(noise$logical_rows, function(row) {
            weights <- unlist(lapply(row, function(term) {
                q <- term[[2L]][[2L]] * if (term[[2L]][[1L]]) -1 else 1
                unlist(lapply(moments$noise$rows[[term[[1L]]+1L]], function(entry) {
                    w <- q * entry$numerator/entry$denominator * if (entry$negative) -1 else 1
                    setNames(w,entry$index)
                }))
            }))
            if (!length(weights)) return(numeric())
            sums <- tapply(weights,as.numeric(names(weights)),sum)
            sums[sums != 0]
        })
    }
    list(statistics=values[[1L]],noise=noise)
}

.lm_refit_plan <- function(fit, formula, response_gram, penalty_matrix = NULL, alpha = NULL, refit = TRUE) {
    plan <- fit$plan
    temporal <- isTRUE(plan$temporal)
    if (temporal) {
        if (is.null(formula) && is.null(alpha) && is.null(response_gram) && is.null(penalty_matrix)) return(plan)
        if (is.null(formula)) {
            if (!is.null(alpha) && !plan$special_single && any(vapply(plan$formula,inherits,TRUE,'odp_equation')))
                stop('supply a target formula to override independently configured equations')
            formula <- plan$formula
            if (is.null(penalty_matrix)) penalty_matrix <- plan$penalty_matrix
            if (is.null(alpha)) alpha <- plan$alpha
        }
    } else {
        if (!is.null(penalty_matrix) && is.null(formula)) {
            if (!is.null(plan$joint) && !isTRUE(plan$special_single)) stop("supply a single target formula")
            formula <- plan$formula
        }
        if (is.null(formula)) {
            if (!is.null(response_gram)) stop("supply a target formula when changing its response Gram")
            return(plan)
        }
        if (length(alpha) != 1L || !inherits(formula,"formula") || is.null(.lm_formula(formula)$offset))
            alpha <- NULL
    }
    metric <- if (temporal) plan$input_metric else input_metric(plan$transformation)
    .lm_plan(formula, plan$domain, alpha=if (is.null(alpha)) 0 else alpha,
             weight=plan$weight, input_metric=metric,
             response_gram=if (is.null(response_gram)) plan$response_gram else response_gram,
             design_clip=plan$design_clip, person=plan$person, panel=plan$panel,
             penalty_matrix=penalty_matrix, time=plan$time, slots=plan$slots, projection=TRUE, refit=refit)
}

.lm_mixed_target <- function(plan, formula) {
    if (is.null(formula)) return(plan)
    parsed <- .lm_formula(formula)
    if (!is.null(parsed$offset) || !is.null(parsed$iv)) stop("mixed refits require pooled OLS")
    .lm_mixed_plan(parsed,formula,plan$domain,plan$metric,plan$person,
                   if (length(parsed$random) || !is.null(plan$window)) plan$time,plan$slots,source=plan,
                   lag=length(parsed$random) > 0 && isTRUE(plan$lag))
}

.lm_bind_mixed_target <- function(plan,moments) {
    if (!inherits(moments,"odp_mixed_moments")) stop("expected retained mixed moments")
    source <- moments$source
    if (identical(plan$bound,source$bound)) return(plan)
    if (!identical(plan$domain,source$domain) || !identical(plan$metric,source$metric) ||
        !identical(plan$person,source$person) || !identical(plan$time,source$time))
        stop("incompatible grouped domain, protected person or time roles")
    .lm_mixed_target(source,plan$formula)
}

.lm_target_from_fit <- function(fit, formula, response_gram, penalty_matrix = NULL, alpha = NULL,
                                refit = TRUE) {
    if (!isTRUE(fit$plan$mixed))
        return(.lm_refit_plan(fit, formula, response_gram, penalty_matrix, alpha, refit))
    if (!is.null(penalty_matrix)) stop('mixed refits require unpenalized OLS')
    .lm_mixed_target(fit$plan, formula)
}

dp_lm_refit <- function(plan, moments = NULL, alpha = NULL, formula = NULL, response_gram = NULL,
                        penalty_matrix = NULL, panel = NULL, first_stage = FALSE) {
    first_stage <- .flag(first_stage)
    if (!is.null(penalty_matrix) && !is.null(alpha) && (length(alpha) != 1L || alpha != 0))
        stop("supply either alpha or a penalty matrix")
    if (inherits(plan, "odp_retained_linear_fit")) {
        moments <- plan$moments
        if (is.null(formula) && is.null(penalty_matrix) && !is.null(alpha) &&
            isTRUE(plan$plan$special_single) && !is.null(plan$model$offset) && is.null(plan$plan$penalty_matrix))
            formula <- plan$plan$formula
        a <- if (!isTRUE(plan$plan$temporal) || length(alpha) == 1L) alpha
        plan <- .lm_target_from_fit(plan, formula, response_gram, penalty_matrix, a)
    } else if (!is.null(formula) || !is.null(response_gram) || !is.null(penalty_matrix))
        stop("supply a retained fit or an explicit target plan")
    if (first_stage && !isTRUE(plan$temporal)) stop('first_stage requires a temporal IV release')
    if (isTRUE(plan$mixed)) {
        if (!is.null(alpha) && !identical(as.double(alpha),0)) stop("mixed refits require unpenalized OLS")
        if (!is.null(panel)) {
            if (!is.null(formula) || !length(panel) || anyDuplicated(panel) || any(!panel %in% .lm_panel_effects))
                stop("select distinct panel effects on the original mixed formula")
            if (!inherits(moments,"odp_mixed_moments") || !identical(plan$bound,moments$source$bound))
                stop("use the original checked mixed plan")
            return(.lm_mixed_panel(moments,.lm_panel_effects[.lm_panel_effects %in% panel],fit=TRUE))
        }
        target <- .lm_bind_mixed_target(plan,moments)
        # Lean binds the requested fixed design and panel mask against the visible draw.
        target$panel <- plan$panel
        mask <- sum(2^(match(target$panel,.lm_panel_effects)-1L))
        return(.lm_refit_physical(target,moments,mode=mask))
    }
    if (isTRUE(plan$temporal)) {
        if (!is.null(panel)) stop('panel consumers do not use temporal rows')
        if (!is.null(alpha) && (!is.numeric(alpha) || !length(alpha) || any(!is.finite(alpha)) || any(alpha < 0)))
            stop("alpha must contain finite nonnegative penalties")
        if (is.null(alpha) || identical(as.double(alpha),as.double(plan$alpha)))
            return(.lm_refit_physical(plan,moments,mode=first_stage))
        if (!plan$special_single && any(vapply(plan$formula,inherits,TRUE,'odp_equation')))
            stop('supply a target formula to override independently configured equations')
        path <- length(alpha) != 1L
        target <- .lm_refit_plan(list(plan=plan),NULL,NULL,alpha=if (path) 0 else alpha)
        return(.lm_refit_physical(target,moments,mode=first_stage,penalties=if (path) alpha))
    }
    if (!inherits(moments, "odp_linear_moments")) stop("expected tagged linear moments")
    if (!identical(plan$columns, moments$columns)) stop("incompatible named columns in linear moments")
    if (!is.null(alpha) && !is.null(plan$joint) && !isTRUE(plan$iv_single) &&
        isTRUE(plan$configured)) stop("supply a target formula to override penalties on independently configured equations")
    if (is.null(alpha)) alpha <- plan$alpha
    if (!is.numeric(alpha) || !length(alpha) || any(!is.finite(alpha)) || any(alpha < 0))
        stop("alpha must contain finite nonnegative penalties")
    if (!is.null(plan$joint)) {
        path <- isTRUE(plan$scalar_path) && length(alpha) > 1L
        data <- NULL
        if (isTRUE(plan$scalar_path) && (path || alpha != plan$alpha)) {
            data <- .fit_encode('f64Array',alpha)
            # Keep unavailable fits local to each penalty in a path.
            args <- .lm_consumer_request(plan$joint, path, gram=plan$response_gram)
        } else {
            if (length(alpha) != 1L || alpha != plan$alpha) stop("supply a target formula for a penalty refit")
            args <- plan$requests
        }
        states <- .decode(.lm_retained_native(.lm_tagged(moments), args, kind=1L,
            source=if (is.null(plan$refit_space)) plan$bound, space=plan$refit_space$handle, data=data, mode=0L))
        if (is.null(data)) return(.lm_joint_result(plan, states))
        states <- lapply(states, function(value) .lm_joint_result(plan, value))
        return(if (path) states else states[[1L]])
    }
    result <- .lm_refit_values(.lm_projection_target(plan), .lm_tagged(moments), alpha)
    if (length(plan$panel)) return(.lm_grouped_states(plan,result))
    states <- lapply(result, function(value) .lm_grouped_state(plan, value))
    if (length(states) == 1L) states[[1L]] else states
}

.lm_projection_target <- function(plan) {
    if (!is.null(plan$projection_target)) return(plan$projection_target)
    if (isTRUE(plan$iv_single)) return(.lm_schema_value(plan$iv_reduced$schema))
    if (is.null(plan$bound)) return(.lm_schema_value(plan$schema))
    .call('value_first', .call('moment_views', plan$bound))
}

dp_lm_project <- function(plan, moments = NULL, formula = NULL, response_gram = NULL) {
    if (inherits(plan, "odp_retained_linear_fit")) {
        moments <- plan$moments
        plan <- .lm_target_from_fit(plan, formula, response_gram, refit = FALSE)
    } else if (!is.null(formula) || !is.null(response_gram)) stop("supply a retained fit or an explicit target plan")
    if (isTRUE(plan$mixed)) {
        target <- .lm_bind_mixed_target(plan,moments)
        if (length(plan$panel)) {
            if (!identical(plan$bound,moments$source$bound) || isTRUE(moments$plan$selected))
                stop("select panel statistics from the original mixed release")
            return(moments)
        }
        return(.lm_project_retained(target,moments))
    }
    if (isTRUE(plan$temporal)) return(.lm_project_retained(plan,moments))
    if (!inherits(moments, "odp_linear_moments")) stop("expected tagged linear moments")
    if (!identical(plan$columns, moments$columns)) stop("incompatible named columns in linear moments")
    result <- .decode(.lm_retained_native(.lm_tagged(moments), .lm_projection_target(plan)))
    noise <- moments$noise
    if (!is.null(noise)) noise <- .lm_noise_with_rows(noise, noise$rows[result[[2L]] + 1L])
    .lm_released(result[[1L]], noise, plan$columns)
}

dp_lm_summary <- function(object, equation = NULL) {
    retained <- inherits(object, "odp_retained_linear_fit")
    model <- if (retained) object$model else object
    if (is.list(model) && !inherits(model, "odp_linear_state")) {
        if (!is.character(equation) || length(equation) != 1L || is.na(equation) ||
            !(equation %in% names(model))) stop("select a fitted equation by name")
        model <- model[[equation]]
    } else if (!is.null(equation)) stop("a single fit has no equation name")
    if (is.null(model)) return(list(unavailable="the equation solve was unavailable"))
    if (!inherits(model, "odp_linear_state")) stop("expected a fitted equation")
    out <- list(coefficients=coef(model), rank=model$rank)
    if (!is.null(model$temporal_slots)) out$temporal_offsets <- model$temporal_offsets
    if (!is.null(model$mixed_diagnostics)) {
        out$variance_components <- model$variance_components
        out$fixed_status <- model$fixed_status
        d <- model$mixed_diagnostics
    } else if (!is.null(model$temporal_slots)) {
        d <- model$temporal_diagnostics
        out$fixed_status <- if (model$temporal_invalid_mass) 'invalid_mass' else character()
    } else {
        if (!retained) return(c(out,list(unavailable="fit with retain_moments=TRUE for moment diagnostics")))
        moments <- object$moments
        if (inherits(moments,"odp_mixed_moments") && !is.null(model$panel_effect)) {
            moments <- tryCatch(.lm_mixed_panel(moments,model$panel_effect,fit=FALSE),error=function(e) NULL)
            if (is.null(moments)) return(c(out,list(unavailable="the release lacks usable panel moments for diagnostics")))
        }
        if (!identical(moments$columns, model$columns)) stop("incompatible named columns")
        state <- .fit_pair(.lm_schema_value(model$schema), .lm_native_state(model))
        ref <- .fit_encode("natList", .lm_refs(model$columns, if (is.null(model$offset)) character() else model$offset))
        panel <- if (is.null(model$panel_effect)) 0L else match(model$panel_effect,.lm_panel_effects)
        d <- .decode(.odp("linear_fit_diagnostics", .lm_tagged(moments), state, ref, panel))
        if (panel && model$rank < length(model$terms))
            out$rank_warning <- "some panel directions are not estimable from this release"
        scale <- moments$noise$scale
        if (identical(model$panel_effect,"within") && !is.null(scale)) {
            ratio <- .decode(.odp("grouped_within_noise_ratio",object$plan$bound,.lm_tagged(moments),.bits(scale)))
            out["gram_noise_ratio"] <- list(ratio)
            if (!is.null(ratio) && ratio > .1) out$rank_warning <- "the weakest within direction is noise dominated"
        }
    }
    if (is.null(d)) return(c(out,list(unavailable="the release lacks checked structural moments for diagnostics")))
    responses <- colnames(model$coefficients)
    residual <- if (!is.null(d[[2L]])) `dimnames<-`(do.call(rbind,d[[2L]]),list(responses,responses))
    ratios <- if (!is.null(d[[3L]])) setNames(vapply(d[[3L]], function(x) if (is.null(x)) NA_real_ else x, 0.),responses)
    reason <- if (is.null(residual)) "the fitted equation did not retain a usable response Gram"
        else if (is.null(ratios) || anyNA(ratios)) "invalid response scatter or residual variance"
    c(out,list(condition_number=d[[1L]], residual_crossproducts=residual, r_squared=ratios,
               r_squared_kind=if (d[[4L]]) "centered" else "uncentered", unavailable=reason))
}

dp_lm_contrast <- function(object, weights, equation = NULL, response = NULL, level = 0.95) {
    if (!is.numeric(level) || length(level) != 1L || !is.finite(level) || level <= 0 || level >= 1)
        stop("level must be between zero and one")
    if (!inherits(object,"odp_retained_linear_fit"))
        return(list(unavailable="fit with retain_moments=TRUE for contrasts"))
    model <- object$model
    if (!inherits(model,"odp_linear_state") && !is.null(model)) {
        if (length(equation) != 1L || !equation %in% names(model)) stop("select a fitted equation")
        model <- model[[equation]]
    } else if (!is.null(equation)) stop("a single fit has no equation name")
    if (is.null(model)) return(list(unavailable="the equation solve was unavailable"))
    if (!isTRUE(model$ols) || !is.null(model$offset))
        return(list(unavailable="inference requires ordinary unweighted, unclipped OLS without an offset"))
    responses <- colnames(model$coefficients)
    if (is.null(response) && length(responses) == 1L) response <- responses
    i <- match(response,responses)
    if (length(i) != 1L || is.na(i)) stop("select one fitted response by name")
    if (!is.numeric(weights) || length(weights) != nrow(model$coefficients) || any(!is.finite(weights)))
        stop("expected one finite contrast weight per coefficient")
    scale <- object$moments$noise$scale
    options <- .fit_tuple(list(.fit_encode("nat",i-1L),.fit_encode("f64Array",weights),
                              if (is.null(scale)) .fit_encode("natList",integer()) else .fit_encode("float",scale)))
    state <- .fit_pair(.lm_schema_value(model$schema),.lm_native_state(model))
    res <- .decode(.odp("linear_fit_contrast",object$plan$bound,.lm_tagged(object$moments),state,options,1L))
    if (is.null(res)) return(list(unavailable="nonfinite or unstable contrast calculation"))
    names(res) <- c("estimate","physical_gradient","noise_variance","sampling_variance","df","gram_noise_ratio",
                    "residual_noise_ratio","reason","public_mass")
    if (is.null(res$estimate)) return(list(unavailable="the contrast estimate is not finite"))
    gradient <- res$physical_gradient
    res$physical_gradient <- setNames(vapply(gradient,`[[`,0.,2L),
        vapply(gradient,function(entry) as.character(entry[[1L]]), ""))
    res$mass_kind <- if (res$public_mass) "public" else "released"
    res$noise_se <- if (!is.null(res$noise_variance)) sqrt(res$noise_variance)
    res$sampling_se <- if (!is.null(res$sampling_variance)) sqrt(res$sampling_variance)
    res$se <- res$interval <- NULL
    if (!is.null(res$reason)) {
        reasons <- c("non-full-rank or unstable solve, or intercept mass was clamped", "Gram noise dominates weak directions",
                     "no mass was retained", "nonpositive degrees of freedom", "no response Gram was retained",
                     "nonpositive residual scatter", "residual scatter is noise dominated", "Gaussian scale is unknown")
        res$unavailable <- reasons[res$reason+1L]
    } else if (!is.null(res$noise_se) && !is.null(res$sampling_se)) {
        res$se <- sqrt(res$noise_variance + res$sampling_variance)
        q <- if (scale == 0) -stats::qt((1-level)/2,res$df) else -stats::qnorm((1-level)/2)
        res$interval <- res$estimate + c(-1,1)*q*res$se
    }
    res[c("reason","public_mass","noise_variance","sampling_variance")] <- NULL
    res
}

summary.odp_linear_state <- function(object, ...) dp_lm_summary(object, ...)
summary.odp_retained_linear_fit <- function(object, ...) dp_lm_summary(object, ...)

dp_lm_residual_crossproducts <- function(moments, model = NULL) {
    if (inherits(moments, "odp_retained_linear_fit")) {
        fit <- moments
        selected <- if (inherits(fit$model,"odp_linear_state")) fit$model else if (length(model) == 1L) fit$model[[model]]
        if (!is.null(selected$temporal_slots) || !is.null(selected$offset) || !is.null(selected$panel_effect)) {
            out <- dp_lm_summary(fit,model)$residual_crossproducts
            if (is.null(out)) stop("residual cross-products require the response Gram")
            return(out)
        }
        plan <- fit$plan
        if (!is.null(plan$joint)) {
            if (isTRUE(plan$special_single)) {
                if (!is.null(model)) stop("the standalone fit has no named equation")
                index <- 1L
                model <- fit$model
            } else {
                if (!is.character(model) || length(model) != 1L || is.na(model) ||
                    !(model %in% names(fit$model))) stop("select a fitted equation by name")
                index <- match(model, names(fit$model))
                model <- fit$model[[index]]
            }
            if (is.null(model)) stop("the selected equation fit is unavailable")
            target <- plan$joint[[index]]
            moments <- dp_lm_project(target, fit$moments)
        } else {
            model <- fit$model
            moments <- fit$moments
        }
    }
    if (!inherits(moments, "odp_linear_moments") || !inherits(model, "odp_linear_state"))
        stop("expected retained linear moments and a fitted linear state")
    if (is.null(moments$summary$response_gram)) stop("residual cross-products require the response Gram")
    if (is.null(model$schema)) stop("fitted state has no design identity; refit it from tagged moments")
    if (!identical(moments$columns, model$columns)) stop("fitted state has an incompatible design for these moments")
    state <- .fit_pair(.lm_schema_value(model$schema), .lm_native_state(model))
    rows <- .decode(.call("fit_residual_crossproducts", .lm_tagged(moments), state))
    if (is.null(rows)) stop("fitted state has an incompatible design for these moments")
    labels <- colnames(model$coefficients)
    out <- do.call(rbind, rows)
    dimnames(out) <- list(labels, labels)
    out
}
