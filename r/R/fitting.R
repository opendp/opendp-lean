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
    lapply(terms, function(term) .lm_refs(columns, term))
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
                       transformation = NULL, extra = list()) {
    .lm_alpha(alpha)
    columns <- domain$columns
    if (is.null(columns)) stop("expected a named moments domain")
    parsed <- .lm_formula(formula)
    if (!is.null(weight) && length(weight) != 1L) stop("expected one scalar weight column")
    flags <- c(as.integer(parsed$intercept), .lm_refs(columns, if (is.null(weight)) character() else weight))
    spec <- .fit_design(flags, .lm_refs(columns, parsed$responses), .lm_term_refs(columns, parsed$terms))
    space <- make_space(domain, input_metric)
    info <- .decode(.call("linear_fit_info", space$handle, spec))[[1L]]
    if (is.null(transformation)) {
        transformation <- .trans(.call("make_linear_workload", space$handle, spec,
                                        .fit_terms(.lm_term_refs(columns, extra))))
    } else {
        if (length(extra)) stop("include all extra terms when compiling the existing workload")
        if (!space_equal(space, input_space(transformation))) stop("incompatible workload input space")
    }
    bound <- .call("bind_linear_fit", .h(transformation, "odp_transformation"), spec)
    terms <- info[[2L]][[2L]]
    term_columns <- lapply(terms, function(term) columns[term[seq(1, length(term), by = 2)]+1L])
    list(transformation = transformation, bound = bound, alpha = alpha, columns = columns,
         terms = terms, term_columns = term_columns, responses = parsed$responses, intercept = parsed$intercept)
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

dp_lm_measurement <- function(plan, scale, retain_moments = FALSE) {
    retain_moments <- .flag(retain_moments)
    .measure(.call("make_linear_fit", plan$bound, .lm_alpha(plan$alpha), .bits(scale), retain_moments),
             function(value) {
                 if (is.null(value)) stop("linear reconstruction failed after release")
                 if (retain_moments) {
                     list(model = .lm_state(plan, value[[1L]][[1L]]),
                          moments = structure(value[[2L]], class = "odp_linear_moments"))
                 } else .lm_state(plan, value[[1L]])
             })
}

unit_of <- function(contributions = NULL, changes = NULL) {
    if (is.null(contributions) == is.null(changes))
        stop("specify exactly one of contributions and changes")
    count <- if (is.null(changes)) contributions else changes
    if (!is.numeric(count) || length(count) != 1L || !is.finite(count) ||
        count < 0 || count != trunc(count)) stop("expected a nonnegative row count")
    distance <- if (is.null(changes)) count else 2*count
    .word(distance)
    list(metric = symmetric_distance(), distance = distance)
}

loss_of <- function(epsilon = NULL, delta = NULL, rho = NULL) {
    if (is.null(epsilon) == is.null(rho)) stop("specify exactly one of epsilon and rho")
    if (!is.null(epsilon)) {
        if (is.null(delta) || (length(delta) == 1L && isTRUE(delta == 0)))
            stop("Gaussian fitting requires positive delta for epsilon-DP")
        privacy_budget(approx_dp = c(epsilon, delta))
    } else privacy_budget(zCDP = c(rho, if (is.null(delta)) 0 else delta))
}

dp_lm <- function(formula, data, privacy_unit, privacy_loss, domain = NULL,
                  bounds = NULL, max_rows = NULL, alpha = 0, weight = NULL) {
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
    plan <- dp_lm_plan(formula, domain, alpha, weight, unit$metric)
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

dp_lm_moments <- function(plan, release) {
    value <- .decode(.call("decode_linear_release", plan$bound, .fit_encode("f64Array", release)))
    structure(value, class = "odp_linear_moments")
}

dp_lm_refit <- function(plan, moments, alpha = plan$alpha) {
    if (!inherits(moments, "odp_linear_moments")) stop("expected tagged linear moments")
    schema <- moments[[1L]]
    fields <- .fit_tuple(lapply(schema[[2L]][[1L]], function(field)
        .fit_pair(.fit_encode("natList", field[[1L]]), .fit_encode("radius", field[[2L]]))))
    design <- schema[[2L]][[2L]]
    tagged <- .fit_pair(.fit_pair(.fit_encode("natList", schema[[1L]]),
                                 .fit_pair(fields, .fit_design(design[[1L]], design[[2L]][[1L]],
                                                               design[[2L]][[2L]]))),
                        .fit_encode("f64Array", moments[[2L]]))
    result <- .decode(.call("refit_linear", plan$bound, tagged, .lm_alpha(alpha)))
    .lm_state(plan, result[[1L]])
}
