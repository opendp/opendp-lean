# Type and structure inferred from an example must be public.
domain_of <- function(.T, infer = FALSE) {
    if (inherits(.T, "odp_domain")) return(.T)
    if (isTRUE(infer)) {
        if (is.object(.T)) stop("expected an unclassed public example", call. = FALSE)
        type <- switch(typeof(.T), integer = "i32", double = "f64", logical = "bool",
                       stop("unsupported public example type", call. = FALSE))
        atom <- domain_of(type)
        return(if (length(.T) == 1L) atom else vector_domain(atom))
    }
    if (!is.character(.T) || length(.T) != 1L || is.na(.T)) stop("expected a carrier type")
    if (startsWith(.T, "Vec<") && endsWith(.T, ">"))
        return(vector_domain(domain_of(trimws(substr(.T, 5L, nchar(.T) - 1L)))))
    if (startsWith(.T, "HashMap<") && endsWith(.T, ">")) {
        args <- trimws(strsplit(substr(.T, 9L, nchar(.T) - 1L), ",", fixed = TRUE)[[1L]])
        if (length(args) != 2L) stop("expected map key and value types")
        return(map_domain(domain_of(args[1L]), domain_of(args[2L])))
    }
    type <- switch(.T, int = "i32", float = "f64", .T)
    if (type == "bool") return(bool_domain())
    if (type %in% c("f32", "f64")) return(float_domain(type))
    int_domain(type)
}

metric_of <- function(.M) {
    if (inherits(.M, "odp_metric")) return(.M)
    if (!is.character(.M) || length(.M) != 1L || is.na(.M)) stop("expected a metric type")
    typed <- list(AbsoluteDistance = absolute_distance, L1Distance = l1_distance,
                  L2Distance = l2_distance, LInfDistance = linf_distance,
                  L01InfDistance = l01inf_distance, L02InfDistance = l02inf_distance)
    .M <- trimws(.M)
    parts <- regmatches(.M, regexec("^([^<]+)<([^>]+)>$", .M))[[1L]]
    if (length(parts)) {
        constructor <- typed[[parts[2L]]]
        if (is.null(constructor)) stop("unsupported metric type")
        atom <- trimws(parts[3L])
        return(constructor(switch(atom, int = "Nat", float = "f64", atom)))
    }
    if (!is.null(typed[[.M]])) return(typed[[.M]]())
    switch(.M, SymmetricDistance = symmetric_distance(), DiscreteDistance = discrete_distance(),
           DirectionalDistance = directional_distance(), LengthDistance = length_distance(),
           stop("unsupported metric type"))
}

space_of <- function(.T, .M = NULL, infer = FALSE) {
    domain <- domain_of(.T, infer)
    if (is.null(.M)) {
        carrier <- domain_carrier_type(domain)
        metric <- if (startsWith(carrier, "Vec<")) symmetric_distance()
                  else if (carrier == "bool") discrete_distance()
                  else if (carrier %in% c("f32", "f64")) absolute_distance(carrier)
                  else if (carrier == "Nat" || grepl("^[iu](8|16|32|64)$", carrier)) absolute_distance()
                  else stop("no default metric for this domain", call. = FALSE)
    } else metric <- metric_of(.M)
    make_space(domain, metric)
}

# Contexts reserve native fixed slots before execution. A slot is never
# refunded on an execution error: the native mechanism may already have read
# private data. Reporting is consequently conservative after rejected calls.
.context_down <- function(value) {
    if (value <= 0) return(0)
    bytes <- writeBin(as.double(value), raw(), size = 8L, endian = "little")
    for (i in seq_along(bytes)) {
        byte <- as.integer(bytes[[i]])
        if (byte > 0L) { bytes[[i]] <- as.raw(byte - 1L); break }
        bytes[[i]] <- as.raw(255L)
    }
    readBin(bytes, what = "double", n = 1L, size = 8L, endian = "little")
}

.normalize_context <- function(domain, privacy_unit, privacy_loss,
                               split_evenly_over = NULL, split_by_weights = NULL) {
    if (!is.list(privacy_unit) || is.null(privacy_unit$metric) || is.null(privacy_unit$distance))
        stop("expected a privacy unit", call. = FALSE)
    if (identical(privacy_unit$metric, symmetric_distance())) {
        distance <- privacy_unit$distance
        if (!is.numeric(distance) || length(distance) != 1L || !is.finite(distance) ||
            distance < 0 || distance != trunc(distance)) stop("expected a nonnegative edit distance")
        space <- make_space(domain, privacy_unit$metric)
        if (!is.null(.odp("space_size", space$handle)) && distance %% 2 != 0)
            stop("fixed-size row replacement requires an even edit distance", call. = FALSE)
    }
    if (!inherits(privacy_loss, c("odp_budget", "odp_unbounded_budget")) ||
        !privacy_loss$kind %in% c("approx_dp", "zCDP"))
        stop("expected an approximate DP or zCDP budget", call. = FALSE)
    if (!is.null(split_evenly_over) && !is.null(split_by_weights))
        stop("specify at most one of split_evenly_over and split_by_weights", call. = FALSE)
    unbounded <- inherits(privacy_loss, "odp_unbounded_budget")
    if (unbounded && (!is.null(split_evenly_over) || !is.null(split_by_weights)))
        stop("an unbounded odometer cannot have fixed allocations", call. = FALSE)
    if (is.null(split_evenly_over) && is.null(split_by_weights)) {
        odometer <- make_fully_adaptive_composition(domain, privacy_unit$metric, privacy_unit$distance)
        accountant <- if (unbounded) odometer else make_privacy_filter(odometer, privacy_unit$distance, privacy_loss)
        return(list(accountant = accountant, allocations = NULL, is_filter = TRUE, unbounded = unbounded))
    }
    if (!is.null(split_evenly_over)) {
        if (length(split_evenly_over) != 1L || !is.numeric(split_evenly_over) ||
            !is.finite(split_evenly_over) || split_evenly_over <= 0 ||
            split_evenly_over != trunc(split_evenly_over)) stop("expected a positive allocation count")
        weights <- rep(1, split_evenly_over)
    } else {
        weights <- split_by_weights
        if (!is.numeric(weights) || !length(weights) || any(!is.finite(weights)) ||
            any(weights < 0) || !any(weights > 0)) stop("expected nonnegative finite weights with positive sum")
    }
    # Scaling by max avoids an overflowing weight sum. Round each positive
    # share down; the native accountant then verifies the entire allocation.
    weights <- weights / max(weights)
    total <- sum(weights)
    make_allocations <- function(down) lapply(weights, function(weight) {
        p <- privacy_loss$parameters * (weight / total)
        if (down) p <- vapply(p, .context_down, numeric(1))
        do.call(privacy_budget, setNames(list(p), privacy_loss$kind))
    })
    # Equal shares may be represented exactly; native composition can verify
    # them without pessimistically discarding one ULP from every allocation.
    equal <- all(weights == weights[1L])
    allocations <- make_allocations(length(weights) > 1L && !equal)
    accountant <- make_adaptive_composition(domain, privacy_unit$metric,
                                           privacy_unit$distance, allocations)
    covered <- check(accountant, privacy_unit$distance, privacy_loss)
    if (!covered && equal && length(weights) > 1L) {
        allocations <- make_allocations(TRUE)
        accountant <- make_adaptive_composition(domain, privacy_unit$metric,
                                               privacy_unit$distance, allocations)
        covered <- check(accountant, privacy_unit$distance, privacy_loss)
    }
    if (!covered)
        stop("composed allocations exceed the declared allowance", call. = FALSE)
    list(accountant = accountant, allocations = allocations, is_filter = FALSE, unbounded = FALSE)
}

.context_create <- function(normalized, queryable, privacy_unit, privacy_loss) {
    ctx <- new.env(parent = emptyenv())
    ctx$accountant <- normalized$accountant
    ctx$queryable <- queryable
    ctx$query_space <- input_space(normalized$accountant)
    ctx$d_in <- privacy_unit$distance
    ctx$d_out <- privacy_loss
    ctx$d_mids <- normalized$allocations
    ctx$d_mids_consumed <- list()
    ctx$is_filter <- normalized$is_filter
    ctx$unbounded <- normalized$unbounded
    ctx$submitting <- FALSE
    class(ctx) <- "opendp_context"
    ctx
}

context_compositor <- function(data, privacy_unit, privacy_loss,
                               split_evenly_over = NULL, split_by_weights = NULL,
                               domain = NULL) {
    if (is.null(domain)) domain <- domain_of(data, infer = TRUE)
    normalized <- .normalize_context(domain, privacy_unit, privacy_loss, split_evenly_over, split_by_weights)
    normalized$accountant <- .lm_with_domain(normalized$accountant, domain)
    queryable <- invoke(normalized$accountant, data)
    context <- .context_create(normalized, queryable, privacy_unit, privacy_loss)
    if (!is.null(domain$factor)) context$factor_domain <- domain
    context
}

Context <- new.env(parent = emptyenv())
Context$compositor <- context_compositor

.context_query <- function(context, ...) {
    args <- list(...)
    if (isTRUE(context$is_filter)) {
        allowance <- if (length(args)) do.call(loss_of, args) else NULL
        if (!is.null(allowance) && allowance$kind != context$d_out$kind)
            stop("query privacy measure does not match the context", call. = FALSE)
        if (inherits(allowance, "odp_unbounded_budget")) stop("a per-query allowance must be finite")
    } else {
        if (length(args)) stop("fixed contexts do not accept query privacy arguments", call. = FALSE)
        if (!length(context$d_mids)) stop("privacy allowance has been exhausted", call. = FALSE)
        allowance <- context$d_mids[[1L]]
    }
    structure(list(context = context, chain = context$query_space, output_measure = context$d_out$kind,
                   d_in = context$d_in, d_out = allowance), class = "opendp_query")
}

Query <- function(chain, output_measure, d_in = NULL, d_out = NULL, context = NULL) {
    if (is.list(chain) && !inherits(chain, c("odp_space", "odp_transformation", "odp_measurement")) && length(chain) == 2L)
        chain <- make_space(chain[[1L]], chain[[2L]])
    if (!inherits(chain, c("odp_space", "odp_transformation", "odp_measurement")))
        stop("expected an input space, transformation, or measurement", call. = FALSE)
    if (!output_measure %in% c("approx_dp", "zCDP")) stop("unsupported output measure")
    if (!is.null(context)) {
        if (!inherits(context, "opendp_context")) stop("expected a context")
        if (output_measure != context$d_out$kind) stop("query privacy measure does not match the context")
        space <- if (inherits(chain, "odp_space")) chain else input_space(chain)
        if (!space_equal(space, context$query_space)) stop("the query and context input spaces disagree", call. = FALSE)
        d_in <- context$d_in
    }
    if (!is.null(d_out) && !inherits(d_out, "odp_budget")) {
        if (is.numeric(d_out) && length(d_out) == 1L) d_out <- c(d_out, 0)
        d_out <- do.call(privacy_budget, setNames(list(d_out), output_measure))
    }
    if (!is.null(d_out) && d_out$kind != output_measure) stop("privacy measure and allowance disagree")
    structure(list(context = context, chain = chain, output_measure = output_measure,
                   d_in = d_in, d_out = d_out), class = "opendp_query")
}

.query_chain <- function(previous, stage) {
    if (inherits(previous, "odp_space") && inherits(stage, c("odp_transformation", "odp_measurement"))) {
        if (!space_equal(previous, input_space(stage)))
            stop("the query and stage input spaces disagree", call. = FALSE)
        return(stage)
    }
    chain(previous, stage)
}

.query_append <- function(x, stage) {
    if (!is.null(x$wrap_release)) stop("a nested compositor ends the query", call. = FALSE)
    if (inherits(stage, "odp_partial")) {
        args <- attr(stage, "arguments")
        positions <- which(vapply(args, inherits, logical(1), "opendp_auto"))
        if (length(positions)) {
            if (length(positions) > 1L || inherits(x$chain, "opendp_partial_chain"))
                stop("a query may have only one auto parameter", call. = FALSE)
            constructor <- attr(stage, "constructor")
            previous <- x$chain
            i <- positions[[1L]]
            x$chain <- structure(function(p) {
                values <- args
                values[[i]] <- p
                .query_chain(previous, do.call(.partial, c(list(constructor), values)))
            }, class = c("opendp_partial_chain", "function"))
            return(x)
        }
    }
    if (inherits(x$chain, "opendp_partial_chain")) {
        old <- x$chain
        x$chain <- structure(function(p) {
            computation <- old(p)
            if (!is.null(attr(computation, "nested_wrap"))) stop("a nested compositor ends the query", call. = FALSE)
            .query_chain(computation, stage)
        }, class = c("opendp_partial_chain", "function"))
    } else x$chain <- .query_chain(x$chain, stage)
    x
}

auto <- function() structure(list(), class = "opendp_auto")

compositor <- function(x, split_evenly_over = NULL, split_by_weights = NULL,
                       d_out = NULL, output_measure = NULL, alpha = NULL) {
    if (!inherits(x, "opendp_query")) stop("expected a query", call. = FALSE)
    measure <- x$output_measure
    if ((!is.null(output_measure) && output_measure != measure) || !is.null(alpha))
        stop("nested measure conversion is not supported", call. = FALSE)
    if (is.null(d_out)) d_out <- x$d_out
    if (is.null(d_out) || inherits(d_out, "odp_unbounded_budget"))
        stop("a nested compositor requires a finite privacy allowance", call. = FALSE)
    if (!inherits(d_out, "odp_budget")) {
        if (is.numeric(d_out) && length(d_out) == 1L) d_out <- c(d_out, 0)
        d_out <- do.call(privacy_budget, setNames(list(d_out), measure))
    }
    if (d_out$kind != measure) stop("query privacy measure does not match the context")
    if (inherits(x$chain, "opendp_partial_chain")) {
        previous <- x$chain
        original <- x
        x$chain <- structure(function(p) {
            next_query <- original
            next_query$chain <- previous(p)
            if (!inherits(next_query$chain, "odp_transformation"))
                stop("a nested compositor must follow a transformation")
            nested <- compositor(next_query, split_evenly_over, split_by_weights,
                                 d_out, output_measure, alpha)
            measurement <- nested$chain
            attr(measurement, "nested_wrap") <- nested$wrap_release
            measurement
        }, class = c("opendp_partial_chain", "function"))
        return(x)
    }
    if (inherits(x$chain, "odp_space")) {
        space <- x$chain
        distance <- x$d_in
    } else if (inherits(x$chain, "odp_transformation")) {
        space <- output_space(x$chain)
        distance <- map(x$chain, x$d_in)
    } else stop("a nested compositor must follow a transformation or input space", call. = FALSE)
    domain <- space_domain(space)
    unit <- list(metric = space_metric(space), distance = distance)
    normalized <- .normalize_context(domain, unit, d_out, split_evenly_over, split_by_weights)
    x$chain <- if (inherits(x$chain, "odp_space")) normalized$accountant else chain(x$chain, normalized$accountant)
    x$wrap_release <- function(queryable) .context_create(normalized, queryable, unit, d_out)
    x
}

resolve <- function(x, allow_transformations = FALSE, bounds = NULL, .T = NULL) {
    if (!inherits(x, "opendp_query")) stop("expected a query", call. = FALSE)
    computation <- x$chain
    if (inherits(computation, "opendp_partial_chain")) {
        if (is.null(x$d_out) || is.null(x$d_in)) stop("parameter search requires input distance and privacy allowance", call. = FALSE)
        build_measurement <- function(p) {
            candidate <- computation(p)
            if (!inherits(candidate, "odp_measurement"))
                stop("a measurement is required for parameter search", call. = FALSE)
            candidate
        }
        value <- binary_search_param(build_measurement, x$d_in, x$d_out, bounds, .T)
        computation <- build_measurement(value)
        attr(computation, "param") <- value
    }
    if (inherits(computation, "odp_transformation") && isTRUE(allow_transformations)) return(computation)
    if (!inherits(computation, "odp_measurement")) stop("query is not yet a measurement", call. = FALSE)
    if (!is.null(x$d_out) && !is.null(x$d_in) && !check(computation, x$d_in, x$d_out))
        stop("query exceeds its allocated privacy allowance", call. = FALSE)
    computation
}

param <- function(x, allow_transformations = FALSE, bounds = NULL, .T = NULL) {
    attr(resolve(x, allow_transformations, bounds, .T), "param")
}

.context_certificate <- function(measurement, allowance) {
    p <- allowance$parameters
    handle <- .odp("measure_record_approx_dp", measurement$handle, .bits(p[1L]), .bits(p[2L]))
    if (is.null(handle)) measurement else .measure(handle, measurement$finish)
}

release <- function(x, data = NULL, bounds = NULL, .T = NULL) {
    if (!inherits(x, "opendp_query")) stop("expected a query", call. = FALSE)
    if (!is.null(x$context) && !is.null(data)) stop("cannot specify data for a context query", call. = FALSE)
    if (is.null(x$context) && is.null(data)) stop("cannot release a stand-alone query without data", call. = FALSE)
    measurement <- resolve(x, bounds = bounds, .T = .T)
    wrap <- attr(measurement, "nested_wrap")
    if (is.null(wrap)) wrap <- x$wrap_release
    if (is.null(x$context)) {
        answer <- invoke(measurement, data)
        return(if (is.null(wrap)) answer else wrap(answer))
    }
    ctx <- x$context
    declared <- measurement$factor_domain
    if (!is.null(declared) && (!identical(declared$factor, ctx$factor_domain$factor) ||
                              !identical(declared$columns, ctx$factor_domain$columns)))
        stop("the context and measurement factor schemas disagree", call. = FALSE)
    if (!space_equal(ctx$query_space, input_space(measurement)))
        stop("the context and measurement input spaces disagree", call. = FALSE)
    if (isTRUE(ctx$is_filter)) {
        allowance <- x$d_out
        if (!is.null(allowance) && !check(measurement, ctx$d_in, allowance))
            stop("query exceeds its declared privacy allowance", call. = FALSE)
        if (!is.null(allowance) && allowance$kind == "approx_dp" && is.null(wrap)) {
            measurement <- .context_certificate(measurement, allowance)
        }
        answer <- query(ctx$queryable, measurement)
        return(if (is.null(wrap)) answer else wrap(answer))
    }
    answer <- .finish(measurement$finish, .context_eval_fixed(ctx, measurement, is.null(wrap)))
    if (is.null(wrap)) answer else wrap(answer)
}

.context_eval_fixed <- function(ctx, measurement, record_certificate) {
    if (ctx$submitting) stop("the context is already answering a query", call. = FALSE)
    if (!length(ctx$d_mids)) stop("privacy allowance has been exhausted", call. = FALSE)
    ctx$submitting <- TRUE
    on.exit(ctx$submitting <- FALSE)
    allowance <- ctx$d_mids[[1L]]
    if (!check(measurement, ctx$d_in, allowance)) stop("query exceeds the next allowance", call. = FALSE)
    if (allowance$kind == "approx_dp" && record_certificate)
        measurement <- .context_certificate(measurement, allowance)
    # Reserve before private execution. The guard ends before host postprocessing.
    ctx$d_mids <- ctx$d_mids[-1L]
    ctx$d_mids_consumed <- c(ctx$d_mids_consumed, list(allowance))
    .queryable_eval(ctx$queryable, measurement)
}

current_privacy_loss <- function(x) {
    if (!inherits(x, "opendp_context")) stop("expected a context")
    if (isTRUE(x$is_filter)) privacy_loss(x$queryable, x$d_in) else x$d_mids_consumed
}
remaining_privacy_loss <- function(x) {
    if (!inherits(x, "opendp_context")) stop("expected a context")
    if (isTRUE(x$unbounded)) stop("the privacy loss is unbounded", call. = FALSE)
    if (isTRUE(x$is_filter)) {
        realized <- privacy_loss(x$queryable, x$d_in)
        spent <- if (x$d_out$kind == "approx_dp") approx_dp(realized) else approx_zcdp(realized)
        remaining <- vapply(seq_along(spent), function(i) {
            if (!is.finite(spent[i]) || spent[i] >= x$d_out$parameters[i]) return(0)
            if (spent[i] == 0) return(x$d_out$parameters[i])
            .context_down(x$d_out$parameters[i] - spent[i])
        }, numeric(1))
        return(do.call(privacy_budget, setNames(list(remaining), x$d_out$kind)))
    }
    x$d_mids
}
