# Public-parameter search, following OpenDP's range-aware passing-side bisection.
.search_flag <- function(predicate, value) {
    result <- predicate(value)
    if (!is.logical(result) || length(result) != 1L || is.na(result))
        stop("predicate must return one non-missing Boolean", call. = FALSE)
    result
}

.search_midpoint <- function(a, b, integer) {
    if (integer) return(floor((as.double(a) + b) / 2))
    # Store binary64 ranks in two exact 32-bit limbs. Both signed zeros
    # have the same rank; bisecting ranks takes at most 64 steps.
    base <- 2^32
    sign <- 2^31
    reflect <- function(hi, lo) c(sign - hi - (lo > 0), (-lo) %% base)
    rank <- function(x) {
        bytes <- as.integer(writeBin(as.double(x), raw(), size = 8L, endian = "big"))
        powers <- 256^(3:0)
        hi <- sum(bytes[1:4] * powers)
        lo <- sum(bytes[5:8] * powers)
        if (hi >= sign) reflect(hi - sign, lo) else c(sign + hi, lo)
    }
    total <- rank(a) + rank(b)
    hi <- total[1L] + floor(total[2L] / base)
    mid <- c(floor(hi / 2), (hi %% 2) * sign + floor((total[2L] %% base) / 2))
    words <- if (mid[1L] < sign) reflect(mid[1L], mid[2L]) + c(sign, 0) else mid - c(sign, 0)
    bytes <- as.raw(floor(rep(words, each = 4L) / 256^(3:0)) %% 256)
    readBin(bytes, "double", 1L, size = 8L, endian = "big")
}

.search_bracket <- function(anchor, at_anchor, opposite) {
    if (at_anchor) c(anchor, opposite) else c(opposite, anchor)  # passing, failing
}
.search_bisect <- function(test, bracket, integer) {
    passing <- bracket[1L]
    failing <- bracket[2L]
    repeat {
        mid <- .search_midpoint(passing, failing, integer)
        if (mid == passing || mid == failing) break
        if (test(mid)) passing <- mid else failing <- mid
    }
    list(value = passing, sign = if (passing > failing) 1L else -1L)
}
.search_overflow <- function(error) inherits(error, "opendp_overflow") ||
    startsWith(conditionMessage(error), "Overflow:")
.search_interrupted <- function(error) inherits(error, "interrupt") ||
    startsWith(conditionMessage(error), "Interrupted:")
.search_try <- function(test, value) tryCatch(list(value = test(value)), error = function(e) {
    if (.search_interrupted(e)) stop(e)
    list(error = e)
})
.search_recover <- function(test, anchor, at_anchor, unavailable, integer, recoverable = .search_overflow) {
    repeat {
        mid <- .search_midpoint(anchor, unavailable, integer)
        if (mid == anchor || mid == unavailable) return(NULL)
        result <- .search_try(test, mid)
        if (!is.null(result$error)) {
            if (!recoverable(result$error)) stop(result$error)
            unavailable <- mid
        } else if (result$value != at_anchor) return(.search_bracket(anchor, at_anchor, mid))
        else anchor <- mid
    }
}
.search_limit <- function(integer) if (integer) .Machine$integer.max else .Machine$double.xmax
.search_points <- function(center, direction, integer) {
    limit <- .search_limit(integer)
    offsets <- if (integer) 16^(0:7) else c(.5, 2^((0:31)^2))
    points <- center + direction * offsets
    unique(c(center, points[abs(points) <= limit], direction * limit))
}
.search_band <- function(test, points, at_center, integer) {
    if (length(points) < 2L) return(NULL)
    for (i in seq.int(2L, length(points))) {
        candidate <- points[i]
        previous <- points[i - 1L]
        result <- .search_try(test, candidate)
        if (!is.null(result$error)) {
            if (!.search_overflow(result$error)) stop(result$error)
            recovered <- .search_recover(test, previous, at_center, candidate, integer)
            if (is.null(recovered)) stop(result$error)
            return(recovered)
        }
        if (result$value != at_center) return(.search_bracket(previous, at_center, candidate))
    }
    NULL
}
.search_infer <- function(test, center, directions, integer) {
    bands <- lapply(directions, function(direction) .search_points(center, direction, integer))
    initial <- .search_try(test, center)
    if (is.null(initial$error)) {
        overflow <- NULL
        for (band in bands) {
            result <- tryCatch(.search_band(test, band, initial$value, integer), error = function(e) e)
            if (!inherits(result, "error")) {
                if (!is.null(result)) return(result)
            } else if (.search_overflow(result)) overflow <- result
            else stop(result)
        }
        if (!is.null(overflow)) stop(overflow)
        return(NULL)
    }
    n <- max(lengths(bands))
    if (n > 1L) for (i in seq.int(2L, n)) for (band in bands) {
        if (i > length(band)) next
        result <- .search_try(test, band[i])
        if (!is.null(result$error)) next
        bracket <- .search_recover(test, band[i], result$value, band[i - 1L], integer, function(e) TRUE)
        if (!is.null(bracket)) return(bracket)
        return(.search_band(test, band[i:length(band)], result$value, integer))
    }
    stop(initial$error)
}
.search_explicit <- function(test, lower, upper, integer) {
    left <- .search_try(test, lower)
    if (!is.null(left$error)) {
        if (!.search_overflow(left$error)) stop(left$error)
        at_upper <- test(upper)
        bracket <- .search_recover(test, upper, at_upper, lower, integer)
        if (is.null(bracket)) stop(left$error)
        return(bracket)
    }
    right <- .search_try(test, upper)
    if (!is.null(right$error)) {
        if (!.search_overflow(right$error)) stop(right$error)
        bracket <- .search_recover(test, lower, left$value, upper, integer)
        if (is.null(bracket)) stop(right$error)
        return(bracket)
    }
    if (left$value == right$value) stop("decision boundary is outside the bounds", call. = FALSE)
    .search_bracket(lower, left$value, upper)
}
.search_type <- function(predicate, present, type) {
    if (!is.null(type)) return(match.arg(type, c("float", "int")))
    if (length(present)) return(if (all(vapply(present, is.integer, logical(1)))) "int" else "float")
    probe <- function(x) is.null(.search_try(predicate, x)$error)
    if (!probe(0.0) && probe(0L)) "int" else "float"
}
.search_predicate <- function(predicate, integer) {
    if (!is.function(predicate)) stop("expected a predicate", call. = FALSE)
    function(x) .search_flag(predicate, if (integer) as.integer(x) else as.double(x))
}

binary_search <- function(predicate, bounds = NULL, .T = NULL, return_sign = FALSE) {
    if (!is.function(predicate)) stop("expected a predicate", call. = FALSE)
    if (is.null(bounds)) bounds <- list(NULL, NULL)
    if (length(bounds) != 2L) stop("expected two optional bounds", call. = FALSE)
    present <- Filter(Negate(is.null), as.list(bounds))
    integer <- .search_type(predicate, present, .T) == "int"
    for (bound in present)
        if (!is.numeric(bound) || length(bound) != 1L || !is.finite(bound) ||
            abs(bound) > .search_limit(integer) || (integer && bound != trunc(bound)))
            stop("invalid search bound", call. = FALSE)
    test <- .search_predicate(predicate, integer)
    if (length(present) == 2L) {
        endpoints <- sort(unlist(present, use.names = FALSE))
        bracket <- .search_explicit(test, endpoints[1L], endpoints[2L], integer)
    } else {
        center <- if (length(present)) present[[1L]] else 0
        directions <- if (!length(present)) c(1L, -1L) else if (is.null(bounds[[2L]])) 1L else -1L
        bracket <- .search_infer(test, center, directions, integer)
    }
    if (is.null(bracket)) stop("unable to bracket the decision boundary", call. = FALSE)
    result <- .search_bisect(test, bracket, integer)
    value <- if (integer) as.integer(result$value) else result$value
    if (.flag(return_sign)) c(value, result$sign) else value
}
exponential_bounds_search <- function(predicate, .T = NULL) {
    if (!is.function(predicate)) stop("expected a predicate", call. = FALSE)
    integer <- .search_type(predicate, list(), .T) == "int"
    bracket <- .search_infer(.search_predicate(predicate, integer), 0, c(1L, -1L), integer)
    if (is.null(bracket)) return(NULL)
    bracket <- sort(bracket)
    if (integer) as.integer(bracket) else as.double(bracket)
}

binary_search_param <- function(make_chain, d_in, d_out, bounds = NULL, .T = NULL)
    binary_search(function(param) check(make_chain(param), d_in, d_out), bounds, .T)
binary_search_chain <- function(make_chain, d_in, d_out, bounds = NULL, .T = NULL)
    make_chain(binary_search_param(make_chain, d_in, d_out, bounds, .T))
