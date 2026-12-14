# Parameter search mirrors OpenDP's passing-side bisection and band search.
# Only public predicates may be used; this never invokes a measurement.
.search_flag <- function(predicate, value) {
    result <- predicate(value)
    if (!is.logical(result) || length(result) != 1L || is.na(result))
        stop("predicate must return one non-missing Boolean", call. = FALSE)
    result
}
.search_bisect <- function(test, bounds, integer) {
    lo <- min(bounds)
    hi <- max(bounds)
    left <- test(lo)
    right <- test(hi)
    if (left == right) stop("decision boundary is outside the bounds", call. = FALSE)
    repeat {
        mid <- if (lo < 0 && hi >= 0) lo / 2 + hi / 2 else lo + (hi - lo) / 2
        if (integer) mid <- floor(mid)
        if (mid == lo || mid == hi) break
        if (test(mid) == right) hi <- mid else lo <- mid
    }
    list(value = if (right) hi else lo, sign = if (right) 1L else -1L)
}
.search_band <- function(test, center, at_center, direction, integer) {
    limit <- if (integer) .Machine$integer.max else .Machine$double.xmax
    offsets <- if (integer) 16^(0:7) else c(.5, 2^((0:31)^2))
    points <- unique(pmax(-limit, pmin(limit, c(center + direction * offsets, direction * limit))))
    previous <- center
    for (candidate in points) {
        if (candidate == previous) next
        if (test(candidate) != at_center) return(c(previous, candidate))
        previous <- candidate
    }
    NULL
}

binary_search <- function(predicate, bounds = NULL, .T = NULL, return_sign = FALSE) {
    if (!is.function(predicate)) stop("expected a predicate", call. = FALSE)
    if (is.null(bounds)) bounds <- list(NULL, NULL)
    if (length(bounds) != 2L) stop("expected two optional bounds", call. = FALSE)
    present <- Filter(Negate(is.null), as.list(bounds))
    if (is.null(.T)) .T <- if (length(present) && all(vapply(present, is.integer, logical(1)))) "int" else "float"
    .T <- match.arg(.T, c("float", "int"))
    integer <- .T == "int"
    limit <- if (integer) .Machine$integer.max else .Machine$double.xmax
    for (bound in present)
        if (!is.numeric(bound) || length(bound) != 1L || !is.finite(bound) ||
            abs(bound) > limit || (integer && bound != trunc(bound)))
            stop("invalid search bound", call. = FALSE)
    test <- function(x) .search_flag(predicate, if (integer) as.integer(x) else as.double(x))
    if (length(present) == 2L) {
        bracket <- unlist(present, use.names = FALSE)
    } else if (length(present) == 1L) {
        center <- present[[1L]]
        bracket <- .search_band(test, center, test(center),
                                if (is.null(bounds[[2L]])) 1L else -1L, integer)
    } else {
        # Like upstream, locate the edge of a constructor's valid region
        # if automatic search begins at an invalid parameter.
        probe <- function(x) tryCatch(list(value = test(x)), error = function(e) list(error = e))
        at_zero <- probe(0)
        if (is.null(at_zero$error)) {
            bracket <- tryCatch(.search_band(test, 0, at_zero$value, 1L, integer),
                                error = function(e) e)
            if (is.null(bracket))
                bracket <- .search_band(test, 0, at_zero$value, -1L, integer)
        } else bracket <- at_zero$error
        if (inherits(bracket, "error")) {
            valid <- function(x) is.null(probe(x)$error)
            at_center <- valid(0)
            edge <- .search_band(valid, 0, at_center, 1L, integer)
            if (is.null(edge)) edge <- .search_band(valid, 0, at_center, -1L, integer)
            if (is.null(edge)) stop(bracket)
            entry <- .search_bisect(valid, edge, integer)
            bracket <- .search_band(test, entry$value, test(entry$value), entry$sign, integer)
        }
    }
    if (is.null(bracket)) stop("unable to bracket the decision boundary", call. = FALSE)
    result <- .search_bisect(test, bracket, integer)
    value <- if (integer) as.integer(result$value) else result$value
    if (.flag(return_sign)) c(value, result$sign) else value
}
binary_search_param <- function(make_chain, d_in, d_out, bounds = NULL, .T = NULL)
    binary_search(function(param) check(make_chain(param), d_in, d_out), bounds, .T)
binary_search_chain <- function(make_chain, d_in, d_out, bounds = NULL, .T = NULL)
    make_chain(binary_search_param(make_chain, d_in, d_out, bounds, .T))
