.fit_encode <- function(tag, value) .encode(odp_tags[[tag]], value)

.moment_batch_value <- function(n, fields, roles, numeric, keys, factors=integer()) {
    roles <- .fit_encode("natList", roles)
    if (length(factors)) roles <- .fit_pair(roles, .fit_encode("natList", factors))
    schema <- .fit_pair(.fit_encode("natList", fields), roles)
    .call("value_moment_batch",.word(n),schema,.fit_encode("f64Array",numeric),.odp("encode_bytes",keys))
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

# A moment table space with a bounds distance: `bounds` the per-field L2
# radii, `nonnegative` flags, `max_rows` the row cap (the row count when
# `fixed`), `roles` the key column roles and `invariants` public facts.
.moment_table_space <- function(bounds, nonnegative, max_rows, fixed = FALSE, roles = integer(),
                                invariants = list()) {
    declared <- .call("encode_words", .moment_invariant_words(invariants), FALSE, FALSE)
    handle <- .odp("domain_moment_table", .fit_encode("natList", rep(1, length(bounds))),
                   .fit_encode("f64Array", as.numeric(bounds)), .fit_encode("natList", as.integer(nonnegative)),
                   .word(max_rows), .flag(fixed), .fit_encode("natList", roles), declared)
    if (is.null(handle)) stop("inconsistent moment table fields, roles or invariants")
    make_space(.domain(handle), .metric("MOMENT_BOUNDS"))
}

.fit_pair <- function(left, right) .call("value_pair", left, right)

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
