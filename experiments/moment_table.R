# Stage 1 host round trip for the moment table (MOMENT_MODEL_DESIGN.md, "Carrier").
# Run after scripts/build-r.sh with: R_LIBS=build/r-library Rscript experiments/moment_table.R
library(opendplean)
ns <- asNamespace("opendplean")
for (f in c(".call", ".trans", ".fit_terms", ".lm_with_domain", ".moment_batch_space", ".moment_table_space",
            ".moment_table_rows"))
    assign(f, get(f, ns))

checks <- 0L; failures <- character()
expect <- function(name, ok) {
    checks <<- checks + 1L
    if (!isTRUE(ok)) failures <<- c(failures, name)
}
fails <- function(expr) inherits(tryCatch({ force(expr); NULL }, error = identity), "error")
per_group <- function(k, by = integer()) list(list(by = by, per_group = k))
# R cannot decode exact fit-map radii; compare the zCDP of a Gaussian at scale 1.
rho <- function(t, d) delta(map(chain(t, then_gaussian(1)), d), c(.5, 1, 2))

n <- 6L
for (fixed in c(FALSE, TRUE)) {
    domain <- moments_domain(c(x1 = 1, x2 = 1, y = 1), n, fixed = fixed)
    space <- make_space(domain, symmetric_distance())
    plan <- dp_lm_plan(y ~ x1 + x2, domain)
    tag <- .call("value_first", .call("moment_views", plan$bound))
    batch <- .moment_batch_space(space, symmetric_distance())
    old <- .trans(.call("make_fit_layout", batch$handle, tag, .fit_terms(list())))
    table <- .moment_table_space(space)
    new <- chain(.moment_table_rows(table), old)
    rows <- data.frame(x1 = (0:(n - 1) %% 5) / 5, x2 = -(0:(n - 1) %% 3) / 3, y = (0:(n - 1) %% 7) / 7 - .5)
    rows_list <- lapply(seq_len(n), function(i) list(rows$x1[i], rows$x2[i], rows$y[i]))
    name <- paste0("fixed=", fixed)
    expect(paste(name, "bitwise"), identical(invoke(new, rows_list), invoke(old, rows_list)))
    expect(paste(name, "n-1 agrees"), fails(invoke(new, rows_list[-1])) == fails(invoke(old, rows_list[-1])))
    expect(paste(name, "empty agrees"), fails(invoke(new, list())) == fails(invoke(old, list())))
    for (k in 1:3) expect(paste(name, "map", k), identical(rho(new, per_group(k)), rho(old, k)))
    expect(paste(name, "underivable rejected"), fails(map(new, list(list(by = integer(), num_groups = 1)))))
    expect(paste(name, "non-key column rejected"), fails(map(new, list(list(by = 0L, num_groups = 1, per_group = 1)))))
}

# Factor lane: keyed bounds and invariants.
domain <- moments_domain(c(g = NA, x = 2, y = 10), n, fixed = FALSE,
                         schema = list(g = list(levels = c("A", "B", "C"), other = "C")))
space <- make_space(domain, symmetric_distance())
plan <- dp_lm_plan(y ~ x + factor(g), domain)
tag <- .call("value_first", .call("moment_views", plan$bound))
batch <- .moment_batch_space(space, symmetric_distance(), factors = 0L)
old <- .lm_with_domain(.trans(.call("make_fit_layout", batch$handle, tag, .fit_terms(list()))), domain)
new <- .lm_with_domain(chain(.moment_table_rows(.moment_table_space(space, factors = 0L)), old), domain)
rows <- data.frame(g = c("A", "B", "C", "Z", "A", "B"), x = c(0, .25, .5, .75, 1, 0), y = 0:5)
expect("factor: column 1 is not a key column", fails(map(new, list(list(by = 1L, num_groups = 1, per_group = 1)))))
expect("factor bitwise", identical(invoke(new, rows), invoke(old, rows)))
expect("L0*Linf total", identical(rho(new, list(list(by = 0L, num_groups = 2, per_group = 3))), rho(old, 6)))
expect("exclusive flag is carried",
       identical(rho(new, list(list(by = 0L, num_groups = 2, per_group = 3, exclusive = TRUE))), rho(old, 6)))
expect("tighter of two", identical(rho(new, list(list(by = 0L, num_groups = 2, per_group = 3),
                                                  list(by = integer(), per_group = 4))), rho(old, 4)))
gated <- .lm_with_domain(chain(.moment_table_rows(.moment_table_space(space, factors = 0L,
    invariants = list(list(by = 0L, lengths = list(list(0, 2), list(1, 2), list(2, 2)))))), old), domain)
expect("lengths: member", !fails(invoke(gated, rows)))
expect("lengths: non-member", fails(invoke(gated, rows[-1, ])))
limited <- function(n) .lm_with_domain(chain(.moment_table_rows(.moment_table_space(space, factors = 0L,
    invariants = list(list(by = 0L, max_length = n)))), old), domain)
expect("max_length: member", !fails(invoke(limited(2), rows)))
expect("max_length: non-member", fails(invoke(limited(1), rows)))
expect("key range on a factor lane refused",
       fails(.moment_table_space(space, factors = 0L, invariants = list(list(by = 0L, key_range = 3)))))

# A signed key word on an equality lane survives the length table.
signed <- .moment_table_space(make_space(moments_domain(c(y = 1), 4, fixed = FALSE), symmetric_distance()),
    roles = 0L, invariants = list(list(by = 0L, lengths = list(list(-3, 2)))))
expect("negative equality key accepted", inherits(signed, "odp_space"))

cat(checks, "checks,", length(failures), "failures\n")
for (f in failures) cat("FAILED:", f, "\n")
if (length(failures)) quit(status = 1)
