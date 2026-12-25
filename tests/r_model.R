library(opendplean)
# Port of the fitting assertions of tests/r_api.R and tests/r_parity.R onto the
# one-model R API (r/R/model.R). References are closed forms, base-R lm()/solve()
# and the old tests' literals; never the old dp_lm stack. Map:
# r_model.map.md beside this file.
# Run: cd <repo> && R_LIBS=build/r-library Rscript r_model.R
.checks <- 0L
check <- function(label, ok) {
    .checks <<- .checks + 1L
    if (!isTRUE(ok)) stop("check failed: ", label, call. = FALSE)
    invisible(TRUE)
}
close <- function(a, b, tol = 1e-10) {
    a <- as.numeric(unlist(a)); b <- as.numeric(unlist(b))
    length(a) == length(b) && all(is.finite(a)) && max(abs(a - b), 0) <= tol
}
raises <- function(expr) inherits(tryCatch({ force(expr); NULL }, error = identity), "error")
ROW <- list(list(per_group = 1))
exact <- function(model, rows, equations = NULL) {
    fit <- model_fit(model, rows, ROW, scale = 0)
    if (is.null(equations)) fit else fit_refit(fit, equations)
}
coefs <- function(s) c(s$intercept, unname(s$coefficients))
delta_at <- function(m, d, probes) delta(map(m, d), probes)
# The plan's released vector on rows, packed as the model packs them.
plan_out <- function(model, data) {
    ns <- asNamespace("opendplean")
    ns$.decode(ns$.call("dyn_invoke", model_plan(model)$handle, ns$.model_pack(model, data)))
}

# P1. Weight union (r_parity.R 7-97): per-equation weights in one release.
section_weights <- function() {
    rows <- data.frame(x=c(-2,-1,1,2), y=c(1,-1,2,5), w=c(1,2,4,1), v=c(4,1,2,3))
    columns <- c(x=2,y=5,w=4,v=4)
    eqs <- list(w="y ~ x", v=list("y ~ x", list(weight="v")),
                plain=list("y ~ x", list(weight=NULL, response_gram=TRUE)))
    m <- dp_model(eqs, columns=columns, max_rows=4, fixed=TRUE, nonnegative=c("w","v"), weight="w")
    fit <- exact(m, rows)
    check("weight w = lm(weights=w)", close(coefs(fit$w), coef(lm(y ~ x, rows, weights=w)), 1e-12))
    check("weight v = lm(weights=v)", close(coefs(fit$v), coef(lm(y ~ x, rows, weights=v)), 1e-12))
    check("unweighted = lm", close(coefs(fit$plain), coef(lm(y ~ x, rows)), 1e-12))
    dup <- dp_model(c(rev(eqs), list(again="y ~ x")), columns=columns, max_rows=4, fixed=TRUE,
                    nonnegative=c("w","v"), weight="w")
    check("reordered + duplicated equations: same released vector",
          identical(invoke(model_plan(dup), rows), invoke(model_plan(m), rows)))
    dfit <- exact(dup, rows)
    check("reordered + duplicated equations: same states",
          all(vapply(names(eqs), function(n) identical(dfit[[n]]$states, fit[[n]]$states), TRUE)) &&
          identical(dfit$again$states, fit$w$states))
    probes <- c(0, 1, 2)
    for (d in 0:2) {
        b <- list(list(per_group = d))
        check(sprintf("duplicated equations: same privacy map (d=%d)", d),
              identical(delta(map(model_measurement(m, 100), b), probes),
                        delta(map(model_measurement(dup, 100), b), probes)))
    }
    rev_fit <- fit_refit(fit, list(r=list("x ~ y", list(weight=NULL))))$r
    check("refit x ~ y = lm(x ~ y)", close(coefs(rev_fit), coef(lm(x ~ y, rows)), 1e-12))
    short <- dp_model("y ~ x", columns=columns, max_rows=4, fixed=TRUE, nonnegative=c("w","v"))
    check("refit x ~ y from a y ~ x release fails",
          !fit_refit(exact(short, rows), list(r="x ~ y"))$r$ok)
    check("refit y ~ x (weight w) = its fit in the joint release",
          identical(fit_refit(fit, list(a="y ~ x"))$a$states, fit$w$states))
    # Ridge and penalty matrix refits against the closed form.
    X <- cbind(1, rows$x)
    A <- crossprod(X, X * rows$w); b <- crossprod(X, rows$y * rows$w)
    ridge <- as.vector(solve(A + diag(c(0, 1)), b))
    path <- fit_refit(fit, list(a0="y ~ x", a1=list("y ~ x", list(penalty=list(ridge=1))),
                                a2=list("y ~ x", list(penalty=list(ridge=1))),
                                pm=list("y ~ x", list(penalty=list(matrix=list(list(1)))))))
    check("alpha path (0, 1, 1): first = WLS", identical(path$a0$states, fit$w$states))
    check("ridge 1 = solve(A + diag(0,1), b)", close(coefs(path$a1), ridge, 1e-12))
    check("repeated alpha gives the same state", identical(path$a1$states, path$a2$states))
    check("penalty matrix [[1]] = ridge 1", close(coefs(path$pm), ridge, 1e-12))
    check("refit of an equation absent from the narrow release fails alone",
          { r <- fit_refit(exact(short, rows), list(v=list("y ~ x", list(weight="v")), a="y ~ x"))
            !r$v$ok && r$a$ok })
    # Zero weights: both weighted equations fail, the draw stays readable.
    bare <- dp_model(list(line="y ~ x", mean="y ~ 1"), columns=columns, max_rows=4, fixed=TRUE,
                     nonnegative=c("w","v"), weight="w")
    zero <- transform(rows, w=0)
    zfit <- exact(bare, zero)
    check("zero weights: line and mean both fail", !zfit$line$ok && !zfit$mean$ok)
    check("zero weights: the release is kept and reads mass 0",
          release_read(attr(zfit, "release"), "line")[["value"]] == 0)
    check("zero weights: the kept release refits (y ~ x, weight w) without error, failing alone",
          !fit_refit(zfit, list(p="y ~ x"))$p$ok)
    for (penalty in list(NULL, list(matrix=list(list(1))))) {
        single <- dp_model(list(s=list("y ~ x", list(penalty=penalty))), columns=columns, max_rows=4,
                           fixed=TRUE, nonnegative=c("w","v"), weight="w")
        check("zero weights: a single strict equation reports failure, not an error",
              !exact(single, zero)$s$ok)
    }
}

# P2. Extreme external draws (r_parity.R 99-118).
section_extreme <- function() {
    for (grouped in c(FALSE, TRUE)) {
        keys <- if (grouped) list(id="equality") else list()
        ridge <- list("y ~ 0 + x", list(penalty=list(ridge=1)))
        m <- dp_model(list(e=ridge), columns=c(x=1,y=2), max_rows=1, keys=keys)
        check(sprintf("y ~ 0 + x on one row releases (Σx², Σxy) = (1, 2) (grouped=%s)", grouped),
              identical(plan_out(m, data.frame(x=1, y=2, id=0)), c(1, 2)))
        eqs <- list(a1=ridge, a0="y ~ 0 + x", b1=ridge)
        f <- release_fit(model_release(m, c(1e-100, 1e250), 0), eqs)
        check("draw (1e-100, 1e250): ridge 1 slope is exactly 1e250", identical(unname(f$a1$coefficients), 1e250))
        check("draw (1e-100, 1e250): alpha 0 has no state", !f$a0$ok)
        check("draw (1e-100, 1e250): repeated alpha 1 gives the same state", identical(f$a1$states, f$b1$states))
        for (bad in c(NaN, Inf)) {
            g <- release_fit(model_release(m, c(bad, 1e250), 0), eqs)
            check(sprintf("nonfinite statistic %s: no state at any alpha", bad), !g$a1$ok && !g$a0$ok)
        }
    }
}

# Packing clamps each numeric column to its bound; membership still checks the bounds.
section_clamp <- function() {
    m <- dp_model(list(m="y ~ x"), columns=c(x=4, y=16), max_rows=4)
    f <- attr(exact(m, data.frame(x=c(5, -9), y=c(-20, 3))), "release")
    check("out-of-bound values are clamped when packing: Σx = 4 - 4 = 0", release_read(f, "m", "x")[["value"]] == 0)
    check("clamped Σy = -16 + 3 = -13", release_read(f, "m", "y")[["value"]] == -13)
    check("a NaN is refused, not clamped", raises(exact(m, data.frame(x=NaN, y=1))))
    check("an infinity is refused, not clamped", raises(exact(m, data.frame(x=Inf, y=1))))
    check("membership still rejects out-of-bound rows", !member(space_domain(m$space), list(list(5, 1))))
    check("membership accepts in-bound rows", member(space_domain(m$space), list(list(4, 1))))
    p <- dp_model(list(m="y ~ x"), columns=c(x=4, y=16), max_rows=2, nonnegative="x")
    g <- attr(exact(p, data.frame(x=c(-3, 7), y=c(1, 1))), "release")
    check("a nonnegative column clamps to [0, bound]", release_read(g, "m", "x")[["value"]] == 4)
}

# Response clips, statistic reads, recursive forecasts, preview and messages.
section_improvements <- function() {
    x <- c(-2, -1, 0, 1, 2, 3)
    d <- data.frame(x = x, y = 3 + 2 * x + (-1)^(0:5) * 4, z = -1 - x + (0:5) %% 3)
    cols <- c(x = 3, y = 20, z = 10)
    cc <- c(1, -2); ss <- c(2, 3)
    m <- dp_model(list(m = list("y + z ~ x", list(response_clip = list(radius = 1.5, center = cc, scale = ss)))),
                  columns = cols, max_rows = 6)
    s <- exact(m, d)$m$states[[1L]]
    U <- sweep(sweep(cbind(d$y, d$z), 2, cc), 2, ss, "/")
    norms <- sqrt(rowSums(U^2))
    U <- U * ifelse(norms > 1.5, 1.5 / norms, 1)
    beta <- qr.solve(cbind(1, x), U)
    check("R response clip: intercepts c + s·a", close(s$intercept, cc + ss * beta[1, ], 1e-9))
    check("R response clip: slopes s·b", close(vapply(s$coefficients, `[[`, 0, 1), ss * beta[2, ], 1e-9))

    r <- model_fit(dp_model(list(m = list("y ~ x", list(response_gram = TRUE))), columns = cols, max_rows = 6),
                   d, ROW, scale = 1)
    rel <- attr(r, "release")
    j <- release_read_joint(rel, "m", list("x", c("x", "y"), "x"))
    v <- vapply(list("x", c("x", "y"), "x"), function(p) release_read(rel, "m", p)[["variance"]], 0)
    check("R joint read: variances on the diagonal", close(diag(j$covariance), v, 0))
    check("R joint read: a statistic read twice", j$covariance[1, 3] == j$covariance[1, 1])
    g <- data.frame(d, id = (0:5) %% 2)
    w <- dp_model(list(w = "y ~ x + absorb(id)"), columns = cols, keys = list(id = "equality"), max_rows = 6)
    got <- release_read(attr(exact(w, g), "release"), "w", by = "id", left = "x", right = "y")[["value"]]
    want <- sum(vapply(0:1, function(k) sum(g$x[g$id == k]) * sum(g$y[g$id == k]) / sum(g$id == k), 0))
    check("R per-group read Σ_g (Σx)(Σy)/n_g", abs(got - want) < 1e-12)

    groups <- list(list(c(0, 1), c(1, 2), c(2, 4), c(4, 8)), list(c(0, 3), c(2, 5), c(3, 6), c(3, 9), c(4, 7), c(5, 0)),
                   list(c(0, -1), c(1, 0), c(2, 3), c(3, 2)))
    rows <- do.call(rbind, lapply(seq_along(groups), function(p)
        do.call(rbind, lapply(groups[[p]], function(ty) data.frame(id = p - 1, slot = ty[[1L]], y = ty[[2L]])))))
    ar <- dp_model(list(ar1 = "y ~ lag(y,1)"), columns = c(y = 9), keys = list(id = "equality", slot = "index"),
                   max_rows = 24, invariants = list(list(by = "slot", key_range = 6), list(by = "id", max_length = 6)),
                   series = list("id", "slot"), response_gram = TRUE)
    fit <- exact(ar, rows)
    future <- data.frame(id = 9, slot = 0:3, y = c(1, 0, 0, 0))
    one <- 32/15 - .15; two <- 32/15 - .15 * one; three <- 32/15 - .15 * two
    check("R recursive forecast, three steps",
          close(fit_predict(fit, "ar1", future, forecast = 2:4)[2:4], c(one, two, three), 1e-14))

    pm <- dp_model(list(m = list("y ~ x", list(response_gram = TRUE))), columns = cols, max_rows = 6)
    p <- model_preview(pm, scale = 1)
    check("R preview: the sd of Σx·y is the read's noise sd",
          abs(p$statistics$m[["the sum of x·y"]] - sqrt(release_read(rel, "m", "x", "y")[["variance"]])) < 1e-9)
    calibrated <- model_preview(pm, bounds = ROW, privacy_loss = loss_of(rho = .5))
    fitted <- model_fit(pm, d, ROW, privacy_loss = loss_of(rho = .5))
    check("R preview: the calibrated scale is the one fit uses", calibrated$scale == attr(fitted, "release")$scale)
    huge <- dp_model(list(s = "y ~ x:x"), columns = c(x = 2^600, y = 1), max_rows = 2)
    why <- tryCatch({ model_plan(huge); "" }, error = conditionMessage)
    check("R refusal names the product and the reason", grepl("x·x", why, fixed = TRUE) && grepl("too large", why))
}

# P3. Instrumental variables (r_api.R 260-360).
section_iv <- function() {
    rows <- expand.grid(x=c(-1,1), z1=c(-1,1), z2=c(-1,1), v=c(-1,1))
    rows$d <- with(rows, x+z1+2*z2+v)
    rows$y <- with(rows, 1+2*x+3*d+2*v+2*z1-z2)
    columns <- c(x=1,z1=1,z2=1,d=5,y=21)
    data <- rows[names(columns)]
    eqs <- list(iv="y ~ x + iv(d, z1 + z2)", first="d ~ x + z1 + z2", reduced="y ~ x + z1 + z2", ols="y ~ x + d")
    model <- function(e, ...) dp_model(e, columns=columns, max_rows=16, ...)
    m <- model(eqs); one <- model(eqs["iv"]); redundant <- model(eqs[1:3])
    check("iv alone and with its first stage and reduced form: same released vector",
          identical(plan_out(one, data), plan_out(redundant, data)))
    check("iv alone and with redundant equations: same privacy map",
          identical(delta(map(model_measurement(one, 1), ROW), c(0,1,2)),
                    delta(map(model_measurement(redundant, 1), ROW), c(0,1,2))))
    fit <- exact(m, data)
    check("iv(d, z1 + z2) = (1, 2, 3)", close(coefs(fit$iv), c(1,2,3), 2e-12))
    check("ols y ~ x + d = (1, 5/3, 10/3)", close(coefs(fit$ols), c(1,5/3,10/3), 2e-12))
    check("iv alone = iv in the joint model", close(coefs(exact(one, data)$iv), coefs(fit$iv), 2e-12))
    check("a fit is the refit of its own release", identical(fit_refit(fit, eqs)$iv$states, fit$iv$states))
    g <- fit_refit(fit, list(a="y ~ x + iv(d, z1)", b="y ~ 0 + x + iv(d, z1 + z2)", c="y ~ 0 + iv(d, z1 + z2)"))
    check("one instrument: (1, 0, 5)", close(coefs(g$a), c(1,0,5), 2e-12))
    check("no intercept: (2, 3), intercept 0", close(coefs(g$b), c(0,2,3), 2e-12))
    check("0 + iv: one coefficient", length(g$c$coefficients) == 1L)
    # A noisy release: the state is 2SLS on the released sums.
    noisy <- model_fit(m, data, ROW, scale=.25)
    rd <- function(...) release_read(attr(noisy, "release"), "iv", ...)[["value"]]
    basis <- list(character(), "x", "z1", "z2")
    A <- outer(1:4, 1:4, Vectorize(function(i, j) rd(c(basis[[i]], basis[[j]]))))
    h <- vapply(basis, function(a) rd(c(a, "d")), 0)
    q <- vapply(basis, function(a) rd(c(a, "y")), 0)
    B <- cbind(A[, 1:2], h)
    expected <- solve(crossprod(B, solve(A, B)), crossprod(B, solve(A, q)))
    check("noisy iv = 2SLS on the released sums", close(coefs(noisy$iv), expected, 2e-12))
    # Collinear instruments: the iv fails alone.
    collinear <- data
    collinear$z2 <- collinear$z1
    collinear$d <- with(rows, x+3*z1+v)
    collinear$y <- with(rows, 1+2*x+3*(x+3*z1+v)+2*v+z1)
    check("collinear instruments: iv alone has no state", !exact(one, collinear)$iv$ok)
    failed <- exact(m, collinear)
    check("collinear instruments: iv fails, the other equations fit",
          !failed$iv$ok && all(vapply(failed[-1L], `[[`, TRUE, "ok")))
    unidentified <- data
    unidentified$d <- unidentified$x
    unidentified$y <- 1 + 2*unidentified$x
    check("unidentified endogenous column: no state", !exact(one, unidentified)$iv$ok)
    # Formulas the old planner refused: errors here are syntax/name errors
    # only, and a combination the solve cannot identify gives no state.
    check("two iv terms: refused", raises(model_plan(model("y ~ iv(d, z1) + iv(d, z2)"))))
    check("iv(d, missing): unknown column refused", raises(model_plan(model("y ~ iv(d, missing)"))))
    check("iv(d, z1 + z1): no state", !exact(model("y ~ iv(d, z1 + z1)"), data)$y$ok)
    check("z1 + iv(d, z1) (instrument also a term): no state", !exact(model("y ~ z1 + iv(d, z1)"), data)$y$ok)
    check("iv with a signed weight column: no state",
          !exact(model(list(iv=list(eqs$iv, list(weight="x")))), data)$iv$ok)
    penalized <- exact(model(list(iv=list(eqs$iv, list(penalty=list(ridge=1))))), data)$iv
    check("iv with ridge 1 fits (new: penalties compose with instruments) and shrinks",
          penalized$ok && !close(coefs(penalized), c(1,2,3), 1e-6))
    # Structural residual cross product from the release (response Gram).
    gm <- model(eqs, response_gram=TRUE)
    gfit <- exact(gm, data)
    rg <- function(...) release_read(attr(gfit, "release"), "iv", ...)[["value"]]
    b <- coefs(gfit$iv)
    Xn <- list(character(), "x", "d")
    XX <- outer(1:3, 1:3, Vectorize(function(i, j) rg(c(Xn[[i]], Xn[[j]]))))
    Xy <- vapply(Xn, function(a) rg(c(a, "y")), 0)
    rss <- rg("y", "y") - 2 * sum(b * Xy) + drop(t(b) %*% XX %*% b)
    check("iv structural residual cross product from the release = 144", close(rss, 144, 1e-9))
    check("... = Σ (y - Xb)² on the rows", close(rss, sum((data$y - cbind(1, data$x, data$d) %*% b)^2), 1e-9))
    ols <- coefs(gfit$ols)
    rss_ols <- rg("y", "y") - 2 * sum(ols * Xy) + drop(t(ols) %*% XX %*% ols)
    check("ols residual cross product from the release = Σ (y - Xb)²",
          close(rss_ols, sum((data$y - cbind(1, data$x, data$d) %*% ols)^2), 1e-9))
    # Calibrated private fits.
    private <- model_fit(m, data, ROW, privacy_loss=loss_of(rho=1e12))
    check("calibrated fit: equation names", identical(names(private), names(eqs)))
    check("calibrated fit: predictions for every row", length(fit_predict(private, "iv", data)) == nrow(data))
    check("calibrated refit y ~ x + iv(d, z1): 3 coefficients",
          length(coefs(fit_refit(private, list(a="y ~ x + iv(d, z1)"))$a)) == 3L)
    # A factor with instruments.
    data$g <- ifelse(rows$v < 0, "A", "B")
    fm <- dp_model(list(ols="y ~ x", iv="y ~ x + factor(g) + iv(d, z1 + z2)"), columns=c(columns, g=NA),
                   max_rows=16, factors=list(g=list(levels=c("A","B"), other="B")))
    check("factor + iv: (-1, 2, 4, 3)", close(coefs(exact(fm, data)$iv), c(-1,2,4,3), 2e-12))
    check("factor + iv, calibrated at rho 1e12: within .01",
          close(coefs(model_fit(fm, data, ROW, privacy_loss=loss_of(rho=1e12))$iv), c(-1,2,4,3), .01))
}

# P4. Two equations on one release; external draws (r_api.R 226-258).
section_two_equations <- function() {
    columns <- c(x=1,z=1,w=1,y=4,u=4)
    rows <- expand.grid(x=c(-1,1), z=c(-1,1), w=c(-1,1))
    rows$y <- with(rows, x+z); rows$u <- with(rows, x+w)
    eqs <- list(first="y ~ x + z", second="u ~ x + w")
    model <- function(e) dp_model(e, columns=columns, max_rows=8)
    m <- model(eqs)
    physical <- plan_out(m, rows)
    check("reversed + duplicated equations: same released vector",
          identical(physical, plan_out(model(list(second=eqs$second, first=eqs$first, duplicate=eqs$first)), rows)))
    dense <- model(list(both="y + u ~ x + z + w"))
    dfit <- exact(dense, rows)
    check("two responses: one state, both exact", length(dfit$both$states) == 1L &&
          close(dfit$both$states[[1]]$intercept, c(0,0), 1e-12) &&
          close(dfit$both$states[[1]]$coefficients, list(c(1,1,0), c(1,0,1)), 1e-12))
    draw <- physical + seq_along(physical) / 1024
    release <- model_release(m, draw, .25)
    states <- release_fit(release)
    for (name in names(eqs)) {
        terms <- if (name == "first") c("x","z") else c("x","w")
        resp <- if (name == "first") "y" else "u"
        rd <- function(...) release_read(release, name, ...)[["value"]]
        basis <- c(list(character()), as.list(terms))
        A <- outer(1:3, 1:3, Vectorize(function(i, j) rd(c(basis[[i]], basis[[j]]))))
        b <- vapply(basis, function(a) rd(c(a, resp)), 0)
        check(sprintf("%s on an external draw = solve(released Gram, released cross products)", name),
              close(coefs(states[[name]]), solve(A, b), 1e-12))
        alone <- release_fit(release, eqs[name])[[name]]
        check(sprintf("%s refit alone from the joint draw = its joint state", name),
              identical(alone$states, states[[name]]$states))
        path <- release_fit(release, setNames(list(eqs[[name]], list(eqs[[name]], list(penalty=list(ridge=2)))),
                                              c("a0", "a2")))
        check(sprintf("%s: ridge 2 = solve(A + 2 diag(0,1,1), b)", name),
              close(coefs(path$a2), solve(A + diag(c(0,2,2)), b), 1e-12))
        same <- exact(m, rows)
        check(sprintf("%s: zero-scale fit = refit of its own release", name),
              identical(same[[name]]$states, fit_refit(same, eqs[name])[[name]]$states))
    }
    check("y ~ w is not in the release: refit fails alone", !release_fit(release, list(a="y ~ w"))$a$ok)
    fit <- model_fit(m, rows, ROW, privacy_loss=loss_of(rho=1e8))
    check("calibrated: equation names", identical(names(fit), names(eqs)))
    check("calibrated: predictions per row", length(fit_predict(fit, "first", rows)) == nrow(rows))
    check("calibrated: refit y ~ x ridge 2 has 2 coefficients",
          length(coefs(fit_refit(fit, list(a=list("y ~ x", list(penalty=list(ridge=2)))))$a)) == 2L)
}

# Least squares from released sums of one equation: solve(Gram, cross products).
released_ols <- function(release, equation, terms, response, ridge = 0) {
    rd <- function(...) release_read(release, equation, ...)[["value"]]
    basis <- c(list(character()), terms)
    k <- length(basis)
    A <- outer(seq_len(k), seq_len(k), Vectorize(function(i, j) rd(c(basis[[i]], basis[[j]]))))
    b <- vapply(basis, function(a) rd(c(a, response)), 0)
    solve(A + ridge * diag(c(0, rep(1, k - 1L)), k), b)
}

# P5. Factors and their interactions (r_api.R 362-535, without design clips).
section_factors <- function() {
    fac <- list(g=list(levels=c("A","B"),other="B"), h=list(levels=c("C","D"),other="D"))
    m <- dp_model("y ~ factor(g)*factor(h)", columns=c(g=NA,h=NA,y=10), max_rows=8, factors=fac, response_gram=TRUE)
    data <- data.frame(g=c("A","B","A","B"), h=c("C","C","D","D"), y=c(1,2,3,5))
    # Exact statistics labelled with scale 1/4, as the old test did.
    fit <- release_fit(model_release(m, plan_out(m, data), .25))
    check("factor(g)*factor(h) = (1, 1, 2, 1)", close(coefs(fit$y), c(1,1,2,1), 1e-12))
    check("2x2 saturated: predictions reproduce y", close(fit_predict(fit, "y", data), data$y, 1e-12))
    check("unknown labels predict as 'other' (B, D): 5",
          close(fit_predict(fit, "y", data.frame(g=NA, h="unknown", y=0)), 5, 1e-12))
    r <- attr(fit, "release")
    rd <- function(...) release_read(r, "y", ...)[["value"]]
    check("indicator reads by label: Σ gB y = 7, Σ hD y = 8, Σ gB hD y = 5",
          close(c(rd("factor(g)[B]","y"), rd("factor(h)[D]","y"), rd("factor(g)[B]","factor(h)[D]","y")), c(7, 8, 5), 1e-12))
    check("saturated: residual Σy² - b'X'y = 0, all from the release",
          close(rd("y","y") - sum(coefs(fit$y) * c(rd("y"), rd("factor(g)[B]","y"), rd("factor(h)[D]","y"),
                                                   rd("factor(g)[B]","factor(h)[D]","y"))), 0, 1e-10))
    check("refit of its own specification is identical", identical(fit_refit(fit, list(y="y ~ factor(g)*factor(h)"))$y$states, fit$y$states))
    triple <- expand.grid(g=c("A","B"),h=c("C","D"),k=c("E","F"), stringsAsFactors=FALSE)
    triple$y <- with(triple, 1 + 2*(g=="B") + 3*(h=="D") + 4*(k=="F") + 5*(g=="B")*(h=="D") +
                     6*(g=="B")*(k=="F") + 7*(h=="D")*(k=="F") + 8*(g=="B")*(h=="D")*(k=="F"))
    tf <- c(fac, list(k=list(levels=c("E","F"),other="F")))
    t3 <- dp_model("y ~ factor(g)*factor(h)*factor(k)", columns=c(g=NA,h=NA,k=NA,y=40), max_rows=8, factors=tf)
    check("three-way saturated factor model reproduces y", close(fit_predict(exact(t3, triple), "y", triple), triple$y, 1e-12))
    pm <- dp_model("y ~ factor(g)*factor(h)", columns=c(g=NA,h=NA,y=10), max_rows=8, factors=fac, response_gram=TRUE)
    private <- model_fit(pm, data, ROW, privacy_loss=loss_of(rho=1e12))
    check("calibrated rho 1e12: refit = fit", identical(fit_refit(private, list(y="y ~ factor(g)*factor(h)"))$y$states, private$y$states))
    check("calibrated rho 1e12: predictions within .01", close(fit_predict(private, "y", data), data$y, .01))

    # Refits of sub-models from one saturated release.
    fac2 <- list(g=list(levels=c("g0","g1"),other="g0"), h=list(levels=c("h0","h1","h2"),other="h0"))
    columns <- c(g=NA,h=NA,y=12)
    d2 <- data.frame(g=rep(c("g0","g1"),each=3), h=rep(c("h0","h1","h2"),2), y=c(1,4,6,3,12,4))
    full <- dp_model(list(full="y ~ factor(g)*factor(h)"), columns=columns, max_rows=6, factors=fac2)
    release <- model_release(full, plan_out(full, d2), .25)
    sub <- release_fit(release, list(h="y ~ factor(h)", g="y ~ factor(g)", hr=list("y ~ factor(h)", list(penalty=list(ridge=1))),
                                     add="y ~ factor(g) + factor(h)", one="y ~ 1"))
    check("y ~ factor(h) = (2, 6, 3)", close(coefs(sub$h), c(2,6,3), 1e-12))
    check("y ~ factor(h): three coefficients named intercept + two indicators", length(sub$h$terms) == 2L)
    hb <- coefs(sub$h)
    check("y ~ factor(h) predictions (2, 8, 5, 2, 8, 5) (computed from the state: fit_predict needs a model equation)",
          close(hb[1] + hb[2]*(d2$h == "h1") + hb[3]*(d2$h == "h2"), c(2,8,5,2,8,5), 1e-12))
    hm <- dp_model(list(h="y ~ factor(h)"), columns=columns, max_rows=6, factors=fac2)
    check("fit_predict of y ~ factor(h) fitted directly: (2, 8, 5, 2, 8, 5)",
          close(fit_predict(exact(hm, d2), "h", d2), c(2,8,5,2,8,5), 1e-12))
    check("y ~ factor(g) = (11/3, 8/3)", close(coefs(sub$g), c(11/3, 8/3), 1e-12))
    check("y ~ factor(h), ridge 1 = (3.8, 2.8, .8)", close(coefs(sub$hr), c(3.8, 2.8, .8), 1e-12))
    check("additive = (2 - 4/3, 8/3, 6, 3)", close(coefs(sub$add), c(2-4/3, 8/3, 6, 3), 1e-12))
    check("y ~ 1 = 5", close(coefs(sub$one), 5, 1e-12))
    enriched <- dp_model(list(full="y ~ factor(g)*factor(h)", h="y ~ factor(h)"), columns=columns, max_rows=6, factors=fac2)
    check("saturated + sub-model: the same released statistics (as a multiset; column order may differ)",
          identical(sort(plan_out(enriched, d2)), sort(plan_out(full, d2))))
    check("saturated + sub-model: same privacy map",
          identical(delta(map(model_measurement(enriched, 1), ROW), c(0,1,2)),
                    delta(map(model_measurement(full, 1), ROW), c(0,1,2))))
    ext <- c(x=2, columns)
    check("y ~ x + x:factor(g) + x:factor(h) compiles",
          !raises(model_plan(dp_model("y ~ x + x:factor(g) + x:factor(h)", columns=ext, max_rows=6, factors=fac2))))
    check("y ~ 0 + x + x:factor(g) compiles",
          !raises(model_plan(dp_model("y ~ 0 + x + x:factor(g)", columns=ext, max_rows=6, factors=fac2))))
    check("two equations y ~ 0 + x:factor(g), y ~ 0 + x:factor(h) compile",
          !raises(model_plan(dp_model(list(g="y ~ 0 + x:factor(g)", h="y ~ 0 + x:factor(h)"), columns=ext, max_rows=6, factors=fac2))))

    # Two factor equations on one release (u = 2y + 1).
    jc <- c(columns, u=25)
    d2$u <- 2 * d2$y + 1
    models <- list(a="y ~ factor(g)", b="u ~ factor(h)")
    joint <- dp_model(models, columns=jc, max_rows=6, factors=fac2)
    physical <- plan_out(joint, d2)
    reorder <- dp_model(list(b=models$b, a=models$a, c=models$a), columns=jc, max_rows=6, factors=fac2)
    check("reordered factor equations: same released statistics (multiset)", identical(sort(plan_out(reorder, d2)), sort(physical)))
    check("reordered factor equations: same privacy map",
          identical(delta(map(model_measurement(reorder, 1), ROW), c(0,1,2)),
                    delta(map(model_measurement(joint, 1), ROW), c(0,1,2))))
    clean <- exact(joint, d2)
    check("exact joint factor fit = refit of its release", identical(fit_refit(clean, models)$a$states, clean$a$states))
    check("exact y ~ factor(g) = (11/3, 8/3)", close(coefs(clean$a), c(11/3, 8/3), 1e-12))
    check("exact u ~ factor(h) = 2 (2, 6, 3) + (1, 0, 0)", close(coefs(clean$b), c(5, 12, 6), 1e-12))
    noisy <- model_release(joint, physical + seq_along(physical) / 1024, .25)
    states <- release_fit(noisy)
    for (name in names(models)) {
        one <- release_fit(noisy, models[name])[[name]]
        check(sprintf("noisy %s refit alone = joint state", name), identical(one$states, states[[name]]$states))
    }
    check("y ~ factor(h) is not in the joint release: refit fails alone",
          !release_fit(noisy, list(c="y ~ factor(h)"))$c$ok)

    # Factor + instruments with a response Gram.
    ivc <- c(g=NA,h=NA,z=2,d=3,y=12,u=25)
    ivd <- data.frame(g=d2$g, h=d2$h, z=c(0,1,2,2,0,1))
    ivd$d <- ivd$z + (ivd$g == "g1")
    ivd$y <- 1 + 2*(ivd$g == "g1") + 3*ivd$d
    ivd$u <- 2*ivd$y + 1
    ivm <- dp_model(list(iv="y ~ factor(g) + iv(d, z)", ols="u ~ factor(h)"), columns=ivc, max_rows=6,
                    factors=fac2, response_gram=TRUE)
    ivf <- exact(ivm, ivd)
    check("factor(g) + iv(d, z) = (1, 2, 3)", close(coefs(ivf$iv), c(1,2,3), 1e-12))
    b <- coefs(ivf$iv)
    rg <- function(...) release_read(attr(ivf, "release"), "iv", ...)[["value"]]
    gB <- as.numeric(ivd$g == "g1")
    X <- cbind(1, gB, ivd$d)
    check("structural residual of factor + iv on the rows is 0", close(ivd$y - X %*% b, rep(0, 6), 1e-12))
    basis <- list(character(), "factor(g)[g1]", "d")
    XX <- outer(1:3, 1:3, Vectorize(function(i, j) rg(c(basis[[i]], basis[[j]]))))
    check("indicator Gram by label = crossprod of the rows", close(XX, crossprod(X), 1e-12))
    check("structural residual Σy² - 2 b'X'y + b'X'Xb = 0, all from the release",
          close(rg("y","y") - 2*sum(b * c(rg("y"), rg("factor(g)[g1]","y"), rg("d","y"))) +
                drop(t(b) %*% XX %*% b), 0, 1e-9))
}

# P6. Configured equations (r_api.R 536-566).
section_configured <- function() {
    data <- expand.grid(x=c(-1,1), z1=c(-1,1), z2=c(-1,1), z3=c(-1,1))
    data <- transform(data, d1=z1+z3+x*z1, d2=z2-z3+x*z2, g=ifelse(z3<0, "lo", "hi"))
    data <- transform(data, y=1+x+2*d1-3*d2+x*z1*z2)
    data$u <- 2*data$y + 1
    columns <- c(x=1,z1=1,z2=1,z3=1,d1=3,d2=3,y=18,u=37,g=NA)
    fac <- list(g=list(levels=c("lo","hi"), other="lo"))
    eqs <- list(base="y ~ x", adjusted=list("y ~ x + d1", list(response_gram=TRUE)),
                ridge=list("y ~ x + d1", list(penalty=list(ridge=2))), iv="y ~ x + iv(d1 + d2, z1 + z2 + z3)",
                second="u ~ x*factor(g)")
    model <- function(e, ...) dp_model(e, columns=columns, max_rows=16, factors=fac, ...)
    m <- model(eqs)
    fit <- exact(m, data)
    Q <- qr.Q(qr(model.matrix(~x+z1+z2+z3, data)))
    expected <- qr.solve(crossprod(Q, model.matrix(~x+d1+d2, data)), crossprod(Q, data$y))
    check("iv terms: x, d1, d2", identical(unlist(fit$iv$terms), c("x","d1","d2")))
    check("iv = 2SLS reference (1e-12)", close(coefs(fit$iv), expected, 1e-12))
    check("base = lm(y ~ x)", close(coefs(fit$base), coef(lm(y ~ x, data)), 1e-12))
    check("adjusted = lm(y ~ x + d1)", close(coefs(fit$adjusted), coef(lm(y ~ x + d1, data)), 1e-12))
    gl <- data$g == "hi"
    check("second = lm(u ~ x * g)", close(coefs(fit$second), coef(lm(u ~ x * gl, data)), 1e-12))
    check("the fit is the refit of its release", all(vapply(names(eqs), function(n)
        identical(fit_refit(fit, eqs[n])[[n]]$states, fit[[n]]$states), TRUE)))
    gm <- model(eqs["iv"], response_gram=TRUE)
    gfit <- exact(gm, data)
    rd <- function(...) release_read(attr(gfit, "release"), "iv", ...)[["value"]]
    b <- as.vector(expected)
    Xn <- list(character(), "x", "d1", "d2")
    XX <- outer(1:4, 1:4, Vectorize(function(i, j) rd(c(Xn[[i]], Xn[[j]]))))
    Xy <- vapply(Xn, function(a) rd(c(a, "y")), 0)
    residual <- data$y - drop(model.matrix(~x+d1+d2, data) %*% expected)
    check("iv residual sum of squares from the release (1e-10)",
          close(rd("y","y") - 2*sum(b*Xy) + drop(t(b) %*% XX %*% b), sum(residual^2), 1e-10))
    check("changed: y ~ x + d1 + d2 (response Gram) refits from the joint release = lm (the iv Gram covers it)",
          close(coefs(fit_refit(fit, list(a=list("y ~ x + d1 + d2", list(response_gram=TRUE))))$a),
                coef(lm(y ~ x + d1 + d2, data)), 1e-12))
    eqs$ridge <- list("y ~ x + d1", list(penalty=list(ridge=3)))
    reorder <- model(rev(eqs))
    check("penalty change and reordering: same released statistics (multiset)", identical(sort(plan_out(reorder, data)), sort(plan_out(m, data))))
    refit <- fit_refit(fit, rev(eqs))
    check("reordered refit: base identical", identical(refit$base$states, fit$base$states))
    check("ridge 3 differs from ridge 2", !identical(refit$ridge$states, fit$ridge$states))
    check("fewer instruments than endogenous columns: no state",
          !fit_refit(fit, list(a="y ~ iv(d1 + d2, z1)"))$a$ok)
}

# P7. The fixed tagged moment fixture shared with the Python suite (r_api.R 697-723).
section_fixture <- function() {
    rows <- data.frame(x0=c(0,1,2,0), x1=c(1,0,-1,0), y=c(1,1,2,4))
    m <- dp_model(list(scaler=list("x0 ~ x0 + x1", list(estimator="scaler")),
                       ridge=list("y ~ x0 + x1", list(penalty=list(ridge=1))),
                       pca=list("x0 ~ x0 + x1", list(estimator=list(pca=1)))),
                  columns=c(x0=6, x1=6, y=6), max_rows=4, fixed=TRUE)
    fit <- exact(m, rows)
    r <- attr(fit, "release")
    rd <- function(...) release_read(r, "ridge", ...)[["value"]]
    check("fixture sums (Σx0, Σx1, Σx0², Σx0x1, Σx1², Σy, Σx0y, Σx1y) = (3, 0, 5, -2, 2, 8, 5, -1)",
          identical(c(rd("x0"), rd("x1"), rd("x0","x0"), rd("x0","x1"), rd("x1","x1"), rd("y"), rd("x0","y"), rd("x1","y")),
                    c(3, 0, 5, -2, 2, 8, 5, -1)))
    check("scaler mean (3/4, 0)", close(fit$scaler$mean, c(3/4, 0), 5e-14))
    check("ridge intercept 73/29", close(fit$ridge$intercept, 73/29, 5e-14))
    check("ridge coefficients (-20, -23)/29", close(fit$ridge$coefficients, c(-20, -23)/29, 5e-14))
    check("PCA variance (19 + sqrt(265))/24", close(fit$pca$variances, (19 + sqrt(265))/24, 5e-14))
}

# P8. Weighted fits with two responses (r_api.R 725-837; Python section C).
section_linear_models <- function() {
    rows <- read.csv("tests/fixtures/linear_models.csv")
    columns <- c(x1=2, x2=2, y1=6, y2=3, w=1)
    m <- dp_model(list(ols="y1 + y2 ~ x1 * x2"), columns=columns, max_rows=6, nonnegative="w",
                  weight="w", response_gram=TRUE)
    fit <- exact(m, rows)
    r <- attr(fit, "release")
    rd <- function(...) release_read(r, "ols", ...)[["value"]]
    check("released weighted mass 3/4", rd() == 3/4)
    C <- matrix(c(rd("y1","y1"), rd("y1","y2"), rd("y2","y1"), rd("y2","y2")), 2)
    check("response Gram [[17/4, 11/8], [11/8, 2]] exactly", identical(C, matrix(c(17/4, 11/8, 11/8, 2), 2)))
    check("terms x1, x2, x1:x2", identical(unlist(fit$ols$terms), c("x1","x2","x1:x2")))
    check("rank 3", fit$ols$rank == 3)
    basis <- list(character(), "x1", "x2", c("x1","x2"))
    A <- outer(1:4, 1:4, Vectorize(function(i, j) rd(c(basis[[i]], basis[[j]]))))
    B <- sapply(c("y1","y2"), function(y) vapply(basis, function(a) rd(c(a, y)), 0))
    X <- cbind(1, rows$x1, rows$x2, rows$x1 * rows$x2)
    Y <- as.matrix(rows[c("y1","y2")])
    states <- list(fit$ols, fit_refit(fit, list(r=list("y1 + y2 ~ x1 * x2", list(penalty=list(ridge=1/8)))))$r)
    for (k in 1:2) {
        alpha <- c(0, 1/8)[k]
        s <- states[[k]]$states[[1]]
        check(sprintf("one state for both responses (alpha=%g)", alpha), length(states[[k]]$states) == 1L)
        H <- matrix(c(s$intercept[1], s$coefficients[[1]], s$intercept[2], s$coefficients[[2]]), 4)
        reference <- qr.solve(rbind(X * sqrt(rows$w), diag(c(0, rep(sqrt(alpha), 3)))),
                              rbind(Y * sqrt(rows$w), matrix(0, 4, 2)))
        check(sprintf("alpha=%g: = augmented least squares (2e-12)", alpha), close(H, reference, 2e-12))
        residual <- C - crossprod(B, H) - crossprod(H, B) + crossprod(H, A %*% H)
        oracle <- if (alpha == 0) diag(c(25/156, 0)) else matrix(c(11/54, 91/5400, 91/5400, 23/540), 2)
        check(sprintf("alpha=%g: residual cross products from the release = direct", alpha),
              close(residual, crossprod((Y - X %*% H) * sqrt(rows$w)), 2e-12))
        check(sprintf("alpha=%g: residual cross products = literal", alpha), close(residual, oracle, 2e-12))
        expected <- if (alpha == 0) c(449/78, 9/2) else c(5, 19/5)
        check(sprintf("alpha=%g: prediction at x1=2, x2=-1 = literal", alpha),
              close(drop(c(1, 2, -1, -2) %*% H), expected, 2e-12))
    }
    eq <- fit_refit(fit, list(e="y1 + y2 ~ x1 + x2 + x2:x1"))$e
    check("y1+y2 ~ x1 + x2 + x2:x1 = x1 * x2", close(eq$states[[1]][-1], fit$ols$states[[1]][-1], 1e-12))
    check("y1 ~ x1 - 1: one coefficient x1, intercept 0",
          { s <- fit_refit(fit, list(e="y1 ~ x1 - 1"))$e; identical(unlist(s$terms), "x1") && s$intercept == 0 })
    check("all weights 0: no state", !exact(m, transform(rows, w=0))$ols$ok)
    # One measurement: its map is the plan's then one Gaussian.
    sigma <- 1/128
    gaussian <- chain(model_plan(m), then_gaussian(sigma))
    probes <- c(0:2, 2^(20:30))
    for (d in 0:2) {
        b <- list(list(per_group = d))
        check(sprintf("measurement map = plan then Gaussian (d=%d)", d),
              identical(delta(map(model_measurement(m, sigma), b), probes), delta(map(gaussian, b), probes)))
    }
    check("zCDP 2^32 at 2 contributions is allowed at scale 1/128",
          opendplean::check(model_measurement(m, sigma), list(list(per_group=2)), privacy_budget(zCDP=c(2^32, 0))))
    noisy <- model_fit(m, rows, ROW, scale=sigma)
    nr <- attr(noisy, "release")
    check("a release read twice gives the same value", identical(release_read(nr, "ols", "y1", "y2"), release_read(nr, "ols", "y1", "y2")))
    check("noisy refit = noisy fit", identical(fit_refit(noisy, list(ols="y1 + y2 ~ x1 * x2"))$ols$states, noisy$ols$states))
    check("read: noise variance is scale² for a single column", release_read(nr, "ols", "y1", "y2")[["variance"]] == sigma^2)
    check("privacy_loss rho = 0: refused", raises(model_fit(m, rows, ROW, privacy_loss=loss_of(rho=0))))
    # Ordinary unweighted fits.
    plain <- dp_model(list(a="y1 ~ x1"), columns=columns, max_rows=6, nonnegative="w")
    check("y1 ~ x1 = lm (2e-12)", close(coefs(exact(plain, rows)$a), coef(lm(y1 ~ x1, data=rows)), 2e-12))
    public <- rows[c("x1","x2","y1")]
    big <- dp_model(list(a="y1 ~ x1 * x2"), columns=c(x1=2, x2=2, y1=6), max_rows=10000)
    check("terms x1, x2, x1:x2", identical(unlist(exact(big, public)$a$terms), c("x1","x2","x1:x2")))
    # A noisy fit of six rows may fail (a nonpositive noisy count); it says so.
    fitted <- model_fit(big, public, ROW, privacy_loss=loss_of(epsilon=1, delta=1e-6))
    check("calibrated (epsilon 1, delta 1e-6): a state or a stated failure", fitted$a$ok || !is.null(fitted$a$error))
    check("calibrated (epsilon 1, delta 1e-6): a state is finite", !fitted$a$ok || all(is.finite(coefs(fitted$a))))
    fixed <- dp_model(list(a="y1 ~ x1"), columns=columns, max_rows=6, nonnegative="w", fixed=TRUE)
    one <- model_fit(fixed, rows, ROW, privacy_loss=loss_of(rho=.5))
    check("fixed-size calibrated fit predicts one row", length(fit_predict(one, "a", data.frame(x1=1, x2=0, y1=0, y2=0, w=0))) == 1L)
}

# P9. Weighted factor rows (r_api.R 907-1043, without design clips).
section_factor_rows <- function() {
    rows <- read.csv("tests/fixtures/factor_rows.csv", stringsAsFactors=FALSE)
    levels <- c("B", "C", "A")
    fac <- list(g=list(levels=levels, reference="A", other="C"))
    columns <- c(g=NA, x=2, y=4, w=2)
    model <- function(e, ...) dp_model(e, columns=columns, max_rows=8, factors=fac, nonnegative="w", weight="w", ...)
    m <- model(list(f="y ~ x * factor(g)"))
    e <- outer(rows$g, levels, `==`) * 1
    X <- cbind(rows$x, e[, 1:2], rows$x * e[, 1:2])
    Z <- cbind(1, X)
    A <- crossprod(Z, Z * rows$w)
    B <- crossprod(Z, rows$y * rows$w)
    check("det of the weighted Gram is 64", close(det(A), 64, 3e-13 * 64))
    fit <- exact(m, rows)
    rd <- function(...) release_read(attr(fit, "release"), "f", ...)[["value"]]
    check("released weighted Σx², Σxy (numeric part of the Gram)", rd("x","x") == A[2,2] && rd("x","y") == B[2])
    expected <- list(c(1,2,-2,3,-1,-3), c(314/271,683/542,-411/271,679/542,-126/271,-91/271))
    states <- list(fit$f, fit_refit(fit, list(f=list("y ~ x * factor(g)", list(penalty=list(ridge=1)))))$f)
    for (alpha in 0:1) {
        s <- states[[alpha + 1L]]
        check(sprintf("alpha=%d: 5 terms x, g[B], g[C], x:g[B], x:g[C]", alpha), length(s$terms) == 5L)
        check(sprintf("alpha=%d: literal coefficients", alpha), close(coefs(s), expected[[alpha + 1L]], 3e-13))
        check(sprintf("alpha=%d: = solve(A + alpha P, B)", alpha),
              close(coefs(s), solve(A + alpha * diag(c(0, rep(1, 5))), B), 3e-13))
        # x = 2 with g = C, NA, unknown (the last two read as other = C).
        b <- coefs(s)
        want <- c(2, 2309/542)[alpha + 1L]
        check(sprintf("alpha=%d: prediction at x=2, g=C = %g", alpha, want), close(b[1] + 2*b[2] + b[4] + 2*b[6], want, 3e-13))
    }
    pred <- fit_predict(fit, "f", data.frame(g=c("C", NA, "unknown"), x=2, y=0, w=1))
    check("predict at x=2 for g = C, NA, unknown: 2 each (unknown labels read as other)", close(pred, rep(2, 3), 3e-13))
    yy <- model(list(f=list("y ~ x * factor(g)", list(response_gram=TRUE))))
    check("weighted Σy² = 47", release_read(attr(exact(yy, rows), "release"), "f", "y", "y")[["value"]] == 47)
    alternate <- rows
    alternate$g <- factor(rows$g, levels=c("unused","C","A","B"))
    check("factor columns pack by label, not by R level code", identical(plan_out(m, alternate), plan_out(m, rows)))
    # Sub-models from the same release.
    targets <- list("y ~ 1", "y ~ x", "y ~ factor(g)", "y ~ x + factor(g)")
    indices <- list(1L, 1:2, c(1L, 3:4), 1:4)
    for (i in seq_along(targets)) for (alpha in 0:1) {
        keep <- indices[[i]]
        penalty <- diag(c(0, rep(1, length(keep) - 1L)), nrow=length(keep))
        want <- solve(A[keep, keep, drop=FALSE] + alpha * penalty, B[keep, , drop=FALSE])
        opts <- if (alpha) list(penalty=list(ridge=1)) else list()
        got <- fit_refit(fit, list(t=list(targets[[i]], opts)))$t
        check(sprintf("refit %s, alpha=%d = solve of the sub-Gram", targets[[i]], alpha), close(coefs(got), want, 3e-13))
    }
    # Noisy release: y ~ x equals the solve of its released sums.
    noisy <- model_fit(m, rows, ROW, scale=.125)
    nr <- attr(noisy, "release")
    xfit <- fit_refit(noisy, list(x="y ~ x"))$x
    rn <- function(...) release_read(nr, "f", ...)[["value"]]
    independent <- solve(matrix(c(rn(), rn("x"), rn("x"), rn("x","x")), 2), c(rn("y"), rn("x","y")))
    check("noisy y ~ x = solve of its released weighted sums", close(coefs(xfit), independent, 3e-13))
    check("noisy y ~ x is finite and predicts", is.finite(sum(coefs(xfit) * c(1, 2))))
    # Gram of other factor designs.
    # Full coding: with no intercept and no x margin, every level gets a mean and a slope.
    full <- exact(model(list(full="y ~ 0 + factor(g) + x:factor(g)")), rows)$full
    gf <- factor(rows$g, levels=levels)
    check("y ~ 0 + factor(g) + x:factor(g): full coding = lm(y ~ 0 + g + x:g, weights=w)",
          close(full$coefficients, unname(coef(lm(rows$y ~ 0 + gf + rows$x:gf, weights=rows$w))), 3e-13))
    check("full coding labels every level", length(unlist(full$terms)) == 6L &&
          all(sprintf("factor(g)[%s]", levels) %in% unlist(full$terms)))
    # B labels as NA read as other = C:
    d <- rows
    d$g[d$g == "B"] <- NA
    indicator <- outer(ifelse(is.na(d$g), "C", d$g), levels, `==`) * 1
    design <- cbind(1, d$x, indicator[, 1:2])
    vf <- exact(model(list(v="y ~ x + factor(g)")), d)
    check("y ~ x + factor(g) with NA labels (read as other): fitted values = weighted least squares",
          close(fit_predict(vf, "v", d), lm.wfit(design, d$y, d$w)$fitted.values, 3e-13))
    # Calibrated fit on R factor columns.
    cal <- model_fit(m, alternate, ROW, privacy_loss=loss_of(rho=2^32))
    check("calibrated rho 2^32 on a factor column: finite state", cal$f$ok && all(is.finite(coefs(cal$f))))
}

# P10. Sensitivity of a ten-statistic release and its ridge reads (r_api.R 1047-1081).
section_workload <- function() {
    m <- dp_model(list(a="y ~ x1 + x2"), columns=c(y=1,x1=1,x2=1), max_rows=100, response_gram=TRUE)
    rows <- expand.grid(y=c(-.75,.75), x1=c(-.75,.75), x2=c(-.75,.75))
    check("y ~ x1 + x2 with response Gram releases 10 statistics", length(plan_out(m, rows)) == 10L)
    check("L2 sensitivity sqrt(10): allows 3.163", opendplean::check(model_plan(m), ROW, 3.163))
    check("L2 sensitivity sqrt(10): refuses 3.162", !opendplean::check(model_plan(m), ROW, 3.162))
    fit <- model_fit(m, rows, ROW, scale=1/64)
    r <- attr(fit, "release")
    rd <- function(...) release_read(r, "a", ...)[["value"]]
    gram <- matrix(c(rd(), rd("x1"), rd("x2"), rd("x1"), rd("x1","x1")+1, rd("x1","x2"),
                     rd("x2"), rd("x1","x2"), rd("x2","x2")+1), 3)
    rhs <- c(rd("y"), rd("x1","y"), rd("x2","y"))
    refit <- fit_refit(fit, list(w2=list("y ~ x1", list(penalty=list(ridge=1))),
                                 w3=list("y ~ x1 + x2", list(penalty=list(ridge=1)))))
    check("noisy ridge 1, y ~ x1 = solve of the released sub-Gram", close(coefs(refit$w2), solve(gram[1:2,1:2], rhs[1:2]), 2e-12))
    check("noisy ridge 1, y ~ x1 + x2 = solve of the released Gram", close(coefs(refit$w3), solve(gram, rhs), 2e-12))
}

# P11. Person random intercepts, residual cross products (r_api.R 1083-1163).
section_grouped <- function() {
    rows <- data.frame(person=rep(c(0,1,2,2), each=2L), g=rep(c("A","B","A","B"), each=2L), x=rep(c(-1,1),4L))
    rows$y <- .25 + .5*rows$x + rep(c(-.5,-.5,.5,.5), each=2L) + rep(c(.25,-.25,.25,-.25), each=2L)*rows$x
    inv <- list(list(by="person", max_length=4))
    m <- dp_model(list(r="y ~ x + (1 | person)"), columns=c(x=1,y=2), keys=list(person="equality"),
                  max_rows=48, invariants=inv)
    fit <- exact(m, rows)
    s <- fit$r
    check("y ~ x + (1 | person) = (.25, .5) exactly", identical(coefs(s), c(.25, .5)))
    check("status interior (4)", s$status == 4)
    check("variance components: person 17/80, residual 1/10", close(s$covariance$parameters, c(17/80, 1/10), 2e-12))
    high <- release_fit(model_release(m, attr(fit, "release")$draw, 64))$r
    check("scale 64: noise dominated (5), no components", high$status == 5 && is.null(high$covariance$parameters))
    check("scale 64: same coefficients", identical(coefs(high), coefs(s)))
    check("y ~ 1 + (1 | person) = .25", close(coefs(fit_refit(fit, list(i="y ~ 1 + (1 | person)"))$i), .25, 2e-12))
    fm <- dp_model(list(m="y ~ x * factor(g) + (1 | person)"), columns=c(x=1,g=NA,y=2), keys=list(person="equality"),
                   factors=list(g=list(levels=c("A","B"), other="B")), max_rows=48, invariants=inv)
    private <- model_fit(fm, rows, ROW, privacy_loss=loss_of(rho=1e8))
    refits <- fit_refit(private, list(a="y ~ x + (1 | person)", b="y ~ 1 + (1 | person)", c="y ~ 0 + x + (1 | person)", ols="y ~ x"))
    check("calibrated rho 1e8: y ~ x + (1 | person) interior", refits$a$status == 4)
    check("calibrated: y ~ 1 + (1 | person) rank 0", refits$b$rank == 0)
    check("calibrated: y ~ 0 + x + (1 | person) one coefficient", length(refits$c$coefficients) == 1L)
    check("calibrated: y ~ x has no variance components", is.null(refits$ols$covariance) && is.null(refits$ols$status))
    check("calibrated: predictions finite", all(is.finite(fit_predict(private, "m", rows))))
    # Residual cross products of refits from one response-Gram release.
    d <- expand.grid(x=c(-1,1), z=c(-1,1)); d$y <- d$x + 2*d$z
    src <- dp_model(list(s="y ~ x + z"), columns=c(x=1,z=1,y=3), max_rows=4, response_gram=TRUE)
    sf <- exact(src, d)
    rd <- function(...) release_read(attr(sf, "release"), "s", ...)[["value"]]
    rss <- function(b, terms) {
        basis <- c(list(character()), as.list(terms))
        k <- length(basis)
        G <- outer(seq_len(k), seq_len(k), Vectorize(function(i, j) rd(c(basis[[i]], basis[[j]]))))
        rd("y","y") - 2*sum(b * vapply(basis, function(a) rd(c(a, "y")), 0)) + drop(t(b) %*% G %*% b)
    }
    check("Σ(y - 2x)² from the release = 20", close(rss(c(0, 2), "x"), 20, 2e-12))
    zr <- fit_refit(sf, list(z="y ~ z", x="y ~ x", x2=list("y ~ x", list(penalty=list(ridge=2)))))
    check("y ~ z: slope 2", close(zr$z$coefficients, 2, 2e-12))
    check("y ~ z: residual cross product 4", close(rss(coefs(zr$z), "z"), 4, 2e-12))
    check("y ~ x: residual cross product 16", close(rss(coefs(zr$x), "x"), 16, 2e-12))
    check("y ~ x, ridge 2: residual cross product 16 + 4/9", close(rss(coefs(zr$x2), "x"), 16 + 4/9, 2e-12))
    sw <- dp_model(list(s="y ~ z"), columns=c(z=1,x=1,y=3), max_rows=4, response_gram=TRUE)
    check("column order does not change the fit: swapped table y ~ z slope 2",
          close(exact(sw, d)$s$coefficients, 2, 2e-12))
    # Weighted two-response residual cross products at two ridge penalties.
    d$a <- with(d, 1 + x + 2*z + .25*x*z); d$b <- with(d, 2 - x + z); d$w <- 1 + (d$x > 0)
    wm <- dp_model(list(ab="a + b ~ x * z"), columns=c(x=1,z=1,a=5,b=5,w=2), max_rows=8, nonnegative="w",
                   weight="w", response_gram=TRUE)
    wf <- model_fit(wm, d, ROW, privacy_loss=loss_of(rho=1e8))
    wr <- function(...) release_read(attr(wf, "release"), "ab", ...)[["value"]]
    basis <- list(character(), "x", "z", c("x","z"))
    G <- outer(1:4, 1:4, Vectorize(function(i, j) wr(c(basis[[i]], basis[[j]]))))
    cross <- sapply(c("a","b"), function(y) vapply(basis, function(t) wr(c(t, y)), 0))
    C <- matrix(c(wr("a","a"), wr("a","b"), wr("a","b"), wr("b","b")), 2)
    for (alpha in c(.25, 2)) {
        s <- fit_refit(wf, list(r=list("a + b ~ x * z", list(penalty=list(ridge=alpha)))))$r$states[[1]]
        H <- matrix(c(s$intercept[1], s$coefficients[[1]], s$intercept[2], s$coefficients[[2]]), 4)
        check(sprintf("weighted two responses, ridge %g: H = solve(G + alpha P, cross) on the release", alpha),
              close(H, solve(G + alpha * diag(c(0,1,1,1)), cross), 2e-12))
        one <- fit_refit(wf, list(r=list("b ~ x * z", list(penalty=list(ridge=alpha)))))$r
        check(sprintf("ridge %g: b alone = second response of the joint fit", alpha), close(coefs(one), H[, 2], 2e-12))
    }
}

# P12. Offset with a penalty matrix; within and between (r_api.R 1165-1207).
section_offset_panels <- function() {
    rows <- data.frame(x=-2:3, z=c(1,-1,2,0,1,-1), w=1:6)
    rows$o <- rows$z + 1
    rows$y <- with(rows, 1 + 2*x - z + o + c(0,1,-.25,.5,-.5,1))
    columns <- c(x=3,z=2,w=6,o=3,y=12)
    P <- matrix(c(2,1,1,2), 2)
    m <- dp_model(list(offset=list("y ~ x + z + offset(o) - 1", list(penalty=list(matrix=list(list(2,1), list(1,2))),
                                                                       response_gram=TRUE)),
                       base="y ~ x + z"), columns=columns, max_rows=6, nonnegative="w", fixed=TRUE, weight="w")
    fit <- exact(m, rows)
    X <- as.matrix(rows[c("x","z")])
    beta <- qr.solve(rbind(X * sqrt(rows$w), chol(P)), c(with(rows, (y - o) * sqrt(w)), 0, 0))
    pred <- drop(X %*% beta) + rows$o
    check("offset + penalty matrix + weight = augmented least squares", close(coefs(fit$offset), c(0, beta), 2e-12))
    rd <- function(...) release_read(attr(fit, "release"), "offset", ...)[["value"]]
    check("Σ w (y - o)² from the release", close(rd("y","y") - 2*rd("y","o") + rd("o","o"), with(rows, sum(w*(y-o)^2)), 2e-12))
    check("prediction from the state: X b + o", close(X %*% coefs(fit$offset)[-1] + rows$o, pred, 2e-12))
    check("fit_predict adds the offset", close(fit_predict(fit, "offset", rows), pred, 2e-12))
    basis <- list("x", "z", "o")
    b3 <- c(beta, 1)
    G <- outer(1:3, 1:3, Vectorize(function(i, j) rd(c(basis[[i]], basis[[j]]))))
    rss <- rd("y","y") - 2*sum(b3 * vapply(basis, function(a) rd(c(a, "y")), 0)) + drop(t(b3) %*% G %*% b3)
    check("offset residual Σ w (y - pred)² from the release", close(rss, sum(rows$w * (rows$y - pred)^2), 2e-12))
    check("refit with the same penalty matrix: same state",
          identical(fit_refit(fit, list(offset=list("y ~ x + z + offset(o) - 1",
                                                    list(penalty=list(matrix=list(list(2,1), list(1,2)))))))$offset$states,
                    fit$offset$states))
    check("base y ~ x + z (weighted) = lm(weights=w)", close(coefs(fit$base), coef(lm(y ~ x + z, rows, weights=w)), 2e-12))
    # Within and between on groups.
    groups <- list(rbind(c(-1,0,1), c(1,0,5), c(2,0,7)), rbind(c(0,1,6), c(2,1,10)), rbind(c(3,2,12)))
    d <- do.call(rbind, Map(function(g, i) data.frame(id=i, x=g[,1], z=g[,2], y=g[,3]), groups, seq_along(groups)))
    pm <- dp_model(list(pooled="y ~ x + z", within="y ~ x + z + absorb(id)", between="y ~ x + z + between(id)"),
                   columns=c(x=3,z=3,y=12), keys=list(id="equality"), max_rows=12,
                   invariants=list(list(by="id", max_length=3)))
    pf <- exact(pm, d)
    check("within: rank 1, (x, z) = (2, 0), no intercept", pf$within$rank == 1 && close(coefs(pf$within), c(0, 2, 0), 2e-12))
    means <- t(vapply(groups, colMeans, numeric(3)))
    bb <- coefs(pf$between)
    check("between predicts the group means", close(bb[1] + means[,1:2] %*% bb[-1], means[,3], 2e-12))
    check("within: predicted change x 2 -> 1 at z 0 = 2", close(sum(pf$within$coefficients * c(2-1, 0)), 2, 2e-12))
    check("pooled = lm", close(coefs(pf$pooled), coef(lm(y ~ x + z, d)), 2e-12))
}

# P13. Ragged mixed model with lag-one residual covariance (r_parity.R 331-393).
section_mixed_ragged <- function() {
    frame <- data.frame(id=c(0,0,0,1,1,2,2,2), site=c(0,1,0,0,1,1,0,1), slot=c(0,1,2,0,3,2,3,1),
                        x=c(2,1,2,0,1,1,0,3), t=c(-1,0,1,-1,2,1,2,0), y=c(1,2,4,3,1,2,-2,1))
    f <- "y ~ x + t + (1 + t | id) + (1 | site)"
    opts <- list(series=list("id","slot"), residual_lag=TRUE)
    model <- function(e, ...) dp_model(e, columns=c(x=3,t=4,y=4), keys=list(id="equality", site="equality", slot="index"),
                                       max_rows=9, ...)
    m <- model(list(m=list(f, opts)))
    physical <- plan_out(m, frame)
    exact_state <- exact(m, frame)$m
    check("exact mixed fixed effects = lm(y ~ x + t) (pooled, no GLS step)", close(coefs(exact_state), coef(lm(y ~ x + t, frame)), 1e-12))
    check("exact mixed fixed effects = (207/142, 18/71, -39/71)", close(coefs(exact_state), c(207/142, 18/71, -39/71), 1e-12))
    nearby <- model_release(m, physical + seq_along(physical) / 8192, 1e-6)
    state <- release_fit(nearby)$m
    check("terms x, t", identical(unlist(state$terms), c("x","t")))
    check("perturbed release: coefficients = Python literals (1e-8)",
          close(coefs(state), c(1.4580840768397805, 0.253360735017887, -0.5493931690968857), 1e-8))
    check("perturbed release: component rank 6, boundary (3)", state$covariance$rank == 6 && state$status == 3)
    check("perturbed release: (id11, id12, id22, site, residual, lag) near the Python literals (1e-3; layout-dependent perturbation)",
          close(state$covariance$parameters, c(.1034290419483711, .111270174075199, .119705755806047, 0,
                                               1.72136814875228, -.860684074376138), 1e-3))
    check("perturbed release: prediction at x = 1, t = 1 = 1.1620516427607817 (1e-8)",
          close(fit_predict(release_fit(nearby), "m", data.frame(id=9, site=9, slot=0, x=1, t=1, y=0)), 1.1620516427607817, 1e-8))
    refits <- release_fit(nearby, list(site=list("y ~ t + (1 | site)", opts), ols="y ~ t", within="y ~ x + t + absorb(id)"))
    check("refit y ~ t + (1 | site): residual component near 2.177897999455957 (1e-3)",
          close(refits$site$covariance$parameters[[2]], 2.177897999455957, 1e-3))
    check("refit y ~ t: no variance components", is.null(refits$ols$covariance))
    check("refit within: near (.4441049368230479, -.2743441114651229) (1e-3)",
          close(refits$within$coefficients, c(.4441049368230479, -.2743441114651229), 1e-3))
    check("refit with an undeclared grouping key: refused", raises(release_fit(nearby, list(u="y ~ x + (1 | undeclared)"))))
    # Priority (the old pooled_gain) changes the noise allocation only.
    prior <- function(p) exact(model(list(m=list(f, opts)), priority=p), frame)$m
    check("priority 8: same exact fit", identical(prior(8)$states, exact_state$states))
    check("priority 0 refused", raises(model_plan(model(list(m=list(f, opts)), priority=0))))
    private <- model_fit(m, frame, ROW, privacy_loss=loss_of(rho=1e30))
    check("calibrated rho 1e30: fixed effects = lm(y ~ x + t) (1e-8)", close(coefs(private$m), coef(lm(y ~ x + t, frame)), 1e-8))
    check("calibrated rho 1e30: a positive scale", attr(private, "release")$scale > 0)
}

# P14. A site random intercept with pooled, within and between equations (r_parity.R 394-561).
section_site_panels <- function() {
    frame <- data.frame(row=1:4, site=c(0,1,1,0), x=c(0,1,2,4), y=c(0,1,4,16))
    columns <- c(x=4, y=16)
    keys <- list(id="equality", site="equality")
    inv <- list(list(by="id", max_length=2))
    eqs <- list(mixed="y ~ x + (1 | site)", pooled="y ~ x", within="y ~ x + absorb(id)", between="y ~ x + between(id)")
    model <- function(e, ...) dp_model(e, columns=columns, keys=keys, max_rows=6, invariants=inv, ...)
    joint <- model(eqs)
    site <- model(eqs["mixed"])
    splits <- list(c(1,1,2,2), c(1,2,1,2))
    slopes <- list(c(5, 19/5), c(53/13, 13/3))
    site_state <- NULL
    for (k in 1:2) {
        rows <- transform(frame, id=splits[[k]])
        fit <- exact(joint, rows)
        alone <- exact(site, rows)$mixed
        if (k == 1L) site_state <- alone
        check(sprintf("split %d: equation names", k), identical(names(fit), names(eqs)))
        check(sprintf("split %d: refit = fit", k), all(vapply(names(eqs), function(n) identical(fit_refit(fit, eqs[n])[[n]]$states, fit[[n]]$states), TRUE)))
        check(sprintf("split %d: the site model alone = within the joint model", k), identical(alone$states, fit$mixed$states))
        check(sprintf("split %d: mixed does not depend on the person split", k), identical(alone$states, site_state$states))
        check(sprintf("split %d: pooled = mixed fixed effects = lm", k),
              close(coefs(fit$pooled), coefs(alone), 1e-13) && close(coefs(fit$pooled), coef(lm(y ~ x, frame)), 1e-12))
        check(sprintf("split %d: within and between slopes (%s)", k, paste(format(slopes[[k]]), collapse=", ")),
              close(c(fit$within$coefficients, fit$between$coefficients), slopes[[k]], 1e-12))
        rss <- sum((frame$y - coefs(alone)[1] - coefs(alone)[2] * frame$x)^2)
        g <- alone$diagnostics
        check(sprintf("split %d: mixed report residual cross product = RSS", k), close(g$residual, rss, 1e-12))
        check(sprintf("split %d: mixed report condition number 1", k), g$condition == 1)
        check(sprintf("split %d: mixed report R² = 1 - RSS/TSS", k), close(g$r_squared, 1 - rss / sum((frame$y - mean(frame$y))^2), 1e-12))
        check(sprintf("split %d: site component reported", k), !is.null(alone$covariance))
        shuffled <- exact(joint, rows[c(1,3,2,4), ])
        check(sprintf("split %d: row order does not change any state", k),
              all(vapply(names(eqs), function(n) identical(shuffled[[n]]$states, fit[[n]]$states), TRUE)))
    }
    # Calibration does not depend on the extra panel equations.
    full <- model(list(m="y ~ x + (1 + x | id)"))
    covered <- model(c(list(m="y ~ x + (1 + x | id)"), eqs[-1]))
    bounds <- list(list(by="id", num_groups=1, per_group=2))
    scale <- function(mm) binary_search_param(function(s) model_measurement(mm, s), opendplean:::.model_bounds(mm, bounds), loss_of(rho=1), c(0, 1e7))
    check("calibrated scale: random slopes alone = with pooled/within/between", identical(scale(full), scale(covered)))
    # A plain response-Gram fit on the same rows.
    for (fixed in c(TRUE, FALSE)) {
        row <- dp_model(list(r="y ~ x"), columns=columns, max_rows=4, fixed=fixed, response_gram=TRUE)
        rf <- exact(row, frame)
        rd <- function(...) release_read(attr(rf, "release"), "r", ...)[["value"]]
        check(sprintf("(Σx, Σy, Σx², Σxy, Σy²) = (7, 21, 21, 73, 273) (fixed=%s)", fixed),
              identical(c(rd("x"), rd("y"), rd("x","x"), rd("x","y"), rd("y","y")), c(7, 21, 21, 73, 273)))
        check(sprintf("refit y ~ 1 = 21/4 (fixed=%s)", fixed), close(coefs(fit_refit(rf, list(i="y ~ 1"))$i), 21/4, 1e-13))
    }
    # Calibrated fit with keys given in another order.
    private <- model_fit(joint, transform(frame, id=splits[[1]])[c(1,3,2,4), ], bounds, privacy_loss=loss_of(rho=1e30))
    check("calibrated rho 1e30: within/between slopes (1e-9)",
          close(c(private$within$coefficients, private$between$coefficients), slopes[[1]], 1e-9))
}

# P15. Lags on series: AR fits, window samples, predictions, lagged IV and factors (r_parity.R 562-731).
section_temporal <- function() {
    units <- list(rbind(c(0,1),c(1,2),c(2,4),c(4,8)), rbind(c(0,3),c(2,5),c(3,6),c(3,9),c(4,7),c(5,0)),
                  rbind(c(0,-1),c(1,0),c(2,3),c(3,2)))
    frame <- do.call(rbind, Map(function(u, i) data.frame(id=i, slot=u[,1], y=u[,2]), units, seq_along(units)))
    keys <- list(id="equality", slot="index")
    INV <- list(list(by="id", max_length=6), list(by="slot", key_range=6))
    model <- function(e, inv=INV) dp_model(e, columns=c(y=9), keys=keys, max_rows=24, invariants=inv,
                                           series=list("id","slot"), response_gram=TRUE)
    check("lag 6 with 6 slots: refused", raises(model_plan(model(list(a="y ~ lag(y, 6)")))))
    eqs <- list(ar1="y ~ lag(y, 1)", gap="y ~ lag(y, 2)", ar2="y ~ lag(y, 1) + lag(y, 2)")
    p <- model(eqs)
    raw <- plan_out(p, frame)
    check("ar1 + gap + ar2: the 22 released statistics are the old literal ones (as a multiset)",
          identical(sort(raw), sort(c(6,11,33,16,12,64,3,9,29,14,1,5,13,2,0,2,6,29,167,83,12,52))))
    check("a draw of the wrong length: refused", raises(release_fit(model_release(p, raw[-1], 0))))
    check("an infinite statistic: the equation reading it has no state",
          !release_fit(model_release(p, c(Inf, raw[-1]), 0))$ar2$ok)
    fit <- exact(p, frame)
    check("ar1 = (32/15, -3/20)", close(coefs(fit$ar1), c(32/15, -3/20), 1e-10))
    check("gap = (64/21, 25/28)", close(coefs(fit$gap), c(64/21, 25/28), 1e-10))
    check("ar2 = (17/4, -3/4, 5/4)", close(coefs(fit$ar2), c(17/4, -3/4, 5/4), 1e-10))
    samples <- list(window="y ~ 1", lag="y ~ lag(y, 1)", raw=list("y ~ 1", list(rows=TRUE)))
    sm <- model(samples)
    both <- exact(sm, frame)
    check("reversed sample equations: same released statistics (multiset)",
          identical(sort(plan_out(model(rev(samples)), frame)), sort(plan_out(sm, frame))))
    check("raw-row mean 49/14", close(coefs(both$raw), 49/14, 1e-10))
    check("window (unique-at-time rows) mean 34/12", close(coefs(both$window), 34/12, 1e-10))
    check("lag in the sample model = ar1", close(coefs(both$lag), c(32/15, -3/20), 1e-10))
    check("refit = fit (sample equations)", all(vapply(names(samples), function(n)
        identical(fit_refit(both, samples[n])[[n]]$states, both[[n]]$states), TRUE)))
    check("raw-row mean from the release: Σy / rows over all 14 rows",
          close(release_read(attr(both, "release"), "raw", "y")[["value"]] / release_read(attr(both, "release"), "raw")[["value"]], 49/14, 1e-12))
    # The measurement is the plan then one Gaussian.
    for (d in 0:2) {
        b <- list(list(per_group = d))
        check(sprintf("AR measurement map = plan then Gaussian (d=%d)", d),
              identical(delta(map(model_measurement(p, .25), b), c(0, 1)), delta(map(chain(model_plan(p), then_gaussian(.25)), b), c(0, 1))))
    }
    noisy <- model_fit(p, frame, ROW, scale=.25)
    check("noisy refit = noisy fit", identical(fit_refit(noisy, eqs)$ar1$states, noisy$ar1$states))
    check("noisy release keeps its scale", attr(noisy, "release")$scale == .25)
    reordered <- model(list(dup=eqs$ar1, rev="y ~ lag(y, 2) + lag(y, 1)", gap=eqs$gap, ar1=eqs$ar1))
    check("reordered/duplicated AR equations: same released statistics (multiset)", identical(sort(plan_out(reordered, frame)), sort(raw)))
    check("reordered/duplicated AR equations: same privacy map", all(vapply(0:2, function(d) {
        b <- list(list(per_group = d))
        identical(delta(map(model_measurement(reordered, .25), b), c(0, 1)), delta(map(model_measurement(p, .25), b), c(0, 1)))
    }, TRUE)))
    draw <- raw + seq_along(raw) / 1000
    moved <- release_fit(model_release(p, draw, 1), list(dup=eqs$ar1, ar1=eqs$ar1, rev="y ~ lag(y, 2) + lag(y, 1)", ar2=eqs$ar2))
    check("duplicate equation: identical state", identical(moved$dup$states, moved$ar1$states))
    check("y ~ lag(y,2) + lag(y,1) = ar2 with the slopes swapped", close(coefs(moved$rev), coefs(moved$ar2)[c(1,3,2)], 1e-10))
    single <- model(eqs["ar1"])
    sf <- exact(single, frame)
    check("ar2 is not in an ar1-only release: fails alone", !fit_refit(sf, list(a=eqs$ar2))$a$ok)
    check("lag 3 is not in the release: fails alone", !fit_refit(fit, list(a="y ~ lag(y, 3)"))$a$ok)
    tail_model <- model(eqs[c("gap","ar2")])
    check("gap from a gap+ar2 release = gap from the full release",
          identical(exact(tail_model, frame)$gap$states, fit$gap$states))
    check("ar1 from a gap+ar2 release (windows over lag 2, not lag 1): fails alone",
          !exact(tail_model, frame, list(a=eqs$ar1))$a$ok)
    # Predictions read lags from earlier public rows of the same series.
    pred <- function(rows) fit_predict(fit, "ar1", rows)
    check("predict slot 2 with no row at slot 1: NA", is.na(pred(data.frame(id=1, slot=c(0,3,3,2), y=c(1,6,9,0)))[4]))
    check("predict slot 1 from y(0) = 1: 32/15 - .15", close(pred(data.frame(id=1, slot=c(0,3,3,1), y=c(1,6,9,0)))[4], 32/15 - .15, 1e-10))
    check("predict slot 4 with two rows at slot 3: NA", is.na(pred(data.frame(id=1, slot=c(0,3,3,4), y=c(1,6,9,0)))[4]))
    check("history in another series does not count: NA", is.na(pred(data.frame(id=c(1,2), slot=c(0,1), y=c(1,0)))[2]))

    # Lagged instruments (old: y ~ x + iv(lag(d,1), lag(z,1) + lag(z,2))): checked against 2SLS below.
    # The same data: lagged terms and a lagged factor by least squares against aligned rows.
    set.seed(23)
    frame <- do.call(rbind, lapply(seq_len(20), function(id) {
        x <- runif(6,-1,1); z <- runif(6,-1,1); d <- 2*z + runif(6,-.3,.3)
        y <- .7*x + 1.5*c(0, head(d,-1)) + runif(6,-.2,.2)
        data.frame(id, slot=0:5, x, z, d, y)
    }))
    tk <- list(id="equality", slot="index")
    tinv <- list(list(by="id", max_length=6), list(by="slot", key_range=6))
    tb <- list(list(by="id", num_groups=1, per_group=6))
    frame$w <- 1 + frame$x/2
    frame$g <- c("a","b")[1 + (frame$id + frame$slot) %% 2]
    frame <- frame[!(frame$id %% 2 == 0 & frame$slot == 1), ]
    key <- function(id, slot) paste(id, slot, sep=":")
    k <- key(frame$id, frame$slot)
    l1 <- match(key(frame$id, frame$slot-1), k)
    l2 <- match(key(frame$id, frame$slot-2), k)
    t_l1 <- which(!is.na(l1)); t_wls <- which(!is.na(l2))
    g <- as.numeric(frame$g[l1[t_l1]] == "b")
    X <- cbind(1, frame$x[t_l1], g, frame$x[t_l1]*g, frame$d[l1[t_l1]])
    expected <- qr.solve(X, frame$y[t_l1])
    eqs <- list(lagged=list("y ~ x*factor(lag(g, 1)) + lag(d, 1)", list(weight=NULL)), wls="y ~ x + lag(z, 2)")
    fm <- dp_model(eqs, columns=c(x=1,z=1,d=3,y=5,w=2,g=NA), keys=tk, factors=list(g=list(levels=c("a","b"), other="b")),
                   nonnegative="w", max_rows=120, invariants=tinv, series=list("id","slot"), weight="w")
    both <- model_fit(fm, frame, tb, privacy_loss=loss_of(rho=1e30))
    wls <- lm.wfit(cbind(1, frame$x[t_wls], frame$z[l2[t_wls]]), frame$y[t_wls], frame$w[t_wls])$coefficients
    check("windows need complete lags: the lag-2 sample is smaller than the lag-1 sample", length(t_wls) < length(t_l1))
    check("y ~ x*factor(lag(g,1)) + lag(d,1), calibrated rho 1e30 = aligned least squares (1e-10)", close(coefs(both$lagged), expected, 1e-10))
    check("weighted y ~ x + lag(z, 2) = lm.wfit on aligned rows (1e-10)", close(coefs(both$wls), wls, 1e-10))
    check("refit = fit", all(vapply(names(eqs), function(n) identical(fit_refit(both, eqs[n])[[n]]$states, both[[n]]$states), TRUE)))
    ivm <- dp_model(list(iv="y ~ x + iv(lag(d,1), lag(z,1) + lag(z,2))"), columns=c(x=1,z=1,d=3,y=5), keys=tk,
                    max_rows=120, invariants=tinv, series=list("id","slot"), response_gram=TRUE)
    t_iv <- which(!is.na(l1) & !is.na(l2))
    Xi <- cbind(1, frame$x[t_iv], frame$d[l1[t_iv]])
    Zi <- cbind(1, frame$x[t_iv], frame$z[l1[t_iv]], frame$z[l2[t_iv]])
    Xh <- Zi %*% qr.solve(Zi, Xi)
    tsls <- solve(crossprod(Xh, Xi), crossprod(Xh, frame$y[t_iv]))
    ivs <- model_fit(ivm, frame[c("id","slot","x","z","d","y")], tb, privacy_loss=loss_of(rho=1e30))$iv
    check("iv(lag(d,1), lag(z,1) + lag(z,2)), calibrated rho 1e30 = 2SLS on complete windows (1e-10)", close(coefs(ivs), drop(tsls), 1e-10))
    check("lagged IV terms are named", identical(unlist(ivs$terms), c("x", "lag(d, 1)")))
    check("y ~ lag(z, 2) + x = wls reordered (1e-10)", close(coefs(fit_refit(both, list(r="y ~ lag(z, 2) + x"))$r), wls[c(1,3,2)], 1e-10))
    hist <- data.frame(id=99, slot=c(1, 2), x=c(0, .25), z=0, d=c(.3, 0), y=0, w=1, g=c("unknown", "a"))
    check("prediction with an unknown lagged label (as other = b): Σ (1, .25, 1, .25, .3) b",
          close(fit_predict(both, "lagged", hist)[2], sum(c(1, .25, 1, .25, .3) * expected), 1e-10))
}

# P16. A grouped factor set: pooled, within and mixed (r_parity.R 732-776).
section_grouped_factors <- function() {
    grid <- expand.grid(x=c(-1,1), g=c("A","B"), h=c("A","B"), stringsAsFactors=FALSE)
    data <- do.call(rbind, lapply(0:3, function(id) {
        d <- grid[-(id+1), ]
        transform(d, id=id, y=x + 2*(g=="B") - 3*(h=="B") + 4*x*(g=="B")*(h=="B") + id)
    }))
    fac <- setNames(rep(list(list(levels=c("A","B"), other="B")), 2), c("g","h"))
    columns <- c(x=1, g=NA, h=NA, y=16)
    form <- "y ~ x * factor(g) * factor(h)"
    inv <- list(list(by="id", max_length=8))
    bounds <- list(list(by="id", num_groups=1, per_group=8))
    model <- function(e, keys=list(id="equality")) dp_model(e, columns=columns, keys=keys, factors=fac, max_rows=40, invariants=inv)
    eqs <- list(pooled=form, within=paste(form, "+ absorb(id)"))
    source <- model(eqs)
    fits <- model_fit(source, data, bounds, privacy_loss=loss_of(rho=1e30))
    reference <- lm(y ~ x * g * h, data)
    X <- model.matrix(reference)[, -1, drop=FALSE]
    center <- function(x) x - ave(x, data$id)
    beta <- qr.solve(apply(X, 2, center), center(data$y))
    check("refit = fit", all(vapply(names(eqs), function(n) identical(fit_refit(fits, eqs[n])[[n]]$states, fits[[n]]$states), TRUE)))
    check("pooled predictions = lm (1e-11)", close(fit_predict(fits, "pooled", data), predict(reference, data), 1e-11))
    # The grammar expands a*b*c as a, b, a:b, c, a:c, b:c, a:b:c (R: a, b, c, a:b, a:c, b:c, a:b:c).
    order <- c(1, 2, 4, 3, 5, 6, 7)
    check("x * factor(g) * factor(h): term order x, g, x:g, h, x:h, g:h, x:g:h", length(fits$within$terms) == 7L)
    check("within coefficients = centered least squares (1e-11)", close(fits$within$coefficients, beta[order], 1e-11))
    check("within predicted changes from row 1 = (X - X1) beta (1e-11)",
          close(sweep(X, 2, X[1, ])[, order] %*% fits$within$coefficients, sweep(X, 2, X[1, ]) %*% beta, 1e-11))
    check("unknown g predicts as other = B",
          identical(fit_predict(fits, "pooled", transform(data, g="unknown")), fit_predict(fits, "pooled", transform(data, g="B"))))
    data$site <- as.integer((data$x > 0) == (data$h == "B"))
    meqs <- list(mixed=paste(form, "+ (1 | id) + (1 | site)"), pooled=form, within=paste(form, "+ absorb(id)"))
    mixed <- model(meqs, keys=list(id="equality", site="equality"))
    mf <- model_fit(mixed, data, bounds, privacy_loss=loss_of(rho=1e40))
    check("mixed refit = fit", all(vapply(names(meqs), function(n) identical(fit_refit(mf, meqs[n])[[n]]$states, mf[[n]]$states), TRUE)))
    check("mixed fixed-effect predictions = lm (1e-11)", close(fit_predict(mf, "mixed", data), predict(reference, data), 1e-11))
    check("pooled predictions in the mixed release = lm (1e-11)", close(fit_predict(mf, "pooled", data), predict(reference, data), 1e-11))
    check("within in the mixed release = centered least squares (1e-11)", close(mf$within$coefficients, beta[order], 1e-11))
    sub <- fit_refit(mf, list(s="y ~ x + factor(g) * factor(h) + (1 | id)"))$s
    check("sub-model y ~ x + g*h + (1 | id) refits from the mixed release", sub$ok)
    sx <- cbind(1, data$x, data$g == "B", data$h == "B", (data$g == "B") & (data$h == "B"))
    check("sub-model fixed effects = pooled least squares (1e-11)", close(coefs(sub), qr.solve(sx, data$y), 1e-11))
}

# P17. A lagged term with a site random intercept, panels and lagged factors (r_parity.R 777-911).
section_lagged_covariance <- function() {
    units <- lapply(0:11, function(id) {
        t <- 0:5
        x <- (3*id + t*t) %% 11 - 5
        g <- (id + t*(1 + id %% 3) + t %/% 2) %% 3
        y <- 1 + 2*c(tail(x,1), head(x,-1)) + (g-1)*6 + (id + 2*t) %% 5 - 2
        data.frame(id, slot=t, site=g, x, y)[6:1, ]
    })
    u <- units[[1]]
    units[[1]] <- rbind(u[u$slot != 2, ], u[u$slot == 0, ])
    units[[13]] <- data.frame(id=12, slot=c(0,2), site=0, x=c(0,5), y=c(0,20))
    frame <- do.call(rbind, units)
    # Aligned rows: each row unique at its slot whose previous slot is also unique.
    aligned <- do.call(rbind, lapply(units, function(u) {
        ok <- vapply(u$slot, function(t) sum(u$slot == t) == 1L && sum(u$slot == t - 1) == 1L, TRUE)
        if (!any(ok)) return(NULL)
        do.call(rbind, lapply(which(ok), function(i)
            data.frame(id=u$id[i], site=u$site[i], x=u$x[u$slot == u$slot[i] - 1], y=u$y[i])))
    }))
    columns <- c(x=5, y=32)
    keys <- list(id="equality", site="equality", slot="index")
    inv <- list(list(by="id", max_length=6), list(by="slot", key_range=6))
    bounds <- list(list(by="id", num_groups=1, per_group=6))
    f <- "y ~ lag(x, 1) + (1 | site)"
    model <- function(e, ...) dp_model(e, columns=columns, keys=keys, max_rows=78, invariants=inv, series=list("id","slot"), ...)
    plan <- model(list(m=f))
    ref <- dp_model(list(m="y ~ x + (1 | site)"), columns=columns, keys=list(id="equality", site="equality"), max_rows=78,
                    invariants=list(list(by="id", max_length=6)))
    fit <- exact(plan, frame)
    expected <- exact(ref, aligned)
    check("windows = aligned rows: same released statistics (multiset)",
          identical(sort(plan_out(plan, frame)), sort(plan_out(ref, aligned))))
    check("lagged fit = aligned fit: coefficients", identical(coefs(fit$m), coefs(expected$m)))
    check("lagged fit = aligned fit: variance components", identical(fit$m$covariance, expected$m$covariance))
    check("site component > 0", fit$m$covariance$parameters[[1]] > 0)
    check("no lag component: two parameters (site, residual)", length(fit$m$covariance$parameters) == 2L)
    check("refit = fit", identical(fit_refit(fit, list(m=f))$m$states, fit$m$states))
    b <- coefs(fit$m)
    check("predict slot 2 from x(1) = 3: b0 + 3 b1",
          close(fit_predict(fit, "m", data.frame(id=99, site=0, slot=c(1,2), x=c(3,0), y=0))[2], b[1] + 3*b[2], 1e-12))
    for (d in 0:2) {
        bd <- list(list(per_group = d))
        check(sprintf("measurement map = plan then Gaussian (d=%d)", d),
              identical(delta(map(model_measurement(plan, .01), bd), c(0,1)), delta(map(chain(model_plan(plan), then_gaussian(.01)), bd), c(0,1))))
    }
    private <- model_fit(plan, frame, bounds, privacy_loss=loss_of(rho=1e20))
    check("calibrated rho 1e20: refit = fit", identical(fit_refit(private, list(m=f))$m$states, private$m$states))
    check("calibrated: y ~ lag(x, 1) refits", fit_refit(private, list(a="y ~ lag(x, 1)"))$a$ok)
    check("calibrated: y ~ lag(x, 2) + (1 | site) is not in the release", !fit_refit(private, list(a="y ~ lag(x, 2) + (1 | site)"))$a$ok)
    # Pooled, within and between on the windows.
    effects <- list(mixed=f, pooled="y ~ lag(x, 1)", within="y ~ lag(x, 1) + absorb(id)", between="y ~ lag(x, 1) + between(id)")
    panel <- model(effects)
    pf <- exact(panel, frame)
    check("panel model: mixed = the site model alone", identical(pf$mixed$states, fit$m$states) &&
          identical(pf$mixed$covariance, fit$m$covariance))
    check("pooled = mixed fixed effects", identical(coefs(pf$pooled), coefs(fit$m)))
    centered <- cbind(aligned$x - ave(aligned$x, aligned$id), aligned$y - ave(aligned$y, aligned$id))
    means <- cbind(ave(aligned$x, aligned$id), ave(aligned$y, aligned$id))
    check("within on windows = lm on id-centered aligned rows", close(pf$within$coefficients, coef(lm(centered[,2] ~ centered[,1] - 1)), 1e-10))
    check("between on windows = lm on aligned group means (row-weighted)", close(coefs(pf$between), coef(lm(means[,2] ~ means[,1])), 1e-10))
    pp <- model_fit(panel, frame, bounds, privacy_loss=loss_of(rho=1e20))
    check("calibrated panel: refit = fit", all(vapply(names(effects), function(n) identical(fit_refit(pp, effects[n])[[n]]$states, pp[[n]]$states), TRUE)))
    # Window equations and raw-row equations in one release (the old panel_formula).
    combo <- model(list(mixed=f, pooled=list("y ~ x", list(rows=TRUE)), within=list("y ~ x + absorb(id)", list(rows=TRUE)),
                        between=list("y ~ x + between(id)", list(rows=TRUE))))
    raw <- dp_model(list(pooled="y ~ x", within="y ~ x + absorb(id)", between="y ~ x + between(id)"), columns=columns,
                    keys=keys, max_rows=78, invariants=inv)
    cf <- exact(combo, frame)
    rf <- exact(raw, frame)
    check("combined: mixed on windows = the site model", identical(cf$mixed$states, fit$m$states))
    check("combined: raw-row panels = the raw-row model", all(vapply(c("pooled","within","between"), function(n)
        close(coefs(cf[[n]]), coefs(rf[[n]]), 1e-12), TRUE)))
    check("raw-row pooled = lm on all rows", close(coefs(rf$pooled), coef(lm(y ~ x, frame)), 1e-10))
    # A lagged factor and a current factor.
    lv <- list(levels=c("a","b","other"), reference="a", other="other")
    coded <- function(id, t) (id*id + t + t %/% (1 + id %% 3)) %% 3
    frame$g <- c("a","b","unseen")[coded(frame$id, frame$slot) + 1L]
    al <- do.call(rbind, lapply(split(frame, frame$id), function(u) {
        ok <- vapply(u$slot, function(t) sum(u$slot == t) == 1L && sum(u$slot == t - 1) == 1L, TRUE)
        if (!any(ok)) return(NULL)
        do.call(rbind, lapply(which(ok), function(i) { j <- which(u$slot == u$slot[i] - 1)
            data.frame(id=u$id[i], site=u$site[i], x=u$x[j], y=u$y[i], now=u$g[i], before=u$g[j]) }))
    }))
    fac_formula <- "y ~ lag(x, 1) * factor(lag(g, 1)) + factor(g) + (1 | site)"
    fac <- dp_model(list(m=fac_formula), columns=c(columns, g=NA), keys=keys, factors=list(g=lv), max_rows=78,
                    invariants=inv, series=list("id","slot"))
    manual <- dp_model(list(m="y ~ x * factor(before) + factor(now) + (1 | site)"), columns=c(columns, now=NA, before=NA),
                       keys=list(id="equality", site="equality"), factors=list(now=lv, before=lv), max_rows=78,
                       invariants=list(list(by="id", max_length=6)))
    actual <- exact(fac, frame)$m
    want <- exact(manual, al)
    check("lagged factor = aligned manual factors: variance components (1e-10)",
          close(actual$covariance$parameters, want$m$covariance$parameters, 1e-10))
    check("lagged factor = aligned manual factors: coefficients as a set (1e-10)",
          close(sort(coefs(actual)), sort(coefs(want$m)), 1e-10))
    pred <- fit_predict(exact(fac, frame), "m", data.frame(id=99, site=0, slot=c(1,2), x=c(3,0), y=0, g=c("b","unseen")))[2]
    check("prediction with an unseen current label (other) and lagged b = manual",
          close(pred, fit_predict(want, "m", data.frame(id=99, site=0, x=3, y=0, now="other", before="b")), 1e-10))
    fitted <- model_fit(fac, frame, bounds, privacy_loss=loss_of(rho=1e20))
    check("calibrated lagged factor: refit = fit", identical(fit_refit(fitted, list(m=fac_formula))$m$states, fitted$m$states))
    check("calibrated: fixed-effect sub-model refits", fit_refit(fitted, list(t="y ~ lag(x, 1) * factor(lag(g, 1)) + factor(g)"))$t$ok)
}

# P18. Design clips, factor labels and contrasts (new surface; Python section clip and formula contrasts).
section_clip_contrast <- function() {
    rows <- read.csv("tests/fixtures/design_rows.csv")
    clip <- list(radius=1.5, center=c(1,0,2), scale=c(2,1,2))
    expected <- list(ols=c(2,2,-3,1), ridge=c(5/18, 283/159, -140/159, 479/477))
    predictions <- list(ols=8, ridge=9427/954)
    for (fixed in c(TRUE, FALSE)) {
        m <- dp_model(list(ols=list("y ~ x1*x2", list(clip=clip)),
                           ridge=list("y ~ x1*x2", list(clip=clip, penalty=list(ridge=.5)))),
                      columns=c(x1=3,x2=2,y=7,w=2), nonnegative="w", weight="w", max_rows=5, fixed=fixed)
        fit <- exact(m, rows)
        for (name in names(expected)) {
            check(sprintf("clipped %s: old literal (fixed=%s)", name, fixed), close(coefs(fit[[name]]), expected[[name]], 3e-13))
            check(sprintf("clipped %s: prediction at the last raw row (fixed=%s)", name, fixed),
                  close(fit_predict(fit, name, rows[nrow(rows), ]), predictions[[name]], 3e-13))
        }
        check(sprintf("clipped terms keep their labels (fixed=%s)", fixed), identical(unlist(fit$ols$terms), c("x1","x2","x1:x2")))
    }
    check("a clip with a zero scale is refused",
          raises(model_plan(dp_model(list(c=list("y ~ x1 + x2", list(clip=list(radius=1, scale=c(1,0))))),
                                     columns=c(x1=3,x2=2,y=7), max_rows=5))))
    # Contrasts: value a·β and standard error √(aᵀΣa).
    set.seed(5)
    d <- data.frame(x=c(-1,0,1,2,0,1), z=c(0,1,1,0,-1,2))
    d$y <- 1 + 2*d$x - d$z + c(.1,-.2,.05,0,.15,-.1)
    a <- c(.25, 1, -.5)
    for (fixed in c(TRUE, FALSE)) {
        m <- dp_model(list(c=list("y ~ x + z", list(response_gram=TRUE, variances=TRUE))), columns=c(x=3,z=2,y=8),
                      max_rows=6, fixed=fixed)
        check(sprintf("contrast estimate at scale 0 = a·lm (fixed=%s)",fixed),
              close(fit_contrast(exact(m, d), "c", list("1"=.25, x=1, z=-.5))[["value"]], sum(a * coef(lm(y ~ x + z, d))), 1e-12))
        nf <- model_fit(m, d, ROW, scale=.001)
        if (nf$c$ok) {
            cov <- nf$c$noise_covariance
            v <- fit_contrast(nf, "c", list("1"=.25, x=1, z=-.5))
            check(sprintf("noisy contrast: value a·β, se √(aᵀΣa) (fixed=%s)", fixed),
                  close(v[["value"]], sum(a * coefs(nf$c)), 1e-12) && close(v[["se"]], sqrt(drop(a %*% cov %*% a)), 1e-12))
        }
    }
    # Rowwise prediction (make_model_inference): the table's rows, mapped, with the prediction last.
    m <- dp_model(list(ols=list("y ~ x1*x2", list(clip=clip))), columns=c(x1=3,x2=2,y=7,w=2), nonnegative="w",
                  weight="w", max_rows=5)
    fit <- exact(m, rows)
    t <- fit_inference(fit, "ols")
    out <- opendplean:::.decode(opendplean:::.call("dyn_invoke", t$handle, opendplean:::.model_pack(m, rows)))
    last <- vapply(out, function(row) unlist(row[[length(row)]]), 0)
    check("rowwise prediction = fit_predict on the same rows", close(last, fit_predict(fit, "ols", rows), 1e-12))
    check("rowwise prediction at the last row = 8", abs(last[nrow(rows)] - 8) < 3e-13)
    mapped <- map(t, opendplean:::.model_bounds(m, list(list(per_group=2))))
    check("rowwise map: the bounds pass through",
          length(mapped) == 1L && identical(mapped[[1L]]$per_group, 2) && !length(mapped[[1L]]$by))
    check("lagged equation: no rowwise prediction",
          raises(fit_inference(model_fit(dp_model(list(a=list("y ~ lag(y, 1)", list(series=list("id","t")))),
                                                  columns=c(y=4), keys=list(id="equality", t="index"), max_rows=8,
                                                  invariants=list(list(by="t", key_range=4))),
                                         data.frame(id=0, t=0:3, y=0:3), list(list(by="id", num_groups=1, per_group=4)),
                                         scale=0), "a")))
    check("contrast without variances: refused",
          raises(fit_contrast(exact(dp_model(list(c="y ~ x"), columns=c(x=3,y=8), max_rows=6), d), "c", list(x=1))))
}

section_moment_estimators <- function() {
    set.seed(3)
    n <- 30
    g <- c("A", "B", "C")[(0:(n - 1)) %% 3 + 1]
    X <- matrix(round(pmin(pmax(rnorm(3 * n), -2.9), 2.9), 3), n, 3)
    X[g == "B", 1] <- X[g == "B", 1] + 1
    y0 <- round(X %*% c(1, -.5, .3) + .2 * rnorm(n), 3); y1 <- round(X %*% c(.2, .4, -.6) + .2 * rnorm(n), 3)
    d <- data.frame(x0 = X[, 1], x1 = X[, 2], x2 = X[, 3], y0 = y0, y1 = y1, g = g)
    cols <- c(x0 = 3, x1 = 3, x2 = 3, y0 = 9, y1 = 9, g = NA)
    fac <- list(g = list(levels = c("A", "B", "C")))
    est <- function(e, f = "x0 ~ x0 + x1 + x2")
        exact(dp_model(list(m = list(f, list(estimator = e))), columns = cols, factors = fac, max_rows = n), d)$m
    s <- est(list(covariance = 0))
    check("R covariance = cov(X)·(n−1)/n", close(s$covariance, cov(X) * (n - 1) / n, 1e-12))
    s <- est(list(lda = "g"))
    mu <- t(sapply(c("A", "B", "C"), function(k) colMeans(X[g == k, ])))
    Sw <- Reduce(`+`, lapply(c("A", "B", "C"), function(k) { Z <- sweep(X[g == k, ], 2, mu[k, ]); t(Z) %*% Z })) / n
    check("R LDA: class means", close(s$means, unname(mu), 1e-12))
    check("R LDA: coefficients Σ⁻¹μ_k", close(s$coefficients, unname(t(solve(Sw, t(mu)))), 1e-9))
    s <- est(list(pls = 3L), "y0 + y1 ~ x0 + x1 + x2")
    ols <- qr.solve(cbind(1, X), cbind(y0, y1))
    check("R PLS with every component = least squares", close(s$coefficients, unname(t(ols[-1, ])), 1e-9))
    s <- exact(dp_model(list(m = list("y0 ~ x0 + x1", list(standard_errors = TRUE))), columns = cols,
                        factors = fac, max_rows = n), d)$m
    want <- summary(stats::lm(y0 ~ x0 + x1, data = d))$coefficients[, 2]
    check("R standard errors on an exact release = lm", close(s$standard_errors, unname(want), 1e-9))
}

section_options <- function() {
    cols <- c(x = 3, y = 20)
    d <- data.frame(x = c(-2, -1, 0, 1, 2, 3), y = c(7, -3, 7, 1, 11, 5))
    err <- tryCatch({ model_fit(dp_model(list(m = list("y ~ x", list(weights = "x"))), columns = cols,
                                         max_rows = 6), d, ROW, scale = 0); "" },
                    error = function(e) conditionMessage(e))
    check("R: an unknown option is refused by name", grepl("unknown equation option 'weights'", err, fixed = TRUE))
    s <- exact(dp_model(list(m = list("y ~ x", list(clip = list(radius = 1e6, center = 0, scale = 2)))),
                        columns = cols, max_rows = 6), d)$m
    check("R: a bare center and scale read as lists of one", isTRUE(s$ok) && close(s$coefficients[["x"]], coef(lm(y ~ x, d))[["x"]], 1e-9))
    fit1 <- function(penalty) exact(dp_model(list(m = list("y ~ x", list(penalty = penalty))), columns = cols, max_rows = 6), d)$m
    lasso <- fit1(list(lasso = 0.5))
    check("R: adaptive weights of one (a bare value) = lasso",
          close(fit1(list(adaptive = list(0.5, 1)))$coefficients, lasso$coefficients, 1e-12))
    check("R: elastic net with l1 ratio 1 = lasso",
          close(fit1(list(elastic_net = c(0.5, 1)))$coefficients, lasso$coefficients, 1e-12))
    m <- dp_model(list(m = "y ~ x"), columns = cols, max_rows = 6)
    err <- tryCatch({ exact(m, d, list(m = list("y ~ x", list(weights = "x")))); "" }, error = function(e) conditionMessage(e))
    check("R: a refit with an unknown option names it", grepl("unknown equation option 'weights'", err, fixed = TRUE))
}

section_sugar_effects <- function() {
    x <- c(-2, -1, 0, 1, 2, 3, .5, -1.5)
    z <- -1 - x + (0:7) %% 3
    y <- 3 + 2 * x - .5 * x^2 + (-1)^(0:7) * .25
    d <- data.frame(x = x, z = z, y = y)
    cols <- c(x = 3, z = 6, y = 20)
    fit1 <- function(f, ...) exact(dp_model(list(m = list(f, list(...))), columns = cols, max_rows = 8), d)$m
    p <- fit1("y ~ poly(x, 2)")
    check("R: poly(x, 2) = lm on raw powers", close(coefs(p), coef(lm(y ~ poly(x, 2, raw = TRUE), d)), 1e-9))
    check("R: poly(x, 2) = x + I(x^2), same fit", isTRUE(p$ok) && length(p$coefficients) == 2 &&
          identical(p$coefficients, fit1("y ~ x + I(x^2)")$coefficients))
    check("R: I(x*z) = lm(y ~ x + I(x*z))", close(coefs(fit1("y ~ x + I(x*z)")), coef(lm(y ~ x + I(x * z), d)), 1e-9))
    xz <- fit1("y ~ x/z")
    check("R: x/z = x + x:z", isTRUE(xz$ok) && length(xz$coefficients) == 2 &&
          identical(xz$coefficients, fit1("y ~ x + x:z")$coefficients))
    f <- exact(dp_model(list(m = list("y ~ x + z", list(standard_errors = TRUE, variances = TRUE, response_gram = TRUE))),
                        columns = cols, max_rows = 8), d)
    l <- lm(y ~ x + z, d)
    V <- vcov(l)
    v <- fit_contrast(f, "m", list(x = 1, z = -1), covariance = "total")
    a <- c(0, 1, -1)
    check("R: contrast with the total covariance = lm", close(v[["value"]], sum(a * coef(l)), 1e-9) &&
          close(v[["se"]], sqrt(drop(t(a) %*% V %*% a)), 1e-9))
    w <- fit_wald(f, "m", list(c(x = 1), list(c(z = 1), .5)))
    L <- rbind(c(0, 1, 0), c(0, 0, 1))
    dd <- L %*% coef(l) - c(0, .5)
    W <- drop(t(dd) %*% solve(L %*% V %*% t(L)) %*% dd)
    check("R: Wald statistic and df = lm", close(w$statistic, W, 1e-8 * W) && w$df == 2)
    check("R: Wald p-value = pchisq", close(w$p_value, pchisq(W, 2, lower.tail = FALSE), 1e-12))
    at <- data.frame(x = c(-1, 0, 2), z = 1, y = 0)
    e <- fit_effects(f, "m", at)
    pr <- predict(l, at, se.fit = TRUE)
    check("R: effects = predict(lm, se.fit = TRUE)", close(e$prediction, pr$fit, 1e-9) && close(e$se, pr$se.fit, 1e-9))
    check("R: R² = summary(lm)", close(f$m$diagnostics$r_squared, summary(l)$r.squared, 1e-9))
    check("R: an unknown term is refused", raises(fit_contrast(f, "m", list(w = 1))))
    d$o <- (0:7) * .5
    fo <- exact(dp_model(list(m = list("y ~ x + offset(o)", list(variances = TRUE))), columns = c(cols, o = 4),
                         max_rows = 8), d)
    at2 <- data.frame(x = c(-1, 0, 2), z = 0, y = 0, o = c(.5, 1, 3))
    eo <- fit_effects(fo, "m", at2, covariance = "noise")
    A <- cbind(1, at2$x)
    check("R: effects with an offset = fit_predict, SEs without the offset column",
          close(eo$prediction, fit_predict(fo, "m", at2), 1e-9) &&
          close(eo$se, sqrt(pmax(diag(A %*% fo$m$noise_covariance %*% t(A)), 0)), 1e-12))
}

section_priors <- function() {
    x <- c(-2, -1, 0, 1, 2, 3, .5, -1.5)
    z <- -1 - x + (0:7) %% 3
    y <- 3 + 2 * x - z + (-1)^(0:7) * .5
    d <- data.frame(x = x, z = z, y = y)
    cols <- c(x = 3, z = 6, y = 20)
    fit1 <- function(...) exact(dp_model(list(m = list("y ~ x + z", list(response_gram = TRUE, ...))),
                                         columns = cols, max_rows = 8), d)$m
    X <- cbind(1, x, z)
    m <- c(1.5, -.5); sd <- c(.4, 2); sigma <- .8
    D <- diag(c(0, 1 / sd^2))
    A <- crossprod(X) / sigma^2 + D
    V <- solve(A)
    mean <- drop(V %*% (crossprod(X, y) / sigma^2 + D %*% c(0, m)))
    s <- fit1(prior = list(mean = m, sd = sd, sigma = sigma))
    check("R: prior posterior mean = conjugate", close(coefs(s), mean, 1e-9))
    check("R: prior posterior covariance = conjugate (exact release)", close(s$posterior$covariance, V, 1e-9))
    check("R: prior N(0, .5²), σ = 1 = ridge 4",
          close(coefs(fit1(prior = list(sd = .5, sigma = 1))), coefs(fit1(penalty = list(ridge = 4))), 1e-9))
    l <- lm(y ~ x + z, d)
    check("R: σ from the release = lm's residual standard error",
          close(fit1(prior = list(mean = m, sd = sd))$posterior$sigma, summary(l)$sigma, 1e-9))
}

section_splines <- function() {
    x <- c(seq(-3, 3, length.out = 21), 3, -.4, 1.7)
    y <- sin(x) + ((seq_along(x) * 7) %% 5 - 2) / 20
    d <- data.frame(x = x, y = y)
    fit1 <- function(formula) exact(dp_model(list(m = formula), columns = c(x = 3, y = 5), max_rows = 30), d)$m
    s <- fit1("y ~ bs(x, knots = c(-1, 0.5), Boundary.knots = c(-3, 3))")
    l <- lm(y ~ splines::bs(x, knots = c(-1, .5), Boundary.knots = c(-3, 3)), d)
    check("R: bs(x, knots, Boundary.knots) = lm(y ~ splines::bs(...))", close(coefs(s), unname(coef(l)), 1e-8))
    s <- fit1("y ~ bs(x, knots = c(-1.5, 0, 1.5), degree = 2)")
    l <- lm(y ~ splines::bs(x, knots = c(-1.5, 0, 1.5), degree = 2, Boundary.knots = c(-3, 3)), d)
    check("R: bs(x, degree = 2) with the column bound as boundary = splines::bs", close(coefs(s), unname(coef(l)), 1e-8))
    # s(x, k = 6, sp = 2): the cubic basis with two even interior knots and λ D'D
    X <- cbind(1, splines::bs(x, knots = c(-1, 1), Boundary.knots = c(-3, 3)))
    D <- diff(diag(6), differences = 2)[, -1]
    P <- matrix(0, 6, 6); P[-1, -1] <- 2 * crossprod(D)
    s <- fit1("y ~ s(x, k = 6, sp = 2)")
    check("R: s(x, k, sp) = solve(X'X + λD'D, X'y)", close(coefs(s), drop(solve(crossprod(X) + P, crossprod(X, y))), 1e-8))
}

section_distributional <- function() {
    set.seed(5)
    n <- 45
    x <- runif(n, -2, 2); z <- runif(n, -1, 1); sx <- round(runif(n, .2, .5), 2)
    g <- rep(c("A", "B", "C"), length.out = n)
    xo <- pmin(pmax(x + sx * rnorm(n), -4), 4)
    y <- pmin(pmax(1 + 2 * x - z + .3 * rnorm(n), -12), 12)
    y2 <- pmin(pmax(-1 + x + z + c(A = .1, B = .5, C = 1.5)[g] * rnorm(n), -9), 9)
    d <- data.frame(x = xo, z = z, sx = sx, y = y, y2 = y2, g = g)
    m <- function(eqs) dp_model(eqs, columns = c(x = 4, z = 1, sx = 1, y = 12, y2 = 9, g = NA), max_rows = n,
                                factors = list(g = list(levels = c("A", "B", "C"))))
    X <- cbind(1, xo, z)
    f <- exact(m(list(m = list("y + y2 ~ x + z", list(response_gram = TRUE)))), d)$m
    R <- cbind(y, y2) - X %*% qr.solve(X, cbind(y, y2))
    check("R: residual correlation = cor(residuals)",
          close(do.call(rbind, f$diagnostics$residual_correlation), cor(R), 1e-9))
    f <- exact(m(list(m = "y ~ me(x, sx) + z")), d)$m
    A <- crossprod(X); A[2, 2] <- A[2, 2] - sum(sx^2)
    check("R: me(x, sx) = the moment-corrected normal equations", close(coefs(f), drop(solve(A, crossprod(X, y))), 1e-8))
    f <- exact(m(list(m = list("y2 ~ x + z", list(sigma = "g")))), d)$m
    w <- rep(1, n)
    for (i in 1:200) {
        b <- drop(solve(crossprod(X, w * X), crossprod(X, w * y2)))
        r <- y2 - X %*% b
        s2 <- tapply(r^2, g, mean)
        w <- as.numeric(1 / s2[g])
    }
    check("R: sigma = 'g' is feasible GLS with sigma_g^2 = RSS_g / n_g", close(coefs(f), b, 1e-7))
    check("R: one residual sd per level", close(unlist(f$sigma)[c("A", "B", "C")], sqrt(s2[c("A", "B", "C")]), 1e-7))
}

sections <- list(section_weights, section_extreme, section_iv, section_two_equations, section_factors,
                 section_configured, section_fixture, section_linear_models, section_factor_rows,
                 section_workload, section_grouped, section_offset_panels, section_mixed_ragged,
                 section_site_panels, section_temporal, section_grouped_factors, section_lagged_covariance,
                 section_clip_contrast, section_clamp, section_improvements,
                 section_moment_estimators, section_options, section_sugar_effects, section_priors, section_splines, section_distributional)
for (section in sections) section()
cat("R model suite:", .checks, "checks passed\n")
