library(opendplean)
stopifnot(identical(names(formals(make_noisy_top_k)),
                    c("input_domain", "input_metric", "scale", "k", "algorithm", "negate")),
          identical(formals(then_noisy_max)$negate, FALSE))
fails <- function(expr, pattern = NULL) {
    err <- tryCatch({ force(expr); NULL }, error = identity)
    inherits(err, "error") && (is.null(pattern) || grepl(pattern, conditionMessage(err), fixed = TRUE))
}

# Exact interchange, including values R cannot represent in a double.
d <- int_domain("i64")
t <- make_identity(d, absolute_distance())
stopifnot(identical(invoke(t, "-9223372036854775808"), "-9223372036854775808"),
          identical(invoke(t, "9223372036854775807"), "9223372036854775807"),
          fails(invoke(t, "9223372036854775808")),
          fails(invoke(t, NA_real_)),
          !member(d, 1.5), member(d, "-9223372036854775808"))
u <- make_identity(vector_domain(int_domain("u64"), size = 2), l1_distance())
stopifnot(identical(invoke(u, c("0", "18446744073709551615")), c("0", "18446744073709551615")),
          fails(invoke(u, c("0", "18446744073709551616"))))
d <- int_domain(bounds = c(-5, 5))
s <- make_space(d, absolute_distance())
t <- make_identity(s)
stopifnot(member(d, 5), !member(d, 6), identical(invoke(t, 3), 3),
          identical(map(t, 2), 2), check(t, 2, 2), !check(t, 2, 1),
          space_equal(s, input_space(t)), fails(invoke(t, 6)))
m <- chain(t, then_laplace(2))
stopifnot(check(m, 1, 1), !check(m, 1, .1),
          is.numeric(invoke(m, 2)), allows(map(m, 1), 1),
          is.numeric(delta(map(m, 1), c(1, 2))))
stopifnot(fails(chain(t, make_identity(int_domain(), absolute_distance())), "DomainMismatch"))
rr <- make_randomized_response_bool(.75)
stopifnot(is.logical(invoke(rr, TRUE)), check(rr, TRUE, 2), !check(rr, TRUE, .1), check(rr, FALSE, 0))
p <- make_composition(list(postprocess(rr, as.integer), rr))
release <- invoke(p, TRUE)
stopifnot(length(release) == 2L, is.integer(release[[1L]]), is.logical(release[[2L]]))
# Reference lifetime through composition and collection.
rm(t, rr, p); gc()
stopifnot(check(m, 1, 1), is.numeric(invoke(m, 2)))

f <- float_domain("f32")
ft <- make_identity(vector_domain(f), l1_distance("f32"))
stopifnot(identical(invoke(ft, c(.5, 1.25)), c(.5, 1.25)), fails(invoke(ft, .1)),
          fails(invoke(ft, c(0, 1e100)), "binary32"),
          fails(float_domain("f32", bounds = c(-1e100, 0)), "binary32"))
f64 <- make_identity(vector_domain(float_domain()), l1_distance("f64"))
stopifnot(identical(invoke(f64, c(-0.5, 0, 1.5)), c(-0.5, 0, 1.5)),
          identical(invoke(f64, 1:3), c(1, 2, 3)),
          member(vector_domain(float_domain(nan = TRUE)), c(-0.5, NaN)),
          fails(invoke(f64, c(1, NA_real_)), "NA"),
          fails(invoke(f64, list()), "vector"),
          fails(invoke(f64, factor("1")), "vector"),
          fails(invoke(f64, structure(1, class = "integer64")), "vector"))
stopifnot(fails(with_approx_dp(privacy_guarantee(), 1, 0)))
enable_features("honest-but-curious")
g <- with_zCDP(privacy_guarantee(), .5)
stopifnot(allows_zcdp(g, 1), !allows_zcdp(g, .1))
# Do not discard numeric classes with a non-binary64 representation.
encoded <- structure(1, class = "integer64")
stopifnot(fails(allows(g, encoded), "invalid budget"),
          fails(allows_zcdp(g, encoded), "invalid budget"),
          fails(privacy_budget(renyiDP = structure(c(4, 1, 0), class = "integer64")),
                "invalid budget"))
classed_curve <- with_renyiDP(privacy_guarantee(), function(orders)
    structure(rep(.125, length(orders)), class = "integer64"))
stopifnot(!allows(classed_curve, privacy_budget(renyiDP = c(4, 1, 0))))
disable_features("honest-but-curious")

# The mutable accountant shares updates across aliases; snapshots are immutable.
gaussian <- make_gaussian(float_domain(), absolute_distance("f64"), 2)
g <- map(gaussian, 2)
a <- privacy_accountant(g, c(2, 4, 8))
snapshot <- accountant_guarantee(a)
alias <- a
accountant_add(alias, g)
stopifnot(allows_zcdp(snapshot, .5), allows_zcdp(accountant_guarantee(a), 1),
          !allows_zcdp(accountant_guarantee(a), .5), is.finite(invoke(gaussian, 0)))
# A callback may attempt to update the same accountant during tabulation.
# Reject the nested update and leave the outer update atomic.
enable_features("honest-but-curious")
base <- with_renyiDP(privacy_guarantee(), function(orders) orders / 8)
a <- privacy_accountant(base, c(2, 4, 8))
rejected <- logical()
incoming <- with_renyiDP(privacy_guarantee(), function(orders) {
    rejected <<- c(rejected, fails(accountant_add(a, base), "already in progress"))
    orders / 8
})
disable_features("honest-but-curious")
accountant_add(a, incoming)
stopifnot(length(rejected) > 0, all(rejected),
          allows(accountant_guarantee(a), privacy_budget(renyiDP = c(4, 1, 0))),
          !allows(accountant_guarantee(a), privacy_budget(renyiDP = c(4, .99, 0))))
accountant_add(a, base)
stopifnot(allows(accountant_guarantee(a), privacy_budget(renyiDP = c(4, 1.5, 0))))
# Staircase scale, shell width, and initial radius are separate ABI arguments.
stair <- chain(make_space(vector_domain(int_domain(), size = 2), linf_distance()),
               then_k_norm_staircase(.5, 2, 1))
stopifnot(check(stair, 2, .5), !check(stair, 3, .5),
          check(stair, 3, 1), length(invoke(stair, c(0, 0))) == 2L)
stair <- chain(make_space(vector_domain(float_domain(), size = 2), l1_distance("f64")),
               then_k_norm_staircase(.5, .5, .25))
stopifnot(check(stair, .5, .5), !check(stair, .75, .5),
          check(stair, .75, 1), length(invoke(stair, c(0, 0))) == 2L)

# Selection handles scores beyond R's exact numeric range and exposes the
# native zero-based index convention.
scores <- make_space(vector_domain(int_domain("u64"), size = 2),
                     linf_distance("f64", monotonic = TRUE))
top <- chain(scores, then_noisy_top_k(scale = 1, k = 2, algorithm = "exponential"))
stopifnot(identical(sort(invoke(top, c("18446744073709551615", "18446744073709551614"))), c(0, 1)),
          allows_zcdp(map(top, 1.5), .25), !allows_zcdp(map(top, 1.5), .249))
# Trusted callbacks survive garbage collection and propagate failure safely.
d <- int_domain("i8", c(-4, 4))
metric <- absolute_distance()
stopifnot(fails(make_user_transformation(d, metric, d, metric, function(x) -x, identity)))
enable_features("unproven")
stopifnot(fails(opendplean:::.make_user_measurement(d, metric, identity, identity, "int"),
                "honest-but-curious"))
disable_features("unproven")
enable_features("honest-but-curious")
plugin <- make_user_transformation(d, metric, d, metric, function(x) -x, identity)
verified <- make_laplace(d, metric, 2)
external <- make_user_measurement(d, metric, function(x) invoke(verified, x),
                                  function(s) map(verified, s), "int")
broken <- make_user_transformation(d, metric, d, metric, function(x) stop("callback failure"), identity)
bad_map <- make_user_measurement(d, metric, identity, function(s) .5, "int")
curve <- with_renyiDP(privacy_guarantee(), function(a) a / 2)
disable_features("honest-but-curious")
composed <- chain(plugin, external)
rm(plugin, external); gc()
stopifnot(check(composed, 1, .5), is.numeric(invoke(composed, 3)),
          fails(invoke(broken, 0), "Callback"), fails(map(bad_map, 1), "Callback"),
          allows(curve, privacy_budget(renyiDP = c(4, 2, 0))))
# Native state is shared across R aliases and survives postprocessing failure.
cheap <- make_laplace(d, metric, 4)
comp <- make_adaptive_composition(d, metric, 1, list(.25, .5))
q <- invoke(comp, -4)
alias <- q
stopifnot(fails(query(q, verified), "FailedFunction"), is.numeric(query(alias, cheap)),
          is.numeric(query(q, verified)), fails(query(alias, cheap), "FailedFunction"))
odo <- make_fully_adaptive_composition(d, metric)
q <- invoke(odo, -4)
stopifnot(fails(query(q, postprocess(verified, function(x) stop("postprocess failure")))))
query(q, cheap)
stopifnot(fits(privacy_loss(q, 1), .75), !fits(privacy_loss(q, 1), .74))
filter <- make_privacy_filter(odo, 1, .5)
q <- invoke(filter, -4)
query(q, verified)
stopifnot(fails(query(q, cheap), "FailedFunction"), fits(privacy_loss(q, 1), .5))

# Cross-measure admission and ownership of returned child handles.
rdp_cap <- privacy_budget(renyiDP = c(4, .5, 0))
parent <- invoke(make_privacy_filter(odo, 1, rdp_cap), -4)
child <- query(parent, filter)
stopifnot(fits(privacy_loss(parent, 1), rdp_cap),
          !fits(privacy_loss(parent, 1), privacy_budget(renyiDP = c(4, .49, 0))),
          fails(query(parent, filter)), fits(privacy_loss(child, 1), 0))
rm(parent); gc()
stopifnot(is.numeric(query(child, verified)), fits(privacy_loss(child, 1), .5))


# Maps, thresholding, and Poisson sampling use native rather than R dispatch.
threshold <- make_laplace_threshold(map_domain(int_domain(), int_domain()),
                                   l01inf_distance(), scale = 0, threshold = 3)
stopifnot(identical(invoke(threshold, list(list(9, 3), list(1, 4))), list(list(1, 4))))
# Binary32 map thresholds and binary64 partition distances are independent.
fd <- map_domain(int_domain("u16"), float_domain("f32"))
fl <- make_laplace_threshold(fd, l01inf_distance("f64"), 0, -2.5)
stopifnot(identical(invoke(fl, list(list(1, -3), list(2, -2.5), list(3, 0))),
                    list(list(1, -3))))
fg <- make_gaussian_threshold(fd, l02inf_distance(), 2, 8)
stopifnot(check(fg, c(2, 1.5, 1), privacy_budget(zCDP = c(.25, .01))),
          !check(fg, c(2, 1.5, 1), privacy_budget(zCDP = c(.249, .01))),
          identical(invoke(fg, list()), list()))
enable_features("honest-but-curious")
zero <- with_approx_dp(privacy_guarantee(), 0, 0)
unit <- with_approx_dp(privacy_guarantee(), 0, 1)
count <- make_user_measurement(vector_domain(d), symmetric_distance(), length,
    function(distance) if (distance == 0) zero else unit, "int")
disable_features("honest-but-curious")
stopifnot(invoke(make_poisson(count, 0), c(1, 1, 2)) == 0,
          invoke(make_poisson(count, 1), c(1, 1, 2)) == 3,
          check(make_poisson(count, .25), 1, c(0, .25)))

# R's lazy evaluation must not skip native invocation or earlier postprocessors.
events <- character()
enable_features("honest-but-curious")
observed <- make_user_measurement(d, metric, function(x) {
    events <<- c(events, "native")
    invoke(verified, x)
}, function(s) map(verified, s), "int")
disable_features("honest-but-curious")
processed <- postprocess(postprocess(observed, function(x) {
    events <<- c(events, "first")
    x
}), function(x) {
    events <<- c(events, "second")
    42
})
stopifnot(invoke(processed, 1) == 42,
          identical(events, c("native", "first", "second")),
          fails(invoke(processed, 100), "FailedFunction"))
# Nested composition must preserve release shape and each leaf's postprocessor.
events <- character()
nested <- make_composition(list(processed, pair(postprocess(observed, function(x) "done"), verified)))
result <- invoke(nested, 1)
stopifnot(identical(result[[1L]], 42), identical(result[[2L]][[1L]], "done"),
          is.numeric(result[[2L]][[2L]]),
          identical(events, c("native", "native", "first", "second")))
# The callback factory retains the function, not the whole constructor frame.
# A captured environment must be collected when the last native owner dies.
collected <- FALSE
mark_collected <- function(e) collected <<- TRUE
make_callback <- function() {
    state <- new.env()
    reg.finalizer(state, mark_collected)
    function(x) { state; x }
}
local({
    enable_features("honest-but-curious")
    m <- make_user_transformation(d, metric, d, metric, make_callback(), identity)
    disable_features("honest-but-curious")
    stopifnot(invoke(m, 1) == 1)
})

local({
    bounds <- c(x=1,z=1,w=1,y=4,u=4)
    domain <- moments_domain(bounds, 8, fixed=FALSE)
    formulas <- list(first=y ~ x + z, second=u ~ x + w)
    plan <- dp_lm_plan(formulas, domain)
    reversed <- dp_lm_plan(list(second=u ~ x + w, first=y ~ x + z, duplicate=y ~ x + z), domain)
    rows <- expand.grid(x=c(-1,1), z=c(-1,1), w=c(-1,1))
    rows$y <- with(rows, x+z)
    rows$u <- with(rows, x+w)
    physical <- invoke(plan$transformation, rows)
    dense <- dp_lm_plan(cbind(y,u) ~ x + z + w, domain)
    stopifnot(length(physical) == 15L, identical(physical, invoke(reversed$transformation, rows)),
              length(invoke(dense$transformation, rows)) == 18L)
    draw <- physical + seq_along(physical)/1024
    moments <- dp_lm_moments(plan, draw, .25)
    same_draw <- invoke(dp_lm_measurement(plan, 0, TRUE), rows)
    for (name in names(formulas)) {
        target <- dp_lm_plan(formulas[[name]], domain)
        projected <- dp_lm_project(target, moments)
        state <- dp_lm_refit(target, projected)
        direct <- dp_lm_refit(target, moments)
        stopifnot(isTRUE(all.equal(coef(state), coef(direct))), projected$noise$size == 15L,
                  length(dp_lm_refit(target, moments, alpha=c(0,2))) == 2L,
                  isTRUE(all.equal(coef(same_draw$model[[name]]),
                      coef(dp_lm_refit(target, same_draw$moments)))))
    }
    stopifnot(fails(dp_lm_project(dp_lm_plan(y ~ w, domain), moments)))
    fit <- dp_lm(formulas, rows, unit_of(contributions=1), loss_of(rho=1e8),
                 bounds=bounds, max_rows=8, retain_moments=TRUE)
    stopifnot(identical(names(fit$model), names(formulas)),
              length(predict(fit$model$first, rows)) == nrow(rows),
              length(coef(dp_lm_refit(fit, formula=y ~ x, alpha=2))) == 2L)
})

local({
    bounds <- c(x=1,z1=1,z2=1,d=5,y=21)
    domain <- moments_domain(bounds, 16, fixed=FALSE)
    rows <- expand.grid(x=c(-1,1), z1=c(-1,1), z2=c(-1,1), v=c(-1,1))
    rows$d <- with(rows, x+z1+2*z2+v)
    rows$y <- with(rows, 1+2*x+3*d+2*v+2*z1-z2)
    data <- rows[names(bounds)]
    formulas <- list(iv=y ~ x + iv(d, z1 + z2), first=d ~ x + z1 + z2,
                     reduced=y ~ x + z1 + z2, ols=y ~ x + d)
    one <- dp_lm_plan(formulas$iv, domain)
    redundant <- dp_lm_plan(formulas[1:3], domain)
    plan <- dp_lm_plan(formulas, domain)
    physical <- invoke(plan$transformation, data)
    stopifnot(length(invoke(one$transformation, data)) == 18L, length(physical) == 20L,
              identical(invoke(one$transformation, data), invoke(redundant$transformation, data)),
              identical(delta(map(dp_lm_measurement(one,1),1),c(0,1,2)),
                        delta(map(dp_lm_measurement(redundant,1),1),c(0,1,2))))
    moments <- dp_lm_moments(plan, physical)
    fitted <- dp_lm_refit(plan, moments)
    close <- function(x,y) isTRUE(all.equal(x,y,tolerance=2e-12,check.attributes=FALSE))
    direct <- invoke(dp_lm_measurement(plan,0), data)
    retained <- invoke(dp_lm_measurement(plan,0,TRUE), data)
    stopifnot(close(coef(direct$iv),coef(fitted$iv)),
              close(coef(retained$model$iv),coef(dp_lm_refit(plan,retained$moments)$iv)),
              close(coef(invoke(dp_lm_measurement(one,0),data)),coef(fitted$iv)))
    stopifnot(close(coef(fitted$iv),c(1,2,3)), close(coef(fitted$ols),c(1,5/3,10/3)),
              close(coef(dp_lm_refit(dp_lm_plan(y ~ x + iv(d,z1), domain), moments)),c(1,0,5)),
              close(coef(dp_lm_refit(dp_lm_plan(y ~ 0 + x + iv(d,z1+z2), domain), moments)),c(2,3)),
              length(coef(dp_lm_refit(dp_lm_plan(y ~ 0 + iv(d,z1+z2), domain), moments))) == 1L)
    noisy <- dp_lm_moments(plan, physical + seq_along(physical)/1024, .25)
    state <- dp_lm_refit(plan, noisy)$iv
    s <- dp_lm_project(one, noisy)$summary
    a <- rbind(c(s$mass,s$feature_sums),cbind(s$feature_sums,s$feature_gram))
    h <- c(s$response_sums[1L],s$feature_response[1L,])
    q <- c(s$response_sums[2L],s$feature_response[2L,])
    b <- cbind(a[,1:2],h)
    expected <- solve(crossprod(b,solve(a,b)),crossprod(b,solve(a,q)))
    stopifnot(close(coef(state),as.vector(expected)))
    bad <- dp_lm_moments(one, invoke(one$transformation,data))
    bad$statistics[7L] <- -16
    stopifnot(is.null(dp_lm_refit(one,bad)))
    collinear <- data
    collinear$z2 <- collinear$z1
    collinear$d <- with(rows, x+3*z1+v)
    collinear$y <- with(rows, 1+2*x+3*(x+3*z1+v)+2*v+z1)
    stopifnot(is.null(dp_lm_refit(one,dp_lm_moments(one,invoke(one$transformation,collinear)))))
    failed <- dp_lm_refit(plan,dp_lm_moments(plan,invoke(plan$transformation,collinear)))
    stopifnot(is.null(failed$iv), all(vapply(failed[-1L], inherits, TRUE, "odp_linear_state")))
    direct_failed <- invoke(dp_lm_measurement(plan,0),collinear)
    stopifnot(is.null(direct_failed$iv), all(vapply(direct_failed[-1L], inherits, TRUE, "odp_linear_state")))
    unidentified <- data
    unidentified$d <- unidentified$x
    unidentified$y <- 1+2*unidentified$x
    stopifnot(is.null(dp_lm_refit(one,dp_lm_moments(one,invoke(one$transformation,unidentified)))),
              fails(dp_lm_plan(y ~ iv(d,z1+z1),domain)),
              fails(dp_lm_plan(y ~ z1 + iv(d,z1),domain)),
              fails(dp_lm_plan(y ~ iv(d,z1) + iv(d,z2),domain)),
              fails(dp_lm_plan(y ~ iv(d,missing),domain)),
              fails(dp_lm_plan(formulas$iv,domain,alpha=1)),
              fails(dp_lm_plan(formulas$iv,domain,weight="x")),
              fails(dp_lm_plan(formulas$iv,domain,design_clip=list(radius=1))))
    gram_plan <- dp_lm_plan(formulas, domain, response_gram=TRUE)
    gram_release <- dp_lm_moments(gram_plan,invoke(gram_plan$transformation,data))
    iv_state <- dp_lm_refit(gram_plan,gram_release)$iv
    structural <- dp_lm_project(dp_lm_plan(y ~ x+d,domain,response_gram=TRUE),gram_release)
    stopifnot(close(dp_lm_residual_crossproducts(structural,iv_state),matrix(144)))
    retained <- structure(list(model=dp_lm_refit(gram_plan,gram_release), moments=gram_release,
                               plan=gram_plan), class="odp_retained_linear_fit")
    stopifnot(close(dp_lm_residual_crossproducts(retained,"iv"),matrix(144)),
              close(dp_lm_residual_crossproducts(retained,"ols"),
                    dp_lm_residual_crossproducts(structural,retained$model$ols)),
              fails(dp_lm_residual_crossproducts(retained)))
    gram_one <- dp_lm_plan(formulas$iv,domain,response_gram=TRUE)
    one_release <- dp_lm_moments(gram_one,invoke(gram_one$transformation,data))
    retained_one <- structure(list(model=dp_lm_refit(gram_one,one_release), moments=one_release,
                                   plan=gram_one), class="odp_retained_linear_fit")
    stopifnot(close(dp_lm_residual_crossproducts(retained_one),matrix(144)))
    retained_one$model <- NULL
    stopifnot(fails(dp_lm_residual_crossproducts(retained_one)))
    public_iv <- dp_lm(formulas$iv, data, unit_of(contributions=1), loss_of(rho=1e12),
                       bounds=bounds, max_rows=16, retain_moments=TRUE, response_gram=TRUE)
    public_structural <- dp_lm_project(dp_lm_plan(y ~ x+d,domain,response_gram=TRUE),public_iv$moments)
    stopifnot(close(dp_lm_residual_crossproducts(public_iv),
                    dp_lm_residual_crossproducts(public_structural,public_iv$model)))
    fit <- dp_lm(formulas, data, unit_of(contributions=1), loss_of(rho=1e12),
                 bounds=bounds, max_rows=16, retain_moments=TRUE)
    stopifnot(identical(names(fit$model),names(formulas)),
              length(predict(fit$model$iv,data)) == nrow(data),
              length(coef(dp_lm_refit(fit,formula=y ~ x + iv(d,z1)))) == 3L)
    data$g <- ifelse(rows$v < 0, "A", "B")
    factor_fit <- dp_lm(y ~ x + factor(g) + iv(d,z1+z2), data,
        unit_of(contributions=1), loss_of(rho=1e12), bounds=c(bounds,g=NA), max_rows=16,
        schema=list(g=list(levels=c("A","B"),other="B")))
    stopifnot(isTRUE(all.equal(unname(coef(factor_fit)), c(-1,2,4,3), tolerance=.01)))
    factor_domain <- moments_domain(c(bounds,g=NA),16,FALSE,
                                    schema=list(g=list(levels=c("A","B"),other="B")))
    mixed <- dp_lm_plan(list(ols=y ~ x, iv=y ~ x + factor(g) + iv(d,z1+z2)),factor_domain)
    stopifnot(!is.null(mixed$design_rows), length(mixed$mapped_requests) > 0L,
              close(coef(dp_lm_refit(mixed,dp_lm_moments(mixed,invoke(mixed$transformation,data)))$iv),
                    c(-1,2,4,3)))
})

local({
    bounds <- c(g=NA, h=NA, y=10)
    schema <- list(g=list(levels=c("A","B"),other="B"), h=list(levels=c("C","D"),other="D"))
    domain <- moments_domain(bounds,8,fixed=FALSE,schema=schema)
    data <- data.frame(g=c("A","B","A","B"), h=c("C","C","D","D"), y=c(1,2,3,5))
    plan <- dp_lm_plan(y ~ factor(g)*factor(h),domain,response_gram=TRUE)
    moments <- dp_lm_moments(plan,invoke(plan$transformation,data),scale=.25)
    state <- dp_lm_refit(plan,moments)
    close <- function(x,y) isTRUE(all.equal(x,y,tolerance=1e-12,check.attributes=FALSE))
    stopifnot(close(coef(state),c(1,1,2,1)), close(predict(state,data),data$y),
              close(predict(state,data.frame(g=NA,h="unknown")),5),
              close(dp_lm_residual_crossproducts(moments,state),matrix(0)),
              close(coef(dp_lm_refit(plan,dp_lm_project(plan,moments))),coef(state)))
    row_predictions <- invoke(dp_lm_predict_rows(state,domain),data)
    stopifnot(close(vapply(row_predictions, function(row) tail(row,1)[[1]], numeric(1)), data$y))
    changed <- schema
    changed$h$levels <- rev(changed$h$levels)
    wrong <- dp_lm_plan(y ~ factor(g)*factor(h),moments_domain(bounds,8,FALSE,schema=changed),
                        response_gram=TRUE)
    stopifnot(fails(dp_lm_refit(wrong,moments)))
    stopifnot(fails(dp_lm_plan(y ~ 0 + factor(g) + factor(h),domain),"hierarchical"),
              fails(dp_lm_plan(y ~ factor(g):factor(h),domain),"hierarchical"))
    private <- dp_lm(y ~ factor(g)*factor(h),data,unit_of(contributions=1),loss_of(rho=1e12),
                     bounds=bounds,max_rows=8,schema=schema,response_gram=TRUE,retain_moments=TRUE)
    stopifnot(close(coef(dp_lm_refit(private)),coef(private$model)),
              isTRUE(all.equal(as.numeric(predict(private$model,data)),data$y,tolerance=.01)))
    triple <- expand.grid(g=c("A","B"),h=c("C","D"),k=c("E","F"))
    triple$y <- with(triple, 1 + 2*(g=="B") + 3*(h=="D") + 4*(k=="F") +
                     5*(g=="B")*(h=="D") + 6*(g=="B")*(k=="F") +
                     7*(h=="D")*(k=="F") + 8*(g=="B")*(h=="D")*(k=="F"))
    triple_schema <- c(schema, list(k=list(levels=c("E","F"),other="F")))
    triple_domain <- moments_domain(c(g=NA,h=NA,k=NA,y=40),8,FALSE,schema=triple_schema)
    stopifnot(fails(dp_lm_plan(y ~ factor(g)*factor(h) + factor(k) +
                               factor(g):factor(h):factor(k), triple_domain), "hierarchical"))
    three <- dp_lm_plan(y ~ factor(g)*factor(h)*factor(k),triple_domain)
    three_fit <- dp_lm_refit(three,dp_lm_moments(three,invoke(three$transformation,triple)))
    stopifnot(close(predict(three_fit,triple),triple$y))
})

local({
    bounds <- c(g=NA,h=NA,y=12)
    schema <- list(g=list(levels=c("g0","g1"),other="g0"),
                   h=list(levels=c("h0","h1","h2"),other="h0"))
    domain <- moments_domain(bounds,6,FALSE,schema=schema)
    data <- data.frame(g=rep(c("g0","g1"),each=3), h=rep(c("h0","h1","h2"),2),
                       y=c(1,4,6,3,12,4))
    full <- dp_lm_plan(y ~ factor(g)*factor(h),domain)
    release <- dp_lm_moments(full,invoke(full$transformation,data),scale=.25)
    close <- function(x,y) isTRUE(all.equal(x,y,tolerance=1e-12,check.attributes=FALSE))
    h <- dp_lm_plan(y ~ factor(h),domain)
    g <- dp_lm_plan(y ~ factor(g),domain)
    hm <- dp_lm_project(h,release)
    hfit <- dp_lm_refit(h,hm)
    stopifnot(close(coef(hfit),c(2,6,3)),
              identical(names(coef(hfit)),c("(Intercept)","factor(h)[h1]","factor(h)[h2]")),
              close(predict(hfit,data),c(2,8,5,2,8,5)),
              close(coef(dp_lm_refit(g,dp_lm_project(g,release))),c(11/3,8/3)),
              hm$noise$size == release$noise$size,
              close(coef(dp_lm_refit(h,hm,1)),c(3.8,2.8,.8)))
    additive <- dp_lm_plan(y ~ factor(g)+factor(h),domain)
    intercept <- dp_lm_plan(y ~ 1,domain)
    stopifnot(close(coef(dp_lm_refit(additive,dp_lm_project(additive,release))),c(2-4/3,8/3,6,3)),
              close(coef(dp_lm_refit(intercept,dp_lm_project(intercept,release))),5))
    enriched <- dp_lm_plan(list(full=y ~ factor(g)*factor(h), h=y ~ factor(h)),domain)
    stopifnot(identical(invoke(enriched$transformation,data),invoke(full$transformation,data)),
              identical(delta(map(dp_lm_measurement(enriched,1),1),c(0,1,2)),
                        delta(map(dp_lm_measurement(full,1),1),c(0,1,2))))
    for (change in list(list(levels=c("h1","h0","h2")), list(reference="h1"), list(other="h1"))) {
        changed <- schema
        changed$h[names(change)] <- change
        wrong <- dp_lm_plan(y ~ factor(h),moments_domain(bounds,6,FALSE,schema=changed))
        stopifnot(fails(dp_lm_project(wrong,release)))
    }
    renamed <- moments_domain(c(other=NA,h=NA,y=12),6,FALSE,schema=list(other=schema$g,h=schema$h))
    stopifnot(fails(dp_lm_project(dp_lm_plan(y ~ factor(h),renamed),release),"named columns"))
    extended <- moments_domain(c(x=2,bounds),6,FALSE,schema=schema)
    stopifnot(fails(dp_lm_plan(y ~ 0+x+x:factor(g)+x:factor(h),extended),"hierarchical"))
    dp_lm_plan(y ~ x+x:factor(g)+x:factor(h),extended)
    dp_lm_plan(y ~ 0+x+x:factor(g),extended)
    dp_lm_plan(list(g=y ~ 0+x:factor(g),h=y ~ 0+x:factor(h)),extended)
    joint_domain <- moments_domain(c(bounds,u=25),6,FALSE,schema=schema)
    data$u <- 2*data$y+1
    models <- list(a=y ~ factor(g),b=u ~ factor(h))
    joint <- dp_lm_plan(models,joint_domain)
    reorder <- dp_lm_plan(list(b=models$b,a=models$a,c=models$a),joint_domain)
    physical <- invoke(joint$transformation,data)
    stopifnot(!is.null(joint$design_rows),length(joint$mapped_requests) > 0,
              identical(invoke(reorder$transformation,data),physical),
              identical(delta(map(dp_lm_measurement(reorder,1),1),c(0,1,2)),
                        delta(map(dp_lm_measurement(joint,1),1),c(0,1,2))))
    clean <- invoke(dp_lm_measurement(joint,0,retain_moments=TRUE),data)
    stopifnot(identical(clean$model,dp_lm_refit(joint,clean$moments)))
    draw <- physical + seq_along(physical)/1024
    retained <- dp_lm_moments(joint,draw,scale=.25)
    states <- dp_lm_refit(joint,retained)
    decoder_indices <- list(a=list(c(0,1),1,c(5,6),1,6),
                            b=list(c(0,1),3,4,c(7,8,9),3,numeric(0),4,8,9))
    for (name in names(models)) {
        target <- dp_lm_plan(models[[name]],joint_domain)
        selected <- dp_lm_project(target,retained)
        s <- selected$summary
        gram <- rbind(c(s$mass,s$feature_sums), cbind(s$feature_sums,s$feature_gram))
        expected <- solve(gram,c(s$response_sums,s$feature_response[1,]))
        stopifnot(close(coef(dp_lm_refit(target,selected)),coef(states[[name]])),
                  close(coef(states[[name]]),expected),
                  selected$noise$size == length(physical), length(physical) == 10L)
        indices <- decoder_indices[[name]]
        entry <- function(i) list(index=i,negative=FALSE,numerator=1,denominator=1)
        stopifnot(identical(selected$noise$rows,lapply(indices,function(ids) lapply(ids,entry))),
                  identical(selected$statistics,vapply(indices,function(ids) sum(draw[ids+1L]),0.)))
    }
    workload <- dp_moment_workload(output_domain(joint$design_rows),requests=joint$mapped_requests)
    rebound <- dp_lm_plan(models,joint_domain,transformation=workload,design_rows=joint$design_rows)
    stopifnot(identical(invoke(rebound$transformation,data),physical),
              close(coef(dp_lm_refit(rebound,retained)$a),coef(states$a)),
              fails(dp_lm_plan(models,joint_domain,transformation=workload,
                               design_rows=dp_lm_plan(models$a,joint_domain)$design_rows)))
    stopifnot(fails(dp_lm_project(dp_lm_plan(y ~ factor(h),joint_domain),retained)))
    iv_domain <- moments_domain(c(g=NA,h=NA,z=2,d=3,y=12,u=25),6,FALSE,schema=schema)
    iv_data <- data.frame(g=data$g,h=data$h,z=c(0,1,2,2,0,1))
    iv_data$d <- iv_data$z + (iv_data$g == "g1")
    iv_data$y <- 1+2*(iv_data$g == "g1")+3*iv_data$d
    iv_data$u <- 2*iv_data$y+1
    iv_joint <- dp_lm_plan(list(iv=y ~ factor(g)+iv(d,z),ols=u ~ factor(h)),iv_domain,response_gram=TRUE)
    iv_release <- dp_lm_moments(iv_joint,invoke(iv_joint$transformation,iv_data))
    iv_state <- dp_lm_refit(iv_joint,iv_release)$iv
    structural <- dp_lm_plan(y ~ factor(g)+d,iv_domain,response_gram=TRUE)
    stopifnot(close(coef(iv_state),c(1,2,3)),
              close(dp_lm_residual_crossproducts(dp_lm_project(structural,iv_release),iv_state),matrix(0)))
    block_factors <- dp_lm_plan(list(a=y ~ factor(g),b=dp_equation(u ~ factor(h),design_clip=list(radius=.75))),
                                joint_domain)
    bf <- dp_lm_moments(block_factors,invoke(block_factors$transformation,data))
    stopifnot(bf$coordinate_system == 'blockwise',length(dp_lm_refit(block_factors,bf)) == 2L)
    clipped_domain <- moments_domain(c(x=3,y=12,u=25,v=25),6,FALSE)
    clipped_data <- data.frame(x=seq(-3,2),y=data$y,u=data$u,v=data$y-1)
    clip <- list(radius=1)
    clipped_models <- list(a=y ~ x,b=u ~ x)
    clipped <- dp_lm_plan(clipped_models,clipped_domain,design_clip=clip)
    workload <- dp_moment_workload(output_domain(clipped$design_rows),requests=clipped$mapped_requests)
    origin <- dp_lm_plan(list(a=u ~ x,b=v ~ x),clipped_domain,design_clip=clip)
    rebound <- dp_lm_plan(clipped_models,clipped_domain,design_clip=clip,
                          transformation=workload,design_rows=origin$design_rows)
    wrong <- dp_lm_plan(list(a=u ~ x,b=v ~ x),clipped_domain,design_clip=list(radius=1,center=.5))
    stopifnot(identical(invoke(rebound$transformation,clipped_data),invoke(clipped$transformation,clipped_data)),
              fails(dp_lm_plan(clipped_models,clipped_domain,design_clip=clip,
                               transformation=workload,design_rows=wrong$design_rows)))
    cr <- dp_lm_moments(clipped,invoke(clipped$transformation,clipped_data))
    states <- dp_lm_refit(clipped,cr)
    target <- dp_lm_plan(y ~ x,clipped_domain,design_clip=clip)
    stopifnot(cr$coordinate_system == "mapped", close(coef(dp_lm_refit(target,dp_lm_project(target,cr))),coef(states$a)),
              fails(dp_lm_project(dp_lm_plan(y ~ x,clipped_domain,design_clip=list(radius=2)),cr)),
              fails(dp_lm_project(dp_lm_plan(y ~ x+x:x,clipped_domain,design_clip=clip),cr)))
    equations <- list(a=dp_equation(y ~ x,design_clip=clip),
                      b=dp_equation(y ~ x,design_clip=list(radius=2)),
                      c=dp_equation(u ~ x,design_clip=NULL))
    block_plan <- dp_lm_plan(equations,clipped_domain,design_clip=clip)
    rev_plan <- dp_lm_plan(rev(equations),clipped_domain,design_clip=clip)
    z <- invoke(block_plan$transformation,clipped_data)
    stopifnot(identical(z,invoke(rev_plan$transformation,clipped_data)))
    mr <- dp_lm_moments(block_plan,z)
    fs <- dp_lm_refit(block_plan,mr)
    for (key in names(equations)) {
        e <- equations[[key]]
        t <- dp_lm_plan(e$formula,clipped_domain,design_clip=e$design_clip)
        select <- dp_lm_project(t,mr)
        stopifnot(close(coef(dp_lm_refit(t,select)),coef(fs[[key]])),
                  identical(select$noise$draw_identity,mr$noise$draw_identity),
                  identical(select$statistics,dp_lm_moments(t,invoke(t$transformation,clipped_data))$statistics))
    }
    narrow <- dp_lm_project(target,mr)
    stopifnot(mr$coordinate_system == 'blockwise',
              fails(dp_lm_project(dp_lm_plan(y ~ x,clipped_domain,design_clip=list(radius=2)),narrow)))
    invisible(NULL)
})
local({
    data <- expand.grid(x=c(-1,1),z1=c(-1,1),z2=c(-1,1),z3=c(-1,1))
    data <- transform(data,d1=z1+z3+x*z1,d2=z2-z3+x*z2,g=ifelse(z3<0,"lo","hi"))
    data <- transform(data,y=1+x+2*d1-3*d2+x*z1*z2)
    data$u <- 2*data$y+1
    domain <- moments_domain(c(x=1,z1=1,z2=1,z3=1,d1=3,d2=3,y=18,u=37,g=NA),16,FALSE,
                             schema=list(g=list(levels=c("lo","hi"),other="lo")))
    equations <- list(base=y ~ x, adjusted=dp_equation(y ~ x+d1,response_gram=TRUE),
                      ridge=dp_equation(y ~ x+d1,alpha=2),iv=y ~ x+iv(d1+d2,z1+z2+z3),
                      second=u ~ x*factor(g))
    plan <- dp_lm_plan(equations,domain)
    fit <- invoke(dp_lm_measurement(plan,0,retain_moments=TRUE),data)
    Q <- qr.Q(qr(model.matrix(~x+z1+z2+z3,data)))
    expected <- qr.solve(crossprod(Q,model.matrix(~x+d1+d2,data)),crossprod(Q,data$y))
    stopifnot(identical(names(coef(fit$model$iv)),c("(Intercept)","x","d1","d2")),
              max(abs(coef(fit$model$iv)-expected)) < 1e-12,
              identical(dp_lm_refit(plan,fit$moments),fit$model))
    iv <- dp_lm_plan(equations$iv,domain,response_gram=TRUE)
    gram <- invoke(dp_lm_measurement(iv,0,retain_moments=TRUE),data)
    class(gram) <- "odp_retained_linear_fit"
    gram$plan <- iv
    residual <- data$y - drop(model.matrix(~x+d1+d2,data) %*% expected)
    stopifnot(abs(summary(gram)$residual_crossproducts[1,1] - sum(residual^2)) < 1e-10,
              fails(dp_lm_project(dp_lm_plan(y ~ x+d1+d2,domain,response_gram=TRUE),fit$moments)))
    equations$ridge <- dp_equation(y ~ x+d1,alpha=3)
    reorder <- dp_lm_plan(rev(equations),domain)
    stopifnot(identical(invoke(reorder$transformation,data),invoke(plan$transformation,data)),
              identical(dp_lm_refit(reorder,fit$moments)$base,fit$model$base),
              !identical(dp_lm_refit(reorder,fit$moments)$ridge,fit$model$ridge),
              fails(dp_lm_plan(y ~ iv(d1+d2,z1),domain),"at least as many instruments"))
})

for (i in 1:5) gc()
stopifnot(collected)
stopifnot(!".odp" %in% getNamespaceExports("opendplean"),
          !".make_user_measurement" %in% getNamespaceExports("opendplean"))
# Scored composition and deferred R postprocessing both execute natively.
local({
    child <- make_laplace(int_domain("i8", bounds = c(-4, 4)), absolute_distance(), 2)
    composed <- make_select_private_candidate_best(make_composition(list(child, child)), 1)
    stopifnot(length(invoke(composed, 0)) == 2L, check(composed, 1, 1))
    payload <- new.env()
    calls <- 0L
    scored <- postprocess(child, function(x) {
        calls <<- calls + 1L
        list(2, payload)
    })
    selected <- make_select_private_candidate_at_least(scored, 3, 2)
    result <- invoke(selected, 0)
    stopifnot(identical(result[[2L]], payload), calls == 1L, check(selected, 1, 1))
    malformed <- postprocess(child, function(x) list("not a score", x))
    stopifnot(is.null(invoke(make_select_private_candidate_best(malformed, 1), 0)),
              is.null(invoke(make_select_private_candidate_at_least(malformed, 1, 0), 0)))
    failed_score <- postprocess(child, function(x) stop("no score"))
    stopifnot(is.null(invoke(make_select_private_candidate_best(failed_score, 1), 0)))
})

# Arbitrary host objects and NULL must be distinct from callback failures.
enable_features("honest-but-curious")
host_domain <- int_domain("i16", c(-5, 5))
host_metric <- absolute_distance()
host <- new.env()
host$x <- "opaque release"
zero_map <- function(d) with_approx_dp(privacy_guarantee(), 0, 0)
host_measurement <- make_user_measurement(host_domain, host_metric,
    function(x) host, zero_map, ExtrinsicObject)
null_measurement <- make_user_measurement(host_domain, host_metric,
    function(x) NULL, zero_map, ExtrinsicObject)
stopifnot(identical(invoke(host_measurement, 0), host),
          is.null(invoke(null_measurement, 0)),
          identical(invoke(make_composition(list(host_measurement, null_measurement)), 0),
                    list(host, NULL)))
disable_features("honest-but-curious")

enable_features("honest-but-curious")
spawn_public_queryable <- function(x) {
    seen <- list()
    new_queryable(function(q, internal) {
        stopifnot(!internal)
        if (identical(q, "fail")) stop("transition failed")
        seen <<- c(seen, list(q))
        seen
    })
}
interactive <- make_user_measurement(host_domain, host_metric,
    spawn_public_queryable, zero_map, UserQueryable)
q <- invoke(interactive, 0)
stopifnot(identical(q(query = "a"), list("a")),
          identical(q(query = NULL), list("a", NULL)),
          fails(q(query = "fail"), "Callback"),
          identical(query(q, "b"), list("a", NULL, "b")))
q <- invoke(make_fully_adaptive_composition(host_domain, host_metric), 0)
children <- query(q, make_composition(list(interactive, interactive)))
stopifnot(identical(query(children[[1]], "left"), list("left")),
          identical(query(children[[2]], "right"), list("right")))
q <- invoke(make_adaptive_composition(host_domain, host_metric, 1,
    list(privacy_budget(approx_dp = c(0, 0)))), 0)
child <- query(q, interactive)
stopifnot(identical(child(query = "fresh"), list("fresh")))
disable_features("honest-but-curious")

enable_features("honest-but-curious")
custom <- user_domain("record", function(x) is.list(x) && !is.null(x$n), list(field = "n"))
distance <- user_distance("record distance", le = function(a, b) a$r <= b$r)
s <- make_space(custom, distance)
id <- make_identity(s)
stopifnot(member(custom, list(n = 2)), !member(custom, list()),
          identical(invoke(id, list(n = 2)), list(n = 2)),
          check(id, list(r = 1), list(r = 2)), !check(id, list(r = 2), list(r = 1)),
          space_equal(input_space(id), s),
          identical(domain_descriptor(input_domain(id)), list(field = "n")),
          identical(invoke(chain(id, id), list(n = 3)), list(n = 3)))
other <- user_domain("record", function(x) TRUE)
stopifnot(fails(chain(id, make_identity(other, distance)), "DomainMismatch"))
transform <- make_user_transformation(custom, distance, int_domain(i32),
    absolute_distance(), function(x) x$n, function(d) d$r)
stopifnot(invoke(chain(id, transform), list(n = 3)) == 3,
          check(transform, list(r = 1), 1),
          map(make_identity(custom, symmetric_distance()), 2) == 2)
other_metric <- user_distance("record distance", le = function(a, b) a$r <= b$r)
stopifnot(fails(chain(id, make_identity(custom, other_metric)), "MetricMismatch"))
m <- make_user_measurement(custom, distance, function(x) 42, zero_map, "int")
parent <- make_adaptive_composition(custom, distance, list(r = 1),
    list(privacy_budget(approx_dp = c(0, 0))))
stopifnot(check(parent, list(r = 1), c(0, 0)),
          query(invoke(parent, list(n = 3)), m) == 42,
          fails(map(parent, list(r = 2)), "InvalidDistance"))

# The input of an adaptive queryable remains alive until native release.
host_collected <- FALSE
mark_host_collected <- function(e) host_collected <<- TRUE
public <- user_domain("public record", function(x) is.environment(x) && identical(x$label, "public"))
public_metric <- symmetric_distance()
read_public <- make_user_measurement(public, public_metric, function(x) x$label,
    zero_map, ExtrinsicObject)
local({
    record <- new.env(parent = emptyenv())
    record$label <- "public"
    reg.finalizer(record, mark_host_collected)
    q <- invoke(make_adaptive_composition(public, public_metric, 1,
        list(privacy_budget(approx_dp = c(0, 0)))), record)
    rm(record)
    gc()
    stopifnot(!host_collected)
    stopifnot(identical(query(q, read_public), "public"))
})
for (i in 1:5) gc()
stopifnot(host_collected)
disable_features("honest-but-curious")


# Canonical noise uses the native profile compiler, including zero scale.
cd <- float_domain()
cm <- absolute_distance("f64")
cs <- map(make_laplace(cd, cm, 1), 1)
cn <- make_canonical_noise(cd, cm, 1, cs)
cz <- make_canonical_noise(cd, cm, 0, cs)
stopifnot(check(cn, 0, c(0, 0)), check(cn, 1, c(1, 0)),
          !check(cn, 2, c(1, 0)), is.numeric(invoke(cn, 0)),
          identical(invoke(cz, Inf), .Machine$double.xmax))

# Reconstruct from the same fixed tagged moment fixture as the Python
# test. R only marshals Value carriers through the generated ABI.
local({
    call <- opendplean:::.call
    tags <- opendplean:::odp_tags
    encode <- function(tag, x) opendplean:::.encode(tags[[tag]], x)
    pair <- function(a, b) call("value_pair", a, b)
    tuple <- function(...) {
        args <- list(...)
        value <- encode("nat", 0)
        for (arg in rev(c(list(encode("nat", length(args))), args))) value <- pair(arg, value)
        value
    }
    schema <- pair(encode("natList", c(1, 0, 2, 4, 1, 1)),
                   tuple(pair(encode("natList", c(2, 0)), encode("radius", 6)),
                         pair(encode("natList", c(1, 0)), encode("radius", 6))))
    release <- pair(schema, encode("f64Array", c(3, 0, 5, -2, 2, 8, 5, -1)))
    models <- tuple(encode("natList", 0),
                    pair(encode("natList", c(1, 0)), encode("float", 1)),
                    encode("natList", c(2, 1)))
    states <- opendplean:::.decode(call("fit_released_moments", release, models))
    stopifnot(length(states) == 3,
              all.equal(states[[1]][[2]][[1]], c(3/4, 0), tolerance = 5e-14),
              all.equal(states[[2]][[2]][[1]], 73/29, tolerance = 5e-14),
              all.equal(states[[2]][[2]][[2]], c(-20, -23)/29, tolerance = 5e-14),
              all.equal(states[[3]][[2]][[3]], (19 + sqrt(265))/24, tolerance = 5e-14))
})

local({
    rows <- read.csv("tests/fixtures/linear_models.csv")
    rows$u <- (seq_len(nrow(rows))-1)/8
    domain <- moments_domain(c(x1=2, x2=2, y1=6, y2=3, w=1, u=1), max_rows=6,
                             nonnegative=c("w", "u"))
    formula <- cbind(y1, y2) ~ x1 * x2
    plan <- dp_lm_plan(formula, domain, weight="w")
    enriched <- dp_lm_plan(formula, domain, weight="w", response_gram=TRUE)
    # Zero noise is used only for the shared public fixture.
    fit <- invoke(dp_lm_measurement(enriched, 0, retain_moments=TRUE), rows)
    baseline <- dp_lm_moments(plan, invoke(plan$transformation, rows))
    s <- fit$moments$summary
    stopifnot(baseline$noise$size == 17, fit$moments$noise$size == 20,
              identical(baseline$statistics, head(fit$moments$statistics, length(baseline$statistics))),
              is.null(baseline$summary$response_gram), is.null(baseline$noise$scale),
              fit$moments$noise$scale == 0, s$mass == 3/4, !s$mass_is_public,
              identical(s$response_gram, matrix(c(17/4, 11/8, 11/8, 2), 2)),
              fails(dp_lm_refit(enriched, baseline)))
    A <- rbind(c(s$mass, s$feature_sums), cbind(s$feature_sums, s$feature_gram))
    B <- rbind(s$response_sums, t(s$feature_response))
    X <- cbind(1, rows$x1, rows$x2, rows$x1 * rows$x2)
    Y <- as.matrix(rows[c("y1", "y2")])
    prediction <- data.frame(x1=2, x2=-1)
    for (alpha in c(0, 1/8)) {
        state <- if (alpha == 0) fit$model else dp_lm_refit(plan, fit$moments, alpha)
        reference <- qr.solve(rbind(X * sqrt(rows$w), diag(c(0, rep(sqrt(alpha), 3)))),
                              rbind(Y * sqrt(rows$w), matrix(0, 4, 2)))
        expected <- if (alpha == 0) c(449/78, 9/2) else c(5, 19/5)
        H <- unname(coef(state))
        direct <- crossprod((Y - X %*% H) * sqrt(rows$w))
        residual <- s$response_gram - crossprod(B,H) - crossprod(H,B) + crossprod(H,A %*% H)
        oracle <- if (alpha == 0) diag(c(25/156, 0)) else matrix(c(11/54, 91/5400, 91/5400, 23/540), 2)
        stopifnot(isTRUE(all.equal(residual, unname(direct), tolerance=2e-12)),
                  isTRUE(all.equal(residual, oracle, tolerance=2e-12)),
                  isTRUE(all.equal(H, unname(reference), tolerance=2e-12)),
                  isTRUE(all.equal(as.numeric(predict(state, prediction)), expected, tolerance=2e-12)),
                  identical(rownames(coef(state)), c("(Intercept)", "x1", "x2", "x1:x2")))
    }
    equivalent <- dp_lm_plan(cbind(y1, y2) ~ x1 + x2 + x2:x1 + x1, domain, weight="w")
    centered <- invoke(dp_lm_measurement(equivalent, 0), rows)
    stopifnot(identical(coef(centered), coef(fit$model)))
    no_intercept <- dp_lm_plan(y1 ~ x1 - 1, domain, weight="w")
    stopifnot(identical(names(coef(invoke(dp_lm_measurement(no_intercept, 0), rows))), "x1"))
    bad_rows <- rows
    bad_rows$w <- 0
    stopifnot(fails(invoke(dp_lm_measurement(plan, 0), bad_rows)))

    cross <- c("y2", "y1", "w")
    covered <- dp_lm_plan(formula, domain, weight="w", response_gram=TRUE, extra=list(cross))
    stopifnot(identical(invoke(covered$transformation, rows), invoke(enriched$transformation, rows)))
    combined <- dp_lm_plan(formula, domain, weight="w", response_gram=TRUE,
                           extra=list(cross=cross, sum_u="u"))
    tx <- combined$transformation
    sigma <- 1/128
    budget <- privacy_budget(zCDP=c(2^32, 0))
    noise <- chain(tx, make_gaussian(output_space(tx), scale=sigma))
    fitted <- dp_lm_measurement(combined, sigma, retain_moments=TRUE)
    stopifnot(check(noise, 2, budget))
    probes <- c(0:2, 2^(20:30))
    covered_fit <- dp_lm_measurement(covered, sigma)
    enriched_fit <- dp_lm_measurement(enriched, sigma)
    for (d in 0:2) {
        stopifnot(identical(delta(map(noise, d), probes), delta(map(fitted, d), probes)),
                  identical(delta(map(covered_fit, d), probes), delta(map(enriched_fit, d), probes)))
    }
    draw <- invoke(noise, rows)
    moments <- dp_lm_moments(combined, draw, scale=sigma)
    last_entry <- tail(moments$noise$rows, 1)[[1]][[1]]
    measured <- invoke(fitted, rows)$moments
    again <- dp_lm_moments(combined, draw, scale=sigma)
    projected <- dp_lm_project(plan, moments)
    stopifnot(identical(moments$noise[c('size','rows','scale')], measured$noise[c('size','rows','scale')]),
              identical(moments$statistics, again$statistics),
              !identical(moments$noise$draw_identity, again$noise$draw_identity),
              identical(moments$noise$draw_identity, projected$noise$draw_identity),
              projected$noise$scale_source == 'external', measured$noise$scale_source == 'measurement',
              moments$noise$size == 21, length(moments$noise$rows) == length(moments$statistics),
              identical(last_entry$numerator, 1), identical(last_entry$denominator, 1))
    extras <- dp_moment_view(tx, draw, domain, list(cross=cross, sum_u="u"))
    cross_entry <- tail(moments$noise$rows, 2)[[1]][[1]]
    stopifnot(length(extras) == 2L, extras[["cross"]] == moments$summary$response_gram[1, 2],
              extras[["cross"]] == draw[cross_entry$index + 1],
              identical(cross_entry$numerator, 1), identical(cross_entry$denominator, 1),
              identical(coef(dp_lm_refit(combined, moments)), coef(dp_lm_refit(plan, moments))),
              fails(dp_lm_plan(formula, domain, weight="u", transformation=tx)),
              fails(dp_lm_plan(cbind(u,y2) ~ x1*x2, domain, weight="w", transformation=tx)))
    forced <- FALSE
    stopifnot(fails(dp_lm(formula, { forced <- TRUE; rows }, domain=domain,
                          privacy_unit=unit_of(changes=1), privacy_loss=loss_of(rho=0), weight="w")),
              fails(dp_lm(formula, { forced <- TRUE; rows }, domain=domain,
                          privacy_unit=unit_of(contributions=1), privacy_loss=loss_of(rho=.5), weight="w")),
              !forced)
    bad_formula <- y1 ~ stop("formula evaluated")
    stopifnot(fails(dp_lm_plan(bad_formula, domain)))

    # Bind an existing general release with ordinary unweighted monomials.
    ordinary <- dp_moment_workload(domain, list(x="x1", y="y1", xx=c("x1", "x1"), xy=c("x1", "y1")))
    from_views <- dp_lm_plan(y1 ~ x1, domain, transformation=ordinary)
    general <- dp_lm_moments(from_views, invoke(ordinary, rows))
    reference <- coef(lm(y1 ~ x1, data=rows))
    stopifnot(isTRUE(all.equal(coef(dp_lm_refit(from_views, general)), reference, tolerance=2e-12)))

    # Ordinary fitting calibrates without forcing the data until after the check.
    public <- rows[c("x1", "x2", "y1")]
    fitted <- dp_lm(y1 ~ x1 * x2, data=public, bounds=c(x1=2, x2=2, y1=6), max_rows=10000,
                    privacy_unit=unit_of(contributions=1), privacy_loss=loss_of(epsilon=1, delta=1e-6))
    fixed <- dp_lm(y1 ~ x1, data=rows, domain=domain, privacy_unit=unit_of(changes=1),
                   privacy_loss=loss_of(rho=.5))
    stopifnot(identical(names(coef(fitted)), c("(Intercept)", "x1", "x2", "x1:x2")),
              length(predict(fixed, data.frame(x1=1.))) == 1L,
              identical(loss_of(epsilon=1), loss_of(epsilon=1, delta=0)),
              fails(unit_of(contributions=1, changes=1)))
})

local({
    rows <- read.csv("tests/fixtures/design_rows.csv")
    fixed <- moments_domain(c(x1=3, x2=2, y=7, w=2), max_rows=5, nonnegative="w")
    clip <- list(radius=1.5, center=c(1,0,2), scale=c(2,1,2))
    formula <- y ~ x1*x2
    plan <- dp_lm_plan(formula, fixed, weight="w", design_clip=clip)
    mapped <- invoke(plan$design_rows, rows)
    expected_t <- rbind(c(0,1,-.5), c(.5,1,0), c(0,.5,-.75), c(-.5,1,-1), c(.5,1,1))
    stopifnot(identical(do.call(rbind, lapply(mapped, function(row) row[[5L]])), expected_t),
              member(output_domain(plan$design_rows), mapped), map(plan$design_rows, 2) == 2,
              identical(plan$term_columns, list("x1", "x2", c("x1","x2"))))
    public <- invoke(dp_lm_measurement(plan, 0, retain_moments=TRUE), rows)
    Z <- cbind(1, sweep(sweep(expected_t, 2, clip$scale, "*"), 2, clip$center, "+"))
    A <- crossprod(Z, Z * rows$w)
    B <- crossprod(Z, rows$y * rows$w)
    stopifnot(isTRUE(all.equal(det(A), 20)), public$moments$coordinate_system == "mapped",
              public$moments$noise$size == 14)
    for (alpha in c(0, .5)) {
        fit <- dp_lm_refit(plan, public$moments, alpha)
        expected <- if (alpha == 0) c(2,2,-3,1) else c(5/18,283/159,-140/159,479/477)
        target <- if (alpha == 0) 8 else 9427/954
        stopifnot(isTRUE(all.equal(unname(coef(fit)), expected, tolerance=3e-13)),
                  isTRUE(all.equal(unname(coef(fit)), as.vector(solve(A+alpha*diag(c(0,1,1,1)), B)),
                                   tolerance=3e-13)),
                  isTRUE(all.equal(as.numeric(predict(fit, rows[5L,])), target, tolerance=3e-13)))
    }

    # A mapped Gram entry is covered while the raw product is an extra.
    gram <- rbind(c(3,0), c(4,0), c(4,1))
    combined <- dp_lm_plan(formula, fixed, weight="w", design_clip=clip,
                           extra=list(mapped_cross=gram, raw=c("x1","x2")))
    tx <- combined$transformation
    values <- dp_moment_view(tx, invoke(tx, rows), fixed, list(mapped_cross=gram, raw=c("x1","x2")))
    stopifnot(isTRUE(all.equal(unname(values), c(.5,9.5))))
    gaussian <- chain(tx, make_gaussian(output_space(tx), scale=.125))
    measurement <- dp_lm_measurement(combined, .125, retain_moments=TRUE)
    for (d in 0:2) {
        probes <- c(0:2, 2^(8:20))
        stopifnot(identical(delta(map(gaussian, d), probes), delta(map(measurement, d), probes)))
    }
    realized <- invoke(measurement, rows)
    stopifnot(identical(coef(realized$model), coef(dp_lm_refit(plan, realized$moments))))
    draw <- invoke(gaussian, rows)
    noisy <- dp_lm_moments(combined, draw, .125)
    alias <- dp_moment_view(tx, draw, fixed, list(mapped_cross=gram))
    geometry <- c('size','rows','scale')
    stopifnot(identical(noisy$noise[geometry], realized$moments$noise[geometry]), noisy$noise$size == 15,
              unname(alias) == noisy$summary$feature_gram[1,2])
    other <- dp_lm_plan(formula, fixed, weight="w", design_clip=list(radius=1.5))
    fails <- function(expr) inherits(tryCatch(force(expr), error=identity), "error")
    stopifnot(fails(dp_lm_refit(other, noisy)),
              fails(dp_lm_plan(formula, fixed, weight="w", design_clip=clip, transformation=tx)),
              fails(dp_lm_plan(y ~ x1 - 1, fixed, design_clip=list(radius=1, center=1))))
    calibrated <- dp_lm(formula, rows, unit_of(changes=1), loss_of(rho=2^32),
                        domain=fixed, weight="w", design_clip=clip)
    stopifnot(all(is.finite(coef(calibrated))))

    simple <- dp_lm_plan(y ~ x1, fixed, design_clip=list(radius=1.5))
    x <- matrix(c(4,0), nrow=1)
    y <- matrix(c(2,0), nrow=1)
    mapped_workload <- dp_moment_workload(output_domain(simple$design_rows),
                                          list(x, y, rbind(x,x), rbind(x,y)))
    external <- dp_lm_plan(y ~ x1, fixed, design_clip=list(radius=1.5),
                          transformation=mapped_workload, design_rows=simple$design_rows)
    summary <- function(p) dp_lm_moments(p, invoke(p$transformation, rows))$summary
    stopifnot(identical(summary(external), summary(simple)))
})

local({
    rows <- read.csv("tests/fixtures/factor_rows.csv")
    levels <- c("B", "C", "A")
    schema <- list(g=list(levels=levels, reference="A", other="C"))
    bounds <- c(g=NA, x=2, y=4, w=2)
    domain <- moments_domain(bounds, 8, fixed=FALSE, nonnegative="w", schema=schema)
    formula <- y ~ x * factor(g)
    plan <- dp_lm_plan(formula, domain, weight="w")
    close <- function(a, b) isTRUE(all.equal(a, b, tolerance=3e-13, check.attributes=FALSE))
    fails <- function(expr) inherits(tryCatch(force(expr), error=identity), "error")
    e <- outer(rows$g, levels, `==`) * 1
    X <- cbind(rows$x, e[,1:2], rows$x * e[,1:2])
    Z <- cbind(1, X)
    A <- crossprod(Z, Z*rows$w)
    B <- crossprod(Z, rows$y*rows$w)
    released <- invoke(dp_lm_measurement(plan, 0, retain_moments=TRUE), rows)$moments
    stopifnot(released$noise$size == 15, close(det(A), 64),
              close(released$summary$feature_gram, A[-1L,-1L]),
              close(released$summary$feature_response, t(B[-1L,,drop=FALSE])))
    expected <- list(c(1,2,-2,3,-1,-3), c(314/271,683/542,-411/271,679/542,-126/271,-91/271))
    for (alpha in 0:1) {
        fitted <- dp_lm_refit(plan, released, alpha)
        stopifnot(identical(names(coef(fitted)), c("(Intercept)", "x", "factor(g)[B]", "factor(g)[C]",
                                                   "x:factor(g)[B]", "x:factor(g)[C]")),
                  close(coef(fitted), expected[[alpha+1L]]),
                  close(coef(fitted), as.vector(solve(A + alpha*diag(c(0,rep(1,5))), B))),
                  close(predict(fitted, data.frame(g=factor(c("C", NA, "unknown"), levels=c("unknown","C")),
                                                  x=2)), rep(c(2,2309/542)[alpha+1L], 3)))
    }
    Y <- dp_lm_plan(formula, domain, weight="w", response_gram=TRUE)
    yy <- dp_lm_moments(Y, invoke(Y$transformation, rows))
    stopifnot(yy$noise$size == 16, yy$summary$response_gram[1,1] == 47)
    alternate <- rows
    alternate$g <- factor(rows$g, levels=c("unused","C","A","B"))
    stopifnot(identical(invoke(plan$transformation, alternate), invoke(plan$transformation, rows)))

    repeat_B <- rbind(c(3,0), c(4,0))
    inner <- dp_moment_workload(output_domain(plan$design_rows), list(B=repeat_B),
                                requests=plan$mapped_requests)
    bound <- dp_lm_plan(formula, domain, weight="w", transformation=inner, design_rows=plan$design_rows)
    tx <- bound$transformation
    # The exact certified L2 radii need not have a binary64 representation.
    radius <- function(t, d) {
        v <- opendplean:::.fit_encode("nat", d)
        opendplean:::.decode(opendplean:::.call("value_radius_parts",
                                               opendplean:::.call("dyn_map", t$handle, v)))
    }
    for (d in 0:2) stopifnot(identical(radius(tx, d), radius(plan$transformation, d)))
    draw <- invoke(chain(tx, make_gaussian(output_space(tx), scale=.125)), rows)
    noisy <- dp_lm_moments(bound, draw, .125)
    stopifnot(noisy$noise$size == 15, length(noisy$noise$rows[[1L]]) == 3L,
              identical(noisy$noise$rows[[3L]], noisy$noise$rows[[13L]]),
              length(noisy$noise$rows[[14L]]) == 0L,
              noisy$summary$feature_gram[2L,3L] == 0,
              noisy$summary$feature_sums[2L] == noisy$summary$feature_gram[2L,2L],
              noisy$summary$feature_sums[2L] == dp_moment_view(tx, draw, domain, list(repeat_B))[[1L]])
    targets <- list(y ~ 1, y ~ x, y ~ factor(g), y ~ x + factor(g))
    indices <- list(1L, 1:2, c(1L,3:4), 1:4)
    for (i in seq_along(targets)) {
        target <- dp_lm_plan(targets[[i]], domain, weight="w")
        keep <- indices[[i]]
        projected <- dp_lm_project(target, released)
        for (alpha in 0:1) {
            fit <- dp_lm_refit(target, released, alpha)
            penalty <- diag(c(0, rep(1, length(keep)-1L)), nrow=length(keep))
            expected <- solve(A[keep,keep,drop=FALSE] + alpha*penalty,
                              B[keep,,drop=FALSE])
            stopifnot(close(coef(fit), as.vector(expected)),
                      identical(coef(fit), coef(dp_lm_refit(target, projected, alpha))))
        }
    }
    x_plan <- dp_lm_plan(y ~ x, domain, weight="w")
    main_plan <- dp_lm_plan(y ~ x + factor(g), domain, weight="w")
    projected <- dp_lm_project(x_plan, noisy)
    keep <- c(1L,2L,7L,8L,23L)
    stopifnot(identical(projected, dp_lm_project(x_plan, dp_lm_project(main_plan, noisy))),
              identical(projected$statistics, noisy$statistics[keep]),
              identical(projected$noise$rows, noisy$noise$rows[keep]),
              projected$noise$size == 15, projected$noise$scale == .125,
              is.finite(predict(dp_lm_refit(x_plan, projected), data.frame(x=2))),
              fails(dp_lm_refit(plan, projected)),
              fails(dp_lm_project(dp_lm_plan(y ~ 0 + factor(g), domain, weight="w"), noisy)))
    s <- projected$summary
    independent <- solve(matrix(c(s$mass, s$feature_sums, s$feature_sums, s$feature_gram), 2L),
                         c(s$response_sums, s$feature_response))
    stopifnot(close(coef(dp_lm_refit(x_plan, noisy)), independent))
    absent_noise <- noisy
    absent_noise$noise <- NULL
    stopifnot(is.null(dp_lm_project(x_plan, absent_noise)$noise),
              is.null(dp_lm_project(x_plan, dp_lm_moments(bound, draw))$noise$scale))
    different <- moments_domain(bounds, 8, fixed=FALSE, nonnegative="w",
                                schema=list(g=list(levels=rev(levels), reference="A", other="C")))
    other_plan <- dp_lm_plan(formula, different, weight="w")
    stopifnot(fails(dp_lm_refit(other_plan, noisy)),
              fails(dp_lm_plan(formula, domain, weight="w", transformation=inner,
                               design_rows=other_plan$design_rows)),
              fails(dp_lm_plan(y ~ factor(g), domain, weight="g")))

    variants <- list(y ~ 0 + factor(g) + x:factor(g), y ~ x + factor(g))
    for (i in seq_along(variants)) {
        d <- rows
        if (i == 2L) d$g[d$g == "B"] <- NA
        indicator <- outer(ifelse(is.na(d$g), "C", d$g), levels, `==`) * 1
        design <- if (i == 1L) cbind(indicator, d$x * indicator) else cbind(d$x, indicator[,1:2])
        p <- dp_lm_plan(variants[[i]], domain, weight="w")
        m <- dp_lm_moments(p, invoke(p$transformation, d))
        stopifnot(m$noise$size == c(15,11)[i], close(m$summary$feature_gram, crossprod(design, design*d$w)),
                  close(m$summary$feature_response, t(crossprod(design, d$y*d$w))))
    }

    clip <- list(radius=1, center=c(1,.25,-.25,.5,-.5))
    clipped <- dp_lm_plan(formula, domain, weight="w", design_clip=clip)
    prepared <- sweep(X, 2L, clip$center)
    prepared <- prepared / pmax(1, sqrt(rowSums(prepared^2)))
    clipped_moments <- dp_lm_moments(clipped, invoke(clipped$transformation, rows))
    stopifnot(clipped_moments$coordinate_system == "mapped",
              close(clipped_moments$summary$feature_gram, crossprod(prepared, prepared*rows$w)))

    unit <- unit_of(contributions=1)
    budget <- loss_of(rho=2^32)
    fit <- dp_lm(formula, alternate, unit, budget, bounds=bounds, max_rows=8, weight="w", schema=schema)
    measurement <- dp_lm_measurement(plan, .125)
    packed_domain <- input_domain(measurement)
    stopifnot(member(packed_domain, alternate))
    ctx <- Context$compositor(alternate, unit, budget, domain=packed_domain, split_evenly_over=1)
    from_ctx <- release(chain(query(ctx), measurement))
    stopifnot(all(is.finite(coef(fit))), all(is.finite(coef(from_ctx))))
    estimator <- dp_lm_refit(plan, released, 0)
    infer <- moments_domain(c(g=NA, x=2), 8, fixed=FALSE, schema=schema)
    tx <- dp_lm_predict_rows(estimator, infer)
    data <- data.frame(g=NA_character_, x=2)
    stopifnot(map(tx, 2) == 2, close(invoke(tx, data)[[1L]][[3L]], 2))
    predict_context <- Context$compositor(data, unit, loss_of(rho=.5), domain=infer, split_evenly_over=1)
    sum <- dp_moment_workload(output_domain(tx), list(matrix(c(2,0), nrow=1L)))
    private_prediction <- chain(chain(tx, sum), make_gaussian(output_space(sum), scale=32))
    stopifnot(length(release(chain(query(predict_context), private_prediction))) == 1L)
})

cat("R framework integration tests passed\n")

local({
    domain <- moments_domain(c(y=1, x1=1, x2=1), max_rows=100, fixed=FALSE)
    terms <- list(mass=character(), y="y", x1="x1", x2="x2",
                  yx1=c("y","x1"), yx2=c("y","x2"), x12=c("x1","x2"),
                  yy=c("y","y"), xx1=c("x1","x1"), xx2=c("x2","x2"))
    tx <- dp_moment_workload(domain, rev(terms), requests=list())
    implicit <- dp_moment_workload(domain, rev(terms))
    plan <- dp_lm_plan(y ~ x1 + x2, domain, response_gram=TRUE)
    with_extra <- dp_lm_plan(y ~ x1 + x2, domain, response_gram=TRUE, extra=list(c("y", "x1")))
    target <- dp_lm_plan(y ~ x1, domain)
    rows <- expand.grid(y=c(-.75,.75), x1=c(-.75,.75), x2=c(-.75,.75))
    stopifnot(check(tx, 1, 3.163), !check(tx, 1, 3.162),
              check(implicit, 1, 3.163), !check(implicit, 1, 3.162),
              identical(invoke(implicit, rows), invoke(tx, rows)),
              identical(invoke(tx, rows), invoke(plan$transformation, rows)),
              identical(invoke(tx, rows), invoke(with_extra$transformation, rows)))
    release <- invoke(chain(tx, make_gaussian(output_space(tx), scale=1/64)), rows)
    logical <- dp_moment_view(tx, release, domain, terms)
    retained <- dp_lm_moments(plan, release, 1/64)
    projected <- dp_lm_project(target, retained)
    stopifnot(length(release) == 10L, length(retained$noise$rows[[1L]]) == 4L,
              projected$noise$size == 10L,
              identical(projected$noise$rows[[1L]], retained$noise$rows[[1L]]),
              projected$summary$mass == logical[["mass"]])
    with(as.list(logical), {
        gram <- matrix(c(mass,x1,x2, x1,xx1+1,x12, x2,x12,xx2+1), 3L)
        rhs <- c(y,yx1,yx2)
        for (width in 2:3) {
            keep <- seq_len(width)
            actual <- if (width == 2L) dp_lm_refit(target, projected, 1) else dp_lm_refit(plan, retained, 1)
            expected <- solve(gram[keep,keep], rhs[keep])
            stopifnot(isTRUE(all.equal(unname(coef(actual)), expected, tolerance=2e-12)))
        }
    })
})

local({
    close <- function(x, y) isTRUE(all.equal(x, y, tolerance=2e-12, check.attributes=FALSE))
    domain <- grouped_moments_domain(c(x=1, y=2), 12, 4)
    plan <- dp_lm_plan(y ~ x + (1 | person), domain, person="person")
    rows <- data.frame(person=rep(c("A","B","C","C"), each=2L), g=rep(c("A","B","A","B"), each=2L),
                       x=rep(c(-1,1),4L))
    rows$y <- .25 + .5*rows$x + rep(c(-.5,-.5,.5,.5), each=2L) +
              rep(c(.25,-.25,.25,-.25), each=2L)*rows$x
    native <- lapply(split(seq_len(nrow(rows)), rows$person), function(group)
        lapply(group, function(i) list(integer(), as.list(rows[i,c("x","y")]))))
    z <- invoke(plan$transformation, native)
    moments <- dp_lm_moments(plan, z, 0)
    initial <- dp_lm_refit(plan, moments)
    high_scale <- dp_lm_refit(plan, dp_lm_moments(plan, z, 64))
    stopifnot(identical(unname(coef(initial)), c(.25,.5)),
              initial$variance_components$status == 'interior',
              close(initial$variance_components$residual, 1/10),
              high_scale$variance_components$status == 'noise_dominated',
              is.null(high_scale$variance_components$blocks),
              identical(coef(initial), coef(high_scale)))
    intercept <- dp_lm_plan(y ~ 1 + (1 | person), domain, person="person")
    projected <- dp_lm_project(intercept, moments)
    stopifnot(projected$noise$size == moments$noise$size,
              close(coef(dp_lm_refit(intercept, projected)), .25))
    fit <- dp_lm(y ~ x * factor(g) + (1 | person), rows, unit_of(contributions=1),
                 loss_of(rho=1e8), person="person", max_units=12, max_rows_per_unit=4,
                 bounds=c(x=1,g=NA,y=2), schema=list(g=list(levels=c("A","B"),other="B")),
                 retain_moments=TRUE)
    ols <- dp_lm_refit(fit, formula=y ~ x)
    stopifnot(dp_lm_refit(fit, formula=y ~ x + (1 | person))$variance_components$status == "interior",
              dp_lm_refit(fit, formula=y ~ 1 + (1 | person))$rank == 0,
              length(coef(dp_lm_refit(fit, formula=y ~ 0 + x + (1 | person)))) == 1L,
              is.null(ols$variance_components),
              all(is.finite(predict(fit$model, rows[c("x","g")]))))

    rows <- expand.grid(x=c(-1,1), z=c(-1,1))
    d <- moments_domain(c(x=1,z=1,y=3), 4, fixed=FALSE)
    src <- dp_lm_plan(y ~ x + z, d, response_gram=TRUE)
    xy <- lapply(seq_len(nrow(rows)), function(i) list(rows$x[i], rows$z[i], rows$x[i]+2*rows$z[i]))
    release <- dp_lm_moments(src, invoke(src$transformation, xy))
    xp <- dp_lm_plan(y ~ x, d, response_gram=TRUE)
    zp <- dp_lm_plan(y ~ z, d, response_gram=TRUE)
    xm <- dp_lm_project(xp, release)
    zm <- dp_lm_project(zp, release)
    zfit <- dp_lm_refit(zp, zm)
    s <- xm$summary
    stopifnot(close(s$response_gram[1L,1L] - 4*s$feature_response[1L,1L] + 4*s$feature_gram[1L,1L], 20))
    stopifnot(close(coef(zfit)[2L], 2), close(dp_lm_residual_crossproducts(zm, zfit), matrix(4)),
              grepl("incompatible design", as.character(try(dp_lm_residual_crossproducts(xm, zfit), silent=TRUE))))
    swapped_domain <- moments_domain(c(z=1,x=1,y=3), 4, fixed=FALSE)
    swapped <- dp_lm_plan(y ~ z, swapped_domain, response_gram=TRUE)
    swapped_rows <- lapply(seq_len(nrow(rows)), function(i) list(rows$z[i], rows$x[i], rows$x[i]+2*rows$z[i]))
    swapped_moments <- dp_lm_moments(swapped, invoke(swapped$transformation, swapped_rows))
    swapped_fit <- dp_lm_refit(swapped, swapped_moments)
    stopifnot(identical(xm$schema, swapped_moments$schema),
              close(dp_lm_residual_crossproducts(swapped_moments, swapped_fit), matrix(4)),
              grepl("incompatible design", as.character(try(dp_lm_residual_crossproducts(xm, swapped_fit), silent=TRUE))),
              inherits(try(dp_lm_project(swapped, xm), silent=TRUE), "try-error"),
              inherits(try(dp_lm_refit(swapped, xm), silent=TRUE), "try-error"))
    independent <- dp_lm_plan(y ~ x, d)
    stopifnot(close(dp_lm_residual_crossproducts(xm, dp_lm_refit(independent, release)), matrix(16)),
              close(dp_lm_residual_crossproducts(xm, dp_lm_refit(xp, xm, 2)), matrix(16+4/9)))
    rows$a <- with(rows, 1+x+2*z+.25*x*z)
    rows$b <- with(rows, 2-x+z)
    rows$w <- 1+(rows$x > 0)
    fit <- dp_lm(cbind(a,b) ~ x * z, rows, unit_of(contributions=1), loss_of(rho=1e8),
                 bounds=c(x=1,z=1,a=5,b=5,w=2), max_rows=8, weight="w", response_gram=TRUE,
                 retain_moments=TRUE)
    s <- fit$moments$summary
    gram <- rbind(c(s$mass,s$feature_sums), cbind(s$feature_sums,s$feature_gram))
    cross <- rbind(s$response_sums,t(s$feature_response))
    for (state in dp_lm_refit(fit, alpha=c(.25,2))) {
        b <- coef(state)
        expected <- s$response_gram - crossprod(b,cross) - crossprod(cross,b) + crossprod(b,gram%*%b)
        stopifnot(close(dp_lm_residual_crossproducts(fit$moments,state), expected))
    }
    projected <- dp_lm_project(fit, formula=b ~ x * z, response_gram=TRUE)
    state <- dp_lm_refit(fit, formula=b ~ x * z, alpha=2, response_gram=TRUE)
    stopifnot(close(dp_lm_residual_crossproducts(projected,state),
                    dp_lm_residual_crossproducts(fit$moments,dp_lm_refit(fit,alpha=2))[2L,2L,drop=FALSE]))
})

local({
    close <- function(x,y) isTRUE(all.equal(x,y,tolerance=2e-12,check.attributes=FALSE))
    rows <- data.frame(x=-2:3,z=c(1,-1,2,0,1,-1),w=1:6)
    rows$o <- rows$z+1
    rows$y <- with(rows,1+2*x-z+o+c(0,1,-.25,.5,-.5,1))
    d <- moments_domain(c(x=3,z=2,w=6,o=3,y=12),6,nonnegative="w",fixed=TRUE)
    P <- matrix(c(2,1,1,2),2)
    f <- y ~ x+z+offset(o)-1
    p <- dp_lm_plan(list(offset=dp_equation(f,penalty_matrix=P,response_gram=TRUE),base=y ~ x+z),d,weight="w")
    m <- dp_lm_moments(p,invoke(p$transformation,rows),scale=0)
    states <- dp_lm_refit(p,m)
    fit <- structure(list(plan=p,moments=m,model=states),class="odp_retained_linear_fit")
    X <- as.matrix(rows[c("x","z")])
    beta <- qr.solve(rbind(X*sqrt(rows$w),chol(P)),c(with(rows,(y-o)*sqrt(w)),0,0))
    pred <- drop(X%*%beta)+rows$o
    view <- dp_lm_offset_moments(m,states$offset)
    stopifnot(close(tail(view$statistics,1L),with(rows,sum(w*(y-o)^2))),
              length(tail(view$noise$rows,1L)[[1L]]) == 3L,
              close(predict(states$offset,rows),pred), close(dp_lm_residual_crossproducts(fit,"offset"),
              matrix(sum(rows$w*(rows$y-pred)^2))),
              close(predict(dp_lm_refit(fit,formula=f,penalty_matrix=P),rows),pred),
              inherits(try(dp_lm_plan(y ~ x+z,d,penalty_matrix=matrix(c(1,2,2,1),2)),silent=TRUE),"try-error"))
    p <- dp_lm_plan(y ~ x+z,d,response_gram=TRUE)
    m <- dp_lm_moments(p,invoke(p$transformation,rows),scale=0)
    fit <- structure(list(plan=p,moments=m,model=dp_lm_refit(p,m)),class="odp_retained_linear_fit")
    out <- dp_lm_contrast(fit,c(0,1,0))
    classic <- summary(lm(y ~ x+z,rows))$coefficients["x",]
    stopifnot(close(out$estimate,classic[[1L]]),close(out$sampling_se,classic[[2L]]),
              close(out$interval,classic[[1L]]+c(-1,1)*qt(.975,3)*classic[[2L]]),
              out$noise_se == 0, out$mass_kind == "public")
    g <- grouped_moments_domain(c(x=3,z=3,y=12),4,3)
    mixed <- dp_lm_plan(y ~ x+z+(1 | id),g,person="id")
    groups <- list(rbind(c(-1,0,1),c(1,0,5),c(2,0,7)),rbind(c(0,1,6),c(2,1,10)),rbind(c(3,2,12)))
    data <- lapply(groups,function(group) lapply(seq_len(nrow(group)),function(i) list(integer(),as.list(group[i,]))))
    source <- dp_lm_moments(mixed,invoke(mixed$transformation,data),scale=0)
    states <- dp_lm_refit(mixed,source,panel=c("pooled","within","between"))
    means <- t(vapply(groups,colMeans,numeric(3)))
    stopifnot(states$within$rank == 1, close(coef(states$within),c(2,0)),
              close(dp_lm_predict_group_means(states$between,means[,1:2]),means[,3]),
              close(dp_lm_predict_change(states$within,data.frame(x=2,z=0),data.frame(x=1,z=0)),2),
              inherits(try(predict(states$within,data.frame(x=2,z=0)),silent=TRUE),"try-error"),
              identical(dp_lm_panel_moments(source,"within")$noise$draw_identity, source$noise$draw_identity))
})
