library(opendplean)
fails <- function(expr, pattern) {
    err <- tryCatch({ force(expr); NULL }, error = identity)
    inherits(err, "error") && grepl(pattern, conditionMessage(err), fixed = TRUE)
}

local({
    rows <- data.frame(x=c(-2,-1,1,2), y=c(1,-1,2,5), w=c(1,2,4,1), v=c(4,1,2,3))
    bounds <- c(x=2,y=5,w=4,v=4)
    domain <- moments_domain(bounds,4,nonnegative=c('w','v'))
    models <- list(w=y ~ x,v=dp_equation(y ~ x,weight='v'),plain=dp_equation(y ~ x,weight=NULL,response_gram=TRUE))
    plan <- dp_lm_plan(models,domain,weight='w')
    draw <- as.numeric(invoke(plan$transformation,unname(rows)))
    retained <- dp_lm_moments(plan,draw,scale=0)
    fits <- dp_lm_refit(plan,retained)
    equal <- function(a,b) isTRUE(all.equal(as.numeric(a),as.numeric(b),tolerance=1e-13))
    stopifnot(length(draw) == 15L,
              equal(coef(fits$w),coef(lm(y ~ x, rows, weights=w))),
              equal(coef(fits$v),coef(lm(y ~ x, rows, weights=v))),
              equal(coef(fits$plain),coef(lm(y ~ x, rows))))
    duplicated <- dp_lm_plan(c(rev(models),list(again=models$w)),domain,weight='w')
    expected <- c(rev(fits),list(again=fits$w))
    stopifnot(identical(as.numeric(invoke(duplicated$transformation,unname(rows))),draw),
              identical(dp_lm_refit(duplicated,retained),expected),
              identical(invoke(dp_lm_measurement(duplicated,0),unname(rows)),expected))
    measured <- dp_lm_measurement(plan,100)
    repeated <- dp_lm_measurement(duplicated,100)
    for (d in 0:2) stopifnot(identical(delta(map(measured,d),c(0,1,2)),delta(map(repeated,d),c(0,1,2))))
    reverse <- dp_lm_plan(x ~ y,domain)
    stopifnot(equal(coef(dp_lm_refit(reverse,retained)),coef(lm(x ~ y,rows))))
    short <- dp_lm_plan(y ~ x,domain)
    stopifnot(fails(dp_lm_project(reverse,dp_lm_moments(short,as.numeric(invoke(short$transformation,unname(rows))))),
                    'native operation failed'))
    wplan <- dp_lm_plan(y ~ x,domain,weight='w')
    visible <- dp_lm_project(wplan,retained)
    fresh <- structure(list(model=fits,moments=retained,plan=plan),class='odp_retained_linear_fit')
    projected <- (function() {
        ns <- asNamespace('opendplean')
        suppressMessages(trace('.call', where=ns, print=FALSE, tracer=quote({
            if (name %in% c('fit_plan_info','make_fit_layout','make_design_rows','make_grouped_linear_layout'))
                stop('projection attempted to plan a measurement workload')
        })))
        on.exit(suppressMessages(untrace('.call',where=ns)))
        dp_lm_project(fresh,formula=y ~ x)
    })()
    stopifnot(identical(projected$statistics,visible$statistics),
              identical(projected$noise$draw_identity,fresh$moments$noise$draw_identity),
              identical(projected$noise$draw_identity$physical,draw),
              bindingIsLocked('physical', projected$noise$draw_identity),
              equal(coef(dp_lm_refit(wplan,visible)),coef(fits$w)),
              fails(dp_lm_refit(plan,visible),'native operation failed'))
    mass <- visible$noise$rows[[1L]][[1L]]
    draw[mass$index+1L] <- -1
    noisy <- dp_lm_refit(plan,dp_lm_moments(plan,draw))
    stopifnot(!identical(projected$noise$draw_identity$physical,draw),is.null(noisy$w),equal(coef(noisy$v),coef(fits$v)),equal(coef(noisy$plain),coef(fits$plain)))
    # The decoded-slot marker survives the R numeric FFI round trip.
    slot <- which(vapply(retained$noise$rows, identical, TRUE, visible$noise$rows[[1L]]))
    stopifnot(length(slot) == 1L)
    partial <- retained
    partial$statistics[slot] <- NaN
    available <- dp_lm_refit(plan,partial)
    stopifnot(is.null(available$w), identical(available$v,fits$v), identical(available$plain,fits$plain),
              equal(coef(dp_lm_refit(reverse,partial)),coef(lm(x ~ y,rows))))

    # Bare equations share the zero-weight sample. Even if both fits fail,
    # the fresh result retains the draw and refits preserve the named slots.
    bare <- dp_lm_plan(list(line=y ~ x, mean=y ~ 1),domain,weight='w')
    zero_weights <- transform(rows, w=0)
    empty <- list(line=NULL,mean=NULL)
    fresh <- invoke(dp_lm_measurement(bare,0,retain_moments=TRUE),unname(zero_weights))
    stopifnot(identical(fresh$moments$noise$draw_identity$physical,
                        invoke(bare$transformation,unname(zero_weights))),
              identical(fresh$model,empty), identical(dp_lm_refit(bare,fresh$moments),empty),
              identical(invoke(dp_lm_measurement(bare,0),unname(zero_weights)),empty),
              !is.null(dp_lm_project(wplan,fresh$moments)))

    # A strict fit still fails without retention, but cannot erase an
    # explicitly requested valid draw. Cover both native constructor kinds.
    for (single in list(wplan, dp_lm_plan(y ~ x,domain,weight='w',penalty_matrix=matrix(1)))) {
        result <- invoke(dp_lm_measurement(single,0,retain_moments=TRUE),unname(zero_weights))
        draw <- as.numeric(invoke(single$transformation,unname(zero_weights)))
        stopifnot(is.null(result$model), identical(result$moments$statistics, dp_lm_moments(single,draw)$statistics),
                  identical(result$moments$noise$scale_source,'measurement'),
                  fails(invoke(dp_lm_measurement(single,0),unname(zero_weights)),'reconstruction failed'))
    }
})

local({
    bounds <- c(x=1,y=2)
    for (grouped in c(FALSE,TRUE)) {
        domain <- if (grouped) grouped_moments_domain(bounds,1,1) else moments_domain(bounds,1)
        plan <- dp_lm_plan(y ~ 0 + x, domain, person=if (grouped) 'id' else NULL)
        row <- list(1,2)
        input <- if (grouped) list(list(list(numeric(),row))) else list(row)
        stopifnot(identical(as.numeric(invoke(plan$transformation,input)),c(1,2)))
        moments <- dp_lm_moments(plan,c(1e-100,1e250))
        path <- dp_lm_refit(plan,moments,alpha=c(1,0,1))
        stopifnot(is.null(path[[2L]]), identical(path[[1L]],path[[3L]]),
                  identical(path[[1L]],dp_lm_refit(plan,moments,alpha=1)),
                  identical(as.numeric(coef(path[[1L]])),1e250),
                  fails(dp_lm_refit(plan,moments,alpha=0),'native operation failed'))
        moments$statistics[1L] <- NaN
        stopifnot(identical(dp_lm_refit(plan,moments,alpha=c(0,1)),list(NULL,NULL)))
        moments$statistics[1L] <- Inf
        stopifnot(fails(dp_lm_refit(plan,moments,alpha=c(0,1)),'native operation failed'))
    }
})

# Use the same callable/pipe conventions as the existing OpenDP R package.
stopifnot(domain_carrier_type(domain_of("Vec<i32>")) == "Vec<i32>",
          domain_carrier_type(domain_of("HashMap<i32, f64>")) == "Map<i32, f64>",
          identical(metric_of("AbsoluteDistance<f64>"), absolute_distance("f64")),
          identical(metric_of("LInfDistance< f64 >"), linf_distance("f64")),
          identical(metric_of("LengthDistance"), length_distance()),
          fails(space_of("HashMap<i32, f64>"), "no default metric"),
          metric_type(space_metric(space_of("Vec<i32>"))) == "SYMMETRIC")
stopifnot(fails(Context$compositor(c(1L, 2L), unit_of(contributions = 1), loss_of(epsilon = 1),
                                  domain = vector_domain(int_domain(), size = 2)), "even"))
s <- make_space(int_domain("i16", c(-5, 5)), absolute_distance())
t <- make_identity(s)
then_noise <- to_then(make_laplace)
m <- t |> then_noise(scale = 2)
stopifnot(t(arg = 4) == 4, t(d_in = 2) == 2,
          t(d_in = 2, d_out = 2), m(d_in = 1, d_out = .5),
          !m(d_in = 1, d_out = .49),
          allows(m(d_in = 1), .5),
          space_equal(m("input_space"), s),
          domain_carrier_type(m("input_domain")) == "i16",
          metric_type(m("input_metric")) == "ABSOLUTE",
          any(grepl("Measurement", capture.output(print(m)), fixed = TRUE)),
          identical((m |> then_postprocess(function(x) "release"))(arg = 1), "release"))
stopifnot(domain_carrier_type(map_domain(int_domain("u16"), float_domain("f32"))) == "Map<u16, f32>",
          domain_nan(float_domain(nan = TRUE)), !domain_nan(float_domain()))
q <- make_fully_adaptive_composition(s)(arg = 1)
q(query = m)
stopifnot(fits(q(d_in = 1), .5))
stopifnot(fails(q(arg = 1), "use query="))

# Passing-side calibration in both directions, including one-sided and
# inferred bounds, and explicit errors when a bracket is not valid.
stopifnot(identical(exponential_bounds_search(function(x) x > 0, "int"), c(0L, 1L)),
          identical(exponential_bounds_search(function(x) x > 0, "float"), c(0, .5)),
          identical(binary_search(function(x) x >= 7L, c(0L, 10L)), 7L),
          identical(binary_search(function(x) x <= -5L, list(-10L, NULL), return_sign = TRUE), c(-5L, -1L)),
          binary_search(function(x) x >= 100, list(0, NULL)) == 100,
          binary_search(function(x) x <= -10) == -10,
          binary_search(function(x) {
              if (x < 1) stop("invalid parameter")
              x >= 4
          }) == 4,
          fails(binary_search(function(x) TRUE, c(0, 1)), "outside"),
          fails(binary_search(function(x) stop("constructor error"), c(0, 1)), "constructor error"),
          fails(binary_search(function(x) NA, c(0, 1)), "Boolean"))
visited <- numeric()
positive <- function(x) {
    visited <<- c(visited, x)
    x > 0
}
stopifnot(binary_search(positive, c(-.Machine$double.xmax, .Machine$double.xmax)) ==
              .Machine$double.xmin * .Machine$double.eps,
          length(visited) <= 66L,
          binary_search(function(x) x < 0, c(-.Machine$double.xmax, .Machine$double.xmax)) ==
              -.Machine$double.xmin * .Machine$double.eps)
visited <- numeric()
stopifnot(fails(binary_search(function(x) {
    visited <<- c(visited, x)
    stop("unexpected constructor failure")
}, c(0, 1)), "unexpected constructor failure"), identical(visited, 0))
# No private invocation is required to calibrate a certified Laplace map.
make <- function(scale) make_laplace(s, scale = scale)
scale <- binary_search_param(make, 1, .5, c(0, 4))
stopifnot(scale == 2, check(binary_search_chain(make, 1, .5, c(0, 4)), 1, .5),
          !check(make(2 - .Machine$double.eps), 1, .5))

ctx <- Context$compositor(1, unit_of(absolute = 1L), loss_of(epsilon = .5),
                          domain = int_domain("i16", c(-5, 5)), split_evenly_over = 1)
qry <- chain(query(ctx), then_laplace(auto()))
stopifnot(param(qry, bounds = c(1, 4)) == 2,
          check(resolve(qry, bounds = c(1, 4)), 1, loss_of(epsilon = .5)),
          length(current_privacy_loss(ctx)) == 0L,
          length(remaining_privacy_loss(ctx)) == 1L)
release(qry, bounds = c(1, 4))
stopifnot(length(current_privacy_loss(ctx)) == 1L,
          length(remaining_privacy_loss(ctx)) == 0L,
          fails(query(ctx), "exhausted"))
weighted <- Context$compositor(1, unit_of(absolute = 1L), loss_of(epsilon = 1),
                               domain = int_domain("i16", c(-5, 5)), split_by_weights = c(1, 3))
wq <- chain(query(weighted), then_laplace(auto()))
stopifnot(param(wq, bounds = c(1, 8)) >= 4)
release(wq, bounds = c(1, 8))
stopifnot(length(current_privacy_loss(weighted)) == 1L, length(remaining_privacy_loss(weighted)) == 1L)
# A host postprocessing error occurs after the private mechanism executes.
failed <- chain(chain(query(weighted), then_laplace(4)), function(x) stop("finish failed"))
stopifnot(fails(release(failed), "finish failed"), length(remaining_privacy_loss(weighted)) == 0L,
          length(current_privacy_loss(weighted)) == 2L)

reentrant <- Context$compositor(1, unit_of(absolute = 1L), loss_of(epsilon = 1),
                                domain = int_domain("i16", c(-5, 5)), split_evenly_over = 2)
wrong_space <- make_laplace(int_domain("i32"), absolute_distance(), 2)
stopifnot(fails(chain(query(reentrant), wrong_space), "input spaces disagree"),
          length(remaining_privacy_loss(reentrant)) == 2L)
next_release <- chain(query(reentrant), then_laplace(2))
enable_features("honest-but-curious")
reentrant_measurement <- make_user_measurement(input_domain(resolve(next_release)), absolute_distance(),
    function(x) {
        stopifnot(fails(release(next_release), "already answering"),
                  length(remaining_privacy_loss(reentrant)) == 1L)
        0L
    }, function(d) map(resolve(next_release), d), "int")
stopifnot(is.numeric(release(chain(chain(query(reentrant), reentrant_measurement),
                                  function(x) release(next_release)))),
          length(current_privacy_loss(reentrant)) == 2L)
disable_features("honest-but-curious")
filtered <- Context$compositor(1, unit_of(absolute = 1L), loss_of(epsilon = 1),
                               domain = int_domain("i16", c(-5, 5)))
fq <- query(filtered, epsilon = .5) |> then_noise(scale = auto())
stopifnot(param(fq, bounds = c(1, 4)) == 2,
          fails(param(chain(query(filtered), then_laplace(auto())), bounds = c(1, 4)), "allowance"))
release(fq, bounds = c(1, 4))
stopifnot(approx_dp(current_privacy_loss(filtered))[1L] == .5,
          remaining_privacy_loss(filtered)$parameters[1L] <= .5)
release(chain(query(filtered), then_laplace(2)))
stopifnot(approx_dp(current_privacy_loss(filtered))[1L] == 1)
unsafe_filter <- Context$compositor(1, unit_of(absolute = 1L), loss_of(epsilon = 2),
                                    domain = int_domain("i16", c(-5, 5)))
unsafe_query <- chain(Query(make_space(int_domain("i16", c(-5, 5)), absolute_distance()),
                            "approx_dp", d_out = c(.1, 0), context = unsafe_filter), then_laplace(1))
stopifnot(fails(release(unsafe_query), "exceeds"),
          approx_dp(current_privacy_loss(unsafe_filter))[1L] == 0)
failed_filtered <- chain(chain(query(unsafe_filter, epsilon = .5), then_laplace(2)),
                         function(x) stop("filter finish failed"))
stopifnot(fails(release(failed_filtered), "filter finish failed"),
          approx_dp(current_privacy_loss(unsafe_filter))[1L] == .5)
parent <- Context$compositor(1, unit_of(absolute = 1L), loss_of(epsilon = 2),
                             split_evenly_over = 2, domain = int_domain("i16", c(-5, 5)))
stopifnot(remaining_privacy_loss(parent)[[1L]]$parameters[1L] == 1)
child_query <- compositor(chain(query(parent), then_identity()), split_evenly_over = 2)
stopifnot(length(current_privacy_loss(parent)) == 0L)
child <- release(child_query)
release(chain(query(parent), then_laplace(1.1)))
release(chain(query(child), then_laplace(2.1)))
release(chain(query(child), then_laplace(2.1)))
stopifnot(length(current_privacy_loss(parent)) == 2L, length(current_privacy_loss(child)) == 2L)
odometer_ctx <- Context$compositor(1, unit_of(absolute = 1L), loss_of(epsilon = Inf),
                                   domain = int_domain("i16", c(-5, 5)))
release(chain(query(odometer_ctx, epsilon = .5), then_laplace(2)))
stopifnot(approx_dp(current_privacy_loss(odometer_ctx))[1L] == .5,
          fails(remaining_privacy_loss(odometer_ctx), "unbounded"))
zctx <- Context$compositor(1, unit_of(absolute = 1L), loss_of(rho = .5),
                           domain = int_domain("i16", c(-5, 5)))
zchild <- release(compositor(query(zctx, rho = .5), split_evenly_over = 1))
release(chain(query(zchild), then_gaussian(1)))
stopifnot(approx_zcdp(current_privacy_loss(zctx))[1L] <= .5)
overflow_predicate <- function(x) {
    if (x >= 100) stop(structure(list(message = "unavailable", call = NULL),
                                 class = c("opendp_overflow", "error", "condition")))
    x <= 5
}
stopifnot(binary_search(overflow_predicate, bounds = c(0L, 1000L)) == 5L,
          binary_search(overflow_predicate, bounds = list(0L, NULL)) == 5L)
standalone <- chain(Query(make_space(int_domain("i16", c(-5, 5)), absolute_distance()),
                          "approx_dp", d_in = 1L, d_out = .5), then_laplace(auto()))
stopifnot(param(standalone, bounds = c(1, 4)) == 2,
          attr(resolve(standalone, bounds = c(1, 4)), "param") == 2)
release(standalone, data = 1, bounds = c(1, 4))

# Public calibration estimates use the ideal laws, including small alpha
# and tiny scale (where naive exp(1/scale) overflows).
stopifnot(abs(laplacian_scale_to_accuracy(1, .05) - log(20)) < 1e-14,
          abs(gaussian_scale_to_accuracy(1, .05) - 1.959963984540054) < 1e-14,
          gaussian_scale_to_accuracy(1, 1e-300) > 37,
          gaussian_scale_to_accuracy(0, .05) == 0,
          discrete_laplacian_scale_to_accuracy(0, .05) == 0,
          is.finite(discrete_laplacian_scale_to_accuracy(1e-300, .05)),
          fails(accuracy_to_gaussian_scale(1, 1), "alpha"))
for (scale in c(.01, 1, 100)) {
    tol <- discrete_laplacian_scale_to_accuracy(scale, .05)
    stopifnot(abs(accuracy_to_discrete_laplacian_scale(tol, .05) / scale - 1) < 1e-12,
              abs(accuracy_to_laplacian_scale(laplacian_scale_to_accuracy(scale, .05), .05) / scale - 1) < 1e-12,
              abs(accuracy_to_gaussian_scale(gaussian_scale_to_accuracy(scale, .05), .05) / scale - 1) < 1e-12)
}
stopifnot(identical(infer_atom_type(1L), i32),
          identical(infer_atom_type(1), f64),
          identical(infer_atom_type(TRUE), bool),
          domain_carrier_type(atom_domain(i16)) == "i16",
          fails(infer_atom_type("123"), "unsupported"))

# Compare the discrete Gaussian estimate to direct normalized mass on
# independent small examples, including a tail much smaller than machine epsilon.
for (scale in c(.1, .8, 3, 20)) {
    xs <- seq_len(ceiling(40 * scale))
    masses <- exp(-.5 * (xs / scale)^2)
    tails <- 2 * rev(cumsum(rev(masses))) / (1 + 2 * sum(masses))
    for (alpha in c(.05, 1e-20)) {
        expected <- which(tails <= alpha)[1L]
        actual <- discrete_gaussian_scale_to_accuracy(scale, alpha)
        stopifnot(actual == expected)
        calibrated <- accuracy_to_discrete_gaussian_scale(actual, alpha)
        stopifnot(discrete_gaussian_scale_to_accuracy(calibrated, alpha) <= actual,
                  calibrated >= scale * (1 - 1e-12))
    }
}
stopifnot(discrete_gaussian_scale_to_accuracy(0, .05) == 1,
          discrete_gaussian_scale_to_accuracy(1, 1) == 0,
          discrete_gaussian_scale_to_accuracy(1e6, .05) >= gaussian_scale_to_accuracy(1e6, .05),
          fails(accuracy_to_discrete_gaussian_scale(.5, .05), "positive integer"))

# The R hash table uses exact character keys for wide integers and
# accepts the same native map descriptors as pair lists.
map_space <- make_space(map_domain(int_domain(u64), int_domain(i32)), l01inf_distance())
id <- make_identity(map_space)
wide <- "18446744073709551615"
h <- new_hashtab(list(wide, 3), list(7, -2))
out <- as_hashtab(id(arg = h))
stopifnot(utils::numhash(out) == 2, identical(utils::gethash(out, wide), 7),
          identical(utils::gethash(out, 3), -2),
          utils::numhash(as_hashtab(id(arg = new_hashtab(list(), list())))) == 0,
          fails(new_hashtab(1:2, 3), "same length"))
# Ragged covariance fixture and deterministic physical perturbation from python_api.py.
local({
    frame <- data.frame(id=c(0,0,0,1,1,2,2,2),site=c(0,1,0,0,1,1,0,1),slot=c(0,1,2,0,3,2,3,1),
                        x=c(2,1,2,0,1,1,0,3),t=c(-1,0,1,-1,2,1,2,0),y=c(1,2,4,3,1,2,-2,1))
    f <- y ~ x+t+(1+t | id)+(1 | site)
    bounds <- c(x=3,t=4,y=4)
    domain <- grouped_moments_domain(bounds,3,3,slots=4)
    plan <- dp_lm_plan(f,domain,person="id",time="slot",slots=4,residual_covariance="lag_one")
    rows <- lapply(split(seq_len(nrow(frame)),frame$id),function(indices) lapply(indices,function(i)
        list(as.numeric(frame[i,c("slot","site")]),as.list(frame[i,names(bounds)]))))
    physical <- invoke(plan$transformation,unname(rows))
    nearby <- dp_lm_moments(plan,physical+seq_along(physical)/8192,scale=1e-6)
    state <- dp_lm_refit(plan,nearby)
    fit <- structure(list(model=state,plan=plan,moments=nearby),class="odp_retained_linear_fit")
    v <- state$variance_components
    close <- function(x,y) max(abs(x-y)) < 1e-8
    stopifnot(length(physical) == 61, identical(names(coef(state)),c("(Intercept)","x","t")),
              close(coef(state),c(1.4580840768397805,0.253360735017887,-0.5493931690968857)),
              identical(names(v$blocks),c("id","site")), v$rank == 6, v$status == "boundary",
              close(c(v$blocks$id[1,1],v$blocks$id[1,2],v$blocks$id[2,2],v$residual,v$lag_one),
                    c(.1034290419483711,.111270174075199,.119705755806047,1.72136814875228,-.860684074376138)),
              close(predict(state,data.frame(x=1,t=1)),1.1620516427607817),
              close(dp_lm_refit(fit,formula=y ~ t+(1 | site))$variance_components$residual,2.177897999455957),
              is.null(dp_lm_refit(fit,formula=y ~ t)$variance_components),
              close(coef(dp_lm_refit(fit,panel="within")$within),c(.4441049368230479,-.2743441114651229)),
              length(dp_lm_panel_moments(nearby,"within")$statistics) == 6L,
              fails(dp_lm_refit(fit,formula=y ~ x+(1 | undeclared)),"grouping role"))
    selected <- dp_lm_project(fit,formula=y ~ t+(1 | site))
    stopifnot(identical(selected$statistics,nearby$statistics),
              close(coef(dp_lm_refit(selected$plan,selected)),coef(dp_lm_refit(fit,formula=y ~ t+(1 | site)))),
              fails(dp_lm_project(plan,selected),"native operation failed"),
              fails(dp_lm_refit(plan,selected),"native operation failed"),
              fails(dp_lm_panel_moments(selected,"within"),"original mixed release"))
    weighted <- dp_lm_plan(f,domain,person="id",time="slot",slots=4,residual_covariance="lag_one",pooled_gain=8)
    priority <- unique(unlist(lapply(nearby$noise$rows[65:79],function(row) vapply(row,`[[`,0,"index"))))
    gains <- rep(1,length(physical)); gains[priority+1] <- 8
    stopifnot(identical(as.numeric(invoke(weighted$transformation,unname(rows))),physical*gains),
              fails(dp_lm_plan(f,domain,person="id",time="slot",slots=4,residual_covariance="lag_one",pooled_gain=0),"pooled_gain"))
    weighted_moments <- dp_lm_moments(weighted,nearby$statistics*gains,scale=1e-6)
    weighted_state <- dp_lm_refit(weighted,weighted_moments)
    stopifnot(close(coef(weighted_state),coef(state)),
              close(weighted_state$variance_components$blocks$id,v$blocks$id),
              close(weighted_state$variance_components$residual,v$residual),
              close(coef(dp_lm_refit(plan,weighted_moments)),coef(state)))
    bad <- physical*gains
    bad[unlist(lapply(weighted_moments$noise$rows[[65L]],`[[`,"index"))+1] <- -8
    fallback <- dp_lm_refit(weighted,dp_lm_moments(weighted,bad))
    stopifnot("invalid_mass" %in% fallback$fixed_status, fallback$variance_components$status == "invalid_mass")
    half <- dp_lm_plan(f,domain,person="id",time="slot",slots=4,residual_covariance="lag_one",pooled_gain=.5)
    raw <- as.numeric(invoke(half$transformation,unname(rows)))
    original <- dp_lm_moments(half,raw)
    j <- original$noise$rows[[70L]][[1L]]$index+1L
    raw[j] <- .Machine$double.xmax
    extreme <- dp_lm_moments(half,raw)
    panels <- dp_lm_refit(half,extreme,panel=c("pooled","between"))
    stopifnot(is.null(panels$pooled), !is.null(panels$between),
              close(coef(panels$between),coef(dp_lm_refit(half,original,panel="between")$between)),
              fails(dp_lm_panel_moments(extreme,"pooled"),"native operation failed"),
              identical(dp_lm_panel_moments(extreme,"between")$statistics,
                        dp_lm_panel_moments(original,"between")$statistics))
    private <- dp_lm(f,frame,unit_of(contributions=1),loss_of(rho=1e30),domain=domain,
                     person="id",time="slot",slots=4,residual_covariance="lag_one",retain_moments=TRUE,pooled_gain=8)
    stopifnot(close(coef(private$model),coef(lm(y ~ x+t,frame))), !is.null(private$moments$noise$scale))
})
local({
    bounds <- c(x=4,y=16)
    domain <- grouped_moments_domain(bounds,3,2)
    f <- y ~ x + (1 | site)
    effects <- c('pooled','within','between')
    make <- function(f,panel=NULL) dp_lm_plan(f,domain,person='id',panel=panel)
    site <- make(f); joint <- make(f,rev(effects))
    full <- make(y ~ x + (1+x | id)); covered <- make(y ~ x + (1+x | id),effects)
    close <- function(a,b) isTRUE(all.equal(as.numeric(a),as.numeric(b),tolerance=1e-13))
    slopes <- list(c(5,19/5),c(53/13,13/3))
    person_products <- list(c(18.5,60.5,200.5),c(14.5,46.5,152.5))
    frame <- data.frame(id=c(1,1,2,2),site=c(0,1,1,0),x=c(0,1,2,4),y=c(0,1,4,16))
    data <- lapply(seq_len(nrow(frame)),function(i) list(frame$site[i],as.list(frame[i,names(bounds)])))
    without_keys <- lapply(data,function(r) list(numeric(),r[[2L]]))
    splits <- list(list(1:2,3:4),list(c(1,3),c(2,4)))
    site_draw <- invoke(site$transformation,lapply(splits[[1L]],function(i) data[i]))
    site_release <- dp_lm_moments(site,site_draw,scale=0)
    site_state <- dp_lm_refit(site,site_release)
    stopifnot(length(site_draw)==10L,identical(names(site_state$variance_components$blocks),'site'),
              fails(dp_lm_panel_moments(site_release,'within'),'native operation failed'))
    for (k in seq_along(splits)) {
        rows <- lapply(splits[[k]],function(i) data[i])
        fit <- invoke(dp_lm_measurement(joint,0,retain_moments=TRUE),rows)
        stopifnot(length(fit$moments$statistics)==13L,
                  identical(invoke(site$transformation,rows),site_draw),
                  identical(names(fit$model),c('mixed',effects)),
                  identical(fit$model,dp_lm_refit(joint,fit$moments)),
                  identical(fit$model$mixed,site_state),
                  close(coef(fit$model$pooled),coef(site_state)),
                  close(c(coef(fit$model$within)[1],coef(fit$model$between)[2]),slopes[[k]]),
                  identical(tail(dp_lm_panel_moments(fit$moments,'between')$statistics,3),person_products[[k]]))
        selected <- dp_lm_project(site,fit$moments)
        within <- dp_lm_panel_moments(fit$moments,'within')
        stopifnot(identical(selected$noise$draw_identity,fit$moments$noise$draw_identity),
                  identical(within$noise$draw_identity,fit$moments$noise$draw_identity),
                  selected$noise$scale_source == 'measurement', within$noise$scale_source == 'measurement',
                  fails(dp_lm_panel_moments(selected,'within'),'original mixed release'))
        bad <- fit$moments$statistics
        bad[selected$noise$rows[[20L]][[1L]]$index+1L] <- 4
        bad <- dp_lm_moments(joint,bad,scale=.125)
        states <- dp_lm_refit(joint,bad)
        stopifnot(states$mixed$variance_components$status=='component_rank',
                  identical(states[effects],fit$model[effects]))
        retained <- structure(list(model=states,moments=bad,plan=joint),class='odp_retained_linear_fit')
        diagnostics <- summary(retained,equation='within')
        stopifnot(identical(dp_lm_refit(retained),states), !is.null(diagnostics$residual_crossproducts),
                  close(diagnostics$gram_noise_ratio,.125*sqrt(2)/(21-person_products[[k]][1L])))
        bare <- lapply(splits[[k]],function(i) without_keys[i])
        stopifnot(identical(invoke(full$transformation,bare),invoke(covered$transformation,bare)))
    }
    calibrated <- function(p) binary_search_param(function(s) dp_lm_measurement(p,s),1,loss_of(rho=1),c(0,12000))
    stopifnot(identical(calibrated(full),calibrated(covered)))
    ns <- asNamespace('opendplean')
    stopifnot(ns$.carrier(input_space(joint$transformation)$handle)[[1L]] == ns$odp_tags[['momentBatch']])
    ids <- c('9007199254740992','9007199254740993')
    exact_frame <- transform(frame, id=ids[id], site=ids[site+1])
    fit <- dp_lm(f,exact_frame[c(1,3,2,4),],unit_of(contributions=1),loss_of(rho=1e30),domain=domain,person='id',
                 panel=effects,retain_moments=TRUE)
    stopifnot(identical(names(fit$model),c('mixed',effects)),identical(dp_lm_refit(fit),fit$model),
              max(abs(c(coef(fit$model$within)[1],coef(fit$model$between)[2])-slopes[[1L]])) < 1e-9)

    word_bytes <- function(x) ns$.odp('pack_signed_words',x)
    site <- c('9007199254740992','9007199254740993','9007199254740993','9007199254740992')
    ids <- c('-9223372036854775808','9223372036854775807')
    encounter <- c(1L,3L,2L,4L)
    person <- ids[frame$id[encounter]]
    perm <- encounter[order(match(person,unique(person)),seq_along(person))]
    stopifnot(identical(perm,1:4))
    numeric <- as.double(base::t(as.matrix(frame[perm,names(bounds)])))
    keys <- c(word_bytes(site[perm]),word_bytes(c(257,2,257,2)))
    offsets <- word_bytes(c(0,2,4))
    value <- ns$.moment_batch_value(4,c(1,1),c(0,1),numeric,keys,offsets)
    metric <- symmetric_distance()
    packed <- ns$.lm_mixed_plan(ns$.lm_formula(f),f,domain,metric,'id',NULL,NULL,
                                panel=effects,batch_roles=c(0,1))
    member <- function(p,v) as.logical(ns$.status('space_member',input_space(p$transformation)$handle,v))
    stopifnot(member(packed,value),
              fails(ns$.lm_mixed_plan(ns$.lm_formula(f),f,domain,metric,'id',NULL,NULL,
                                      panel=effects,batch_roles=integer()),'native operation failed'))
    bad <- ns$.moment_batch_value(4,2,c(0,1),numeric,keys,offsets)
    stopifnot(!member(packed,bad), !member(packed,ns$.moment_batch_value(4,c(1,1),c(0,1),numeric,keys,word_bytes(c(0,3,4)))),
              fails(ns$.moment_batch_value(4,c(1,1),c(0,1),numeric,keys[-1L],offsets),'native operation failed'))
    raw_invoke <- function(name,h,v) ns$.decode(ns$.call(name,h,v))
    old <- invoke(dp_lm_measurement(joint,0,retain_moments=TRUE),lapply(splits[[1L]],function(i) data[i]))
    m <- dp_lm_measurement(packed,0,retain_moments=TRUE)
    emitted <- raw_invoke('measure_invoke',m$handle,value)
    stopifnot(identical(emitted[[2L]],old$moments$statistics), identical(calibrated(joint),calibrated(packed)))
    root <- dp_lm_moments(packed,emitted[[2L]],scale=0)
    stopifnot(identical(dp_lm_refit(packed,root),old$model),
              identical(dp_lm_panel_moments(root,'between')$statistics,dp_lm_panel_moments(old$moments,'between')$statistics),
              identical(dp_lm_panel_moments(root,'within')$statistics,dp_lm_panel_moments(old$moments,'within')$statistics))
    noisy <- dp_lm_measurement(packed,2^-12,retain_moments=TRUE)
    stopifnot(check(noisy,1,loss_of(rho=1e14)))
    released <- noisy$finish(raw_invoke('measure_invoke',noisy$handle,value))
    stopifnot(identical(dp_lm_refit(packed,released$moments),released$model),
              identical(dp_lm_panel_moments(released$moments,'between')$noise$rows,
                        dp_lm_panel_moments(root,'between')$noise$rows))
    for (fixed in c(TRUE,FALSE)) {
        d <- moments_domain(bounds,4,fixed=fixed)
        row <- dp_lm_plan(y~x,d,response_gram=TRUE)
        b <- ns$.call('domain_moment_batch',d$handle,ns$.fit_encode('natList',c(0,1)))
        s <- make_space(ns$.domain(b),metric)
        schema <- ns$.call('value_first',ns$.call('moment_views',row$bound))
        p <- row
        p$bound <- ns$.call('make_fit_layout',s$handle,schema,ns$.fit_terms(list()))
        p$transformation <- ns$.trans(p$bound)
        v <- ns$.moment_batch_value(4,c(1,1),c(0,1),numeric,keys)
        r <- invoke(dp_lm_measurement(row,0,retain_moments=TRUE),lapply(data,`[[`,2L))
        m <- dp_lm_measurement(p,0,retain_moments=TRUE)
        fitted <- m$finish(raw_invoke('measure_invoke',m$handle,v))
        stopifnot(member(p,v), !member(p,value), identical(calibrated(p),calibrated(row)),
                  identical(dp_lm_refit(p,fitted$moments),r$model),identical(fitted$model,r$model))
    }
})
local({
    close <- function(x,y) isTRUE(all.equal(as.numeric(x),as.numeric(y),tolerance=1e-10))
    domain <- grouped_moments_domain(c(y=9),4,6,slots=6)
    make <- function(f) dp_lm_plan(f,domain,person='id',time='slot',slots=6,response_gram=TRUE)
    a <- y ~ lag(y,1); b <- y ~ lag(y,2); c <- y ~ lag(y,1)+lag(y,2)
    p <- make(list(ar1=a,gap=b,ar2=c))
    units <- list(rbind(c(0,1),c(1,2),c(2,4),c(4,8)),rbind(c(0,3),c(2,5),c(3,6),c(3,9),c(4,7),c(5,0)),
                  rbind(c(0,-1),c(1,0),c(2,3),c(3,2)))
    rows <- lapply(units,function(u) lapply(seq_len(nrow(u)),function(i) list(u[i,1],list(u[i,2]))))
    raw <- invoke(p$transformation,rows)
    stopifnot(identical(raw,c(6,11,33,16,12,64,3,9,29,14,1,5,13,2,0,2,6,29,167,83,12,52)))
    fit <- invoke(dp_lm_measurement(p,0,retain_moments=TRUE),rows)
    measurement <- dp_lm_measurement(p,.25,retain_moments=TRUE)
    noisy <- invoke(measurement, rows)
    gaussian <- chain(p$transformation, then_gaussian(.25))
    stopifnot(identical(noisy$model, dp_lm_refit(p, noisy$moments)), noisy$moments$noise$scale == .25,
              !identical(noisy$moments$draw, raw))
    for (d in 0:2) stopifnot(identical(delta(map(measurement,d),c(0,1)), delta(map(gaussian,d),c(0,1))))
    frame0 <- do.call(rbind,Map(function(id,u) data.frame(id,slot=u[,1],y=u[,2]),seq_along(units),units))
    retained <- dp_lm(list(ar1=a,gap=b,ar2=c),frame0,unit_of(contributions=1),loss_of(rho=1e30),
                      domain=domain,person='id',time='slot',slots=6,response_gram=TRUE,retain_moments=TRUE)
    stopifnot(close(coef(fit$model$ar1),c(32/15,-3/20)),close(coef(fit$model$gap),c(64/21,25/28)),
              close(coef(fit$model$ar2),c(17/4,-3/4,5/4)),
              close(summary(retained,equation='ar1')$residual_crossproducts,179/15),
              !is.null(dp_lm_contrast(retained,c(1,0),equation='ar1')$unavailable))
    draw <- raw+seq_along(raw)/1000
    moments <- dp_lm_moments(p,draw,scale=1)
    reordered <- make(list(dup=a,rev=y~lag(y,2)+lag(y,1),gap=b,ar1=a))
    stopifnot(identical(invoke(reordered$transformation,rows),raw))
    refit <- dp_lm_refit(reordered,moments)
    single <- make(a)
    projected <- dp_lm_project(single,moments)
    hidden <- make(c)
    logical <- (function() {
        ns <- asNamespace('opendplean')
        suppressMessages(trace('.call', where=ns, print=FALSE, tracer=quote({
            if (name %in% c('make_temporal_fit_layout','fit_plan_info'))
                stop('temporal reconstruction attempted to plan a measurement workload')
        })))
        on.exit(suppressMessages(untrace('.call',where=ns)))
        selected <- dp_lm_project(retained,formula=a)
        stopifnot(identical(dp_lm_refit(single,selected),dp_lm_refit(retained,formula=a)),
                  identical(dp_lm_refit(single,selected,alpha=c(1,2)),dp_lm_refit(retained,formula=a,alpha=c(1,2))),
                  inherits(try(dp_lm_project(hidden,selected),silent=TRUE),'try-error'))
        selected
    })()
    stopifnot(identical(logical$noise$draw_identity,retained$moments$noise$draw_identity),
              identical(logical$noise$rows,retained$moments$noise$rows[1:6]),
              identical(projected$draw,draw),identical(projected$noise$rows,moments$noise$rows[1:6]),
              identical(projected$noise$draw_identity,moments$noise$draw_identity),
              projected$noise$scale_source == 'external', noisy$moments$noise$scale_source == 'measurement',
              projected$noise$size==length(draw),projected$noise$scale==1,
              identical(coef(refit$dup),coef(refit$ar1)),
              identical(dp_lm_refit(single,projected), dp_lm_refit(single,moments)),
              close(unname(coef(dp_lm_refit(single,projected))[2]),(draw[1]*draw[4]-draw[5]*draw[2])/(draw[1]*draw[6]-draw[5]^2)),
              inherits(try(dp_lm_refit(make(c),projected),silent=TRUE),'try-error'),
              inherits(try(dp_lm_refit(retained,formula=y~lag(y,3)),silent=TRUE),'try-error'))
    tail <- dp_lm_project(make(list(gap=b,ar2=c)),moments)
    last <- make(b)
    nested <- dp_lm_project(last,tail)
    stopifnot(identical(tail$noise$rows,moments$noise$rows[7:22]),
              identical(nested$noise$rows,moments$noise$rows[17:22]),
              identical(dp_lm_refit(last,tail),dp_lm_refit(last,moments)),
              inherits(try(dp_lm_refit(single,tail),silent=TRUE),'try-error'))
    predictions <- dp_lm_predict_temporal(retained,data.frame(slot=c(2,1,4)),
        data.frame(slot=c(0,3,3),y=c(1,6,9)),equation='ar1')
    stopifnot(identical(predictions[[1]]$reason,'missing y at slot 1'),
              close(predictions[[2]]$value,32/15-.15),
              identical(predictions[[3]]$reason,'ambiguous history at slot 3'))
    forecasts <- dp_lm_predict_temporal(retained,data.frame(slot=c(2,1),y=c(99,-99)),
        data.frame(slot=c(0,1),y=c(1,100)),recursive=TRUE,equation='ar1')
    stopifnot(close(forecasts[[1]]$value,32/15-.15*(32/15-.15)))
    gap_forecast <- dp_lm_predict_temporal(retained,data.frame(slot=c(1,3)),
        data.frame(slot=c(0,2),y=c(1,99)),recursive=TRUE,equation='ar1')
    stopifnot(identical(gap_forecast[[2]]$reason,'missing y at slot 2'))
    forecast <- function(targets, history, recursive=FALSE) {
        dp_lm_predict_temporal(retained,targets,history,recursive=recursive,equation='ar1')
    }
    stopifnot(close(forecast(data.frame(slot=1,id='a'),data.frame(slot=0,id='a',y=1))[[1]]$value,32/15-.15),
              inherits(try(forecast(data.frame(slot=1,id='a'),data.frame(slot=0,id='b',y=1)),silent=TRUE),'try-error'),
              inherits(try(forecast(data.frame(slot=2),data.frame(slot=0:1,id=1:2,y=1:2),TRUE),silent=TRUE),'try-error'),
              inherits(try(forecast(data.frame(slot=1,id=NA_character_),data.frame(slot=0,y=1)),silent=TRUE),'try-error'))

    # Independently aligned 2SLS and first-stage references.
    set.seed(23)
    frame <- do.call(rbind,lapply(seq_len(20),function(id) {
        x <- runif(6,-1,1); z <- runif(6,-1,1); d <- 2*z+runif(6,-.3,.3)
        y <- .7*x+1.5*c(0,head(d,-1))+runif(6,-.2,.2)
        data.frame(id,slot=0:5,x,z,d,y)
    }))
    iv <- dp_lm(y~x+iv(lag(d,1),lag(z,1)+lag(z,2)),frame,unit_of(contributions=1),loss_of(rho=1e30),
                bounds=c(x=1,z=1,d=3,y=5),person='id',time='slot',slots=6,max_units=20,max_rows_per_unit=6,
                response_gram=TRUE,retain_moments=TRUE)
    at <- which(frame$slot>=2)
    Z <- cbind(1,frame$x[at],frame$z[at-1],frame$z[at-2]); X <- cbind(Z[,1:2],frame$d[at-1]); Y <- frame$y[at]
    Q <- qr.Q(qr(Z))
    stage <- dp_lm_refit(iv,first_stage=TRUE)
    stopifnot(close(unname(coef(iv$model)),qr.solve(crossprod(Q,X),crossprod(Q,Y))),
              close(unname(coef(stage)),qr.solve(Z,frame$d[at-1])),
              identical(colnames(stage$coefficients),'lag(d, 1)'))
})
cat("R framework parity tests passed\n")


