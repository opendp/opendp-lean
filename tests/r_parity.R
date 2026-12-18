library(opendplean)
fails <- function(expr, pattern) {
    err <- tryCatch({ force(expr); NULL }, error = identity)
    inherits(err, "error") && grepl(pattern, conditionMessage(err), fixed = TRUE)
}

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
    private <- dp_lm(f,frame,unit_of(contributions=1),loss_of(rho=1e30),domain=domain,
                     person="id",time="slot",slots=4,residual_covariance="lag_one",retain_moments=TRUE,pooled_gain=8)
    stopifnot(close(coef(private$model),coef(lm(y ~ x+t,frame))), !is.null(private$moments$noise$scale))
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
    stopifnot(identical(projected$draw,draw),identical(projected$noise$rows,moments$noise$rows[1:6]),
              projected$noise$size==length(draw),projected$noise$scale==1,
              identical(coef(refit$dup),coef(refit$ar1)),
              close(unname(coef(dp_lm_refit(single,projected))[2]),(draw[1]*draw[4]-draw[5]*draw[2])/(draw[1]*draw[6]-draw[5]^2)),
              inherits(try(dp_lm_refit(make(c),projected),silent=TRUE),'try-error'),
              inherits(try(dp_lm_refit(retained,formula=y~lag(y,3)),silent=TRUE),'try-error'))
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


