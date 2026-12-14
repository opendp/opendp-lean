library(opendplean)
fails <- function(expr, pattern) {
    err <- tryCatch({ force(expr); NULL }, error = identity)
    inherits(err, "error") && grepl(pattern, conditionMessage(err), fixed = TRUE)
}

# Use the same callable/pipe conventions as the existing OpenDP R package.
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
stopifnot(identical(binary_search(function(x) x >= 7L, c(0L, 10L)), 7L),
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
# No private invocation is required to calibrate a certified Laplace map.
make <- function(scale) make_laplace(s, scale = scale)
scale <- binary_search_param(make, 1, .5, c(0, 4))
stopifnot(scale == 2, check(binary_search_chain(make, 1, .5, c(0, 4)), 1, .5),
          !check(make(2 - .Machine$double.eps), 1, .5))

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
cat("R framework parity tests passed\n")

