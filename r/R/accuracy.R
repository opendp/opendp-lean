# Public accuracy estimates for the ideal additive noise distributions.
# These are not privacy certificates or bounds on floating release rounding.
.accuracy_args <- function(value, alpha, inverse = FALSE) {
    if (!is.numeric(value) || length(value) != 1L || !is.finite(value) || value < 0)
        stop("scale or accuracy must be finite and nonnegative", call. = FALSE)
    if (!is.numeric(alpha) || length(alpha) != 1L || !is.finite(alpha) ||
        alpha <= 0 || alpha > 1 || (inverse && alpha == 1))
        stop(if (inverse) "alpha must be in (0, 1)" else "alpha must be in (0, 1]",
             call. = FALSE)
}

laplacian_scale_to_accuracy <- function(scale, alpha) {
    .accuracy_args(scale, alpha)
    -scale * log(alpha)
}
accuracy_to_laplacian_scale <- function(accuracy, alpha) {
    .accuracy_args(accuracy, alpha, inverse = TRUE)
    -accuracy / log(alpha)
}
gaussian_scale_to_accuracy <- function(scale, alpha) {
    .accuracy_args(scale, alpha)
    scale * stats::qnorm(log(alpha) - log(2), lower.tail = FALSE, log.p = TRUE)
}
accuracy_to_gaussian_scale <- function(accuracy, alpha) {
    .accuracy_args(accuracy, alpha, inverse = TRUE)
    accuracy / stats::qnorm(log(alpha) - log(2), lower.tail = FALSE, log.p = TRUE)
}

# For two-sided geometric noise, P(|X| > k) = 2 exp(-(k+1)/s)/(1+exp(-1/s)).
# The real-valued tolerance below can be floored, as in upstream OpenDP.
# Writing the logarithm this way avoids exp(1/scale) overflow.
discrete_laplacian_scale_to_accuracy <- function(scale, alpha) {
    .accuracy_args(scale, alpha)
    if (scale == 0) return(0)
    scale * (-log(alpha) - log1p(expm1(-1 / scale) / 2))
}
accuracy_to_discrete_laplacian_scale <- function(accuracy, alpha) {
    .accuracy_args(accuracy, alpha, inverse = TRUE)
    if (accuracy == 0) return(0)
    # The continuous solution is an upper bracket for the real tolerance.
    upper <- accuracy_to_laplacian_scale(accuracy, alpha)
    if (!is.finite(upper)) stop("accuracy scale exceeds binary64 range", call. = FALSE)
    # The continuous and discrete answers can coincide after rounding.
    if (discrete_laplacian_scale_to_accuracy(upper, alpha) <= accuracy) return(upper)
    binary_search(function(scale) discrete_laplacian_scale_to_accuracy(scale, alpha) <= accuracy,
                  c(0, upper))
}
