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

# Estimate log P(|X| >= k) under the ideal discrete Gaussian. Sum the
# relative masses directly at moderate scales; at large scales use an
# integral upper estimate to avoid work proportional to the noise scale.
.dg_log_tail <- function(scale, k) {
    if (k <= 0) return(0)
    if (scale == 0) return(-Inf)
    if (scale > 1024) {
        # Z >= sqrt(2*pi)*scale - 1; the two-sided numerator is at
        # most twice the integral from k-1 to infinity.
        correction <- -log1p(-1 / sqrt(2 * pi) / scale)
        return(min(0, log(2) + stats::pnorm((k - 1) / scale,
                   lower.tail = FALSE, log.p = TRUE) + correction))
    }
    # Beyond 40 standard deviations the omitted mass is below the
    # smallest positive binary64 alpha in this range of scales.
    end <- ceiling(40 * scale)
    if (k > end) return(-Inf)
    z <- 1 + 2 * sum(exp(-.5 * (seq_len(end) / scale)^2))
    exponent <- -.5 * (seq.int(k, end) / scale)^2
    first <- exponent[1L]
    if (!is.finite(first)) return(-Inf)
    log(2) + first + log(sum(exp(exponent - first))) - log(z)
}

discrete_gaussian_scale_to_accuracy <- function(scale, alpha) {
    .accuracy_args(scale, alpha)
    if (alpha == 1) return(0)
    if (scale == 0) return(1)
    # Return the smallest positive integer threshold with estimated
    # P(|X| >= threshold) <= alpha. Above the safe integer range no
    # consecutive thresholds can be represented in R.
    upper <- ceiling(40 * scale) + 1
    if (!is.finite(upper) || upper > 2^53 - 1)
        stop("accuracy exceeds the safe integer range", call. = FALSE)
    floor(binary_search(function(k) .dg_log_tail(scale, floor(k)) <= log(alpha),
                        c(0, upper), .T = "float"))
}

accuracy_to_discrete_gaussian_scale <- function(accuracy, alpha) {
    .accuracy_args(accuracy, alpha, inverse = TRUE)
    if (accuracy < 1 || accuracy != floor(accuracy) || accuracy > 2^53 - 1)
        stop("accuracy must be a positive integer in the safe integer range", call. = FALSE)
    binary_search(function(scale) .dg_log_tail(scale, accuracy) <= log(alpha),
                  list(0, NULL), .T = "float")
}
