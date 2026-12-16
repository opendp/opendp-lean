\name{dp_lm}
\alias{moments_domain}
\alias{dp_moment_workload}
\alias{dp_moment_view}
\alias{dp_lm_plan}
\alias{dp_lm_measurement}
\alias{dp_lm}
\alias{dp_lm_moments}
\alias{dp_lm_refit}
\title{Fit numeric linear models from bounded row moments}
\description{
Build a checked row-moment workload and fit least squares or ridge by
postprocessing a single Gaussian release. Fitted states support
\code{coef} and \code{predict} on public data.
}
\usage{
moments_domain(bounds, max_rows, fixed = TRUE, nonnegative = character())
dp_moment_workload(domain, terms, input_metric = symmetric_distance())
dp_moment_view(transformation, release, domain, terms)
dp_lm_plan(formula, domain, alpha = 0, weight = NULL,
           input_metric = symmetric_distance(), transformation = NULL,
           extra = list())
dp_lm_measurement(plan, scale, retain_moments = FALSE)
dp_lm(formula, data, domain, scale, d_in, budget, alpha = 0, weight = NULL,
      input_metric = symmetric_distance(), retain_moments = FALSE)
dp_lm_moments(plan, release)
dp_lm_refit(plan, moments, alpha = plan$alpha)
}
\arguments{
  \item{bounds}{Named numeric bounds for scalar fields.}
  \item{max_rows}{Public row cap, or public row count if \code{fixed} is true.}
  \item{fixed}{Whether the row count is public and fixed.}
  \item{nonnegative}{Names of fields restricted to nonnegative values.}
  \item{domain, input_metric}{Public bounded-row domain and symmetric distance.}
  \item{terms, extra}{Lists of character vectors. Each vector names the
    factors of one product. An empty vector requests a count.}
  \item{transformation}{Compatible checked row-moment workload.}
  \item{release}{Finite noisy vector from the specified workload.}
  \item{formula}{Numeric formula with optional interactions and intercept.
    Use \code{cbind} for multiple responses.}
  \item{alpha}{Finite nonnegative sum-of-squares ridge penalty.}
  \item{weight}{Optional name of a nonnegative scalar weight field.}
  \item{plan}{Checked plan returned by \code{dp_lm_plan}.}
  \item{scale}{Gaussian noise standard deviation.}
  \item{retain_moments}{Whether to return the tagged moments with the fitted model.}
  \item{data}{Data frame with the declared numeric columns.}
  \item{d_in, budget}{Public edit distance and privacy allowance.}
  \item{moments}{Tagged moments from a compatible plan.}
}
\value{
A domain, workload, decoded view, plan, measurement, tagged release or
fitted state, according to the function. With \code{retain_moments = TRUE},
the measurement returns a list with \code{model} and \code{moments}.
}
