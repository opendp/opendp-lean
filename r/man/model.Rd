\name{dp_model}
\alias{dp_model}
\alias{model_plan}
\alias{model_map}
\alias{model_measurement}
\alias{model_fit}
\alias{model_preview}
\alias{model_release}
\alias{release_fit}
\alias{release_read}
\alias{release_read_joint}
\alias{fit_refit}
\alias{fit_predict}
\alias{fit_inference}
\alias{fit_contrast}
\alias{fit_wald}
\alias{fit_effects}
\title{Private regression models on one release of moments}
\description{
\code{dp_model} declares named equations (R and brms style formulas) over
columns with public bounds. Lean compiles the equations to one vector of sums,
releases it once with Gaussian noise, and fits every equation from it. Refits,
predictions, contrasts, tests and effects are postprocessing of the same
release and cost no further privacy. \file{MODEL_GUIDE.md} walks through
examples; \file{MOMENTS.md} lists the formula grammar and every option.
}
\usage{
dp_model(equations, columns, max_rows, keys = list(), factors = list(), fixed = FALSE,
         nonnegative = character(), invariants = list(), ...)
model_plan(model)
model_map(model, bounds)
model_measurement(model, scale)
model_fit(model, data, bounds, scale = NULL, privacy_loss = NULL)
model_preview(model, bounds = NULL, scale = NULL, privacy_loss = NULL, data = NULL)
model_release(model, draw, scale)
release_fit(release, equations = NULL)
release_read(release, equation, ..., by = NULL, left = NULL, right = NULL)
release_read_joint(release, equation, statistics)
fit_refit(fit, equations)
fit_predict(fit, equation, data, response = 1L, forecast = integer())
fit_inference(fit, equation, response = 1L)
fit_contrast(fit, equation, weights, response = 1L, covariance = "noise")
fit_wald(fit, equation, hypotheses, response = 1L, covariance = "total")
fit_effects(fit, equation, data, response = 1L, covariance = "total")
}
\arguments{
  \item{equations}{A named list of formulas. An entry is a formula string, or
    \code{list(formula, options)} with options for that equation. A single
    unnamed string is the equation \code{y}.}
  \item{columns}{A named vector of public absolute bounds, one per numeric
    column; \code{NA} for a declared factor. Values outside a bound are clamped
    to it.}
  \item{max_rows}{A public cap on the number of rows.}
  \item{keys}{A named list mapping key columns to \code{"equality"} (a group
    label) or \code{"index"} (a time).}
  \item{factors}{A named list mapping factor columns to
    \code{list(levels, reference, other)}: public levels, the reference level
    (default the first), and the level unknown labels read as.}
  \item{fixed}{Whether the number of rows is public and fixed.}
  \item{nonnegative}{Numeric columns known to be nonnegative.}
  \item{invariants}{Public facts about groupings (key ranges, group lengths).}
  \item{...}{Equation options shared by every equation, such as
    \code{penalty = list(ridge = 1)}, \code{prior = list(sd = 1)},
    \code{series = list("id", "t")}, \code{response_gram = TRUE},
    \code{standard_errors = TRUE}, \code{variances = TRUE},
    \code{clip = list(radius = 2)}, \code{sigma = "g"} or
    \code{estimator = "scaler"}.}
  \item{model}{A model from \code{dp_model}.}
  \item{bounds}{Contribution bounds, the input distance: a list of
    \code{list(by = key names, num_groups, per_group, exclusive)}. For example,
    \code{list(list(per_group = 1))} is one row per person.}
  \item{scale}{The Gaussian noise scale. \code{0} releases the exact moments,
    for checks on public or synthetic data only.}
  \item{privacy_loss}{A budget from \code{loss_of} or \code{privacy_budget};
    the scale is calibrated against the privacy map under \code{bounds}.
    Give exactly one of \code{scale} and \code{privacy_loss}.}
  \item{data}{A data frame with the model's columns (and keys). For
    \code{model_preview}, public or made-up rows, used to approximate
    coefficient standard errors.}
  \item{draw, release}{A released vector of the plan and its scale; a release
    from \code{model_release} or a measurement.}
  \item{statistics, by, left, right}{Products of columns to read from a
    release, pooled or per group.}
  \item{fit}{A fit from \code{model_fit} or \code{release_fit}.}
  \item{equation}{An equation's name.}
  \item{response}{Which response (1-based) of a multi-response equation.}
  \item{forecast}{Rows (1-based) whose response is predicted recursively.}
  \item{weights}{A named vector of weights on \code{"1"} (the intercept) and
    term names.}
  \item{hypotheses}{A list of hypotheses, each a named vector of weights (its
    combination is 0) or \code{list(weights, value)}.}
  \item{covariance}{\code{"noise"} (the release's noise only; needs
    \code{variances = TRUE}), \code{"sampling"} or \code{"total"} (sampling
    plus noise; needs \code{standard_errors = TRUE}).}
}
\value{
\code{model_fit}, \code{release_fit} and \code{fit_refit} return a named list
of equation fits. Each fit has \code{ok}, \code{intercept}, \code{coefficients}
(named by term), \code{terms}, \code{diagnostics} (residual cross products,
\code{r_squared}, \code{residual_correlation}), and the estimator's outputs:
\code{variances}, \code{noise_covariance}, \code{standard_errors},
\code{sampling_covariance}, \code{posterior} (under a prior), \code{sigma}
(with \code{sigma = "g"}), or \code{error} when the fit failed.
\code{fit_predict} returns a vector; \code{fit_effects} a data frame of
\code{prediction} and \code{se}; \code{fit_contrast} the value and its
\code{se}; \code{fit_wald} the \code{statistic}, \code{df}, \code{p_value} and
\code{estimates}. \code{model_preview} returns the \code{scale} and, per
equation, the noise standard deviation of every statistic it reads.
}
\examples{
set.seed(1)
n <- 2000
d <- data.frame(x = runif(n, -1, 1), z = runif(n, -1, 1))
d$y <- 1 + 2 * d$x - d$z + 0.1 * rnorm(n)
m <- dp_model(list(a = "y ~ x + z", s = "y ~ bs(x, df = 4)"),
              columns = c(x = 1, z = 1, y = 5), max_rows = n,
              standard_errors = TRUE, variances = TRUE)
one_row <- list(list(per_group = 1))

# the exact moments (scale 0): a check on synthetic data
exact <- model_fit(m, d, one_row, scale = 0)
stopifnot(abs(exact$a$coefficients[["x"]] - coef(lm(y ~ x + z, d))[["x"]]) < 1e-9)

# a private release
fit <- model_fit(m, d, one_row, privacy_loss = loss_of(rho = 1))
fit_contrast(fit, "a", c(x = 1, z = 1))
fit_wald(fit, "a", list(c(x = 1)), covariance = "noise")
fit_effects(fit, "a", data.frame(x = c(-1, 1), z = 0, y = 0), covariance = "noise")
fit_predict(fit, "s", data.frame(x = c(-1, 0, 1), z = 0, y = 0))
small <- fit_refit(fit, list(b = "y ~ x"))
model_preview(m, bounds = one_row, privacy_loss = loss_of(rho = 1))$scale
}
