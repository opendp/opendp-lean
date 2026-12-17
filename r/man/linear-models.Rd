\name{dp_lm}
\alias{moments_domain}
\alias{dp_moment_workload}
\alias{dp_moment_view}
\alias{dp_lm_plan}
\alias{dp_lm_measurement}
\alias{dp_lm}
\alias{dp_lm_moments}
\alias{dp_lm_refit}
\alias{dp_lm_project}
\alias{dp_lm_predict_rows}
\alias{unit_of}
\alias{loss_of}
\title{Fit linear models from bounded row moments}
\description{
Build a checked row-moment workload and fit least squares or ridge by
postprocessing a single Gaussian release. Fitted states support
\code{coef} and \code{predict} on public data.
}
\usage{
moments_domain(bounds, max_rows, fixed = TRUE, nonnegative = character(),
               schema = NULL)
dp_moment_workload(domain, terms = list(), input_metric = symmetric_distance(),
                   requests = NULL)
dp_moment_view(transformation, release, domain, terms)
dp_lm_plan(formula, domain, alpha = 0, weight = NULL,
           input_metric = symmetric_distance(), transformation = NULL,
           extra = list(), response_gram = FALSE,
           design_clip = NULL, design_rows = NULL)
dp_lm_measurement(plan, scale, retain_moments = FALSE)
unit_of(contributions = NULL, changes = NULL, absolute = NULL, l1 = NULL,
        l2 = NULL, local = NULL, identifier = NULL, ordered = FALSE, U = NULL)
loss_of(epsilon = NULL, delta = NULL, rho = NULL)
dp_lm(formula, data, privacy_unit, privacy_loss, domain = NULL,
      bounds = NULL, max_rows = NULL, alpha = 0, weight = NULL,
      design_clip = NULL, schema = NULL)
dp_lm_moments(plan, release, scale = NULL)
dp_lm_refit(plan, moments, alpha = plan$alpha)
dp_lm_project(plan, moments)
dp_lm_predict_rows(object, domain, input_metric = symmetric_distance())
}
\arguments{
  \item{bounds}{Named numeric bounds for scalar fields. Use \code{NA} for
    the factor slot.}
  \item{schema}{Optional one-element named list for the factor column.
    Its ordered distinct string \code{levels}, optional \code{reference}
    (defaults to the first level), and required \code{other} label are public.
    Missing and unknown labels are pooled into \code{other}.}
  \item{requests}{Optional \code{mapped_requests} from a plan whose
    \code{design_rows} output domain matches \code{domain}.}
  \item{object}{Released fitted state. The returned row transformation
    appends predictions for use in a separately protected query.}
  \item{max_rows}{Public row cap, or public row count if \code{fixed} is true.}
  \item{fixed}{Whether the row count is public and fixed.}
  \item{nonnegative}{Names of fields restricted to nonnegative values.}
  \item{domain, input_metric}{Public bounded-row domain and symmetric distance.}
  \item{terms, extra}{Lists of character vectors. Each vector names the
    factors of one product. An empty vector requests a count. A two-column
    numeric matrix can instead supply zero-based field and component
    indices, including references to the appended design field.}
  \item{transformation}{Compatible checked row-moment workload.}
  \item{design_clip}{Optional list with a positive \code{radius} and
    optional \code{center} and positive \code{scale} vectors in the
    normalized predictor order. The plan exposes that order in
    \code{term_columns}. Defaults are zero center and unit scale.}
  \item{design_rows}{Certified row transformation from a configured plan,
    required when binding a factor or clipped formula to an existing workload
    compiled on its output domain.}
  \item{release}{Finite noisy vector from the specified workload.}
  \item{formula}{Formula with numeric products, optional intercept and up to one
    \code{factor(column)} with a public schema.
    Use \code{cbind} for multiple responses.}
  \item{alpha}{Finite nonnegative sum-of-squares ridge penalty.}
  \item{weight}{Optional name of a nonnegative scalar weight field.}
  \item{plan}{Checked plan returned by \code{dp_lm_plan}.}
  \item{scale}{Gaussian noise standard deviation. For an external vector,
    \code{NULL} leaves the scale unknown.}
  \item{response_gram}{Whether to include the symmetric Gram of the
    declared responses, using the model's weights when supplied.}
  \item{retain_moments}{Whether to return the tagged moments with the fitted model.}
  \item{data}{Data frame with the declared columns. The factor accepts
    R character or factor values and uses their labels.}
  \item{contributions, changes}{Number of insertions or removals, or number of
    replacements. One replacement counts as two symmetric edits.}
  \item{absolute, l1, l2, local}{Numeric aggregate or local privacy distance.}
  \item{identifier, ordered}{Not currently supported.}
  \item{U}{Optional numeric distance type.}
  \item{epsilon, delta, rho}{Privacy parameters. Supply either epsilon or rho.
    A missing delta denotes zero; Gaussian model fitting requires positive delta.}
  \item{privacy_unit, privacy_loss}{The public unit and allowance returned by
    \code{unit_of} and \code{loss_of}.}
  \item{moments}{Tagged moments from a compatible plan.}
}
\details{
Factor levels are used in public order. A factor main effect uses all levels
without an intercept and all nonreference levels with an intercept.
Interactions use nonreference deviations when the numeric term also
appears globally, and include every level otherwise. These rules apply
after term collection. The plan exposes the expanded order in
\code{term_columns}. Ridge penalizes the requested coefficient basis.
For a clipped formula, training uses the complete expanded predictor
list, and prediction uses the unclipped terms.

Use \code{dp_lm_refit} to fit a compatible target plan from retained
moments alone. The target may select and reorder predictors and responses
given the required source blocks, weight and preprocessing. With clipping,
the complete ordered clipping design and its parameters must match.
\code{dp_lm_project} returns the target's tagged statistics with selected
decoder rows and the original physical width and scale. Refit and projection
use no additional rows, noise or privacy charge.
}
\examples{
rows <- data.frame(x1=c(-1,0,1), x2=c(1,0,-1), y=c(2,3,1))
model <- dp_lm(y ~ x1 * x2, rows, bounds=c(x1=2,x2=3,y=10), max_rows=10000,
               privacy_unit=unit_of(contributions=1),
               privacy_loss=loss_of(epsilon=1,delta=1e-6))
coef(model)
predict(model, data.frame(x1=1,x2=0))

rows <- data.frame(g=c("A","B","C","A","C","B"), x=c(-1,0,1,1,0,2),
                   y=c(-1,-1,3,3,4,1), w=c(1,2,1,2,1,1))
schema <- list(g=list(levels=c("B","C","A"), reference="A", other="C"))
domain <- moments_domain(c(g=NA,x=2,y=4,w=2), 8, fixed=FALSE,
                         nonnegative="w", schema=schema)
fit <- dp_lm(y ~ x * factor(g), rows, unit_of(contributions=1), loss_of(rho=2^16),
             domain=domain, weight="w", alpha=1)
predict(fit, data.frame(g="C", x=2))

covering <- dp_lm_plan(y ~ x * factor(g), domain, weight="w")
source <- invoke(dp_lm_measurement(covering, .125, retain_moments=TRUE), rows)$moments
target <- dp_lm_plan(y ~ x, domain, weight="w")
projected <- dp_lm_project(target, source)
predict(dp_lm_refit(target, projected, alpha=1), data.frame(x=2))
}
\value{
A domain, workload, decoded view, plan, measurement, tagged release or
fitted state, according to the function. With \code{retain_moments = TRUE},
the measurement returns a list with \code{model} and \code{moments}.
A tagged release exposes \code{statistics} in release order and
\code{summary} with \code{mass}, \code{mass_is_public},
\code{feature_sums}, \code{feature_squares}, \code{feature_gram},
\code{response_sums}, \code{feature_response}, and \code{response_gram}.
Omitted blocks are \code{NULL}. Feature-response products are
response-major. When \code{coordinate_system} is \code{"mapped"}, the feature
statistics and their noise use the appended training coordinates. Fitted
coefficients and prediction use the original predictor terms.
The \code{noise} component contains the physical \code{size},
checked sparse decoder \code{rows} in statistics order, and \code{scale}.
Each decoder entry gives the zero-based physical \code{index},
\code{negative} sign flag, and exact \code{numerator} and
\code{denominator} as little-endian 64-bit limbs.
}
