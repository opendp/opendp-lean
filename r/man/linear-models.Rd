\name{dp_lm}
\alias{moments_domain}
\alias{grouped_moments_domain}
\alias{dp_moment_workload}
\alias{dp_moment_view}
\alias{dp_lm_plan}
\alias{dp_lm_measurement}
\alias{dp_lm}
\alias{dp_lm_moments}
\alias{dp_lm_refit}
\alias{dp_lm_project}
\alias{dp_lm_residual_crossproducts}
\alias{dp_lm_predict_rows}
\alias{dp_lm_predict_temporal}
\alias{unit_of}
\alias{loss_of}
\title{Fit linear models from bounded row moments}
\description{
Build a checked row-moment workload and fit least squares, ridge or 2SLS
by postprocessing a single Gaussian release. Temporal equations fit the
empirical conditional regression on each equation's complete windows;
lagging does not establish exogeneity or correct for omitted person effects.
Refits require the same window support and covered statistics. Temporal
inference intervals are unavailable. Use \code{dp_lm_predict_temporal}
for public time-series prediction; it returns a value or missing reason
for each target in the supplied order.
}
\usage{
moments_domain(bounds, max_rows, fixed = TRUE, nonnegative = character(),
               schema = NULL)
grouped_moments_domain(bounds, max_units, max_rows_per_unit,
                       nonnegative = character(), schema = NULL, slots = NULL)
dp_moment_workload(domain, terms = list(), input_metric = symmetric_distance(),
                   requests = NULL)
dp_moment_view(transformation, release, domain, terms)
dp_lm_plan(formula, domain, alpha = 0, weight = NULL,
           input_metric = symmetric_distance(), transformation = NULL,
           extra = list(), response_gram = FALSE,
           design_clip = NULL, design_rows = NULL, person = NULL,
           panel = NULL, penalty_matrix = NULL, time = NULL, slots = NULL,
           residual_covariance = NULL, pooled_gain = 1, panel_formula = NULL)
dp_lm_measurement(plan, scale, retain_moments = FALSE)
unit_of(contributions = NULL, changes = NULL, absolute = NULL, l1 = NULL,
        l2 = NULL, local = NULL, identifier = NULL, ordered = FALSE, U = NULL)
loss_of(epsilon = NULL, delta = NULL, rho = NULL)
dp_lm(formula, data, privacy_unit, privacy_loss, domain = NULL,
      bounds = NULL, max_rows = NULL, alpha = 0, weight = NULL,
      design_clip = NULL, schema = NULL, person = NULL, max_units = NULL,
      max_rows_per_unit = NULL, response_gram = FALSE, retain_moments = FALSE,
      panel = NULL, penalty_matrix = NULL, time = NULL, slots = NULL,
      residual_covariance = NULL, pooled_gain = 1, panel_formula = NULL)
dp_lm_moments(plan, release, scale = NULL)
dp_lm_refit(plan, moments = NULL, alpha = NULL, formula = NULL,
            response_gram = NULL, penalty_matrix = NULL, panel = NULL,
            first_stage = FALSE)
dp_lm_project(plan, moments = NULL, formula = NULL, response_gram = NULL)
dp_lm_residual_crossproducts(moments, model = NULL)
dp_lm_predict_rows(object, domain, input_metric = symmetric_distance())
dp_lm_predict_temporal(object, targets, history, recursive = FALSE, equation = NULL)
}
\arguments{
  \item{bounds}{Named numeric bounds for scalar fields. Use \code{NA} for
    the factor slot.}
  \item{schema}{Optional named list of public factor columns. Each entry's
    ordered distinct string \code{levels}, optional \code{reference}
    (defaults to the first level), and required \code{other} label are public.
    Missing and unknown labels are pooled into \code{other}.}
  \item{requests}{Optional \code{mapped_requests} from a plan whose
    \code{design_rows} output domain matches \code{domain}.}
  \item{object}{Released fitted state. For temporal prediction this may also
    be a named fit or a retained fit.}
  \item{targets, history}{Explicit public data frames for one trajectory, each
    with the declared time column. The person column may be omitted; if supplied,
    its identifiers must be nonmissing and agree across both frames.
    Targets require current predictors, not responses.}
  \item{recursive}{Feed earlier predicted responses into later targets in slot
    order instead of using observed responses at forecast slots.}
  \item{equation}{Name to select from a joint fit.}
  \item{first_stage}{For temporal IV, reconstruct the first-stage regression
    of the endogenous fields on controls and instruments on the IV sample.}
  \item{max_rows}{Public row cap, or public row count if \code{fixed} is true.}
  \item{max_units, max_rows_per_unit}{Public caps on protected people and their rows.}
  \item{person}{Public name of the identifier column for whole-person protection.
    Statistical grouping columns in data-frame fits use exact signed 64-bit
    integers. Supply canonical decimal strings for IDs outside the safe R
    numeric range. The protected person identifier may also be a label.}
  \item{time, slots, residual_covariance}{For tridiagonal lag-one residual
    covariance, set \code{residual_covariance = "lag_one"}, give the time
    column name and its public slot count, and encode times as integers in
    \code{0:(slots - 1)}. Gaps and duplicates suppress adjacency edges.
    Temporal formula regression uses \code{time} and \code{slots} with
    \code{residual_covariance = NULL}, and requires exactly one row at
    every required slot within each person. For example,
    \code{y ~ lag(x, 1) + (1 | site)} fits a lagged numeric predictor
    and current-row site random intercept together on those same windows
    with one release. Fixed predictors can include public categorical
    terms such as \code{factor(lag(group, 1))}. The combination supports
    unweighted OLS and optional panel fits on the same complete windows,
    but not lag-one residual covariance. Within and between panel summaries
    use only each person's eligible windows. Use
    \code{dp_lm_predict_temporal} for population-mean predictions with
    public history.}
  \item{pooled_gain}{Experimental public gain on the checked physical
    coordinates used by pooled normal equations in composed covariance
    fits. The default 1 leaves the encoding unchanged. Larger gains may
    improve fixed coefficients at the cost of more noise elsewhere.
    The gain must be between \code{2^-32} and \code{2^32}, inclusive; the
    scaled domain must still admit a finite certified representation.}
  \item{panel}{Optional selection of pooled, within or between fits. With a
    composed covariance formula, planning panels adds any missing person
    products to the same release and returns a named list with \code{mixed}
    and the selected effects. A post hoc panel refit requires the original
    retained release to cover the selected products.}
  \item{panel_formula}{With lagged mixed covariance and \code{panel}, an
    optional unweighted OLS formula without lags, offsets or random terms.
    The panel effects use all original person rows, including duplicate slots,
    while mixed covariance still uses complete windows. Both blocks share
    one calibrated draw. Omission keeps the existing same-window panel fit.}
  \item{penalty_matrix}{Optional symmetric positive semidefinite penalty
    on the ordered expanded slope coefficients.}
  \item{model}{Fitted state compatible with the tagged moments, or the name
    of an equation when supplying a retained named joint fit.}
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
  \item{formula}{Formula, or a named list of formulas for a joint row fit,
    with numeric products, optional intercept and
    \code{factor(column)} with a public schema.
    Use \code{cbind} for multiple responses. \code{(1 | person)} adds
    a random intercept for the declared protected person. Experimental
    composed covariance terms, such as \code{(1 + t | id) + (1 | site)},
    support bounded numeric random slopes and crossed or nested grouping.
    These require one unweighted response without offsets or penalties.
    A numeric IV
    equation may include one \code{iv(d, z1 + z2)} term. With a timed
    protected-person domain, RHS terms (including IV roles) may use
    \code{lag(column, k)} with a positive integer literal below \code{slots}.
    For a factor with a public schema, use \code{factor(g)} or
    \code{factor(lag(g, 1))}, including interactions such as
    \code{x * factor(lag(g, 1))}. These may be IV controls, but endogenous
    variables and excluded instruments must be numeric.}
  \item{alpha}{Finite nonnegative sum-of-squares ridge penalty. Refit accepts
    a vector of penalties and returns their fits in order, using \code{NULL}
    for any numerically unavailable fit in the path.}
  \item{weight}{Optional name of a nonnegative scalar weight field.}
  \item{plan}{Checked plan from \code{dp_lm_plan}, or a retained fit for
    formula refit and projection.}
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
  \item{moments}{Tagged moments from a compatible plan, or a retained fit
    for residual cross-products.}
}
\details{
Factor levels are used in public order. A factor main effect uses all levels
without an intercept and all nonreference levels with an intercept.
Interactions use nonreference deviations when the numeric term also
appears globally, and include every level otherwise. These rules apply
after term collection. The plan exposes the expanded order in
\code{term_columns}. Ridge penalizes the requested coefficient basis.
Multiple factors require an intercept and hierarchical factor interactions:
terms formed by removing a factor must also be present. The same rules apply
in grouped and panel fits and in the fixed design of composed covariance fits.
Ordinary multiple-factor workloads use generic polynomial
certificates; the specialized partition encoding remains available for one factor.
For a clipped formula, training uses the complete expanded predictor
list, and prediction uses the unclipped terms.

Use \code{dp_lm_refit} to fit a compatible target plan from retained
moments alone. The target may reassign or reorder predictors and responses
when all required weighted products are present and preprocessing matches. With clipping,
the complete ordered clipping design and its parameters must match.
For a context that releases a fitted model, pass the measurement's
\code{input_domain(measurement)} as the domain to \code{Context$compositor}.
\code{dp_lm_project} returns the target's tagged statistics with selected
decoder rows and the original physical width and scale. Refit and projection
use no additional rows, noise or privacy charge.
Named formula lists fit their equations from one shared release. A numerically
unavailable equation has a \code{NULL} result without discarding other fits
or the requested retained moments, even if every equation is unavailable.
A standalone fit with \code{retain_moments = TRUE} also returns its valid
moments with a \code{NULL} model if numerical reconstruction fails.
Named ordinary or temporal equations can override the shared weight using
\code{dp_equation(..., weight = "w")}, or opt out with \code{weight = NULL}.
For ordinary row equations, \code{dp_equation(..., design_clip = list(radius = 2))}
overrides the plan-wide clip; \code{design_clip = NULL} opts out. Equations
with different clips share one calibrated release, but have separate moment
blocks. Project or refit a compatible equation using those retained moments.
For timed fixed-effect equations, \code{dp_equation(..., sample = "rows")}
uses every original row of each person, including duplicate time slots, and
cannot contain lagged terms. The default (or \code{sample = "windows"}) uses
unique occupied slots with all required lags present. Both samples can be
specified in one named model for one calibrated release, but a projection
from one sample cannot read the other.
Omission inherits the outer weight. A temporal weight must be a contemporaneous
field; an unweighted temporal IV equation can share the release with weighted
least squares.
Project a target plan to inspect its individual summary.
IV fits use one endogenous column and one or more distinct excluded numeric
instruments. They require ordinary unweighted, unpenalized rows without design
clipping. A singular or indefinite instrument or structural system
returns an unavailable IV result. The numerical rank check uses the largest
absolute eigenvalue times the dimension divided by \eqn{2^{46}} and does not
establish instrument strength or validity. Prediction uses the observed
endogenous column and the controls. With \code{response_gram = TRUE},
\code{dp_lm_residual_crossproducts} projects the structural moments from a
retained IV fit. For a named joint fit, pass the equation name as \code{model}.
Random intercepts, random slopes, and crossed effects use the same
mixed covariance fit from pooled OLS residual moments. It accepts one
response and no weights or penalties. Prediction uses only the fixed
predictors. Variance estimates can be withheld when the component system
is rank deficient or dominated by noise. A grouped carrier uses one
outer list per protected person, with each row supplying a key vector
and the bounded fields.

Use \code{response_gram = TRUE} to retain response cross-products.
The extra block participates in calibration. Residual cross-products
are evaluated from the released original statistics and fitted
coefficients, including for ridge. Noisy indefinite results are
returned as computed.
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

grouped <- data.frame(person=rep(c("A","B","C","C"), each=2),
                      g=rep(c("low","high","low","high"), each=2),
                      x=rep(c(-1,1),4), y=c(-1,.5,-.5,0,0,1.5,.5,1))
unit <- unit_of(contributions=1)
loss <- loss_of(rho=1e8)
fit <- dp_lm(y ~ x * factor(g) + (1 | person), grouped, unit, loss,
             person="person", max_units=12, max_rows_per_unit=4,
             bounds=c(x=1,g=NA,y=2), schema=list(g=list(levels=c("low","high"),other="high")),
             retain_moments=TRUE)
dp_lm_refit(fit, formula=y ~ x + (1 | person))
dp_lm_refit(fit, formula=y ~ 1 + (1 | person))
dp_lm_refit(fit, formula=y ~ x)
dp_lm_refit(fit, formula=y ~ x, alpha=c(0,.25,1))
predict(fit$model, data.frame(x=.25,g="low"))

rows <- expand.grid(x=c(-1,1), z=c(-1,1))
rows$a <- with(rows, 1+x+2*z)
rows$b <- with(rows, 2-x+z)
rows$w <- 1+(rows$x > 0)
fit <- dp_lm(cbind(a,b) ~ x * z, rows, unit, loss, weight="w",
             bounds=c(x=1,z=1,a=5,b=5,w=2), max_rows=8,
             response_gram=TRUE, retain_moments=TRUE)
path <- dp_lm_refit(fit, alpha=c(.25,2))
b <- dp_lm_project(fit, formula=b ~ x * z, response_gram=TRUE)
fit_b <- dp_lm_refit(fit, formula=b ~ x * z, alpha=2, response_gram=TRUE)
dp_lm_residual_crossproducts(b, fit_b)
}
\value{
A domain, workload, decoded view, plan, measurement, tagged release or
fitted state, according to the function. With \code{retain_moments = TRUE},
the measurement returns a list with \code{model} and \code{moments}.
The high-level call also retains the public \code{plan}.
A tagged release exposes \code{statistics} in release order and
\code{summary} with \code{mass}, \code{mass_is_public},
\code{feature_sums}, \code{feature_squares}, \code{feature_gram},
\code{response_sums}, \code{feature_response}, and \code{response_gram}.
Omitted blocks are \code{NULL}. If decoding a finite draw produces an
out-of-range statistic, the affected slot is \code{NaN} and a complete
\code{summary} is unavailable. That slot cannot be projected as a number,
but refits and projections that do not require it remain available.
Feature-response products are response-major. When \code{coordinate_system} is \code{"mapped"}, the feature
statistics and their noise use the appended training coordinates. Fitted
coefficients and prediction use the original predictor terms.
Residual cross-products require a fitted state with the same ordered design
and named columns and preprocessing as the moments. Projection and refitting
also require the same named columns. Grouped fits use the released positive row
mass when centering, including after projection to a fixed-only model.
The \code{noise} component contains the physical \code{size},
checked sparse decoder \code{rows} in statistics order, and \code{scale}.
The \code{scale_source} is \code{"measurement"} for a native measurement,
\code{"external"} for a caller-supplied scale, or \code{NULL} when unknown.
Projections of one retained draw share the same in-memory \code{draw_identity};
separate imports or measurement invocations do not, even if their values match.
Neither an imported draw nor its scale establishes that a budget was spent.
Each decoder entry gives the zero-based physical \code{index},
\code{negative} sign flag, and exact \code{numerator} and
\code{denominator} as little-endian 64-bit limbs.
}
