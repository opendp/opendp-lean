# Moment models

How the moment stack works as built. `MOMENT_MODEL_DESIGN.md` is the design it was built
from; its file and line references describe the code before the rebuild. Experiment records
are listed in `experiments/README.md`.

A model is a set of named equations on one table. Lean compiles every sum of products the
equations need into one released vector with one Gaussian measurement, and fits each equation
from the release afterwards. The fit is postprocessing: it adds no statistic, bound or proof
obligation, so a refit or a different estimator on the same release costs no privacy.

## Pipeline

| Step | What happens | Modules |
| --- | --- | --- |
| Table | The input is one packed row batch: numeric fields with declared bounds, and Int64 key columns. A person, if there is one, is an ordinary key column. Membership checks only the declared bounds and public key facts. | `Transformations/MomentBatch`, `MomentTable`, `Dynamic/MomentTable` |
| Distance | Contribution bounds, as in OpenDP's Polars frame distance: each names a grouping (a list of key columns) with an optional number of groups (L0) and of rows per group (L∞). Two tables are close when their symmetric difference satisfies every bound. | `MomentTable` |
| Row map | Clipping, factor indicators and derived fields act on each row and keep the table's bounds. | `MomentTableMap`, `MomentOneHot`, `Measurements/DesignRows` |
| Terms | Every statistic is a rational combination of one term type, `MomentStatTerm`: two monomials summed over rows that share an outer and an inner group, divided by a mass (row count, window count or a weight sum). Lags read complete windows of a series. | `MomentTerm`, `MomentWindowSample` |
| Compile | Normalize terms to atoms, choose a physical basis by exact elimination, certify each requested statistic against it, optionally scale coordinates by public gains, and bound the squared L2 change of the vector between close tables. | `MomentStatCompiler`, `MomentRowBound`, `MomentTermStability`, `MomentWeightedMass`, `MomentKeyBuckets` |
| Measure | One Gaussian measurement on the vector, with its zCDP guarantee from the certified radius. | `Dynamic/MomentModel` (`ffiMakeModelMeasurement_privacy`) |
| Read | A requested combination is solved over the visible released columns by exact elimination, choosing the combination of least noise variance (untrusted search), then checked for every interpretation of the atoms. Only the columns a read uses are decoded, so one overflow fails only the reads that use it. | `MomentReader` |
| Fit | Each equation reads what it needs and fails alone when a statistic is missing. | `Measurements/MomentModel`, `LinearFit`, `MomentModelFit`, `MomentEstimators`, `Dynamic/MomentModelOutput` |

The privacy proof covers the table through the measurement. Reads and fits are binary64
postprocessing. `Measurements/LinearAlgebra` holds the shared matrix code: the Jacobi
eigensolver, the spectral solves and their rank cutoff, the exact PSD check, the pseudo-inverse
and coordinate descent. `Measurements/LinearFit` holds the solvers on a fit summary: least
squares and penalties, elastic net, instruments, priors, the scaler and diagnostics.

## Specification

Hosts send the table layout and one JSON specification; Lean parses, plans, compiles and fits.
The specification reader is the only list of option names, and it refuses unknown keys by name.

- Model keys: `fields`, `keys`, `factors`, `equations`.
- Factor keys: `column`, `levels`, `reference`, `other`.
- Equation options: `name`, `formula`, `weight`, `penalty`, `series`, `rows`, `residual_lag`,
  `response_gram`, `standardize`, `priority`, `levels`, `estimator`, `variances`, `clip`,
  `response_clip`, `standard_errors`, `prior`, `sigma`.
- Penalties: `ridge`, `lasso`, `elastic_net` [alpha, l1 ratio], `adaptive` [alpha, factors],
  `matrix`.
- Prior (instead of a penalty): `mean` (default 0), `sd` (required), `sigma` (optional). The
  coefficients get independent normal priors and the intercept a flat one. The estimate is the
  conjugate posterior mean. The output key `posterior` holds `sigma` (the given σ, or
  √(RSS/(n − k)) from the release), `covariance` (σ²(X′X + diag(σ²/sd²) + S)⁻¹ plus the
  release's noise covariance, intercept first) and `sd`. Instruments or several responses give
  no posterior.
- Estimators: least squares (default, with blocks, instruments and penalties as the formula and
  options say), `scaler`, `pca`, `covariance` (shrinkage), `graphical_lasso`,
  `factor_analysis`, `lda`, `qda`, `naive_bayes`, `centroid` (by a factor), `cca`, `pls`,
  `reduced_rank`, `multitask`.
- Clips: `radius`, `center`, `scale`; a clipped fit is reported in the raw terms' units.

### Formula grammar (`Measurements/MomentFormula`)

```
y ~ x + factor(site) + lag(x, 1)            fixed terms, factors, lags
  + x:z + x*z                                products; a*b is a + b + a:b
  + iv(d, z1 + z2)                           endogenous d, excluded instruments
  + offset(o)                                offset
  + (1 + x | id) + (1 | site) + (1 | a:b)    random blocks; crossed; nested key
  + absorb(id)                               within estimator
  + between(id)                              between estimator (group means)
  + (1 + x || id)                            uncorrelated blocks: (1 | id) + (0 + x | id)
  + (1 | a/b)                                nested: (1 | a) + (1 | a:b); a/b in fixed terms is a + a:b
  + poly(x, 3) + I(x^2 * z)                  raw powers x, x², x³; a monomial
  + bs(x, df = 5) + bs(z, knots = c(-1, 0.5)) B-spline bases
  + s(x, k = 10, sp = 2)                     P-spline: basis plus a difference penalty
  + me(x, sx) + me(z, 0.5)                   measured with Gaussian error of sd sx, 0.5
  + ar(time, gr)                             lag-one residual covariance within gr (p = 1)
```

The sugar is parsing only: each form compiles to the same plan as its expansion. `poly(x, k)`
releases raw powers, not R's default orthogonal polynomials: an orthogonal basis is computed
from the data, which the release cannot see. Fitted values are the same; the coefficients are
those of `poly(x, k, raw = TRUE)`. Repeated factors are named as powers (`x^2`).

Splines are row maps: each distinct basis appends one field to the row map. The field holds the B-spline
functions at the column's value, clamped to the boundary (a NaN reads the low end), computed
in binary64 and pulled into the unit L2 ball. B-spline values are nonnegative and sum to 1, so
the pull changes them by rounding at most, and the bound comes from the pull rather than from a
proof about B-splines
(`MomentBatchRowMap.appendSpline?`).
- `bs(x, df, knots =, degree = 3, Boundary.knots =)` follows `splines::bs` with
  `intercept = FALSE`: terms read every function except the first, named `bs(x)[j]`.
- The boundary defaults to the column's public bound `[-r, r]`. R's default is `range(x)`,
  which the release cannot see.
- With `df`, the interior knots are evenly spaced. R puts them at quantiles.
- With explicit `knots` and `Boundary.knots`, the coefficients equal R's for data inside the
  boundary.
- `bs(lag(x, 1))` reads the field at the earlier row, and `bs(x):z` takes products with the
  basis.

`s(x, k = 10, sp = λ, Boundary.knots =)` is a P-spline (Eilers and Marx), not mgcv's thin-plate
basis:
- the basis is cubic with `k` functions and evenly spaced knots, giving `k − 1` coefficients;
- the penalty is λ times the sum of squared second differences of the coefficients, with the
  first coefficient fixed at 0;
- λ is public and given, not selected from the data;
- the penalty is the equation's `smoothing` matrix, which is added to the quadratic part of any
  penalty or prior (ridge, matrix, prior, the elastic net's Gram, any of them standardized) and rescaled under a design clip;
- only the main `s()` terms carry it, so `s(x):z` is not penalized;
- a smoothed fit has no sampling covariance.

`me(x, sd)`: x is observed with independent Gaussian error whose sd at a row is the column `sd`
or a public number.
- Every pooled product the equation reads is corrected to the latent x's (`momentLatent?`):
  E[x_obs^k r] = Σ over even j of C(k, j) (j − 1)!! E[x^(k−j) sd^j r], inverted step by step.
- The correction monomials (x^(k−j) sd^j r) are added to the plan. Plans without `me()` are
  unchanged.
- `I(x^2)`, products and lags (the error is independent across rows) are corrected at every
  power.
- A corrected design Gram that is not PSD fails the fit. This happens when the error's sd
  exceeds the data's spread, or under heavy noise.
- Per-level fits (`levels`) are corrected within each level.
- With blocks or the lag-one residual, `me()` is refused, because their per-key statistics
  include same-row products the correction does not cover yet. This is the one correctness
  limit of the grammar.
- Under a design clip, and in `bs()` or `s()` of x, terms read a derived field, which is not
  corrected: `me()` then corrects only products that read x directly.
- A corrected fit has no classical sampling covariance and no conjugate posterior.

Equation option `sigma: "g"` (brms's `sigma ~ g`) fits one residual variance per level of the
factor g:
- the coefficients are feasible GLS, with weights 1/σ_g² on the level Grams and the equation's
  penalties included;
- penalties see the weights normalized to Σ n_g w_g = n, so the weighted residual sum is in the
  response's squared units, and equal variances give the unweighted fit;
- a prior sees the weights 1/σ_g² with σ = 1, giving the conjugate posterior mean given the
  level variances (any `sigma` in the prior is unused);
- σ_g² = RSS_g/n_g, the maximum-likelihood variance, iterated until it settles; the fit fails
  if it has not settled after 100 rounds;
- there is no classical sampling covariance and no conjugate posterior; the noise covariance
  (`variances`) is by central differences through the iterated fit;
- the output `sigma` maps level names to residual sds;
- it reads the Gram within each level, and the fit fails when a level's released mass or
  residual sum is not positive;
- it needs least squares with one response, and is refused with blocks or the lag-one
  residual.

The diagnostics include `residual_correlation`: the responses' residual correlation (brms's
`rescor`), from the residual cross products. It needs `response_gram`, and is null when a
released residual sum of squares is not positive or, under noise, a correlation falls outside
[-1, 1].

## Hosts

Python (`python/opendp/model.py`) and R (`r/R/model.R`) keep only packing and display.

| Python | R | |
| --- | --- | --- |
| `Model(equations, columns=, max_rows=, ...)` | `dp_model(...)` | the specification |
| `plan()`, `map(bounds)`, `measurement(scale)` | `model_plan`, `model_map`, `model_measurement` | compile; bounds distance; the measurement |
| `fit(rows, bounds=, scale= or privacy_loss=)` | `model_fit` | release and fit in one call |
| `preview(...)` | `model_preview` | noise SD of every released sum, and approximate SEs at public rows, without data |
| `release(draw, scale)`, `Release.fit`, `read`, `read_joint` | `model_release`, `release_fit`, `release_read`, `release_read_joint` | work from a stored draw |
| `Fit.refit`, `predict`, `inference` | `fit_refit`, `fit_predict`, `fit_inference` | postprocessing of one release |
| `Fit.contrast`, `wald`, `effects`, `EquationFit.r_squared` | `fit_contrast`, `fit_wald`, `fit_effects`, `diagnostics$r_squared` | a linear combination and its SE; a joint Wald test (χ²); predictions with SEs at public rows; R² |

Effects and tests take `covariance = "noise"` (the release's noise only), `"sampling"` or
`"total"` (sampling plus noise, as classical standard errors with the noise added; needs
`standard_errors`).

Python also has scikit-learn style estimators (`LinearRegression`, `Ridge`, `StandardScaler`,
`PCA`) on the same path.

## Checks

- `scripts/regression.sh`: CI's proof build and Lean check files, then the moment experiments
  compared with `experiments/baselines/` (timings masked). `--update` replaces the baselines.
  `experiments/MomentAcceptance.lean`, the design's acceptance model, runs compiled
  (`lake exe momentAcceptance`, about two minutes) and exits nonzero if a check fails.
- `scripts/build-native.sh` and `scripts/build-r.sh`: the native library, then the Python and R
  suites (`tests/python_model*.py`, `tests/r_model.R`), which check fits against NumPy,
  scikit-learn and base R.
