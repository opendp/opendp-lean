# Stage 6: hosts

The old fitting assertions (`tests/python_api.py` from line 1958, `tests/temporal_regression.py`,
the fitting parts of `tests/r_api.R` and `tests/r_parity.R`) map to the new host suites
`tests/python_model.py` and `tests/r_model.R`. Each old assertion maps to a new check, or is
dropped with a reason, or is listed as a gap.

## Host changes in this stage

- `OpenDP/Dynamic/MomentModel.lean`: `momentJsonFloat` writes the exact decimal of a binary
  float (`num·5^k / 10^k`). Lean's float printer had rounded results to six digits.
- `python/opendp/model.py`: the wrapper formula kept terms in set order. It now keeps column order.
- `r/R/model.R` (new): the R twin of `model.py`, with the same specification and exports.
  - It includes a JSON writer and reader. R's decimal parser is not correctly rounded: about 21%
    of 17-digit strings parse to a neighbouring double. The reader therefore decodes the exact
    decimals natively written by Lean, dividing the digits by 5^k and scaling by 2^-k.
- `r/R/framework.R`: a rational L2 radius that is not a float (the plan's map) now decodes to the
  nearest double instead of failing.

## Python map

### `test_native_fitting` (1958–2120) → `section_estimators`

| Old assertion | New check |
| --- | --- |
| scaler mean, variance, scale vs numpy (fixed and free) | `scaler mean/variance/scale (fixed=…)` |
| ridge coefficients and intercept vs numpy; 73/29 intercept | `ridge coefficients/intercept`, `ridge intercept literal 73/29` |
| standardized ridge vs numpy | `standardized ridge`, `standardized intercept` |
| PCA direction and variance | `PCA direction`, `PCA variance` |
| measurement map equals plan then Gaussian | `measurement map = plan then Gaussian` |
| a noisy fit equals its refit from the retained release | `a fit is the refit of its own release` |
| refit needing absent statistics fails | `refit needing absent statistics fails alone` |
| width-one zero-scatter PCA | `PCA of one zero-scatter column` |
| block ridge b0 = 0 and the rank-one normal equations | `block ridge: b0 = 0`, `block ridge: normal equations…` |
| block PCA variances and second direction | `block PCA variances`, `block PCA second direction` |
| old view/consumer objects, kind numbers | DROPPED: old plumbing |

### `test_fitting_from_checked_views` (2122–2218) → `section_shared`

| Old assertion | New check |
| --- | --- |
| a shared statistic released once: joint plan fits equal separate fits | `… same fit alone and jointly` |
| refits of ridge3/scaler/PCA from the ridge release equal joint fits | `refit of … = its joint fit` |
| the scaler's diagonal release cannot answer PCA | `the scaler releases squares…` |
| reads with noise variance; absent product refused | `read: …` |
| compile_moment_views / consumer dicts | DROPPED: old plumbing |

### `test_linear_models` (2220–2729) → `section_linear_models`

| Old assertion | New check |
| --- | --- |
| OLS rank 3 and term names | `OLS rank 3`, `term names` |
| weight total 3/4; response gram literal | `released weight total 3/4`, `response gram …` |
| α ∈ {0, 1/8}: fit equals augmented least squares | `weighted fit α=… = augmented least squares` |
| residual cross products recovered from the summary, literals | `residual cross products from the release` |
| predictions (449/78, 9/2), (5, 19/5) | `prediction at x1=2, x2=-1` and native `predict = intercept + Σ b x` |
| weighted mean; no-intercept spellings | `weighted mean…`, `no intercept…` |
| union of scaler, ridge, PCA, weighted formula: each fit equals its own plan's fit (fixed and free) | `union fit of … = its own plan's fit` |
| reordered models give the same map and states | `equation order does not change the map` |
| each union state equals its projection from a noisy draw | `refit of … alone from the union draw = its union fit` |
| fit/moment measurement maps equal plan then Gaussian | `measurement map = plan then Gaussian at d=…` |
| a negative weighted mass withholds only the weighted fit | `a nonpositive weighted mass fails the weighted fit`, `the other equations still fit…` |
| relabeled columns: same coefficients, own labels | `relabeled columns…` |
| compact response Gram; permuted responses; subset y2 ~ 0 + x1; y1 ~ y2 from the Gram | `response Gram = Σ y yᵀ`, `permuted responses…`, `subset…`, `y1 ~ y2 refits…` |
| collinear rank 1, minimum-norm split, slope | `collinear: …` |
| scale-free rank at relative 2^-25 / 2^-20 | `rank … at relative 2^-…` |
| shared plan map literals (…, 79.1454…) | `map at d=2 no larger than the old 79.14543574963804` (the new compiler may only be smaller) |
| unrepresentable PCA variance on a huge draw leaves scaler and mean | covered by the negative-mass local-failure check (same mechanism: an equation fails alone) |
| compile_moment_views coverage, adjoints, ideal covariances of aliases, 3/4-scale decoder inverse, minimum-variance binding of a 2^-10 alias | DROPPED here: reader properties tested in Lean (stage 4: `experiments/MomentReader.lean`, minimum-variance read, duplicated statistic) |
| indefinite/malformed/signed-zero payload tampering via `replace(...)` | DROPPED: old release payload objects (an external draw goes through `Model.release` and the same reader) |
| design_clip literals (ols, ridge, predictions, Gram det 20) | `section_clip` (Python), `section_clip_contrast` (R); the joint-bound-≥-parts property is the row map's bound, checked in Lean |
| summary dataclass fields, `bind_fit` refusals of wrong roles | DROPPED: old plumbing |

### Other sections

The remaining maps were in `experiments/host_maps/`, one per suite (removed once the port was done; in git at commit 7d8756e):

| Map | Suite |
| --- | --- |
| `d_rows.map.md` | `tests/python_model_rows.py` (factor rows, weighted rows, design rows) |
| `e_estimators.map.md` | `tests/python_model_estimators.py` (sklearn-style wrappers) |
| `f_mixed.map.md` | `tests/python_model_mixed.py` (random effects, panels, priority) |
| `g_formula.map.md` | `tests/python_model_formula.py` (formula surface, IV, offsets, contrasts) |
| `h_temporal.map.md` | `tests/python_model_temporal.py` (`tests/temporal_regression.py`) |
| `r_model.map.md` | `tests/r_model.R` (`tests/r_api.R`, `tests/r_parity.R`) |

The maps were written while porting. Some GAP rows in them were fixed afterwards, and the
suites now check the fixed behaviour:

| GAP in the maps | Fix | Now checked by |
| --- | --- | --- |
| design clips not in the surface | equation option `clip` (row map field, penalty and state in raw units) | Python `section_clip`; R `section_clip_contrast` |
| factor coding: no full coding without a margin (GAP-6) | R-style symbolic expansion (`expand`) | `y ~ 0 + factor(g)` level means; R full coding vs `lm` |
| indicator statistics not readable (GAP-7) | reads by label, e.g. `factor(g)[B]` | R saturated and IV residuals from the release |
| predict omits the offset (GAP-10) | `predict` adds the offset | Python and R offset predictions |
| priority (old pooled gain) | `priority` option → `MomentPairAllocation.priority` | Python and R `priority 8: same exact fit`, refusals |
| lagged instruments | `iv()` takes `lag(x, k)` | numpy / base-R 2SLS on complete windows |
| fixed-size row count noisy | public facts: read exactly, variance 0 | public-count checks |
| equation order changes the draw | canonical request order | equal draws on reordering |
| no contrast / noise covariance | `variances` emits `noise_covariance`; `Fit.contrast`, `fit_contrast` | formula contrasts (Python), R `section_clip_contrast` |
| no fit diagnostics | `linearDiagnostics?` (residual, R², condition) | factor residual from diagnostics |
| no Context/compositor adapter | `Context` over `model.space`; `context.sklearn(model or wrapper)` | `python_model_context.py` |
| no private rowwise predict | `make_model_inference` (row view, row map, clipped prediction field); `Fit.inference`, `fit_inference`, `sklearn(fitted, method="predict")` | `python_model_context.py` `section_rowwise_prediction`, R `section_clip_contrast` |
| zero summary mass fits | a mass ≤ 0 fails that fit | temporal zero-mass check (expects a stated failure) |

## Open gaps

Behaviours of the old modules that the new surface does not offer. Each is recorded rather
than ported; none blocks deleting the old fit modules, because no non-fit consumer needs them.

- per-key reads of absorbed or between equations;
- covariance between two reads;
- vector columns with one shared norm bound;
- recursive (multi-step) forecasts;
- first-stage IV output;
- an empty window support is accepted (temporal check pinned);
- the fixed-size count coordinate stays in the plan (16 coordinates against the old 15; it
  has no sensitivity under replacement);
- a weight on a column not declared nonnegative is accepted;
- `max_length` alone does not complete a series bound;
- R keys of 2^53 or more;
- mixed-model variances are not mapped through a clip;
- the R ragged mixed variance components match the Python literals only to 1e-3 (the
  perturbation depends on layout).

## Status

`tests/python_model.py` (with its parts) and `tests/r_model.R` pass against the new exports.
