# Stage 5: the model layer

Done-when (stage 5): every existing estimator fixture reproduces its state within documented rounding differences.

Steps:
1. Model data, requirement functions and feature theorems.
2. Read, center, penalized solve and report, for the row estimators: least squares, ridge and matrix penalties, weight, offset, multiple responses, factor, scaler, PCA and IV.
3. Absorbed and random blocks (variance components), lags and lag-one residual covariance, and noise-aware variances from the reader's covariance.
4. The formula parser and a replay of the Python estimator fixtures. An inventory of those fixtures decides whether this comes before step 3.
5. Lasso and elastic net, checked by exact optimality (KKT) conditions on the Gram.

## Step 1: model data and requirements (`OpenDP/Measurements/MomentModel.lean`)

**Data.** A `MomentModel` is a list of named `MomentEquation`s on one table. Every feature is a field of the equation, and there is no kind switch: the old `LinearModelRoles` and `BoundLinearModel` are not used. An equation has:
- responses and terms, where a term is a product of coordinates, each at a lag;
- intercept, weight and offset;
- endogenous coordinates and their instruments;
- grouping blocks, each on key lanes and either absorbed or random with its own terms;
- a series, given as key lanes and a time lane, which makes the sample the complete windows over the lags the terms use;
- `responseGram` and `diagonal`;
- penalty (none, ridge, matrix, lasso, elastic net) and priority.

Coordinates index the fields after the row map, so factors and clips stay in the row map.

**Requirements.** `MomentEquation.requests`:
- the pooled Gram of the endpoints [1, terms, instruments, endogenous, responses, offset], skipping products of two outcomes unless `responseGram`, and keeping only squares and sums when `diagonal` is set;
- per-key normalized products for each absorbed block;
- T and D products for the random blocks, with the residual as one more component.

A weight is a factor of every product and the mass of normalized terms. `MomentModel.requests` is the union over equations. `prioritized` is the Gram without products of two outcomes.

**Theorem.** `MomentEquation.gram_value`: a pooled term is the sum, over the sample's units, of the weight times its monomial. It uses only propext, Classical.choice and Quot.sound. Least squares, IV, offset, multiple responses, scaler and PCA all read only these terms. The absorbed and random statistics get their theorems in step 3, where the within and variance-component stages consume them.

**Oracle** (`experiments/MomentModel.lean`). The old families' logical requests, translated to terms as in stage 3, are compared with the new requirements as sets of requests up to normalization.

| fixture | old | new | equal |
|---|---|---|---|
| 2a / 2b / 2c vector X Gram | 20 / 14 / 21 | 20 / 14 / 21 | yes |
| 2h complete Gram, 8 features | 55 | 55 | yes |
| interaction x1·x2 | 14 | 14 | yes |
| weight | 5 | 5 | yes |
| scaler (vector X) | 9 | 9 | yes |
| iv(d, z), without / with reduced response square | 14 / 15 | 14 / 15 | yes |
| offset(o) | 7 | 7 | yes |
| grouped panel 7 (absorbed person) | 4 | 4 | yes |
| mixed (1 + x \| person) | 40 | 46 | yes |
| mixed (1 \| site) | 16 | 22 | yes |
| mixed (1 \| site) + (1 \| person) | 27 | 33 | yes |
| mixed (1 \| site) with panel 7, as two equations | 19 | 27 | yes |
| priority (gain 0.5): old slots vs `prioritized` | 5 | 5 | yes |
| ar1, ar2, and ar1 + gap + ar2 in one model | 6 / 10 / 22 | 6 / 10 / 22 | yes |

The larger new mixed counts are repeats: the pooled Gram equals the residual component's T products. The compiler maps equal requests to one coordinate.

**Not in step 1.**
- Lag-one residual covariance: the old lag requests, which stage 3 also dropped from the mixed ports. It comes in step 3, with its estimator.
- Hierarchical `levels`: no old fixture uses them, and per-level statistics need indicator fields in the row map.
- Factor expansion into the row map: done by model compilation in step 2.

## Step 2: row estimators (`OpenDP/Measurements/MomentModelFit.lean`)

The fit reads its pooled terms through the reader (`MomentEquation.read?`), fills a `FitSummary`, and calls the surviving solvers unchanged. Ordinary, ridge, matrix-penalty, weighted, offset and multiple-response fits go through `fitSummaries?`. IV goes through `fitIV?`, standardized ridge through `fitMomentStates?`, and the scaler and PCA through `fitScaler?` / `fitPca?`. A factor is its indicator fields in the row map (`FitFactor.appendIndicators?`), and terms refer to them like any other coordinate. `MomentEquation` gained only `standardize`.

**Old vs new on the same released floats** (`experiments/MomentModelFit.lean`): both paths are fitted from one float release of the same rows. On exact (noiseless rational) statistics the two paths give identical states in every case, so the gaps below come from the float release rounding of differently shaped coordinates, not from the solver. Recorded, not tuned.

| case | max ulp |
|---|---|
| OLS, 3 features | 16 |
| no intercept | 3 |
| OLS, 8 features, rank 6 | 166 |
| ridge | 7 |
| matrix penalty | 30 |
| interaction | 39 |
| weight | 3 |
| offset | 0 |
| IV | 1 |
| scaler mean / variance / scale | 3 / 1 / 0 |
| PCA mean / variances / components | 3 / 1 / 7 |

**Python fixtures** (literal and numpy values, written by hand, since the parser comes in step 4). All pass:
- native, fixed p = 2 and free p = 3: ridge(1) and standardized ridge equal numpy, the intercept is 73/29 within 5e-14, the scaler equals numpy, and PCA's explained variance is λmax/3;
- linear models: rank 3; predictions (449/78, 9/2) and, for ridge 1/8, (5, 19/5) within 2e-12; mass 3/4; response Gram (17/4, 11/8, 2); residual matrices diag(25/156, 0) and [[11/54, 91/5400], [91/5400, 23/540]]; `y1 ~ 1` has rank 0 with the weighted mean; `y1 ~ 0 + x1` has intercept 0;
- IV (`check_instrumental_variables`, 16 sign corners): iv(d, z1 + z2) gives (1, 2, 3); OLS gives (1, 5/3, 10/3); one instrument gives (1, 0, 5); no intercept gives (0; 2, 3); atol 1e-12;
- offset (`check_offset_column_layout`): alpha 2 gives slope exactly 1, alpha 0 gives exactly 2;
- weight union (`check_equation_weight_union`): weighted by w, by v and unweighted in one model, each matches the closed-form slope and intercept within 1e-14;
- factor (`test_formula_factor_rows`, y ~ x * factor(g), weight w, levels (B, C, A), reference A, other C), fixed and free size: coefficients (1, 2, −2, 3, −1, −3) for alpha 0 and (314/271, 683/542, −411/271, 679/542, −126/271, −91/271) for alpha 1, and predictions at x = 2, g = C of 2 and 2309/542, within 3e-13.

**Left for later steps:** absorbed and random blocks, lags and noise-aware variances (step 3); formula-driven replay, including the pandas-blocked fixtures (step 4); lasso and elastic net (step 5).

## Step 3: blocks, variance components and the lag-one residual

**Model.** `MomentEquation` gained `residualLag : Option (List Nat × Nat)`, the series lanes and time lane of the lag-one residual covariance. The equation's own sample does not change: only the lag component uses windows. A component is `MomentComponent.group g entries` (a block term pair, or the residual on the singleton group) or `.lag S τ`. `tRequest` and `dRequest` give each component's product with an endpoint pair and with each other component.

The lag component pairs a unit with the row one step before it (`adjacent`: window sample, inner singleton, raw-row mass). A key group meets that pair only on windows of the series extended by the group's keys. No unit is adjacent to itself, so the residual × lag entries are the empty request (0). With several absorbed blocks, the requirements add the grand-mean term (the absorbed product on no keys).

**Fit** (`MomentModelFit.lean`). Each stage is the existing code, unchanged:
- **Absorb** (`within?`, `solved`): the pooled product minus each absorbed block's per-key product. With k blocks the grand mean is added back k − 1 times, and the intercept is dropped. This is the within Gram for one block and for balanced crossed blocks. Other combinations get this estimator as stated.
- **Variance components** (`fitMixedWith?`, `fitMixed?`): the stages of `MixedFitLayout.fit?`. Fixed effects come from the residual component's T (the pooled Gram). Then `r_a = cᵀT_a c`, `fitMixedCovariance?` and the old status ladder run unchanged. The exact two-column solve covers one random intercept without a lag, on any grouping key (the old code required the person key).
- **Noise ratio:** each D entry's read weights are multiplied by their columns' scales and passed with σ = 1, so releases with several blocks need no solver change.

**Theorems** (propext, Classical.choice and Quot.sound only):
- `absorbed_grand`: the grand-mean term is ΣwaΣwb/Σw.
- `adjacent_value`: an unnormalized adjacent term sums `l` at each complete window's unit times `r` one step back.

**Checks** (`experiments/MomentModelBlocks.lean`):

| part | check | result |
|---|---|---|
| A | every T (60 / 50) and D (36 / 25) entry of `y ~ x + t + (1+t \| id) + (1 \| site)` with and without `lag_one`, against `covariance_reference` ported from `check_mixed_covariance`, by position, on `ragged`, `ragged[1:]`, `[[ragged[0][0]], *ragged[1:]]`, `duplicate` | equal on every data set, `duplicate` with the lag included (below); D[0][3] = 13/3 and D[3][0] = 3 |
| B | old `MixedFitLayout.fit?` vs new `fitMixedWith?` on the same exact statistics | identical states and components on every data set |
| B | the same on Python's perturbed release (logical values dumped from the Python plan) | identical; components (.1034290419, .1112701741, .1197057558, 0, 1.7213681488, −.8606840744) and prediction 1.16205164276 match the test's literals within 1e-8; rank 6 |
| C | fit from the compiled release by term reads (61 / 46 columns) | matches the exact fit within 1e-9; noise ratio about 1e-6 at scale 1e-6; noise-dominated (status 5) at scale 1e6; residual cross product and R² match a direct computation within 1e-12 |
| D | `y ~ x + absorb(person)` and `y ~ x + between(person)` against the old unit panel | within 5 and 53/13, between 19/5 and 13/3; two absorbed blocks on a balanced 2 × 2 design give the two-way within slope 13/3 |
| E | `check_grouped_formula_fits`, `y ~ x + (1 \| person)` | (0.25, 0.5); interior; person 17/80 and residual 1/10 exactly; noise-dominated at scale 64 with the same coefficients; statuses boundary, unavailable_counts, fixed_rank, fixed_rank |
| F | `check_lagged_covariance`: `y ~ lag(x,1) + (1 \| site)` on windows vs `y ~ x + (1 \| site)` on the aligned rows | identical; site component > 0; no lag component |
| G | offset with a random intercept vs the random intercept on y − o | identical |
| H | `check_temporal_regression`: AR literals, sample means, windowed within and between | all within the test's tolerance |

**Site × lag entries and agreement lanes.** D[a][b] must pair the two components' own kernels. The lag component's kernel takes adjacent rows that are each unique at their slot within the person: windows over the person. The first version of the site × lag entries used windows over (person, site), which changes the uniqueness rule. On `duplicate`, person 0 has two rows at slot 1, at sites 0 and 1, so it gave D[site][lag] = 1 and D[lag][site] = 4 instead of 1/2 and 2. The fix is a window sample with agreement lanes: `MomentTermSample.windows series time lags agree`. A unit is a window over the series whose lag rows also agree with the anchor on the `agree` lanes. With `agree = []` this is the old semantics. The group × lag entries now use windows over the person that agree on the group's keys. This reverses the stage 2 decision ("no agree field"); it was done to complete the design. The term semantics, the derived-table proofs (`momentDerived_close_capped`, `momentUnits_le_range`, `MomentStatTerm.derived_value`) and the compiler carry the lanes, and their axioms are still propext, Classical.choice and Quot.sound. Part A now shows all 36 D entries equal on `duplicate` with the lag, and Part B is identical.

**Fixed effects inside the mixed fit** go through `fitLinearWith?` with the same reader as `fitLinear?`, so an offset, instruments, a penalty or absorbed blocks combine with random blocks. The residual coefficients are placed by endpoint position: −a, −b, 0 on instruments, 1 on the response, −1 on the offset. Part G: `y ~ x + offset(o) + (1 | person)` equals `y − o ~ x + (1 | person)` exactly.

**Between** (`between(id)`, `MomentBlockKind.between`): the fixed effects fitted on the per-key normalized products, i.e. the group means weighted by group size, keeping the intercept. Part D reproduces the old unit panel's between slopes 19/5 and 13/3. Part H reproduces the windowed within and between estimates against the aligned rows of `check_temporal_regression`. A block is now `random`, `absorbed` or `between` (`kind`), replacing the `absorbed` flag.

**Part H** (`check_temporal_regression`, through the parser on compiled releases): AR(1), the lag-2 gap and AR(2) give (32/15, −3/20), (64/21, 25/28) and (17/4, −3/4, 5/4) within 1e-14. The window mean, the AR(1) intercept and the raw mean give 34/12, 32/15 and 49/14. Within and between on windows equal the aligned-row references within 1e-13.

**Not done:** noise-aware variances of fitted coefficients from `momentJointCovariance`. No old fixture reports them; the old stack's only noise-aware quantity is the mixed noise ratio, which is ported.

**Not ported:** hierarchical `levels` (no old fixture uses them).

## Step 4: the formula parser (`OpenDP/Measurements/MomentFormula.lean`)

`parseMomentEquation? σ options formula` maps a formula to a `MomentEquation`, given a schema σ (numeric column names, key column names, and each factor's non-reference indicator coordinates). `parseMomentModel?` does the same for named formulas. The grammar is the design's, plus `a:b` products, `a*b` (meaning a + b + a:b), `0`, `- 1`, `(y1, y2)` / `y1 + y2` responses and `factor(lag(g, k))`. Precedence, loosest first: `|`, then `+` and `-`, then `*`, then `:`. The weight, penalty, series, lag-one residual, response Gram, standardization and priority are options passed beside the formula. The parser reports only syntax and name errors. It never refuses a combination of features; for example, an under-identified IV yields no state from the solve.

**Checks** (`experiments/MomentFormula.lean`):
- Every equation written by hand in steps 2 and 3, parsed from its Python formula: 15 / 15 structurally equal. These cover the mixed model (timed and untimed), factor, IV, IV without intercept, offset, random intercept, lagged covariance, one and two absorbed blocks, two responses, tuple responses with rank 0, nested key, the reordered mixed formula, and an interaction without intercept.
- Errors: unknown column, two `~`, two offsets, empty random block, a numeric column used as a key, lag 0, a truncated formula, a bad character, an unknown factor.
- `check_grouped_factor_set`: `y ~ x * factor(g) * factor(h)`, pooled and `+ absorb(id)`, match exact least squares within 1e-12.
- `check_configured_equations` (blocked in Python by pandas): five formulas in one model on one release.
  - IV matches the numpy 2SLS reference (1, 1, 2, −3) within 1e-12.
  - `y ~ x`, `y ~ x+d1` and `u ~ x*factor(g)` match exact least squares.
  - Reversing the equation order gives the same states and requirements.
  - Ridge with α = 3 differs from α = 2.
  - `y ~ iv(d1+d2,z1)` gives no state.

## Step 5: lasso and elastic net

`fitElasticNet?` minimizes `(1/2m)·RSS + α·ρ‖b‖₁ + (α(1−ρ)/2)‖b‖²` (scikit-learn's ElasticNet; m is the released mass; the intercept is unpenalized; `lasso α` is ρ = 1) on the centered Gram system, after absorbing and subtracting the offset. Coordinate descent is the search and is untrusted. A state is returned only if two trusted checks pass. First, the released centered Gram plus the ridge part must be positive semidefinite (`validQuadraticPenalty`, exact), so the objective is convex and the KKT conditions certify a minimum, not a stationary point. Second, the coefficients must satisfy those conditions within 1e-9 relative to the system's scale. `rank` is the size of the active set. It needs no new statistics.

**Checks** (`experiments/MomentModelPenalty.lean`; the old stack has no lasso, so there is nothing to compare with):
- Orthogonal design: lasso gives the soft-threshold closed form (2, 0) with intercept 1; elastic net (α 1, ρ 1/2) gives (5/3, 0).
- Correlated design, 7 (α, ρ) pairs: the KKT conditions recomputed from the raw rows hold within 1e-10, with active sets from 1 to 3.
- α = 0 gives least squares. ρ = 0 gives the ridge solve with penalty α·m on the unnormalized Gram, so `ridge` and `elasticNet α 0` differ by the factor m. α ≥ α_max gives all zeros and the mean of y as intercept.
- Two responses, no intercept, and a weight (checked on rows replicated by weight) each satisfy their KKT conditions. On a noisy release the state satisfies the KKT conditions recomputed from the released term reads.

## Stage 5 done-when

"Every existing estimator fixture reproduces its state within documented rounding differences." **Met.** By fixture function:

| fixture | where | status |
|---|---|---|
| `check_linear_models`, native fixed/free rows (ridge, standardized ridge, scaler, PCA) | step 2 | ported, literal/numpy values reproduce |
| `check_instrumental_variables` | step 2 | ported |
| `check_offset_column_layout` (pandas-blocked) | step 2 | ported |
| `check_equation_weight_union` | step 2 | ported |
| `test_formula_factor_rows` | step 2 | ported |
| Lean row-family fixtures (OLS, ridge, matrix, interaction, weight, offset, IV, scaler, PCA) | step 2 | identical on exact statistics; float gaps in the ulp table |
| `check_mixed_covariance` | step 3 | ported: T/D by position, old fit on exact and perturbed statistics, literals, noise ratio. Equal on `duplicate` with the lag after agreement lanes. Refit, project, ingest and calibration parts: host plumbing (stage 6) |
| `check_grouped_formula_fits` | step 3 | ported (scalar-key representation parts: host plumbing) |
| `check_lagged_covariance` (pandas-blocked) | step 3 | ported |
| `check_temporal_regression` | step 3 | ported: AR literals, sample means, windowed within/between. Projection and rejection parts: host plumbing |
| unit panel (`unitPort`, Lean) | step 3 | within and between ported |
| `check_configured_equations` (pandas-blocked) | step 4 | ported |
| `check_grouped_factor_set` | step 4 | ported (pooled and within) |
| `check_mixed_panel_union` | — | host plumbing: one release shared by panel and mixed views, projection, shared draws. Its slopes equal separate fits of the same equations, which the multi-equation model gives by construction |

On exact statistics the old and new fits are identical. On float releases they differ by release rounding, recorded in the step 2 ulp table. The literals of `check_mixed_covariance` are layout-dependent and reproduce only from Python's perturbed logical values (step 3).

## Levels, the acceptance test and one new feature

**Levels** (`MomentEquation.levels`, formula option `levels`). A level is a factor's non-reference indicators. `levelGram` reads the level equation's Gram again with each indicator as one more factor. The level equation (`atLevel`) has no blocks, no residual covariance, and none of the level's own indicator terms, which are constant within a key. `fitLevels?` fits each listed key and then the reference key, whose Gram is the pooled Gram less the listed ones. `level_reference` proves that this difference sums the units outside the listed keys. The fits use the same stages as the pooled equation (instruments, penalty, weight). Absorbed and random blocks are not applied within a level.

**Stages that silently dropped a feature, fixed.** `fitLinearWith?` used to send instruments straight to `fitIV?`, which ignored both the penalty and the offset. The stages now compose:
1. The response less the offset (read linearly).
2. With instruments, `ivProject?`: the structural system with the endogenous columns projected on the instruments. It is `fitIV?`'s own projection, returned as a Gram system.
3. The penalized solve on that system.

Without a penalty `fitIV?` itself is used, so the IV fixtures are unchanged.

**Weight with random blocks.** The residual component's group is a unit alone. With a weight it was a weighted-mass term with an outer singleton, and the compiler refused it. `normalized` now writes such a term as `w·l·r` with the plain mass. This is the same value (`w·l·w·r/w`), in the form whose bound is certified. Unweighted requests are unchanged. The lag-one residual kernel is `w` at the later row. `adjacent_value` now holds with a weight as well.

**Weighted mass on windows** (compiler). `derived?` maps a window term with weighted mass to the derived table, with the mass weighted by the derived copy of the weight column. That column is the weight on window units and 0 elsewhere (`momentDerived_weight`). `windowCovered` accepts the term when the weight's field is nonnegative. The bound is the one already proved on derived rows (`close_le_base` with `momentDerived_weight_nonneg`); the tighter windows-only bound is not used for it. Before this change, any weighted model with a lag and random or absorbed blocks failed to compile.

**Acceptance test** (`experiments/MomentAcceptance.lean`). The model is `y ~ x + factor(region) + lag(x, 1) + iv(d, z) + (1 + x | id) + (1 | site)` with weight `w`, lasso α = 1/20 and `levels = [region]`, compiled into one release of 212 columns. All of the following come from that release:
- All 268 requests read from it equal their reference values on the rows (relative 1e-9).
- α = 0 equals weighted 2SLS on the window sample, computed from the rows (1e-9).
- At α = 1/20 the lasso coefficients satisfy the optimality conditions of that system (violation 0) and differ from 2SLS.
- The variance components are estimated (status 3, rank 5).
- Each region's level fit equals 2SLS within the region (1e-9), and its lasso fit satisfies the conditions within the region.
- At scale 1e-6 the fixed effects are within 1e-4 of the exact fit.

**Estimands of the open combinations.**
- *Instruments with random blocks:* the fixed effects are weighted 2SLS, ignoring the random-effect covariance (no GLS step). The variance components are method-of-moments estimates from the structural residuals `y − Xb` (original, not projected, endogenous columns). They are consistent when the instruments are also exogenous to the random effects.
- *Penalties with variance components:* the fixed effects are the pooled penalized estimates. The components are moments of the penalized residuals, which shrinkage biases upward. The fixed-rank check is skipped for sparse penalties.
- *Weighted kernels:* a key group's kernel is `wᵢwⱼ/m_g` (m_g the group's weighted mass), the residual's is `wᵢ`, and the lag-one residual's is `wᵢ` at the later row.

**One new feature: the adaptive lasso.** First a refactor with no behaviour change: the penalty dispatch moved into `MomentPenalty.sparse?`, and `fitElasticNet?` took optional per-coefficient factors. Then a snapshot. Then the feature: `MomentPenalty.adaptive alpha factors`. The diff against the snapshot (`experiments/acceptance_feature.diff`) is:
- one constructor;
- one line in the penalized-solve dispatch;
- one theorem, `requests_penalty`, which says the requirements do not depend on the penalty (`rfl`).

It touched no requirement function (a penalty reads nothing new), no compiler, no reader, and no other stage. From the same release, with factors 1/|2SLS slope|, its coefficients satisfy the weighted optimality conditions. With unit factors it equals the lasso.

**Noise-aware variances** (the report stage). The fits read through `MomentReads`: per request, its value and its weights on release columns. `MomentRelease.reads` builds this, holding the model's requests in a hash table, and `shift` moves column values without certifying again. `momentNoiseVariances?` gives the first-order noise variance of any fit's outputs: per column, the central difference over one noise standard deviation, squared and summed. It is exact for outputs linear in the statistics. `coefficientVariances?` covers the fixed-effect state, and `mixedVariances?` adds the covariance parameters. Checks in the acceptance experiment:
- a weighted mean equals the delta method in closed form (relative 1e-6);
- the 2SLS variances scale with scale² (ratio 4.000000);
- the variances of the lasso-with-components fit (fixed effects and θ) are finite and nonnegative.

The cost is two refits per column. It is opt-in in the host API (`"variances": true`).
