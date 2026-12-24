# Map: tests/python_api.py 3219-4198 → e_estimators.py

Sections: E = `section_estimator_api`, F = `section_windows`, G = `section_availability`.
Run result: 96 checks, all pass (5 runs).

Reasons for dropping, used below:
- **D-plumbing**: old internal machinery: carriers (`_Code.MOMENT_BATCH/ROWS`), packed vs logical folds, `_bounded_space` descriptors, domain field tuples, `_records`, `_ingest_release`, `retain_moments`, moment-summary objects (`statistics`, `noise.shares_draw`, `scale_source`), `bind_fit`/`compile_fit`.
- **D-context**: `Context.compositor` / `query().sklearn(...)` mechanics (resolve, param, allocation counting, failed ingest). The new module has no Context adapter. See gap 9.
- **D-workload**: the request-level workload API (`make_moments` requests with `modes`, `partition`, `channels`, `weights`, `selected`, `off_scale`, `scales`, `coupled`, `blocks`, `groups`; `compile_moment_views` views, `adjoint`, `exact`, `rounding_error_bounds`; `_compile_sparse_row_moment_views`). The new compiler derives the layout from the formulas, and no host request interface exists. The `map(1) < p/q` bounds there are certificates of those hand-built workloads and have no counterpart.
- **D-sklearn**: sklearn protocol details: `fit_predict` raising NotImplementedError, `hasattr` of fit_transform/fit_predict, `__sklearn_is_fitted__`, `__sklearn_clone__`, `named_coefficients["(Intercept)"]`, the `y_bounds` attribute, and a frozen `make_measurement` not changed by a later `set_params`.

| old function (lines) | assertion / property | new check label or DROPPED(reason) or GAP |
|---|---|---|
| test_estimator_api 3239-3246 | loss_of / unit_of equalities and rejections | E: "loss_of(epsilon=1) = …", "unit_of(absolute=1)", "unit_of(l1=2)", "unit_of(l2=3)", "unit_of(local=True)", "loss_of rejects epsilon with rho", "unit_of rejects two distances", "unit_of(changes=1) is two edits" |
| 3256 | variable-size default domain, max_rows 10 000 | DROPPED(D-plumbing); the wrapper takes `max_rows` directly |
| 3257-3260, 3280-3282 | y_bounds (0,100) centred to ±50; X clipped to L2 norm 5; clipped rows literal; extreme row clips to norm 5 / 50 | GAP 1, GAP 2 |
| 3258 | clipping map 1→1, 2→2 | GAP 1 (no clipping transformation) |
| 3265-3279 | packed and logical folds equal bit for bit and in map; packed fit = logical fit | DROPPED(D-plumbing) |
| 3284 | calibrated measurement passes check(1, loss) | E: "calibrated measurement passes", "approx-DP calibration passes", "calibrated scale = Δ/√(2ρ)", "the next smaller scale fails" |
| 3286, 3291 | direct/resolved carriers | DROPPED(D-plumbing) |
| 3293 | direct = calibrated = resolved map | DROPPED(D-context); measurement map = plan ≫ Gaussian is in G "weighted model: measurement map = plan then Gaussian" (and section A of python_model.py) |
| 3294, 3298-3299 | Context allocation counting; second release rejected | DROPPED(D-context) |
| 3296-3297 | released clone has 2 coef; prototype not fitted | E: "two coefficients, two predictions"; the rest DROPPED(D-sklearn) |
| 3304, 3316, 3321 | centred response map and scale < uncentred | GAP 2 |
| 3322-3323 | fit returns self; 2 coef; 2 predictions | E: "fit returns the estimator", "two coefficients, two predictions" |
| 3325-3326 | refit replaces state_ | E: "a second fit replaces the state" |
| 3328 | invalid budget rejected without reading records | E: "a zero budget is rejected"; reading records before validation: GAP 3 |
| 3330 | state_ kept after a rejected fit | E: "a rejected fit keeps the previous state" |
| 3331 | fit_predict NotImplementedError | DROPPED(D-sklearn) |
| 3349-3350 | translated y box: same target, centred rows and utility | GAP 2 |
| 3353 | OLS slope 10, intercept 50 | E: "OLS slope 10, intercept 50" |
| 3351-3352 | set_params after make_measurement does not change the frozen measurement | DROPPED(D-sklearn); see GAP 6 for a related set_params bug |
| 3355-3356 | translated slope equal; prediction +32 | E: "translating y by 32 keeps the slope", "translated prediction at 2 is the original + 32" |
| 3360 | Ridge with multiple y_bounds rejects before reading data | GAP 3 (wrappers take one response only, GAP 10) |
| 3364 | two responses: intercepts (50,-20), slopes (10,6) | E: "two responses: intercepts (50, -20)", "two responses: slopes (10, 6)" |
| 3365 | named_coefficients (Intercept) | DROPPED(D-sklearn) |
| 3366 | predict at 6 = [110, 16], unclipped | E: "two-response prediction at x = 6 is (110, 16), unclipped", computed from the states because Fit.predict returns the first response only: GAP 8 |
| 3367-3370 | rowwise predict transformation appends predictions | GAP 7 |
| 3372-3378 | ridge(1): 20/3, 50; standardized ridge on x+2: 7.5, 35 | E: "ridge(1): slope 20/3, intercept 50", "standardized ridge(1) on x + 2: slope 7.5, intercept 35" (through Model: the Ridge wrapper has no `standardized`, GAP 10) |
| 3379-3382 | through origin on x+2: 0, 160/7 | E: "through the origin on x + 2: intercept 0, slope 160/7" |
| 3383-3385 | constant y box (3,3): intercept 3, slope 0 | E: "constant response 3: intercept 3, slope 0" (data already constant; the box clipping is GAP 1) |
| 3388-3401 | endpoint table: offsets, extents, clipped images, map 2→2 | GAP 1, GAP 2 |
| 3403-3406 | plain clipping without a centring shift | GAP 1 |
| 3408-3422 (pandas) | y ~ x1 * x2: fit returns self, 3 coef, finite intercept, 3 predictions; clone params copied, not aliased | E: "y ~ x1 * x2 has three coefficients", "finite intercept and three predictions" (when the noisy fit is ok), "get_params returns a copy (clone does not alias)"; `__sklearn_is_fitted__` DROPPED(D-sklearn) |
| 3426 | Ridge rejects a zero budget (before reading) | E: "Ridge rejects a zero budget"; before-reading part GAP 3 |
| 3427 | Ridge(alpha=-1) rejected | GAP 4 |
| 3430-3431 | hasattr fit_transform / fit_predict | DROPPED(D-sklearn) |
| 3432-3434 | frozen PCA measurement keeps n_components 1 after set_params | DROPPED(D-sklearn) |
| 3435-3436 | PCA(2) fit on a fixed domain with changes=1: 2 components; transform has width 2 | E: "PCA fit returns the estimator", "PCA(2): two orthonormal components", "PCA(2): leading component = top eigenvector of the scatter"; transform GAP 5; the fixed domain / changes=1 unit in the wrapper GAP 10 |
| 3437-3439 | PCA rowwise transform keeps row[1], row[0] = transform | GAP 7, GAP 5 |
| 3446 | grouped calendar pack map 1→2, fixed output | E: "person per_group 2 map = 2 × row map"; fixed output DROPPED(D-plumbing) |
| 3450-3454, 3458-3460, 3465 | query resolution, carriers, pack ≫ packed rejected, allocations | DROPPED(D-context / D-plumbing) |
| 3461-3464 | calibrated at the transformed (grouped) distance; maps equal | E: "grouped calibration: scale ratio = map ratio (rel 1e-9)" |
| 3469-3472 | two releases are independent clones; prototype params not changed by set_params; y_bounds kept | DROPPED(D-context / D-sklearn); GAP 6 (set_params) |
| 3475-3486 | inference query; rowwise predict = predict; rowwise domain and map 2 | GAP 7; Context parts DROPPED(D-context) |
| 3488-3491 | rowwise output domain rejects a huge coefficient | GAP 7 |
| 3493-3501 | failed ingest consumes the allocation | DROPPED(D-context) |
| IV calendar 3509-3525 | zero-extended two-lag IV statistics [2,0,0,1,1,.25] | GAP 11 |
| 3528-3537 | within 7/6, between 5/6, lag block .5; map < 4 | F: "within slope = -(1/2)/(7/6) = -3/7" (uses within scatter 7/6), "between = size-weighted regression of unit means (slope 0, intercept 1/4)"; 5/6 and .5 are not readable: note 13; map < 4 under per-unit adjacency: nearest model `y ~ lag(x,1) + absorb(id)` (series, exclusive person, per_group 3) maps to 5.29 (√28), but it releases more products. Recorded only; per-unit tightness is checked by F "person-exclusive lag map = 2√2" |
| 3539-3545 | joint centred x/instrument moments with covariance, 8 values; map < 6.01 | values DROPPED(D-workload); no formula releases this joint block alone (the instruments would need iv with lags, GAP 11) |
| 3548-3553 | direct lag kernel = expanded = [1]; map | F: "lag window: Σ x_{t-1} y_t = 1 over Σ x_{t-1}² = 2, slope 1/2"; map < 2.01 per unit: F "person-exclusive lag map = 2√2 (tight…)" (two products, each moved by ≤ 2) |
| 3557-3570 | signed lag aliases share one physical matrix; size 6; equal map; transposed view and adjoint | F: "two equations on one lag product share it: same size and map"; view/adjoint DROPPED(D-workload) |
| 3571-3586 (`wrong_lag_axis`) | a host axis error in the request encoding is caught natively | DROPPED: no host-side request encoding; formulas are parsed in Lean |
| 3590-3603 | total scatter is a view of the centred release: same size 6 and map; view values and adjoints | F: "pooled and between views add no coordinates to the absorbed release"; values/adjoints DROPPED(D-workload) |
| 3606-3613 | decoded off-diagonal sum overflow; exact / rounding bounds | DROPPED(D-workload; compact off-diagonal scale) |
| 3616-3622 | local lag toggle: [2] → [0] with a duplicate; map < 2.01 on long calendars | F: "lag product on three slots: slope … 2/2", "a duplicate at slot 1 removes both windows (rank 0)", "lag map does not grow with the row cap (rel 1e-7)"; row-level map 5√2 vs closed form 2√2: GAP 12 |
| 3626-3631 | large span: map(1) − map(0) = 2; 0 < map(0) < 1/500000 | F: "rounding allowance at distance 0 is positive and small (< 1e-6)", "lag map does not grow with the row cap"; the row-level map (5√2, not ≈ 2√2) is GAP 12 |
| 3634-3638 | lag zero: 3 → 2 with a duplicate; map | F: "lag zero: Σ x² over unique slots = 3", "lag zero with a duplicate at slot 1 = 2"; map < 1.01: with a series the scaler (count, Σx, Σx²) maps to 3√3 where the closed form is √3 (F "row-level scaler map … = √3" without a series): GAP 12 |
| 3642-3647 | centred: (8/3, 1/3) → (0, 2) with a duplicate at slot 0; map | F: "within slope on x = (-1, 1, 1), y = (0, 1, 3): (8/3)/(8/3) = 1", "a duplicate at slot 0 leaves x constant within: rank 0"; between 1/3 → 2 not readable (note 13); map < 5.01: `y ~ x + absorb(id)` with a series maps to 14.39 at row level against 4.80 without a series (a factor of 3, as in GAP 12) |
| 3650-3653 | single slot: centred [0, 1]; map < 1.01 | values DROPPED(D-workload: single-mode request); the row-level series factor applies here too (GAP 12) |
| 3656-3674 | compact centred values, size 6, map; zero off_scale rejected | DROPPED(D-workload) |
| 3677-3686 | within-only / weighted mode selection, sizes and maps | DROPPED(D-workload); precision allocation is now the `priority` option (outside this range) |
| 3688-3701 | logical consumers select modes; between view, adjoint | DROPPED(D-workload) |
| 3704-3713 | legacy aliases and literal request through the checker | DROPPED(D-workload) |
| `reconstruct_iv` 3715-3723 | IV solve (.5, .25); Gaussian at map passes zCDP .5; finite postprocessed | GAP 11; calibration covered by E "calibrated scale = Δ/√(2ρ)" |
| 3727-3756 | coupled scatter modes: values, size, maps, variances; invalid couples rejected | DROPPED(D-workload) |
| 3760-3783 | fused precision blocks: encoded, views, adjoints, size, map; extreme scales | DROPPED(D-workload) |
| 3787-3797 | omitted between mode; partial scatter family | DROPPED(D-workload) |
| 3801-3842 | joint scatter/lag, fixed roster, VAR(1), random-effects slope designs: values and maps | DROPPED(D-workload) |
| 3847-3899 | channel requests: shared Gram, views, adjoints, variance ratio, reorder/repeat, mixed count | DROPPED(D-workload) |
| 3903-3965 | sparse proposals: rejection, quotient values, adjoint, rounding, nonfinite/overflow rejection | DROPPED(D-workload) |
| check_bound_fit_overflow 3986-3988 | scale-0 fit = fit from retained moments; all fit; linear slope 2 | G: "all four fit; linear slope 2", "scale-0 fit = refit of its own release" |
| 3989-3993 | overflowing halved coordinates → PCA and mean fail, scaler and linear keep their states | G: for every coordinate i, "coordinate i nonfinite: exactly the equations reading … fail" and "… the other equations keep their clean states" (an inf coordinate; note 14) |
| 3992 | two NaN statistics | DROPPED(D-plumbing) |
| 3998-3999 | vector-only plan: same local failure | G: covered by the same per-coordinate checks (pca and scaler in one model) |
| 4000-4006 | projection to linear equals clean and shares the draw; mean projection raises | G: "coordinate i: refit of linear alone from the broken release = clean"; mean failing alone is in the per-coordinate checks; shares_draw DROPPED(D-plumbing) |
| 4009-4012 | inf in the release raises | DROPPED: new Release.fit reports per-equation errors (note 12) |
| check_formula_fit_availability 4024-4027 | zero weights: weighted fit None; mass 0 | G: "zero weights: the weighted equation fails", "zero weights: released weighted mass is 0"; retained/scale_source DROPPED(D-plumbing) |
| 4028-4029 | measurement without retain raises | DROPPED: per-equation error, not an exception |
| 4030-4032 | estimator ingest keeps moments | DROPPED(D-plumbing) |
| 4034-4047 | [weighted, plain]: weighted None, plain slope 2; [weighted, weighted]: both None; projection mass 0 | G: "zero weights: the unweighted equation fits slope 2", "two zero-weight equations both fail", "zero weights: released weighted mass is 0" |
| 4048-4051 | fit measurement map = moment measurement map, k = 0..2 | G: "weighted model: measurement map = plan then Gaussian (d = 0, 2, 4)" |
| check_penalty_path_availability 4062-4065 | transformation output [1, 2], ungrouped and grouped | G: "rows/grouped: the release is (Σx², Σxy) = (1, 2)" |
| 4068-4071 | release [1e-100, 1e250]: ridge = repeat, OLS None; coef 1e250, rank 1 | G: "unpenalized coefficient 1e350 overflows: OLS fails alone", "ridge(1) coefficient … = 1e250, rank 1", "a repeated ridge equation gives the same state" |
| 4072-4073 | release.fit(0.) raises | G: "OLS fails alone" (error state, not an exception) |
| 4079-4101 | noncontiguous channel subsets, cut | DROPPED(D-workload) |
| 4106-4130 | crossed layout, contrast, invalid certificate | DROPPED(D-workload) |
| 4133-4154 | variable-occupancy calendar membership, pack, occupancy, invalid packing mode, lag [.5] | DROPPED(D-plumbing; calendar carrier). Membership of an out-of-range slot: `key_range` invariants are outside this range |
| 4157-4183 | raw-row roster: pack, occupancy, lag [.5], duplicate → 0, order invariance; joint [.125, 2.125, .5] and with duplicate [0, 1.25, 0]; maps | F: "raw-row lag: Σ x_{t-1} x_t = 1/2 over 1", "row order does not change the fit", "a duplicate at group 0 slot 0 removes the window"; pack/occupancy DROPPED(D-plumbing); joint centred values not readable (note 13); maps DROPPED(D-workload) |
| 4185-4198 | setup data for the next section (shared outer groups); no assertions | n/a |

## Gaps

1. **No clipping** (3248-3282, 3383-3406). The old wrappers clipped the feature vector to an L2 norm (`clip_norm`) and the response to a box. In the new Model, a value out of bounds makes the measurement fail instead of being clipped. Reproducer: `Model({"m": "y ~ x"}, columns={"x": 1., "y": 1.}, max_rows=3).fit([{"x": 5., "y": 0.}, {"x": 0., "y": 1.}], bounds=[{"per_group": 1}], scale=0.)` raises `OpenDPException: measure_invoke failed`. Needed: a clipping preprocessing step (per column, or the norm of a group of columns) with a stability map.
2. **No asymmetric response bounds with centring** (3301-3321, 3349-3350, 3387-3401). The old `y_bounds=(lo, hi)` shifted the response by the box centre, so the sensitivity used the half-width: the map and scale were smaller than uncentred, and the same for a translated box. Columns are now symmetric (`|v| ≤ bound`), so a response in (0, 100) costs bound 100. Needed: per-column `(lo, hi)` bounds, centred internally with the intercept restored.
3. **Validation reads private rows first** (3328, 3360, 3426-3427). `_Estimator.fit` calls `self._rows(X, y)`, and `Model.fit` calls `self._pack(rows)`, before the budget or the specification is checked, so the old `Unreadable` sentinel would be iterated. Needed: check the budget, scale and specification (`plan()`, calibration) before touching data.
4. **A negative ridge penalty is accepted** (3427). Reproducer: `Model({"m": ("y ~ x", {"penalty": {"ridge": -1}})}, columns={"x": 1., "y": 1.}, max_rows=3).fit([{"x": 1., "y": 0.}, {"x": 0., "y": 1.}], bounds=[{"per_group": 1}], scale=0.)["m"].raw` returns rank 1 with coefficient 1, i.e. it solves (Sxx − 1)b = Sxy. Needed: reject α < 0 in the parser or spec, or check that the penalized Gram is positive definite.
5. **`PCA.transform` is broken.** PCA inherits `StandardScaler.transform`, which reads `state_.scale`; a PCA state has no `scale`, so `PCA(1).fit(...).transform(X)` raises `AttributeError: 'EquationFit' object has no attribute 'scale'`. The old transform projected centred rows onto the components (width n_components).
6. **`LinearRegression.set_params(fit_intercept=True)` after a no-intercept fit has no effect.** `_model` assigns `self._formula = "y ~ 0 + {terms}"` on the instance and never resets it. Reproducer: `lr = LinearRegression(fit_intercept=False); lr.fit([[1.],[0.],[-1.]], [1.,0.,-1.], privacy_loss=None, scale=0., y_bound=1.); lr.set_params(fit_intercept=True); lr.fit([[1.],[0.],[-1.]], [2.,1.,0.], privacy_loss=None, scale=0., y_bound=2.)` gives intercept 0 and slope 1 instead of intercept 1.
7. **No rowwise predict/transform transformation on private rows** (3367-3370, 3437-3439, 3476-3491). The old estimators gave a stable transformation that appends predictions (or PCA scores) to private rows, with an output domain that rejects unbounded predictions. Now only `Fit.predict` on public rows exists.
8. **`Fit.predict` returns the first response only** (3366). It sends `states[0]["coefficients"][0]`. For `y1 + y2 ~ x` there is no way to predict y2.
9. **No Context / compositor adapter** (3287-3299, 3441-3501). There is no `query().sklearn(...)` equivalent for Model or the wrappers. `Model.measurement` returns a Measurement on the moment-bounds distance, but its use in a Context was not verified here.
10. **Wrapper options are missing**: Ridge `standardized`; multiple responses; fixed-size domains and other privacy units (the wrapper always uses `[{"per_group": 1}]` on a variable-size table); a `clip_norm` / `y_bounds` interface (3357-3378, 3432-3436). All except clipping are expressible through `Model`.
11. **Temporal IV with lagged regressors and instruments, and zero-extended calendars** (3506-3525, 3715-3723). `iv(lag(x,1) + lag(x,2), lag(z,1) + lag(z,2))` does not compile: "expected numeric columns a + b". Separately, the old calendar statistics treated missing slots as zero (partial windows), while the new series sample uses complete windows only, so the old estimand (.5, .25) on `iv_units` is not available. Needed: lags inside `iv()`; optionally a zero-filled window mode.

12. **Row-level window maps are loose by the series spread factor** (3553, 3622, 3631, 3638, 3647, 3653). Without an exclusive grouping inside the series, the compiler uses `(1 + 2k)·T` (family_parity.md, `momentDerived_close_spread`). `x ~ 0 + lag(x, 1)` with keys (id, t), series (id, t), |x| ≤ 1 and bounds `[{"per_group": 1}]` maps to 5√2 = 7.071. The closed form is 2√2: a row toggle, including a duplicate that invalidates its slot, changes at most two windows, each moving Σ lag² and Σ lag·x by ≤ 1. The old single-product bound was < 2.01. Likewise the scaler `x ~ x` on the same series maps to 3√3 against √3 (√3 without a series), and `y ~ x + absorb(id)` maps to 14.39 with a series against 4.80 without. Under an exclusive person bound the lag map is the tight 2√2 (checked in F). This is not a wrong result, only a looser certificate: up to 2.5× more noise at row level for series models.
13. **A `max_length` invariant does not complete a grouped bound.** `Model({"w": "y ~ x"}, columns={"x": 1., "y": 1.}, keys={"id": "equality", "t": "index"}, max_rows=8, invariants=[{"by": ["id"], "max_length": 3}]).map([{"by": ["id"], "num_groups": 1, "exclusive": True}])` raises `OpenDPException: dyn_map failed`. With `per_group: 3` it works (6.708). family_parity.md says the compiler adds `max_length` as a per-group bound (2L on the map), so the bound without `per_group` was expected to give the `per_group: 6` value (13.416). Adding `key_range` to the same invariant is refused ("Inconsistent moment table roles or invariants"). The ports above use explicit `per_group`.

Notes (behaviour differences, not counted as gaps):

12. A nonfinite draw coordinate is accepted by `Release.fit` and fails exactly the equations that read it. The old stack raised (4009-4012). Since fitting is postprocessing, this is arguably fine.
13. `Release.read` reads pooled column products only: no lagged products and no absorbed/between per-key statistics. So the old literal statistics (5/6, 1/3 → 2, lag block .5, [.125, 2.125, .5]) were checked through fits (slopes, ranks) instead.
14. On this model the new layout releases unscaled sums, so the old overflow-by-decoding (halved coordinates set to the largest float) cannot be reproduced. The locality property is ported with an inf coordinate instead.
