# g_formula: map of tests/python_api.py 5486-6591 onto opendp.model

Sections in `g_formula.py`: 1 `section_grouped_formula`, 2 `section_residual_crossproducts`,
3 `section_grouped_factor_set`, 4 `section_joint_formula`, 5 `section_joint_compact`,
6 `section_instrumental_variables`, 7 `section_configured_equations`, 8 `section_weight_union`,
9 `section_offset`, 10 `section_regression_views`, 11 `section_multiple_factor_interaction`,
12 `section_factor_submodel`. 185 checks, all pass (20 consecutive runs, noise included).

Residual cross products are computed host-side from `Release.read` products (`residual(...)` helper:
C - BᵀH - HᵀB + HᵀAH), because the new API has no residual helper for non-mixed fits (G1).

| old function (lines) | assertion / property | new check label or DROPPED(reason) or GAP |
|---|---|---|
| check_grouped_formula_fits (5486-5591) | exact (intercept, slope) = (.25, .5) | "random intercept: (intercept, slope) = (0.25, 0.5)" |
| | status interior | "random intercept: status interior" |
| | person block 17/80, residual 1/10 exactly | "random intercept: person component 17/80, residual 1/10 exactly" |
| | scale 64 on same draw: noise_dominated, blocks None, same coef | "scale 64: status noise_dominated", "scale 64: no component estimates", "scale 64: same coefficients" |
| | retained noisy states == fit_from_moments(retained) | "noisy fit = refit of its own release" |
| | noise.scale_source == 'measurement' | DROPPED (old dataclass field) |
| | refit 'y ~ x': same coef, no variance components | "refit y ~ x: same coefficients, no variance components" |
| | project 'y ~ 1 + (1 \| person)' shares draw, == refit | "refit y ~ 1 + (1 \| person) from the same release" (shares_draw: DROPPED, plumbing; refits read the same draw by construction) |
| | statuses boundary / unavailable_counts / fixed_rank / fixed_rank, intercept finite | "status of no person effect = 3", "... one row per person = 6", "... constant x = 0", "... constant x, one row per person = 0" |
| | scalar-key domain: carrier codes, packed vs logical draws, maps, measurement maps, states, retained statistics, project shares draw, OverflowError on -1 key | DROPPED (two old row representations compared with each other; the new table has one carrier) |
| | "y ~ x + (1 \| x)" raises | "(1 \| x) does not compile" |
| | "(1 \| person)" with alpha=1 raises | DROPPED (intentional: penalties combine with random blocks in the new model, experiments/model.md "Penalties with variance components") |
| | pandas: factor_fit refit "y ~ x + (1\|person)" interior | "factor fit refit y ~ x + (1 \| person): interior" |
| | refit "y ~ 1 + (1\|person)" rank 0 | "factor fit refit y ~ 1 + (1 \| person): rank 0" |
| | refit "y ~ 0 + x + (1\|person)" intercept 0 | "factor fit refit y ~ 0 + x + (1 \| person): intercept 0" |
| | refit "y ~ x" no variance components | "factor fit refit y ~ x: no variance components" |
| | predictions finite | "factor fit predictions finite" |
| | fit without person column raises | "fit without the person column fails" (raises KeyError from packing, not ValueError) |
| check_formula_residual_crossproducts (5594-5665) | projected y ~ z coef 2, residual 4 | "projected y ~ z: coefficient 2", "residual of y ~ z from the release = 4" |
| | Σy² - 4Σxy + 4Σx² = 20 | "Σy² - 4Σxy + 4Σx² = 20" |
| | residual_crossproducts of an incompatible design raises | DROPPED (old host helper's argument validation) |
| | swapped column order: payload equal, residual 4 | "column order does not change y ~ z", "column order: residual of y ~ z = 4" |
| | swapped fit on x-view raises; cross-domain project/fit raise "Incompatible named columns" | DROPPED (no cross-model projection in the new API: a release is refit only by its own model) |
| | independent plan (no response gram) fits from release; residual 16 | "a model without the response gram fits y ~ x the same", "residual of y ~ x = 16" |
| | ridge 2 residual 16 + 4/9 | "ridge 2: slope 2/3", "residual of ridge 2 = 16 + 4/9" |
| | pandas: a + b ~ x*z weighted, ridge .25/2, residual = formula from summary | "private two-response residual cross products finite (ridge …)", "exact release: two-response residual = direct weighted residuals (ridge …)" (host formula over reads; helper: G1) |
| | projection compiles no workload (patch) | DROPPED (plumbing) |
| | projected b ~ x*z residual = joint [1][1] | "projection b ~ x * z = second response of the joint fit", "its residual = joint residual [1][1]" |
| check_grouped_factor_set (5671-5786) | packed vs logical draws/states/maps (shared_inner both ways) | DROPPED (old representations compared with each other) |
| | feature names | "seven terms in formula order" (names format differs: GAP G6) |
| | pooled = lstsq, within = demeaned lstsq (1e-12) | "pooled factor set = least squares (1e-12)", "within factor set = demeaned least squares (1e-12)" |
| | project 'y ~ factor(g)*factor(h) + x' without replanning | "projected y ~ factor(g) * factor(h) + x = least squares" (no-replan patch DROPPED) |
| | changed level order → project raises | DROPPED (a refit uses its model's own factors; no cross-schema projection) |
| | 'y ~ factor(g):factor(h)' raises (hierarchy) | DROPPED (intentional: the grammar never refuses combinations, MomentFormula.lean header) |
| | mixed + (1\|id) + (1\|site): draws/states equal logical; components not None; names | "mixed: fixed effects = pooled least squares, components estimated" |
| | numeric 0/1 markers give same variance components | "numeric 0/1 markers give the same variance components" |
| | mixed pooled = lstsq, within = lstsq | "mixed: fixed effects = pooled least squares, …", "within factor set = …" |
| | maps of packed vs logical, measurement maps | "factor-set measurement map = plan then Gaussian" (packed-vs-logical part DROPPED) |
| | panel_moments('within') shares draw | DROPPED (plumbing) |
| | subformula refit == view fit, no constructor | "projected mixed submodel: fixed effects = least squares, components estimated" |
| | root covariance from view raises | DROPPED (plumbing) |
| | '+ (1 + h \| site)' raises | GAP G7 (a factor column is accepted as a numeric term) |
| check_joint_formula_fits (5792-5885) | 15 coordinates; reorder same draw; same map | "joint y ~ x + z, u ~ x + w: 15 released coordinates", "equation order and repeats do not change the draw", "… the map" |
| | mutual regressions: 6 coords, same draw, maps 0..2, states reversed | "y ~ x and x ~ y: 6 coordinates in either order", "reverse regressions: same map in either order", "reverse regressions: same states in either order" |
| | dense 18 | "y + u ~ x + z + w: 18 coordinates" |
| | perturbed release: reorder states | "perturbed draw: reordered equations give the same states" |
| | path with ridge 2: same draw, states, projected fit(2) | "a ridge equation adds no coordinates", "path states = joint states and the ridge refit" |
| | selected views size 15, fit == state, fit(0., 2.)[0] == state | "refit of first/second alone from the joint release = joint state", "… alone at scale 0 from its own draw = exact joint state" (view size DROPPED) |
| | ideal_covariance of the two mass reads = 1/16 | "mass read of each equation: variance 1/16" (the cross covariance itself: GAP G2) |
| | project 'y ~ w' raises | "refit y ~ w from the joint release fails alone" |
| | pandas named model: names, predict, refit | "named fit: equation names", "named fit: predictions per equation" |
| | set_params reorder → refit order and same states; native call counts | "refit in another order: same states by name, new order" (call counts DROPPED) |
| | refit penalties path == refit alpha; matrix [[2]] == alpha 2 | "matrix penalty [[2]] = ridge 2" (penalty-path call counts DROPPED) |
| | measurement snapshots formula dict | "a model snapshots its equations" |
| | formula "y ~ w" refit raises | "refit y ~ w fails alone" |
| check_joint_compact_vector_sensitivity (5891-5927) | requests contain vector blocks | DROPPED (request plumbing) |
| | output size 56 | "joint compact model: 56 coordinates" (scalar columns) |
| | joint map < scalar map / 2 (compact vector sensitivity) | GAP G3 (no vector-valued column with one norm bound) |
| | reorder same map and draw | "reordered: same draw and map" |
| | projected summaries = direct summaries; view(physical) == statistics | "refit of y/u from the joint release = its own exact fit" |
| | full feature gram = xᵀx | "released feature Gram = XᵀX (1e-14)" |
| | compile_moment_views rebound | DROPPED (plumbing) |
| check_instrumental_variables (5933-6080) | draw sizes 18 / 20; one == redundant draw; bind_fit/explicit equal | "first stage and reduced form add no coordinates to IV", "IV draw size 20 (old layout 18), full model 20", "the IV release also carries Σd² = 112 and Σdy = 400" (bind_fit/explicit DROPPED) |
| | maps one == redundant; measurement maps | "first stage and reduced form …", "IV measurement map = redundant measurement map" |
| | make_measurement == fit_from_moments; retained | "IV refit from the full release = IV alone" (retain plumbing DROPPED) |
| | "IV does not support penalties" | DROPPED (intentional: IV composes with penalties, model.md "Stages that silently dropped a feature, fixed") |
| | IV (1,2,3); OLS (1,5/3,10/3); single (1,0,5); no intercept (0;2,3); no controls intercept 0 | "iv(d, z1 + z2) = (1, 2, 3)", "OLS y ~ x + d = (1, 5/3, 10/3)", "iv(d, z1) = (1, 0, 5)", "no intercept: (0; 2, 3)", "no controls: intercept 0" |
| | noisy IV = 2SLS from reduced summary (2e-12) | "noisy IV = 2SLS from the released reduced-form Gram (2e-12)" |
| | tampered statistic -16 → None | DROPPED (payload tampering; the analogous negative-mass case is in section 8) |
| | collinear → None; only IV fails in the joint plan | "collinear instruments: IV gives no state", "collinear instruments: only the IV equation fails" |
| | unidentified → None | "d = x: IV gives no state" |
| | 4 bad formulas raise | "y ~ iv(d, z1) + iv(d, z2) does not compile", "y ~ iv(d, missing) does not compile"; "y ~ iv(d, z1 + z1): no state", "y ~ z1 + iv(d, z1): no state" (intentional: parser refuses only syntax/name errors; the fit fails) |
| | column aliases raise | DROPPED (no column alias mapping in the new API) |
| | alpha / weight with IV raise | DROPPED (intentional: supported now) |
| | design_clip with IV raises | GAP G4 (no design_clip) |
| | structural residual 144 | "structural residual of IV = 144" |
| | pandas fit: parse count | DROPPED (plumbing) |
| | predict/refit names; unchanged refit no replan | "private IV model: predictions per equation", "private IV model: unchanged refit = fit" |
| | refit(formula=dict) "single formula"; IV penalty refits raise | DROPPED (old API arg validation / now supported) |
| | IV refit with one instrument: 2 coefs | "private IV refit y ~ x + iv(d, z1): 2 coefficients" |
| | residual_crossproducts('iv') finite | "private IV structural residual finite" |
| | standalone refit == state, alpha 0; formula change; ingest unavailable | DROPPED (estimator-object plumbing; unavailable state is "collinear instruments: IV gives no state") |
| | factor + IV ≈ (-1,2,4,3) (ρ=1e12, atol .01) | "factor(g) + iv: (-1, 2, 4, 3)" (exact, 1e-12) |
| | factor name in reduced state | "factor(g) + iv: an indicator term of g" |
| check_configured_equations (6086-6134) | IV = QR 2SLS reference (1e-12); names (x, d1, d2) | "configured IV = 2SLS reference (1e-12)", "configured IV terms (x, d1, d2)" |
| | fit_from_moments(release) == states | covered by section-wide refits; plus "configured base/adjusted = least squares", "configured u ~ x*factor(g) = least squares" (new independent references) |
| | reordered: same draw, same map | "reversed order and ridge 3: same coordinates up to order and same map" (draw order: GAP G5) |
| | reordered fit: same base state; ridge 3 differs | "reversed order: same base state", "ridge 3 differs from ridge 2" |
| | noisy: reordered base == base | "noisy draw: reordered base = base" |
| | residual cross products of IV = Σ(y - Xβ)² | "IV residual cross product = Σ(y - Xβ)² (1e-10)" |
| | "y ~ x+d1+d2" cannot project | DROPPED (layout coverage: the new IV release carries d1·d2); replaced by "y ~ x+d1+d2 refits from the IV release = least squares" |
| | "y ~ iv(d1+d2,z1)" raises | "y ~ iv(d1+d2,z1): no state (fewer instruments than endogenous)" (intentional: no refusal at parse) |
| | shared model with retain_moments raises | DROPPED (old API arg validation) |
| check_equation_weight_union (6140-6216) | 15 coordinates | GAP G8 (16: the fixed count is released) |
| | make_measurement == fit_from_moments | covered by refit checks |
| | reordered / duplicated same draw; states reversed / repeated | "reordered and duplicated equations: same draw", "reordered: states in reverse order", "duplicated: the repeat equals w" |
| | maps at 0, 1, 2 equal | "reordered and duplicated: same map at 0, 1, 2" |
| | measurement maps equal (scale 100) | "duplicated measurement map = plan measurement map (scale 100)" |
| | closed-form slopes/intercepts per weight | "w/v/plain: closed-form weighted slope and intercept" |
| | mass_is_public == (weight is None); mass | "w/v/plain: released mass = …" (mass_is_public: GAP G8) |
| | noisy fits = closed form from summaries | "w/v/plain: noisy fit = closed form from the released sums" |
| | broken w mass → w None, others same; mass -1 | "w's mass reads one coordinate", "negative w mass: w gives no state, v and plain unchanged", "negative w mass is read as -1" |
| | reverse x ~ y from release == own fit | "x ~ y refits from the union = its own exact fit" |
| | short release cannot fit/project x ~ y | "x ~ y cannot refit from y ~ x alone (no Σy²)" |
| | w_view refits one equation, not others | DROPPED (view plumbing) |
| | v not declared nonnegative → plan raises | GAP G9 (compiles) |
| | plan from bounds | DROPPED (old constructor path) |
| check_offset_column_layout (6222-6248) | ridge 2 slope exactly 1; refit == state | "offset, ridge 2: slope exactly 1", "unchanged refit = fit" |
| | offset_moments selected[-1] == 11 | "Σ(y - o)² from the release = 11" |
| | residual_crossproducts == 2 | "residual cross product of the offset fit = 2" |
| | alpha 0 slope 2; refit alpha 2 == state | "offset, no penalty: slope exactly 2", "refit with ridge 2 = fit" |
| | zero.predict == y | GAP G10 |
| | ambiguous vector-field columns | DROPPED (column-to-field mapping of vector fields; no such fields, G3) |
| check_regression_views (6254-6349) | weighted offset + matrix penalty = augmented lstsq, ±intercept | "weighted offset with matrix penalty = augmented least squares (intercept=…)" |
| | predict = Xβ + o | GAP G10 |
| | residual_crossproducts = Σw(y - pred)² | "weighted residual cross product with offset (intercept=…)" |
| | offset_moments last = Σw(y-o)²; noise view rows | "Σw(y - o)² from the release (intercept=…)" (view rows DROPPED) |
| | refit with same matrix predicts the same | "refit with the same matrix = fit (intercept=…)" |
| | ridge 2 == matrix 2I | "ridge 2 = matrix 2I" |
| | invalid penalty matrices raise | GAP G11 (accepted and fitted) |
| | contrast: mass_kind, df, noise_se 0, estimate, sampling_se | "contrast estimate a·β (fixed=…)", "noise variances 0 at scale 0 (fixed=…)", "noise variances positive at scale 0.001 (fixed=…)"; mass_kind/df/sampling_se/interval: GAP G12 |
| | physical gradient = finite differences; zero contrast gradient () | GAP G12 |
| | interval None at scale 100 | GAP G12 |
| | within rank 1, no intercept, coef (2, 0) | "within: rank 1, no intercept, coefficients (2, 0)" |
| | predict_change = 2; predict raises for within | "within: predicted change from x = 1 to 2 is 2" (difference of two predictions; the refusal of within levels: GAP G12) |
| | between predict_group_means = group mean y | "between: predictions at group means = group mean responses" |
| | panel_moments('within') shares draw, stats equal | "within refit from the mixed release = within" |
| | plan without person cannot fit panels | "a release without per-id statistics cannot fit the within model" |
| | noisy within: gram_noise_ratio > .1, rank warning | GAP G13 |
| check_multiple_factor_interaction (6352-6449) | packed vs legacy draws incl. unknown and empty rows; maps; reversed lanes; make_fit_layout | DROPPED (old layouts compared with each other) |
| | coefficients (1,1,2,1) | "factor(g) * factor(h) = (1, 1, 2, 1)" |
| | names | "three terms: g, h, g:h indicators" (format: GAP G6) |
| | predictions = y; unknown row → 5 | "predictions = y", "unknown labels predict at the 'other' levels (B, D): 5" |
| | residual_crossproducts == 0 | GAP G14 (reads of indicator columns) |
| | projected fit == state | covered by "factor(g) * factor(h) = …" (fit of a release at scale .25) |
| | rowwise predict transformation | DROPPED (old helper) |
| | weight w = 1: predictions, residual 0 | "weighted (w = 1) predictions = y" (residual: G14) |
| | design_clip variant | GAP G4 |
| | reversed schema order: same state | "factor declaration order does not change the fit" |
| | changed levels → raises | DROPPED (no cross-schema projection) |
| | non-hierarchical formulas raise | DROPPED (intentional: grammar does not refuse combinations) |
| | private fit: refit == state, predictions ≈ y (.01) | "private fit: unchanged refit = fit", "private fit (ρ=1e12): predictions within .01 of y" |
| | three-factor non-hierarchical raises | DROPPED (same) |
| | three-factor saturated = 1..8; g*h*k predictions | "three-factor saturated fit = 1..8 (1e-10)", "g*h*k predictions = y (1e-10)" |
| | (extra) unknown labels are counted at the other levels | "an unknown row joins cell (B, D): its mean 6, fit (1, 1, 2, 2)" |
| check_factor_submodel_projection (6452-6591) | enriched plan: same draw and map | "adding y ~ factor(h) adds no coordinates (12, up to order) and keeps the map" (order: G5) |
| | factor(h): (2,6,3), ridge (3.8,2.8,.8), names, predictions | "projected y ~ factor(h) = …", "projected ridge y ~ factor(h) = …", "y ~ factor(h): 2 indicator terms, same in the ridge fit", "y ~ factor(h) predictions …" |
| | factor(g): (11/3, 8/3), ridge (4.2, 1.6), … | same labels for y ~ factor(g) |
| | additive (2/3,8/3,6,3); y ~ 1 (5) | "projected y ~ factor(g)+factor(h) = …", "projected y ~ 1 = (5.0,)" |
| | changed schema / renamed column → raises | DROPPED (no cross-schema projection) |
| | "y ~ 0+x+x:factor(g)+x:factor(h)" raises; others compile | "slopes by factor compile" (refusal DROPPED: intentional) |
| | joint y ~ factor(g), u ~ factor(h): reorder same draw/map | "reordered factor equations: same coordinates up to order and same map (order: GAP)" (G5) |
| | states == fit_from_moments(clean); statistics | "joint fit = refit of its own release" |
| | measurement map == moment measurement map | "joint measurement map = plan then Gaussian (scale 100)" |
| | compile_moment_views / bind_fit with design rows | DROPPED (plumbing) |
| | selected fit == state; view rows/decoder indices; statistics | "y/u: refit alone = joint state" (view rows DROPPED); "joint factor equations: 9 coordinates (old partition layout: 10)" |
| | state = solve of selected summary | GAP G14 |
| | ideal covariance of mass reads = 1/8 | "mass read of each equation: variance 2 × 0.25² = 1/8 (two count coordinates)" (cross covariance: G2) |
| | y ~ factor(h) from joint release raises | "y ~ factor(h) cannot refit from the joint release" |
| | factor IV (1,2,3); structural residual 0 | "factor(g) + iv(d, z) = (1, 2, 3)", "structural OLS y ~ factor(g) + d on exact IV data = (1, 2, 3)"; residual: G14 |
| | blockwise draw with design_clip; clipped models; bind_fit with origins; clip radius/center mismatches | GAP G4 (design_clip) / DROPPED (bind_fit plumbing) |
| | block models: reverse same draw, map; states reversed; noisy projections; plan then Gaussian maps | "joint measurement map = plan then Gaussian (scale 100)" for the unclipped joint model; clipped blocks: G4 |

## Gaps

- **G1 residual helper.** Non-mixed fits report no residual cross products (`diagnostics` exists only for mixed
  fits); old `residual_crossproducts` / `offset_moments` / `summary()["residual_crossproducts"]`. Ported via
  `Release.read` products host-side (works for numeric columns only, see G14). Needed: residual (and R²) in the
  linear fit JSON, as mixed fits already have.
- **G2 cross covariance of reads** (5811-5814, 6542-6545). `Release.read` gives one product's variance; the old
  `ideal_covariance` between two equations' reads has no counterpart. Needed: a covariance read for two products.
- **G3 vector columns** (5891-5900, 6242-6245). `Model` columns are scalars with per-column bounds; the old
  8-wide vector field with one L2 bound (and its compact sensitivity, joint map < scalar map / 2) cannot be
  declared.
- **G4 design_clip** (6040, 6409, 6553-6591). No row clipping option in the model (`_OPTIONS`).
- **G5 coordinate order follows equation order when a factor is present** (6108-6110, 6464, 6505). The
  coordinates are a permutation and the map is equal, but the draw layout changes, and `Model.release(draw)` of
  a reordered model accepts the other model's draw (same size) and silently misreads it. Reproducer:
  ```python
  cols, fac = {"x": 1., "g": None, "y": 4.}, {"g": {"levels": ["lo", "hi"]}}
  rows = [{"x": x, "g": g, "y": y} for x, g, y in [(-1., "lo", 1.), (1., "hi", 2.), (1., "lo", 0.), (-1., "hi", 3.)]]
  A = Model({"a": "y ~ 1", "b": "y ~ factor(g)"}, columns=cols, factors=fac, max_rows=4)
  B = Model({"b": "y ~ factor(g)", "a": "y ~ 1"}, columns=cols, factors=fac, max_rows=4)
  exact(A, rows).release.draw   # [2, 2, 1, 5]
  exact(B, rows).release.draw   # [2, 5, 2, 1]
  B.release(exact(A, rows).release.draw, 0.).fit()["a"].intercept   # 2.333…, true value 1.5
  ```
  Without factors (sections 4, 5, 8) the order is stable. Ported via sorted draws + `Fit.refit` with reordered
  equations.
- **G6 term names of factor indicators** are `g[5]` (coordinate index), not the level label (`factor(g)[B]`).
- **G7 factor column as numeric term.** `"y ~ … + (1 + h | site)"` with `h` a factor compiles, using the level
  index as a number (old: refused, 5785-5786). Reproducer:
  ```python
  m = Model({"a": "y ~ g"}, columns={"g": None, "y": 4.}, factors={"g": {"levels": ["a", "b", "c"]}}, max_rows=4)
  exact(m, [{"g": "a", "y": 1.}, {"g": "c", "y": 3.}, {"g": "b", "y": 2.}])["a"].coefficients  # {'g': 1}: level index as x
  ```
- **G8 fixed-size count is released** (6150, 6170). With `fixed=True` the row count is still a noisy coordinate:
  `Model({"p": "y ~ x"}, columns={"x": 2., "y": 5.}, max_rows=4, fixed=True).fit(rows, bounds=ROW, scale=1.)`
  has 5 coordinates and `release.read("p")` has variance 1 (old: 4 coordinates, `mass_is_public`).
- **G9 weight on a column not declared nonnegative compiles** (6213-6214; old: refused):
  `Model({"v": ("y ~ x", {"weight": "v"})}, columns={"x": 2., "y": 5., "v": 4.}, max_rows=4).plan()` succeeds.
- **G10 predict omits the offset** (6241, 6281). `ffiPredict` returns a + Σ b·x; the old predictions added the
  offset: `y ~ x + offset(o)` on x = o = (-1, 0, 1), y = (-2, 1, 4) predicts (-1, 1, 3), not y.
- **G11 invalid penalty matrices accepted, and partly read** (6292-6294; old: refused). On
  `y ~ x+z` (section 10 rows, fixed=True, exact) via `fit.refit({"b": ("y ~ x+z", {"penalty": {"matrix": P}})})`:
  `[[1,2],[2,1]]` (indefinite) returns a state (slopes 1.8757, -0.9249); `[[2,0],[1,2]]` (asymmetric) and `[[2]]`
  (1×1 for two terms) both return exactly the `[[2,0],[0,2]]` state (1.7558, -0.4624, intercept 2.5679). So the
  lower triangle is ignored and a short matrix is filled in silently, which is worse than accepting it.
- **G12 inference helpers**: `contrast` (estimate, sampling_se, df, mass_kind, noise_se of a general contrast,
  physical gradient, interval), `predict_change` / refusal of within levels, `predict_group_means`. Only
  per-coefficient noise variances (`variances: true`) exist; ported: estimate, zero/positive noise variances,
  predictions differences.
- **G13 noise diagnostics for linear fits** (6341-6346): no `gram_noise_ratio` or rank warning for non-mixed
  fits (mixed fits have `covariance.noise_ratio`).
- **G14 reads of factor indicators** (6383, 6406, 6531-6535, 6560-6561). `Release.read` takes numeric column
  names only (`schema.numeric?`), so factor-model residuals and released Grams of indicators cannot be read.
- **G15 predict on refit equations** (minor): `Fit.predict` of an equation given only to `refit` raises
  (`Fit._source` not implemented). Ported by putting those equations in the model.
