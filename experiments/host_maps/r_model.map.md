# Map: fitting assertions of tests/r_api.R and tests/r_parity.R -> r_model.R

Port file: `r_model.R` (17 sections, 328 checks, all pass against build/r-library built 17:22; the repo's
`OpenDP/Dynamic/MomentModel.lean` changed during the run, after that build: clips, `momentModelAllocation?`).
Labels in the third column are check labels in r_model.R, shortened; "P<n>" is the section.
"DROPPED(mechanics)" means the assertion is about old-API plumbing (plan objects, `noise$rows`,
`draw_identity`, `scale_source`, decoder indices, workload rebinding, `design_rows`,
`mapped_requests`, `coordinate_system`, trace-based "no replanning", class names, error strings),
which has no counterpart in the one-model API.

## Kept in r_api.R / r_parity.R (not fitting, not ported)

| file | lines | content |
|---|---|---|
| r_api.R | 1-224 | interchange, domains, budgets, accountants, staircase, top-k, callbacks, compositions, filters, maps/thresholds, Poisson, lazy evaluation, callback collection |
| r_api.R | 568-571 | collected callback environment, namespace exports |
| r_api.R | 572-696 | scored composition, host objects, queryables, user domains/metrics, adaptive queryable lifetime, canonical noise |
| r_api.R | 835-836 | `loss_of(epsilon=1)` identity, `unit_of(contributions, changes)` conflict |
| r_api.R | 1045 | banner |
| r_parity.R | 1-5, 120-329 | helper; callable/pipe conventions, Context compositors, binary search, accuracy laws, discrete Gaussian, atom types, hashtab |

## r_api.R

| old function (lines) | assertion / property | new check label or DROPPED / GAP |
|---|---|---|
| two equations (226-238) | plan length 15, reversed+duplicate plan identical, dense cbind plan length 18 | P4 "reversed + duplicated equations: same released vector"; P4 "two responses: one state, both exact"; lengths DROPPED(mechanics: column count of the old layout) |
| (239-251) | project+refit = direct refit; projected size; alpha path length 2; measurement(0, retain) = refit | P4 "<eq> on an external draw = solve(released Gram, ...)", "<eq> refit alone from the joint draw = its joint state", "<eq>: ridge 2 = solve(A + 2 diag(0,1,1), b)", "<eq>: zero-scale fit = refit of its own release" |
| (252) | projecting y ~ w fails | P4 "y ~ w is not in the release: refit fails alone" |
| (253-257) | dp_lm rho 1e8: names, predict length, refit y ~ x alpha 2 has 2 coefs | P4 "calibrated: equation names / predictions per row / refit y ~ x ridge 2 has 2 coefficients" |
| IV (273-276) | iv alone vs iv+first+reduced: identical physical, identical maps; lengths 18/20 | P3 "iv alone and with its first stage and reduced form: same released vector", "... same privacy map"; lengths DROPPED(mechanics) |
| (277-284) | direct, retained and one-equation fits equal the refit | P3 "iv alone = iv in the joint model", "a fit is the refit of its own release" |
| (285-288) | iv (1,2,3); ols (1,5/3,10/3); one instrument (1,0,5); no intercept (2,3); 0+iv one coef | P3 same-named checks |
| (289-297) | noisy iv = 2SLS from the summary | P3 "noisy iv = 2SLS on the released sums" (via release_read) |
| (298-300) | tampered mass statistic -> NULL | DROPPED(mechanics: needs the old decoder's slot index; no layout map in the new API) |
| (301-309) | collinear instruments: iv NULL alone and in the joint fit; others fit | P3 "collinear instruments: iv alone has no state", "... iv fails, the other equations fit" |
| (310-313) | unidentified -> NULL | P3 "unidentified endogenous column: no state" |
| (314-317) | planner refuses iv(d,z1+z1), z1+iv(d,z1), two iv, iv(d,missing) | P3 "two iv terms: refused", "iv(d, missing): unknown column refused"; changed by design: "iv(d, z1 + z1): no state", "z1 + iv(d, z1) ...: no state" (grammar errors are syntax/name only) |
| (318-320) | iv refuses alpha, weight="x", design_clip | changed by design: P3 "iv with ridge 1 fits ... and shrinks", "iv with a signed weight column: no state"; design_clip: GAP-1 |
| (321-338) | residual cross products 144 (structural, retained, one-equation); ols residual; error without equation | P3 "iv structural residual cross product from the release = 144", "... = Σ (y - Xb)² on the rows", "ols residual cross product from the release"; error cases DROPPED(mechanics: old helper's arguments); see GAP-7 (no host residual helper) |
| (339-343) | public dp_lm iv residual = structural residual | covered by P3 residual checks (same quantity); calibrated part P3 "calibrated fit: ..." |
| (344-348) | dp_lm rho 1e12: names, predict, refit 3 coefs | P3 "calibrated fit: equation names / predictions for every row / refit y ~ x + iv(d, z1): 3 coefficients" |
| (349-353) | factor + iv at rho 1e12 within .01 | P3 "factor + iv, calibrated at rho 1e12: within .01" |
| (354-359) | mixed plan design_rows non-null; iv exact (-1,2,4,3) | P3 "factor + iv: (-1, 2, 4, 3)"; design_rows DROPPED(mechanics) |
| two factors (367-374) | coef (1,1,2,1); predict = y; unknown -> 5; residual 0; project/refit same | P5 "factor(g)*factor(h) = (1, 1, 2, 1)", "2x2 saturated: predictions reproduce y", "unknown labels predict as 'other' (B, D): 5", "saturated: residual Σy² - b'X'y = 0 (... indicator sums from the rows: GAP-7)", "refit of its own specification is identical" |
| (375-376) | predict_rows transformation | DROPPED(mechanics: old row-prediction transformation); predictions via fit_predict above |
| (377-381) | reversed levels: refit fails | GAP-2 |
| (382-383, 394-395) | "hierarchical" refusals | DROPPED(by design: MomentFormula.lean, the grammar never refuses a combination) |
| (384-387) | private rho 1e12: refit = model; predict within .01 | P5 "calibrated rho 1e12: refit = fit", "... predictions within .01" |
| (388-398) | three-way saturated predicts y | P5 "three-way saturated factor model reproduces y" |
| sub-models (408-420) | h (2,6,3), names, predict (2,8,5,...), g (11/3,8/3), size, ridge (3.8,2.8,.8) | P5 "y ~ factor(h) = (2, 6, 3)", "... three coefficients ...", "y ~ factor(h) predictions ... (computed from the state ...)", "fit_predict of y ~ factor(h) fitted directly", "y ~ factor(g) = (11/3, 8/3)", "y ~ factor(h), ridge 1 = (3.8, 2.8, .8)"; coefficient names: GAP-3; predicting a refit: GAP-4 |
| (421-424) | additive, intercept | P5 "additive = ...", "y ~ 1 = 5" |
| (425-428) | enriched = full: physical, map | P5 "saturated + sub-model: the same released statistics (as a multiset ...)", "... same privacy map" (column order differs: see GAP-2) |
| (429-436) | changed levels/reference/other or renamed column: project fails | GAP-2 |
| (437-441) | x:factor hierarchical refusal; three plans compile | refusal DROPPED(by design); P5 "y ~ x + x:factor(g) + x:factor(h) compiles", "y ~ 0 + x + x:factor(g) compiles", "two equations ... compile" |
| (442-453) | joint factor equations: reorder physical/map identical; clean refit identical | P5 "reordered factor equations: same released statistics (multiset)", "... same privacy map", "exact joint factor fit = refit of its release", "exact y ~ factor(g) = (11/3, 8/3)", "exact u ~ factor(h) = ..." |
| (454-472) | noisy: projected refit = joint; = solve(summary); decoder rows/indices; size 10 | P5 "noisy <eq> refit alone = joint state"; solve from summary needs indicator products: GAP-7; decoder rows/size DROPPED(mechanics) |
| (473-478) | workload rebinding | DROPPED(mechanics) |
| (479) | y ~ factor(h) not in joint release | P5 "y ~ factor(h) is not in the joint release: refit fails alone" |
| (480-490) | factor + iv (1,2,3), structural residual 0 | P5 "factor(g) + iv(d, z) = (1, 2, 3)", "structural residual of factor + iv on the rows is 0", "structural residual ... = 0 (release and row sums ...: GAP-7)" |
| (491-535) | blockwise/mapped design_clip releases, clip rebinding and projection | GAP-1 |
| configured (536-559) | iv names, = 2SLS reference, refit identical, residual SS, projection of y~x+d1+d2 fails | P6 "iv terms: x, d1, d2", "iv = 2SLS reference (1e-12)", "base = lm ...", "adjusted = ...", "second = lm(u ~ x * g)", "the fit is the refit of its release", "iv residual sum of squares from the release (1e-10)"; the failing projection is changed: P6 "changed: y ~ x + d1 + d2 (response Gram) refits from the joint release = lm" |
| (560-565) | reorder physical identical; base identical; ridge 3 != 2; too few instruments refused | P6 "penalty change and reordering: same released statistics (multiset)", "reordered refit: base identical", "ridge 3 differs from ridge 2", "fewer instruments than endogenous columns: no state" (old: plan error; new: no state, by design) |
| fixture (697-723) | tagged fixture: scaler (3/4,0), ridge 73/29 and (-20,-23)/29, PCA (19+sqrt(265))/24 (Python parity) | P7 "fixture sums ... = (3, 0, 5, -2, 2, 8, 5, -1)", "scaler mean (3/4, 0)", "ridge intercept 73/29", "ridge coefficients (-20, -23)/29", "PCA variance (19 + sqrt(265))/24" |
| linear_models (734-742) | sizes 17/20, prefix identity, no response gram/scale, scale 0, mass 3/4 not public, response gram literal, refit without gram fails | P8 "released weighted mass 3/4", "response Gram [[17/4, 11/8], [11/8, 2]] exactly"; sizes, prefix, mass_is_public, scale fields DROPPED(mechanics) |
| (743-762) | per alpha: residual = direct, = literal; H = augmented LS; predictions literal; names | P8 "one state for both responses", "alpha=..: = augmented least squares", "... residual cross products from the release = direct", "... = literal", "... prediction at x1=2, x2=-1 = literal", "terms x1, x2, x1:x2", "rank 3" |
| (763-765) | x1 + x2 + x2:x1 + x1 identical to x1*x2 | P8 "y1+y2 ~ x1 + x2 + x2:x1 = x1 * x2"; the repeated x1: GAP-5 |
| (766-767) | y1 ~ x1 - 1 names "x1" | P8 "y1 ~ x1 - 1: one coefficient x1, intercept 0" |
| (768-770) | all-zero weights fails | P8 "all weights 0: no state" |
| (772-802) | extra statistics (cross, sum_u) covered/combined, map identity, draw identity, scale source, sizes | P8 "measurement map = plan then Gaussian (d=..)", "zCDP 2^32 at 2 contributions is allowed at scale 1/128", "a release read twice gives the same value", "noisy refit = noisy fit", "read: noise variance is scale² for a single column"; extras/draw identity/sizes DROPPED(mechanics: no "extra" requests; release_read covers single products) |
| (803-810) | moment view of extras; refit equal; weight/transformation mismatches fail | DROPPED(mechanics) |
| (811-816) | rho 0 / changes unit fail without forcing data | P8 "privacy_loss rho = 0: refused"; not forcing: GAP-8; unit_of(changes) DROPPED(framework) |
| (817-818) | formula with side effects not evaluated | DROPPED(mechanics: formulas are strings) |
| (820-825) | ordinary monomial workload bound to y1 ~ x1 = lm | P8 "y1 ~ x1 = lm (2e-12)" (workload binding DROPPED(mechanics)) |
| (827-836) | calibrated epsilon/delta names; fixed-domain fit predicts one row | P8 "calibrated (epsilon 1, delta 1e-6): terms ...", "... finite state", "fixed-size calibrated fit predicts one row" |
| design_rows (839-905) | mapped design rows, clipped fits literals (2,2,-3,1), (5/18,...), predictions 8 / 9427/954, extras, maps, rebinding | GAP-1 (all assertions in this block use design_clip) |
| factor_rows (907-925) | size 15, det 64, released Gram/cross products = direct | P9 "det of the weighted Gram is 64", "released weighted Σx², Σxy (numeric part of the Gram)"; indicator entries need GAP-7; size DROPPED |
| (926-935) | per alpha: names, literals, = solve, predictions C/NA/unknown | P9 "alpha=..: 5 terms ...", "... literal coefficients", "... = solve(A + alpha P, B)", "... prediction at x=2, g=C = ..", "predict at x=2 for g = C, NA, unknown: 2 each"; names: GAP-3 |
| (936-941) | response gram 47; size 16; R factor level codes don't matter | P9 "weighted Σy² = 47", "factor columns pack by label, not by R level code"; size DROPPED |
| (943-962) | inner workload with repeated B, exact radii, noise rows, view | DROPPED(mechanics) |
| (963-977) | four sub-models x two alphas = solve of sub-Gram; projection = refit | P9 "refit <formula>, alpha=.. = solve of the sub-Gram" (8 checks) |
| (978-992) | noisy x_plan: projected statistics/rows, size, scale, predict finite, refit plan fails, 0+factor projection fails; = independent solve | P9 "noisy y ~ x = solve of its released weighted sums", "noisy y ~ x is finite and predicts"; rows/size DROPPED(mechanics) |
| (993-996) | absent noise | DROPPED(mechanics) |
| (997-1003) | reversed levels refit fails; rebinding fails; weight="g" refused | GAP-2; rebinding DROPPED; weight on a factor: GAP-9 |
| (1005-1015) | 0 + factor(g) + x:factor(g) and NA-B design Grams | 0 + factor(g) variant: GAP-6; NA-B variant: P9 "y ~ x + factor(g) with NA labels (read as other): fitted values = weighted least squares" (Gram entries of indicators: GAP-7) |
| (1017-1023) | clipped factor design | GAP-1 |
| (1025-1033) | calibrated fit; Context compositor fit | P9 "calibrated rho 2^32 on a factor column: finite state"; compositor DROPPED(framework) |
| (1034-1042) | predict_rows transformation + private prediction pipeline | DROPPED(mechanics); predictions P9 above |
| workload (1047-1070) | sensitivity 3.163/3.162 (sqrt 10), implicit = explicit, plan = workload, projection rows/mass | P10 "y ~ x1 + x2 with response Gram releases 10 statistics", "L2 sensitivity sqrt(10): allows 3.163", "... refuses 3.162"; rest DROPPED(mechanics) |
| (1071-1080) | ridge 1 on logical view = solve(gram + I) widths 2, 3 | P10 "noisy ridge 1, y ~ x1 = ...", "noisy ridge 1, y ~ x1 + x2 = ..." |
| grouped (1085-1102) | (.25,.5) exact; interior; residual 1/10; scale 64 noise dominated, no blocks, same coefs | P11 "y ~ x + (1 | person) = (.25, .5) exactly", "status interior (4)", "variance components: person 17/80, residual 1/10", "scale 64: noise dominated (5), no components", "scale 64: same coefficients" |
| (1103-1106) | intercept + (1|person) = .25, projected size | P11 "y ~ 1 + (1 | person) = .25"; size DROPPED |
| (1107-1116) | dp_lm with factor + (1|person): refits interior, rank 0, one coef, ols no components, predict finite | P11 "calibrated rho 1e8: ..." (5 checks) |
| (1118-1144) | residual cross products 20, 4, 16, 16+4/9; slope 2; incompatible design errors; swapped columns | P11 "Σ(y - 2x)² from the release = 20", "y ~ z: slope 2", "y ~ z: residual cross product 4", "y ~ x: residual cross product 16", "y ~ x, ridge 2: ... 16 + 4/9", "column order does not change the fit ..."; error strings and schema identity DROPPED(mechanics) |
| (1145-1162) | weighted two responses: residuals per alpha; projected b residual | P11 "weighted two responses, ridge ..: H = solve(G + alpha P, cross) on the release", "ridge ..: b alone = second response of the joint fit" |
| offset (1166-1186) | offset view statistic; predict = Xb + o; residual; refit with P; indefinite P refused | P12 "offset + penalty matrix + weight = augmented least squares", "Σ w (y - o)² from the release", "prediction from the state: X b + o (fit_predict omits the offset: GAP-10)", "offset residual Σ w (y - pred)² from the release", "refit with the same penalty matrix: same state", "base y ~ x + z (weighted) = lm(weights=w)"; indefinite P: GAP-11 |
| (1187-1194) | dp_lm_contrast vs summary(lm): estimate, se, t interval, noise_se 0, mass public | GAP-12 |
| (1195-1206) | within rank 1 (2,0); between predicts group means; predict_change 2; predict(within) refused; panel draw identity | P12 "within: rank 1, (x, z) = (2, 0), no intercept", "between predicts the group means", "within: predicted change x 2 -> 1 at z 0 = 2", "pooled = lm"; refusal of predict on within: GAP-13; draw identity DROPPED |

## r_parity.R

| old function (lines) | assertion / property | new check label or DROPPED / GAP |
|---|---|---|
| weights (7-20) | draw length 15; w, v, unweighted = lm | P1 "weight w = lm(weights=w)", "weight v = ...", "unweighted = lm"; length DROPPED |
| (21-28) | duplicated/reordered: physical, refit, measurement identical; maps | P1 "reordered + duplicated equations: same released vector", "... same states", "duplicated equations: same privacy map (d=..)" |
| (29-33) | x ~ y = lm; projecting from short release fails | P1 "refit x ~ y = lm(x ~ y)", "refit x ~ y from a y ~ x release fails" |
| (34-62) | no-replan trace; refits wls/path/ridge from projection; draw identity, locked binding | P1 "refit y ~ x (weight w) = its fit in the joint release", "alpha path (0, 1, 1): first = WLS", "ridge 1 = solve(A + diag(0,1), b)", "repeated alpha gives the same state", "penalty matrix [[1]] = ridge 1", "refit of an equation absent from the narrow release fails alone"; trace/identity/locking DROPPED(mechanics) |
| (63-74) | tampered mass / NaN slot: w fails, others unchanged | DROPPED(mechanics: needs the old decoder's slot index) |
| (76-86) | zero weights: line, mean NULL; draw retained; projection works | P1 "zero weights: line and mean both fail", "zero weights: the release is kept and reads mass 0", "zero weights: the kept release refits ... without error, failing alone" |
| (88-96) | strict single fits: NULL with retention, error without | P1 "zero weights: a single strict equation reports failure, not an error" (2); retention/scale_source DROPPED |
| extreme (99-117) | physical (1,2); draw (1e-100,1e250): path NULL at 0, ridge 1 = 1e250, repeated equal; alpha 0 error; NaN -> NULLs; Inf -> error; grouped and not | P2 "y ~ 0 + x on one row releases (Σx², Σxy) = (1, 2)", "draw (1e-100, 1e250): ridge 1 slope is exactly 1e250", "... alpha 0 has no state", "... repeated alpha 1 gives the same state", "nonfinite statistic NaN/Inf: no state at any alpha" (changed: Inf gives no state, not an error) |
| ragged mixed (331-356) | length 61; names; coefs literal; blocks; rank 6; boundary; components literal; prediction literal; refits; within literal; panel stats 6; undeclared key | P13 "exact mixed fixed effects = lm(y ~ x + t)", "... = (207/142, 18/71, -39/71)", "terms x, t", "perturbed release: coefficients = Python literals (1e-8)", "... component rank 6, boundary (3)", "... (id11, ..., lag) near the Python literals (1e-3 ...)", "... prediction ... = 1.1620516427607817 (1e-8)", "refit y ~ t + (1 | site): residual component near 2.177897999455957 (1e-3)", "refit y ~ t: no variance components", "refit within: near (...) (1e-3)", "refit with an undeclared grouping key: refused". The perturbation `+ seq/8192` is layout dependent: coefficients reproduce to 0 but components/refits only to ~3e-4 (experiments/model.md, step 3); length and panel sizes DROPPED |
| (357-362) | projection of the mixed release | DROPPED(mechanics) |
| (363-373) | pooled_gain 8: physical*gains; gain 0 refused; same fit | GAP-14 |
| (374-389) | invalid_mass / extreme between-panel tampering | DROPPED(mechanics: slot indices) |
| (390-392) | private rho 1e30 = lm | P13 "calibrated rho 1e30: fixed effects = lm(y ~ x + t) (1e-8)", "... a positive scale" |
| site panels (409-424) | site-only draw length, names, within error; per split: 13 stats, site draw identical, names, refit identical, mixed = site state, pooled, within/between slopes, between person products | P14 "split k: equation names", "split k: refit = fit", "split k: the site model alone = within the joint model", "split k: mixed does not depend on the person split", "split k: pooled = mixed fixed effects = lm", "split k: within and between slopes (...)"; counts DROPPED(mechanics); between per-person products (18.5, 60.5, 200.5) / (14.5, 46.5, 152.5): GAP-7 (the slopes, which are functions of them, are checked) |
| (425-430) | summary: rss, condition 1, R², components | P14 "split k: mixed report residual cross product = RSS", "... condition number 1", "... R² = 1 - RSS/TSS", "site component reported" |
| (431-446) | projections, scale source, tampered component_rank, gram_noise_ratio | DROPPED(mechanics/tampering) |
| (447-458) | full = covered physical; intercept projections equal | P14 "split k: row order does not change any state"; projections DROPPED |
| (460-461) | calibrated(full) == calibrated(covered) | P14 "calibrated scale: random slopes alone = with pooled/within/between" |
| (462-469) | carrier tag; exact 2^53 string ids; slopes 1e-9 | P14 "calibrated rho 1e30: within/between slopes (1e-9)" (with small ids); string ids: GAP-15; carrier DROPPED |
| (471-532) | moment batch internals: membership, bad lanes/offsets, emitted draws, interleaved rows; within statistics (6.5, 26.5, 120.5) and between products (522-523) | P14 "split k: row order does not change any state"; the within/between statistic literals: GAP-7; rest DROPPED(mechanics) |
| (533-560) | fixed/free row layout: tails (7,21,21,73,273), (21,273), intercept 21/4 | P14 "(Σx, Σy, Σx², Σxy, Σy²) = (7, 21, 21, 73, 273) (fixed=..)", "refit y ~ 1 = 21/4 (fixed=..)" |
| temporal (567-577) | lag 6 refused; max length 1 refused; raw literal; wrong length / Inf draws fail | P15 "lag 6 with 6 slots: refused", "ar1 + gap + ar2: the 22 released statistics are the old literal ones (as a multiset)", "a draw of the wrong length: refused", "an infinite statistic: the equation reading it has no state"; max_length 1: GAP-16 |
| (578-592) | sample equations: reverse identical, refit, raw 49/14, window 34/12, lag; projection; rows+lag refused | P15 "reversed sample equations: same released statistics (multiset)", "raw-row mean 49/14", "window ... mean 34/12", "lag in the sample model = ar1", "refit = fit (sample equations)", "raw-row mean from the release ..."; rows + lag: GAP-16 |
| (593-599) | noisy: refit, scale .25, draw differs; maps | P15 "AR measurement map = plan then Gaussian (d=..)", "noisy refit = noisy fit", "noisy release keeps its scale" |
| (600-606) | AR literals; residual 179/15; contrast unavailable | P15 "ar1 = (32/15, -3/20)", "gap = (64/21, 25/28)", "ar2 = (17/4, -3/4, 5/4)"; residual of a lag model from the release: GAP-7; contrast: GAP-12 |
| (607-650) | reordered physical, maps; dup = ar1; slope from draws; projections, rows, draw identity; hidden/lag 3 fail; tail/nested | P15 "reordered/duplicated AR equations: same released statistics (multiset)", "... same privacy map", "duplicate equation: identical state", "y ~ lag(y,2) + lag(y,1) = ar2 with the slopes swapped", "ar2 is not in an ar1-only release: fails alone", "lag 3 is not in the release: fails alone", "gap from a gap+ar2 release = gap from the full release", "ar1 from a gap+ar2 release ...: fails alone"; slope-from-draw needs lag reads (GAP-7); rows/identity DROPPED |
| (651-668) | temporal predictions: missing, value, ambiguous; recursive; id handling | P15 "predict slot 2 with no row at slot 1: NA", "predict slot 1 from y(0) = 1: 32/15 - .15", "predict slot 4 with two rows at slot 3: NA", "history in another series does not count: NA"; reason strings DROPPED; recursive forecasts: GAP-17 |
| (670-686) | lagged 2SLS and first stage vs aligned reference | GAP-18 |
| (688-730) | lagged factor iv + weighted wls: iv = 2SLS, wls = lm.wfit, reorder, first stage, prediction | iv parts GAP-18; ported on the same data with least squares: P15 "windows need complete lags ...", "y ~ x*factor(lag(g,1)) + lag(d,1), calibrated rho 1e30 = aligned least squares (1e-10)", "weighted y ~ x + lag(z, 2) = lm.wfit on aligned rows (1e-10)", "refit = fit", "y ~ lag(z, 2) + x = wls reordered (1e-10)", "prediction with an unknown lagged label (as other = b) ..." |
| grouped factors (741-756) | refit identical; alpha refused; pooled predict = lm; within change = centered; unknown -> B | P16 "refit = fit", "pooled predictions = lm (1e-11)", "x * factor(g) * factor(h): term order ...", "within coefficients = centered least squares (1e-11)", "within predicted changes from row 1 = (X - X1) beta", "unknown g predicts as other = B"; alpha refusal DROPPED(changed: penalties compose with absorbed blocks) |
| (757-760) | reversed levels projection fails | GAP-2 |
| (762-775) | mixed (1|id)+(1|site): refit, predictions = lm, within; sub-view | P16 "mixed refit = fit", "mixed fixed-effect predictions = lm (1e-11)", "pooled predictions in the mixed release = lm", "within in the mixed release = centered least squares", "sub-model ... refits from the mixed release", "sub-model fixed effects = pooled least squares" |
| lagged covariance (777-811) | windows = aligned physical; fit = aligned fit (coefs, components); site > 0; no lag; offsets; prediction | P17 "windows = aligned rows: same released statistics (multiset)", "lagged fit = aligned fit: coefficients", "... variance components", "site component > 0", "no lag component: two parameters (site, residual)", "refit = fit", "predict slot 2 from x(1) = 3: b0 + 3 b1"; temporal_offsets DROPPED; 2^54 string site ids: GAP-15 (small ids used) |
| (812-822) | maps; private refit; projection; lag 2 fails | P17 "measurement map = plan then Gaussian (d=..)", "calibrated rho 1e20: refit = fit", "calibrated: y ~ lag(x, 1) refits", "calibrated: y ~ lag(x, 2) + (1 | site) is not in the release" |
| (824-848) | panel on windows: physical = aligned; mixed components; pooled; within/between = lm; refit; summary | P17 "panel model: mixed = the site model alone", "pooled = mixed fixed effects", "within on windows = lm on id-centered aligned rows", "between on windows = lm on aligned group means (row-weighted)", "calibrated panel: refit = fit"; summary/projection DROPPED |
| (850-851) | residual lag + panel refused ("not both") | DROPPED(by design: equations combine) |
| (852-876) | panel_formula: windows + raw-row panels in one draw; isolation with zero panel | P17 "combined: mixed on windows = the site model", "combined: raw-row panels = the raw-row model", "raw-row pooled = lm on all rows"; zero-panel isolation DROPPED(mechanics: draw surgery) |
| (878-901) | lagged factor = aligned manual factors: physical, components, coefficients, unseen prediction | P17 "lagged factor = aligned manual factors: variance components", "... coefficients as a set", "prediction with an unseen current label (other) and lagged b = manual"; physical identity DROPPED (different factor columns) |
| (902-910) | private lagged factor: refit, view | P17 "calibrated lagged factor: refit = fit", "calibrated: fixed-effect sub-model refits" |

## Gaps

1. **design_clip** (r_api 318-320, 491-535, 839-905, 1017-1023): the model has no design clip. Note: the Lean
   source in the working tree is being changed (`momentModelRowMap? d s.factors s.clips`), after the build
   these checks ran on.
2. **A release has no schema identity; column order depends on the equations.** `model_release(other_model,
   draw, scale)` with a model of the same draw length is read silently under the other model's layout. The
   old tests refused projections onto reversed levels, changed reference/other, renamed columns.
   Reproducer: `full <- dp_model(list(full="y ~ factor(g)*factor(h)"), ...)`, `enriched <- dp_model(list(full=...,
   h="y ~ factor(h)"), ...)` (same columns, P5 data); `release_fit(model_release(enriched, attr(exact(full, d2),
   "release")$draw, 0))$full` gives (3, -2, 0, -7/3, 0, 7/3) instead of (1, 2, 3, 5, 6, -4). Same for reordered
   equations whose statistics are a permutation.
3. **Factor coefficient names** are `g[7]` (indicator coordinate index), not the level (`factor(g)[B]`).
4. **fit_predict of a refit equation**: fit_predict uses the original model's formula for that name, so a
   `fit_refit` state (e.g. `y ~ factor(h)` from a saturated release) cannot be predicted ("rows do not match the table").
5. **Repeated terms are not merged**: `y1 + y2 ~ x1 + x2 + x2:x1 + x1` fits x1 twice (rank-deficient split
   0.141/0.141) where R/old gave the `x1 * x2` coefficients.
6. **`0 + factor(g)` drops the reference level** (R codes all levels without an intercept); the old
   `y ~ 0 + factor(g) + x:factor(g)` design had 3 + 3 columns, the new one 2 + 2.
7. **release_read reads pooled products of plain columns only**: no `lag(...)` products, no factor indicators,
   no per-key (absorb/between) products, and the host has no residual-cross-product helper. Not portable:
   AR(1) residual 179/15 (r_parity 605), slope from draws (641), between per-person products
   (18.5, 60.5, 200.5) / (14.5, 46.5, 152.5) (r_parity 424, 522), within statistics (6.5, 26.5, 120.5)
   (r_parity 523), solve of factor sub-Grams from summaries (r_api 454-466), factor Gram entries (923-925,
   1013-1014). Two P5 residual checks take indicator sums from the rows for this reason.
8. **Calibration forces the data first**: `model_fit(m, {forced <- TRUE; rows}, ROW, privacy_loss=loss_of(rho=0))`
   errors but sets `forced` (packing happens before the privacy check); old r_api 811-816 required `!forced`.
9. **A factor column as the weight is accepted** (reads the level index): `weight="g"` compiles and fits
   (old r_api 1003 refused).
10. **fit_predict omits the offset**: for `y ~ x + z + offset(o) - 1` it returns X b, not X b + o (old predict
    included o). The port adds `rows$o` itself.
11. **An indefinite penalty matrix is accepted**: `penalty=list(matrix=list(list(1,2),list(2,1)))` compiles and
    fits (old r_api 1186 refused).
12. **No contrast / sampling inference**: `dp_lm_contrast` (estimate, sampling SE, t interval, noise SE, mass
    kind) has no counterpart; `variances=TRUE` gives noise variances only.
13. **Predicting from a within (absorbed) state is not refused**: fit_predict returns b'x without intercept
    (old refused and offered predict_change).
14. **priority (old pooled_gain) has no effect in the built library**: with `priority=8` the plan output and
    map equal the plain plan's (probe on the P13 data); `priority=0` compiles and then fails at invoke
    ("FailedFunction: measure_invoke") instead of being refused. The working-tree source is adding
    `momentModelAllocation?` after this build.
15. **64-bit keys in R**: `.model_pack` applies `as.numeric` to key columns, so decimal-string keys at or
    beyond 2^53 (`"9007199254740993"`, `"18014398509481985"`) error ("use a decimal string ...") although
    `pack_signed_words` accepts strings. The port uses small integer ids.
16. **Window/sample combinations not refused**: a lag with `max_length=1` compiles (old refused);
    `rows=TRUE` with a lagged term fits `y ~ lag(y, 1)` on raw rows as (3.5, 0) (old refused `sample="rows"`
    with a lag).
17. **No recursive temporal forecast** (`recursive=TRUE`, r_parity 656-661), and fit_predict gives NA without a reason.
18. **Lagged arguments of iv()**: `iv(lag(d, 1), lag(z, 1) + lag(z, 2))` and `iv(d, lag(z, 1) + ...)` fail
    ("expected numeric columns a + b", a misleading message); a lagged response (`lag(d,1) ~ ...`) is refused,
    so neither the lagged 2SLS (r_parity 670-686, 702-730) nor its first stage is expressible.
19. **Loosened tolerances in P13 (ragged mixed model)**: the old test's `+ seq/8192` perturbation lands on
    different statistics in the new 64-column layout (old 61), so the variance components and the
    `y ~ t + (1 | site)` / within refits match the Python literals only to 1e-3 (old: 1e-8). The fixed-effect
    coefficients and the prediction 1.1620516427607817 still match at 1e-8 (difference 0).
20. **No public pre-noise vector or named bounds for calibration**: `invoke(model_plan(m), rows)` fails on keyed or
    factor tables ("expected numeric data frame columns in the declared field order"), and
    `binary_search_param` needs lane-encoded bounds. The port uses internals: `plan_out` (`.model_pack` +
    `.call("dyn_invoke")`) and `.model_bounds`.
