# tests/temporal_regression.py → h_temporal.py

Sections: `section_lagged_covariance` (old `check_lagged_covariance`, l.13-261), `section_temporal_ar` (old
`check_temporal_regression` l.264-536) and `section_temporal_designs` (l.538-705). 129 checks, all pass.

Conventions: the old `person`, `time`, `slots`, `max_units` and `max_rows_per_unit` become `keys={"id": "equality",
"slot": "index"}`, `series=(["id"], "slot")`, `invariants=[{"by": ["slot"], "key_range": [slots]}, {"by": ["id"],
"max_length": rows_per_unit}]` and `max_rows = max_units·rows_per_unit`. `contributions=d` becomes `[{"by": ["id"],
"num_groups": d, "per_group": rows_per_unit, "exclusive": True}]`. `per_group` must be given; the `max_length`
invariant does not supply it (see the notes). The old `transformation(rows)` is `model.plan()(model._pack(rows))`. The
old `fit_from_moments`/`project_moments` become `Release.fit` / `Fit.refit`, and `predict_temporal` becomes
`Fit.predict` on one table of history plus target rows. "DROPPED(old API)" means old-stack mechanics with no
counterpart: dataclass fields, `patch` interception of `_call`/host methods, `noise.shares_draw`/`scale_source`,
Context/compositor/sklearn plumbing, `_fit_space`/`_fit_plan`, packed-batch spaces, `compile_moment_views`, and kind
or status strings.

| old function (lines) | assertion / property | new check label or DROPPED(reason) or GAP |
|---|---|---|
| lagged_cov (14) | pandas import | DROPPED(no pandas; frames are lists of dicts) |
| lagged_cov (41-47) | `residual_covariance='lag_one'` with a complete-window fit is refused ("not both") | GAP 1: "GAP l.41: residual_lag with a lag term compiles and yields a rank-0 state" |
| lagged_cov (53) | raw draw == reference on the aligned rows | "windowed draw == draw of the reference on aligned rows (l.53)" |
| lagged_cov (53) | != reference on the wrong (lag-row) site keys | "windowed draw != reference on lag-row site keys (l.53)"; "wrong-key reference has other variance components (l.53)" |
| lagged_cov (56-57) | measurement map == transformation >> Gaussian, d=0,1,2 | "measurement map = plan then Gaussian, {d} persons (l.56-57)" |
| lagged_cov (58,67,68) | state coef/intercept/variance components == reference | "windowed fit == aligned reference fit: fixed effects, components, status (l.58,67-68)" |
| lagged_cov (61) | fresh fit == fit_from_moments(retained) | "a fit is the refit of its own release (l.61,76)" |
| lagged_cov (62-64) | host Gaussian not used; moments_only statistics == retained == raw | DROPPED(old API: patch, moment-only measurement; the new release *is* the draw) |
| lagged_cov (65-66) | noise equality, scale_source, not shares_draw | DROPPED(old API: noise objects) |
| lagged_cov (69) | site block variance > 0 | "site variance component > 0 (l.69)" |
| lagged_cov (70) | lag_one component is None | "two components (site, residual): no lag-one component (l.70)" |
| lagged_cov (71) | temporal_offsets == (0,1), feature_names == ('lag(x, 1)',) | "feature name lag(x, 1) (l.71)" (offsets field: DROPPED(old API); the lag is in the term name) |
| lagged_cov (72) | predict_temporal from x=3 at slot 1 == intercept + 3·coef | "predict at slot 2 from x=3 at slot 1 = intercept + 3·b (l.72)" |
| lagged_cov (73-76) | sklearn fit on a frame; state not None; refit() == state | "a fit is the refit of its own release (l.61,76)" (frame/sklearn: DROPPED(no pandas, old API)) |
| lagged_cov (77-86) | Context compositor: no loss before; check passes; one loss after release | DROPPED(old API: Context) |
| lagged_cov (87-88) | project shares the draw | DROPPED(old API: projection objects; a refit reads the same `Release`) |
| lagged_cov (89) | refit 'y ~ lag(x, 1)' == fit of its projection | "refit y ~ lag(x, 1) = OLS on aligned rows (l.89)" (numpy reference instead) |
| lagged_cov (90) | refit of the model formula == state | "refit of the model's own formula = its state (l.90)" |
| lagged_cov (91-98) | refit at lag 2 is refused | "refit at another lag (another window) fails alone (l.91)" |
| lagged_cov (92) | the full plan cannot fit from a narrower projection | DROPPED(old API: projections); the same property in the new API is the l.695 and l.463/476/477 checks |
| lagged_cov (99) | one loss charged | DROPPED(old API: Context) |
| lagged_cov (104-107) | panel clone with pooled/within/between | the `panel` model: cov + `pooled` + `absorb(id)` + `between(id)` on the windows |
| lagged_cov (108-109) | panel draw == aligned panel draw | "panel windowed draw == panel draw on aligned rows (l.108-109)" |
| lagged_cov (110) | panel maps equal, d=0,1,2 | "panel maps equal the aligned panel's maps, d = 0,1,2 (l.110)" (needs equal `max_rows` = 96; with 80 for the reference the maps differ by ~1e-15 relative, from the table-size allowance) |
| lagged_cov (111-112) | states == fit_from_moments(draw) | "panel fit is the refit of its release (l.112)" |
| lagged_cov (113) | covariance fit unchanged in the panel model | "covariance fit unchanged inside the panel model (l.113)" |
| lagged_cov (114) | pooled coef == covariance fixed coef | "pooled slope = the covariance fit's fixed effects (l.114)" |
| lagged_cov (115-121) | within slope == numpy person-centered, 1e-13 | "windowed within slope = person-centered numpy (l.121, 1e-13)" |
| lagged_cov (122) | between (intercept, slope) == numpy on size-weighted means, 1e-13 | "windowed between = size-weighted person means numpy (l.122, 1e-13)" |
| lagged_cov (123-124) | predict_change 3 vs 1 == 2·coef | "within predictions differ by 2·b between lag x = 3 and 1 (l.123)" |
| lagged_cov (125) | panel moments share the draw | DROPPED(old API: noise objects) |
| lagged_cov (126-128) | compositor panel release; refit(panel=...) == refit()['within'] | "panel fit is the refit of its release (l.112)" (Context: DROPPED(old API)) |
| lagged_cov (129-130) | narrow projection shares the draw | DROPPED(old API) |
| lagged_cov (131-136) | the covariance-only projection cannot reopen panel statistics | "refit of an absorbed panel not in the release fails alone (l.131-136)" |
| lagged_cov (137) | one loss | DROPPED(old API: Context) |
| lagged_cov (139-150) | `panel_formula='y ~ x'` planned without the `moment_views` schema lookup | DROPPED(old API: patch of `_call`); the raw-row panels are `{"rows": True}` equations in the `combo` model |
| lagged_cov (151-159) | the native panel refit takes exactly one zero penalty | DROPPED(old API: panel refit penalty tuple) |
| lagged_cov (160-161) | combo states == (state, *raw panel states) == fit_from_moments | "combined model: covariance fit unchanged (l.161)"; "combined model: raw panels = a separate raw-row model (l.161)"; "combined fit is the refit of its release (l.161,189)"; plus "raw within slope = person-centered numpy on raw rows" and "raw panels differ from the windowed panels (different samples)" |
| lagged_cov (162-163) | combo draw == raw ++ raw_panel draw (concatenation) | DROPPED(layout: the new compiler shares equal requests and orders coordinates itself; the map and fit checks cover it) |
| lagged_cov (164) | combo == logical `_fit_plan` | DROPPED(old API: packed vs logical plans) |
| lagged_cov (165-172) | direct-sum map: radius² ≥ q and (radius − ulp)² ≤ q, d=0,1,2 | "combined map² ≥ sum of block maps², d={d} (l.170)"; "combined map is the 2-norm of the block maps up to allowances, d={d} (l.171-172)" (relative 1e-12 for d ≥ 1; at d=0 the map is nonzero but < 1e-9, from allowances only) |
| lagged_cov (173-174) | combo measurement map == plan >> Gaussian | "combined measurement map = plan then Gaussian, d={d} (l.174)" |
| lagged_cov (175-178) | panel moments of combo == raw panel's, share the draw | DROPPED(old API: panel_moments / noise objects); the states are compared at l.161 |
| lagged_cov (179-180) | zeroed covariance block → invalid_mass only for the covariance fit; panels unchanged | DROPPED(layout: coordinates are not per equation, so the block cannot be zeroed by slicing). Failure isolation is checked by "zero weights: WLS has no state, the unweighted sibling is unchanged (l.607)" and "a nonfinite coordinate fails only the equations reading it" |
| lagged_cov (184-188) | zeroed panel block → covariance unchanged, panels == raw-panel zero-mass fits | DROPPED(same layout reason) |
| lagged_cov (189) | combo fit_from_moments == combo result | "combined fit is the refit of its release (l.161,189)" |
| lagged_cov (190-201) | compositor combo; refit within; projection cannot reopen panels; budget exhausted | DROPPED(old API: Context/projection); non-reopening is "refit of an absorbed panel not in the release fails alone (l.131-136)" |
| lagged_cov (206-211) | factor model, logical plan | `factor_model` (`factor(lag(g,1))`, `factors={"g": ...}`) |
| lagged_cov (228) | factor draw == logical == ordinary on manual rows | DROPPED(the logical half: old API) and the draw equality: the fit comparisons below stand in (the two models have different columns, so their draws are not comparable coordinate by coordinate) |
| lagged_cov (229-230) | maps equal | DROPPED(different tables: the ordinary model has two factor columns) |
| lagged_cov (234) | intercept and variance components == ordinary | "factor-lag mixed fit: intercept and components = ordinary fit on aligned rows (l.234)" |
| lagged_cov (235) | sorted coefficients == ordinary, 1e-13 | "factor-lag mixed fit: coefficients = ordinary fit, as sets (l.235, 1e-13)" |
| lagged_cov (236-237) | predict_temporal (g unseen, lag g=b, x=3) == ordinary predict, 1e-13 | "factor-lag predict (g unseen → other, lag g = b, lag x = 3) = ordinary predict (l.236-237, 1e-13)" |
| lagged_cov (238-244) | native panel within: states[0] == actual, states[1] not None, == fit_from_moments, shares draw | "factor-lag within fit = ordinary within fit on aligned rows (l.242)" (stronger); "factor model is the refit of its release (l.243,257)"; shares_draw: DROPPED(old API) |
| lagged_cov (245-251) | panel_formula 'y ~ x * factor(g)' on raw rows == separate raw model | "raw-row factor panel beside the windowed fits = a separate raw-row model (l.251)" |
| lagged_cov (252-253) | == logical `_fit_plan` | DROPPED(old API) |
| lagged_cov (254-257) | sklearn fit on a frame; refit(formula) == state | "factor model is the refit of its release (l.243,257)" (frame: DROPPED(no pandas)) |
| lagged_cov (258-261) | fixed-only projection shares the draw; refit == projection fit | "fixed-only refit from the factor release = ordinary OLS on aligned rows (l.258-261, 1e-12)"; shares_draw: DROPPED(old API) |
| temporal (278-284) | lag(y,6) with 6 slots refused | "no eligible support: lag(y,6) with 6 slots does not compile (l.278, 479)" |
| temporal (278-284) | ar1 with max_rows_per_unit=1 refused | GAP 2: "GAP l.478: ar1 with at most one row per person compiles" |
| temporal (285-289) | model, plan, release | setup |
| temporal (290) | wrong-length release refused | "a release of the wrong length raises (l.290)" |
| temporal (291) | inf in the release refused | behaviour change: "a nonfinite coordinate fails only the equations reading it (l.291: old rejected the release)" |
| temporal (292) | raw == literal 22 values | "draw: the old 22 statistics, as a multiset (l.292)"; "draw: the ar1 window block [6,11,33,16,12,64] is one run (l.292)"; "ar1 window mass 6, ar2 window mass 3, Σy = 11, Σy² = 33 on the ar1 window (l.292,356-357)" (exact order: DROPPED(layout)) |
| temporal (293) | reversed rows + empty unit → same draw | "draw invariant to unit order and row order (l.293)" (an empty unit is not representable in a flat table; the person ids are permuted instead) |
| temporal (294-295) | 10^7 slots → same draw | "draw unchanged with a 10^7-slot range (l.294-295)" |
| temporal (296) | without the first unit, the first coordinate is 4 | "without the first person, ar1 window mass 4 (l.296)" |
| temporal (297) | empty → zeros | "empty table: all-zero draw (l.297)" |
| temporal (301-307) | window/lag/raw model; draw == logical plan | sample model built; logical plan: DROPPED(old API) |
| temporal (308-309) | reversed equation order → same draw | "reversed equation order: same draw (l.309)" |
| temporal (310-311) | fitted == fit_from_moments | "fresh fit = refit of its own release (l.311,329,337,349)" |
| temporal (312) | reverse fits the release in reversed order | "reversed model fits the same draw to the same states (l.312)" |
| temporal (313) | intercepts 34/12, 32/15, 49/14 | "window mean 34/12, AR(1) intercept 32/15, raw mean 49/14 (l.313)" |
| temporal (316-317) | raw projection shares the draw | DROPPED(old API) |
| temporal (318) | raw plan fit of the projection == fitted[2] | "raw-sample refit from the shared draw = its own fit (l.318)" |
| temporal (319) | window plan cannot read the raw view | "window mean cannot be refit from a raw-sample release (l.319)" |
| temporal (320) | raw plan cannot read the window view | "raw mean cannot be refit from a window release (l.320)" |
| temporal (321) | a lag with sample='rows' refused | GAP 1: "GAP l.321: a lag term with rows=True compiles and yields a rank-0 state" |
| temporal (322-326) | make_measurement and make_moment_measurement maps == Gaussian, d=0..2 | "sample model: measurement map = plan then Gaussian, d={d} (l.322-326)" (one measurement in the new API) |
| temporal (328-329) | make_measurement(0) == fit_from_moments | "fresh fit = refit of its own release (l.311,329,337,349)" |
| temporal (334-336) | native fresh fit without a host refit (patch) | DROPPED(old API: patch) |
| temporal (337) | direct == fit_from_moments(retained) | "noisy fit = refit of the same draw (l.337)" |
| temporal (338-339) | no cached fit handle | DROPPED(old API) |
| temporal (340) | noise scale; draw != raw | "noisy draw differs from the exact draw, scale recorded (l.340)" |
| temporal (341-343) | noisy measurement map == moment-only map | "measurement map = plan then Gaussian, d={d} (l.342-343)" |
| temporal (344-348) | moment-only measurement: statistics, draw, noise equality, scale_source | DROPPED(old API: moment-only measurement, noise objects) |
| temporal (349) | fit of the measured moments == states | "fresh fit = refit of its own release (l.311,329,337,349)" |
| temporal (350-352) | AR literals (32/15,−3/20), (64/21,25/28), (17/4,−3/4,5/4), 1e-14 | "{name} coefficients {expected} (l.350-352, 1e-14)" ×3 |
| temporal (353) | temporal_offsets (0,1), (0,2), (0,1,2) | "lag offsets as term names (l.353)" |
| temporal (354) | the empty release has invalid_mass | GAP 3: "GAP l.354: a zero-mass release yields ok rank-0 states with intercept 0" |
| temporal (356-365) | complete views over the grams; low(rows) == raw; maps equal | DROPPED(old API: compile_moment_views). Gram entries: GAP 4, partly covered by "ar1 window mass 6, ...(l.292,356-357)" |
| temporal (367-411) | packed batch spaces with an unused discrete lane: same maps, same bits, rejects slot 6 | DROPPED(old API: packed carrier; the new table is always packed). The semantic part is "an unused extra column leaves the draw and the maps unchanged (l.367-426, extra lane)" |
| temporal (412-426) | vector fields with a zero-width field: component addressing [6, 24] | DROPPED(old carrier: vector widths; new columns are scalar). Same extra-lane check |
| temporal (428) | packed plan fit == states | DROPPED(old API) |
| temporal (429) | packed plan refuses the sparse plan's release | DROPPED(old API); a wrong-model release is covered by l.463/476/477 |
| temporal (430-431) | packed views exact == views exact | DROPPED(old API) |
| temporal (432-433) | each view == its gram entries | GAP 4 (lagged products are not addressable by `Release.read`) |
| temporal (434-436) | adjoint identity in exact arithmetic | DROPPED(old API: view adjoints) |
| temporal (437-440) | AR(1) slope on the AR(2) window == −3/14 | GAP 5 (no window option independent of the terms) |
| temporal (442-444) | dup/rev/gap/ar1 model: same draw | "duplicate and reordered equations: same draw (l.444)"; "rev = ar2 with its two coefficients swapped (l.442)" |
| temporal (445) | same maps | "duplicate and reordered equations: same maps (l.445)" |
| temporal (446-450) | packed and logical fits of the perturbed release agree | DROPPED(old API: packed vs logical) |
| temporal (451-452) | reversed_states[0] == reversed_states[3] | "dup = ar1 on a perturbed draw (l.452)" |
| temporal (454-456) | the ar1 projection is perturbed[:6]; noise view size and scale | "the ar1 block occurs once in the 3-equation draw"; "ar1 refit from the perturbed 3-equation draw = ar1 fit from its own six coordinates (l.461)" (noise view: DROPPED(old API)) |
| temporal (459-461) | refit without host projection; == fit of the full release | "ar1 refit from the perturbed 3-equation draw = ar1 fit from its own six coordinates (l.461)" (patch: DROPPED) |
| temporal (462) | slope == closed form, 1e-14 | "ar1 refit slope = closed form (nΣxy−ΣxΣy)/(nΣx²−(Σx)²) of the perturbed statistics (l.462, 1e-14)" |
| temporal (463) | ar2 cannot fit from the ar1 projection | "ar2 cannot be refit from an ar1-only release (l.463)" |
| temporal (467-469) | tail projection == perturbed[6:] | DROPPED(layout/projection objects) |
| temporal (470-474) | nested and direct gap projections agree (statistics, rows) | DROPPED(old API: projections) |
| temporal (475) | gap fit from the tail == from the full release | "gap refit from a gap+ar2 release = gap fit from the full release (l.475)" (at scale 0: draws of different models are not perturbed together) |
| temporal (476) | ar1 cannot fit from the tail | "ar1 cannot be refit from a gap+ar2 release (l.476)" |
| temporal (477) | ar1 cannot fit from an ar2-only release | "ar1 cannot be refit from an ar2-only release (l.477)" |
| temporal (478) | max_rows_per_unit=1 refused | GAP 2 (same check as l.278) |
| temporal (479) | lag(y, 6) refused | "no eligible support: lag(y,6) with 6 slots does not compile (l.278, 479)" |
| temporal (480) | lag(y, 1.0) refused | "a non-integer lag is a formula error (l.480)" |
| temporal (481) | 'y ~ y + lag(y, 1)' refused | GAP 6: "GAP l.481: y ~ y + lag(y, 1) compiles and fits y on itself" |
| temporal (482-484) | explicit intercept=/responses=/terms= with a formula refused | DROPPED(old API keyword arguments) |
| temporal (485-486) | ar1 − 1: intercept 0 | "ar1 - 1: intercept 0 (l.485-486)" |
| temporal (488-490) | reasons: missing y at slot 1, value, ambiguous at slot 3 | "predict: missing slot 1 → NaN (l.490)"; "predict: slot 1 from y=1 at slot 0 = 32/15 − 3/20 (l.490)"; "predict: ambiguous history at slot 3 → NaN (l.490)" (reason strings: DROPPED; NaN marks an incomplete window) |
| temporal (492) | same id → same prediction | "predict: same id history gives the same value (l.492)" |
| temporal (493) | another id's history refused | behaviour change: "predict: history of another id does not apply → NaN (l.493; old raised)" |
| temporal (494) | recursive with mixed ids refused | GAP 7 (no recursive option) |
| temporal (495) | id None refused | DROPPED(host typing: keys are packed as integers, so None raises TypeError in `_pack`) |
| temporal (496-497) | recursive two-step values | "two-step forecast by feeding back the one-step prediction (l.497)" (by host composition; GAP 7) |
| temporal (498-499) | recursive: missing y at slot 2 | GAP 7 |
| temporal (500) | plain predict on a temporal state refused | behaviour change: "predict without history → NaN (l.500; old raised)" |
| temporal (501) | `_inference_args` refused | DROPPED(old API) |
| temporal (503-509) | scale = map(1) rounded up passes ρ=1/2; nextafter down fails (plan and packed plan) | "scale = Δ (rounded up) passes zCDP ρ = 1/2 (l.508)"; "the next smaller float fails (l.509)" (packed plan: DROPPED) |
| temporal (510-514) | compositor release; refit() == state without replanning | "a calibrated release refits to itself (l.514)" (Context/patch: DROPPED) |
| temporal (522-527) | logical-only refit of ar1; projection shares the draw; lag 3 refused | "calibrated release refits ar1; lag 3 is not in it (l.523-527)" (patch/shares_draw: DROPPED) |
| temporal (528-529) | predict_temporal with mismatched ids refused | behaviour change, see l.493 |
| temporal (530) | budget exhausted | DROPPED(old API: Context) |
| temporal (531-536) | sample-model compositor release; refit() == state; raw projection shares the draw; budget | "raw-sample refit from the shared draw = its own fit (l.318)" covers the refit; the rest: DROPPED(old API) |
| temporal (559-562) | lagged IV fit; make_measurement == fit | GAP 8: "GAP l.559: iv(lag(d,1), lag(z,1) + lag(z,2)) does not parse" |
| temporal (563-565) | first stage; `_fit_from_path` | GAP 8 / GAP 9 (first stage); path: DROPPED(old API) |
| temporal (566-570) | 2SLS == numpy, 1e-12 | GAP 8 |
| temporal (571-573) | first stage == numpy; response/feature names | GAP 8, GAP 9 |
| temporal (576-583) | named iv + wls, refit without layout calls == states | "WLS fit is the refit of its release (l.582-583)" (IV sibling: GAP 8; it is replaced by an unweighted sibling, "unweighted sibling = numpy OLS on the same windows (1e-12)") |
| temporal (584) | iv == numpy | GAP 8 |
| temporal (585-586) | the WLS sample is larger than the IV window | "WLS sample needs only the lag-two slot (l.586)" |
| temporal (587-590) | WLS == numpy, 1e-12 | "WLS on the lag-two windows = numpy (l.590, 1e-12)" |
| temporal (594-596) | reordered projection shares the draw | DROPPED(old API) |
| temporal (597-600) | reordered fit == permuted WLS, from both the projection and the full release | "reordered WLS refit = permuted coefficients (l.594-600, 1e-12)" |
| temporal (601) | iv cannot fit from the WLS projection | GAP 8 |
| temporal (605-607) | zero weights → (iv_fit, None) | "zero weights: WLS has no state, the unweighted sibling is unchanged (l.607)" |
| temporal (608-609) | same from the release and its projection | "zero weights: refit of the same draw agrees (l.608-609)" |
| temporal (611-616) | ingested release; one native path call; path == (wls, alpha=1 refit, path[1]) | "weighted ridge(1) refit = numpy centered weighted ridge (l.614-616, 1e-12)" (ingest/path call count: DROPPED(old API)) |
| temporal (617) | refit at lag 3 refused | "a refit at lag 3 (another window) fails alone (l.617)" |
| temporal (619-635) | factor IV; constant g → IV unavailable, WLS unchanged | "constant g: WLS sibling unchanged (l.634-635)" (the IV half: GAP 8) |
| temporal (636-643) | factor IV == numpy | GAP 8. Ported without the instrument: "factor(lag(g,1)) on the lag-1/2 windows = numpy OLS (l.643, 1e-12)" |
| temporal (642) | factor IV feature names | "factor-lag term names cover x, the lagged indicator and their product (l.642)" (exact strings differ: the new names are `lag(g[k], 1)`) |
| temporal (644) | factor WLS == numpy | "WLS sibling unchanged by the factor equation (l.644)" |
| temporal (646) | fit_from_moments == states | "factor model is the refit of its release (l.646)" |
| temporal (647, 654-656) | first stage of the factor IV | GAP 8, GAP 9 |
| temporal (648-652) | WLS target projection shares the draw; fit == factor_wls | "WLS refit from the factor release = its fit (l.650-652)" |
| temporal (653) | the factor plan cannot fit from the WLS projection | DROPPED(projection object); see l.695 |
| temporal (657-658) | factor IV predict (g unknown → other) | "factor-lag predict: g unknown → other b at slot 1 (l.657-658, 1e-12)" (on the OLS port) |
| temporal (659-662) | legacy == packed bits and maps | DROPPED(old API) |
| temporal (664-668) | VAR with a penalty matrix | `var` model, `penalty={"matrix": ...}` |
| temporal (669-673) | packed VAR: same bits, same fit | DROPPED(old API) |
| temporal (674-677) | smaller projection fit == full release fit | "smaller design from the VAR release = its own fit (l.677)" |
| temporal (680-683) | nested restriction: fewer statistics; shares the draw | DROPPED(old API: projections) |
| temporal (684-686) | restricted fit equal from the nested view, the visible view and the full release | "restricted refit: same from the smaller and the full release (l.685)" |
| temporal (687-691) | restricted == numpy WLS, intercept 0 | "restricted no-intercept refit = numpy WLS (l.689-691, 1e-12)" |
| temporal (692) | restricted feature names | "restricted term names (l.692)"; "VAR term names (l.692)" |
| temporal (695) | VAR cannot fit from the smaller view | "the VAR cannot be refit from the smaller release (l.695)" |
| temporal (696-701) | VAR both responses == numpy penalized solve, 1e-12 | "VAR with a penalty matrix: both responses = numpy (l.701, 1e-12)" |
| temporal (702-703) | temporal_diagnostics[1] == weighted residual cross products | GAP 10 |
| temporal (704-705) | predict_temporal value == [1, .25·(−.45), .7, .25] @ expected | "VAR predict (first response) from u at slot 0 and y at slot 1 (l.704-705, 1e-12)" (the second response: GAP 11) |

## Gaps

1. **A lag term without windows silently degenerates** (l.41-47, l.321). With `residual_lag=True` (which clears the window `series`, MomentFormula.lean `parseMomentEquation?`) or `rows=True`, a `lag(...)` term has no support on raw rows. The model compiles and returns `ok` with rank 0 and coefficient 0 (mixed status 0). The old stack refused both. Needed: refuse lag terms when the sample is not windows, or give `residual_lag` its own windowed fixed-effects sample. Reproducer: `Model({"m": "y ~ lag(x,1) + (1 | site)"}, ..., series=(["id"],"slot"), residual_lag=True)` → `state.coefficients == [[0]]`, `rank == 0`. The same happens with `("y ~ lag(y,1)", {"rows": True})`.
2. **No refusal of empty window support** (l.278-284, 478). With the `{"by": ["id"], "max_length": 1}` invariant, `y ~ lag(y,1)` compiles although no window can exist. The old binder refused it. `lag(y,6)` with `key_range [6]` is refused, so only the row-count case is missing.
3. **No invalid-mass status for linear fits** (l.354). A zero-mass release gives `ok` states with rank 0, intercept 0 and coefficient 0. The old fit reported `invalid_mass`. Needed: an error or status when the released mass is ≤ 0.
4. **`Release.read` cannot address lagged products** (l.356-357, 432-433). `ffiReadRelease` resolves `product` names with `numeric? (.name n)` only, so `lag(y,1)` products (Σ lag, Σ lag², Σ lag·y) cannot be read. Plain products on the window sample work (mass, Σy, Σy²).
5. **No window independent of the terms** (l.437-440). The AR(1) slope on the AR(2) window (−3/14) needs an equation whose sample is the windows over lags {1,2} while its terms use only lag 1. The sample is always the complete windows over the lags the terms use.
6. **Response as its own predictor accepted** (l.481). `y ~ y + lag(y, 1)` compiles and fits coefficient 1 on `y`. The old stack refused it. The parser documents that it never refuses combinations, so this may be by design. Recorded.
7. **No recursive multi-step prediction** (l.494, 496-499). `Fit.predict` reads lags only from given rows. The two-step forecast is reproduced by feeding the one-step prediction back as history (host composition). There is no native `recursive` option and no "missing y at slot k" reason (NaN only).
8. **Lagged instruments and endogenous columns do not parse** (l.559-573, 576-584, 601, 619-662). `iv(lag(d,1), lag(z,1) + lag(z,2))` gives "expected numeric columns a + b": `numerics?` in MomentFormula.lean accepts bare names only. Needed: `numeric?` (lags) inside `iv(...)`. This blocks the lagged 2SLS, the factor IV, and their predictions against numpy. The factor-at-a-lag part is ported as OLS.
9. **No first-stage output** (l.563-565, 571-573, 647, 654-656). There is no option or field for the IV first-stage regression (`first_stage=True`, `response_names_ == ('lag(d, 1)',)`).
10. **No residual diagnostics for non-mixed fits** (l.702-703). The linear-fit JSON (`momentFitEquation`, `.linear`, no random block) has no `diagnostics`; only mixed fits report the residual cross product. Needed: the weighted residual cross-product matrix (and R²) for linear fits, as for mixed ones.
11. **`Fit.predict` returns only the first response** (l.704-705). `predict` sends `coefficients[0]` only, so a two-response (VAR) state cannot predict its second response.

## Other findings (not in the old test, found while porting)

- **Penalty matrix dimension unchecked (wrong result).** An oversized matrix, for example 3×3 on a 2-term equation, triggers Lean panics (`index out of bounds` in `fitQuadraticSolve?`, printed to stderr) and silently uses the top-left block. An undersized 1×1 matrix gives another, unexplained state. Reproducer: `rows=[{"x":i,"z":(i*i)%3,"y":(7*i)%5} for i in range(6)]` with `Model({"a":"y ~ x + z"}, columns={"x":6.,"z":3.,"y":5.}, max_rows=6, penalty={"matrix": [[2,0,0],[0,3,0],[0,0,1]]})`. It gives the same coefficients as `[[2,0],[0,3]]`, with 12 panics. `[[2]]` gives (−0.0765, 0.7459).
- **A refit inherits the releasing model's options.** `Release.fit` merges `self.options` into every refit equation (`_specification`). Refitting a smaller design from a model with a model-level `penalty={"matrix": 3×3}` applies that 3×3 matrix (the panic above) unless the refit passes `{"penalty": None}`. The port passes `{"penalty": None}` explicitly.
- **`per_group` is not derived from a `max_length` invariant.** `[{"by":["id"],"num_groups":1,"exclusive":True}]` fails `map` (`dyn_map failed`) even with `{"by":["id"],"max_length":6}` declared, so `per_group` must be repeated in the bounds.
- **Behaviour changes, accepted:** a nonfinite release coordinate fails only the equations that read it (the old stack rejected the release, l.291). Prediction with another series' history, or with no history, gives NaN instead of raising (l.493, 500, 528-529).
