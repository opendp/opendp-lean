# Map: tests/python_api.py 4199-5485 → f_mixed.py

Sections in f_mixed.py: D `section_covariance_reference`, E `section_mixed_covariance`, F `section_panel_union`,
G `section_person_products`, H `section_packed_rows`, I `section_joint_second_moments`. 208 checks, all pass.

Most of this range drives the old low-level request/view layer: `dp.grouped_moments_domain`, `dp.t.make_moments`,
`_compile_moment_views` with raw `grouped`/`selected`/`contractions`/`reduce`/`lag_reduce`/`covariance` requests,
`MomentView.exact/adjoint/rounding_error_bounds/ideal_covariance`, and packed-word helpers. All of these sit on carriers
the design deletes. `Model` has no raw requests, and `Release.read` only reaches pooled products, so these assertions
are DROPPED with a reason. Where the same estimand can be reached through a model fit, it is ported.

"DROPPED(view)" means the old assertion checked the request/view layer: coordinate counts, physical layout, view
rows and adjoints, aliasing of views, per-request maps, or FFI rejection of hand-built requests. The new compiler
picks its own coordinates, and no such host objects exist.

| old function (lines) | assertion / property | new check label or DROPPED(reason) or GAP |
|---|---|---|
| grouped_oracle + loop (4199-4316) | domain membership; `full`/`contracted`/`weighted` input domains equal | DROPPED(view: grouped carrier deleted) |
| (4231-4234) | grouped products Σ_g(Σx_i a)(Σx_j a)/n_g, contractions, selections on 7 datasets | DROPPED(view: no raw grouped request. The per-key normalized products are reached only through fits. G checks within/between and E checks the random-block D/T through fitted components) |
| (4243-4268) | joint vs encoded sizes, reordered consumers, view aliasing, `encoded.map(1) < joint.map(1)` | DROPPED(view) |
| (4271-4284) | generic vs grouped syntax, interleaved order, `compressed` size 3, C ≤ radius < C+1e-3 | DROPPED(view: per-request radii of hand-built requests) |
| (4287-4299) | unit-local grouping values, size 3, radius 3; C ≤ contracted ≤ full < C+1e-3; weighted ≈ C√2 | DROPPED(view: per-request radii) |
| (4300-4316) | zero-scale request, zero view; invalid requests rejected | DROPPED(view) |
| shared inner bucket (4321-4327) | full([pos]*3)=9, with negative unit 3, `full.map(1) >= 6 > 3` | G "shared site bucket: insertion moves the plan, within its map" and "removing person k stays within the map" (map soundness on a shared key, (1\|site) model). Literal 9/3 values: DROPPED(view) |
| three keys (4329-4344) | reduce on key 2 = 5/3+6/4, 7, 7; optimized = tx, same maps | DROPPED(view) |
| singleton groupings (4346-4363) | singleton outer/inner Grams, size 3, radius 3 | DROPPED(view) |
| alias requests (4365-4383) | count / Σx² aliases share one coordinate, maps equal | DROPPED(view). Count read: G "raw count and Σ x0²" |
| person domain (4385-4418) | 16 coordinates, combined maps, map(2)-map(1) linear, membership of absent/out-of-range time, invalid time declarations | DROPPED(view/carrier: grouped calendar domain deleted; slot range is the table invariant `key_range`) |
| person_reference (4420-4456) | literal dict for `people`; site effects 1 and 27/2 | G "person_reference literals", "site effects of person 0 alone = 1", "... person 1 alone = 27/2" |
| (4458-4466) | each view's exact/decoded values = reference on 5 datasets | G "raw count and Σ x0²" (4 datasets, via `read`), "unique-slot within slope", "unique-slot between", "unique-slot pooled" (unique-occupancy semantics through absorb/between fits), "AR(1) on unique-slot windows" (lag on unique slots). Effects/lag/within/between *as raw vectors*: DROPPED(view: not readable) |
| (4468-4481) | direct = person_reference values; wrong lag axis rejected; invalid decoder index rejected | DROPPED(view / host patching) |
| (4483-4493) | combined map² = Σ part maps² | DROPPED(view: per-consumer partial plans) |
| (4495-4513) | adjoint transpose of lag/reverse; calibrated `private.check`; view answers alias each other; total = within + between | DROPPED(view). Calibration tightness: E/F "calibrated scale passes", "... is tight" |
| covariance setup (4515-4578) | layouts differ only at d46,d64 with 8/5, 4/5, 8, 4 | D "layouts differ only at D[site][lag]...", "D[site][lag] 8/5 vs 4/5, D[lag][site] 8 vs 4" |
| check_mixed_covariance (4597-4598) | plan size and maps = low-level covariance encoder | DROPPED(view) |
| (4599-4611) | calibrated scale passes; nextafter fails, for plan and moment measurement; measured scale/size | E "{tag}: calibrated scale passes", "{tag}: calibrated scale is tight", "{tag}: measurement map = plan then Gaussian" |
| (4613-4622) | released T/D view = covariance_reference by position, 4 datasets, q=6 and 5 | E "{tag}/{label}: components = cone-constrained least squares on the oracle's D, r (1e-6)" (T/D used through the fitted components), "component rank". Positional view rows: DROPPED(view) |
| (4626-4627) | D[0][3]=13/3, D[3][0]=3, rank q | D "ragged: D[0][3] = 13/3 and D[3][0] = 3", "ragged: D has full rank {q}" |
| (4628-4632) | fit on a perturbed draw; `_ingest_release`, `refit() == state`, `contrast(...)["unavailable"]` | DROPPED(host plumbing: no ingest/contrast). "A fit is the refit of its own release": F "refit of the model on its draw = the fit" |
| (4633-4643) | detached summary of the mixed fit: condition not None, variance_components, residual cross product, R² vs numpy | E "{tag}/{label}: condition number reported", "residual cross product = Σ e²", "R² = 1 - RSS/TSS", "fixed effects = OLS" |
| (4644-4658) | refit/project `y ~ t + (1\|site)`; `y ~ t` has no components (both models); projection sizes; project/fit of a projection raise; panel_moments raise; sub rank 1; state rank q | E "refit y ~ t + (1\|site): rank 1, slope = OLS", "... has {3\|2} components", "{tag}: refit y ~ t has no variance components", "component rank {q}". Model-level options carry into new refits, so the timed `y ~ t` refit passes `residual_lag: False, series: None` explicitly. That is a semantic difference, not a gap. Projection objects: DROPPED(host plumbing) |
| (4659-4664) | literals .1034…, .1112…, .1197…, 1.7213…, -.8606…, prediction 1.16205…, sub residual 2.1778… | DROPPED(layout-dependent: from a perturbed draw in the old physical layout, per experiments/model.md). The exact estimand is checked against an independent cone-LS oracle (E) |
| (4665) | `refit(panel=("pooled","within"))["pooled"].coef_ == state.coef_` | F "mixed fixed effects = pooled" |
| (4666-4672) | reordered formula: same draw, same map, keys, reversed coefficients | E "reordered formula has the same map", "reordered formula: reversed coefficients". Same draw: DROPPED(layout: coordinate order follows the formula) |
| (4673) | `panel_moments("within")` length 6 | DROPPED(host plumbing) |
| (4674-4675) | refit with an unknown key raises | E "refit with an unknown key raises" |
| (4676-4677) | scale 1e6 → noise_dominated | E "noise_dominated (status 5) at scale 1e6, fixed effects unchanged" |
| (4678-4724) | pooled_gain=8: physical audit, gains on coordinates, `tx.map(1) > plan.map(1)` (4695), calibration, same coef and blocks; extreme value in a gained coordinate, panel reads | Same exact fit: E "priority 8: same exact fit". This passes trivially, because priority is currently a no-op (GAP 1), so it is not evidence that priority works. Larger map (4695): **GAP 1**. Physical audit/gains/overflow: DROPPED(view) |
| (4725-4734) | dense adjoint; noise ratio = σ·‖projected‖/s_min (rtol 1e-9) | E "noise ratio > 0 and doubles with the scale", "noise ratio small at scale 1e-6". The exact formula needs the physical read weights, which are not exposed: DROPPED(view). Lean computes the same formula as the old code |
| (4736-4739) | reorder on gained draw; precise refit = model refit | DROPPED(host ingest); exact-fit invariance covered by E priority check |
| (4740-4744) | sign-flipped mass coordinate → invalid_mass | DROPPED(view: needs coordinate tampering). invalid_mass status exists in Lean (status 7) |
| (4745-4746) | pooled_gain = max float refused | **GAP 1** |
| (4747-4749) | pooled_gain 0, -1, nan, inf refused | E "priority nan / inf refused". 0 and -1 are accepted: **GAP 1** |
| (4750-4759) | nested `(1\|site:team)`, keys 2**53, 2**53+1, -1; insertion keeps encodings (pandas) | E "nested key on 2**53 / 2**53+1 and -1 = the fit with small keys", "... differs from the fit with the sites merged". Record encoding: DROPPED(pandas host path) |
| (4760-4765) | factor model with gain 1 vs 8: same exact fit | E "factor model: priority 1 and 8 give the same exact fit" (passes trivially while GAP 1 stands) |
| (4766-4768) | `(1\|id)+(0+t\|id)` plans; `(1+t\|id)+(1\|id)` refused | E "(1\|id)+(0+t\|id) fits". Duplicate intercept: E "(1+t\|id)+(1\|id): component_rank (status 1), no parameters". The new grammar never refuses combinations, so the duplicate fails at the component rank instead |
| (4769-4773) | intercept-only refit = direct fit's components | E "refit y ~ x+t+(1\|id) = its direct fit" |
| (4774-4778) | mutated `timed.slots` → refit raises | DROPPED(mutable host config) |
| (4779-4784) | constant t → component_rank | E "constant t: component_rank (status 1)", "a failed component fit fails alone" |
| (4785-4790) | Context compositor fit, refit `y ~ x` rank 1; timed sklearn query raises | E "rho=1e20 fit then refit y ~ x has rank 1". Context/sklearn: DROPPED(old host API) |
| check_mixed_panel_union (4814-4817) | site draw length 10, same for both arrangements; within panel_moments raise | F "site plan has 10 columns; joint plan adds at most 3", "site fit does not depend on the person arrangement". Panel raise: DROPPED(host plumbing) |
| (4818-4819) | pooled-only plan = mixed plan (draw and maps) | DROPPED(view: the old pooled panel shared the mixed coordinates) |
| (4820-4821) | site fit has only the site block | F "site components only (2 parameters)", "site and residual components = 2x2 moment solve (interior)" |
| (4823-4835) | root/independent same stats, not shared draw; 13 coords; joint fit = per-equation fits; states[1].coef = site.coef; slopes (5, 19/5), (53/13, 13/3); project is identity | F "within slope", "between slope", "mixed fixed effects = pooled", "pooled = OLS", "{name} in the joint release = its separate fit". Draw sharing and coordinate count: DROPPED(view) |
| (4836-4837; literals at 4823) | between products 18.5, 60.5, 200.5 / 14.5, 46.5, 152.5 | **GAP 2** (not readable). The between slopes that consume them are checked |
| (4838-4851) | only new coords are person products; adjoints; ideal covariance 4; projected panel raises | F "joint plan adds at most 3". Rest: DROPPED(view) |
| (4852-4855) | no-key full vs full_joint same transformation/noise/maps | DROPPED(view) |
| (4857-4867) | tampered D → component_rank, others unchanged; ingest; refit = state | "Fails alone": E "a failed component fit fails alone" (through data, not tampering). Ingest: DROPPED(host plumbing) |
| (4868-4870) | `summary("within")` residual cross products; gram_noise_ratio = .125√2/(21-18.5) | **GAP 3** |
| (4872-4879) | calibration passes and is tight; measurement map = Gaussian map at distances 0,1,2 | F "calibrated scale passes and is tight", "measurement map = plan then Gaussian at num_groups 1 and 2" |
| (4880-4890) | interleaved 2**53 / 2**53+1 frame (pandas) = draw of two[0]; batch carrier; fit + refit | F "interleaved 2**53 / 2**53+1 ids and sites = the draw with keys 0 / 1", "ids -2**63 and 2**63-1 ...", "draw does not depend on row order", "rho=1e30 fit then refit = the fit". Carrier code: DROPPED |
| check_packed_moment_batch (4950-4966) | ordinary batch = rows; ±0/subnormal bit-exact; 2**53+1 rejected "not exactly representable" (4960); maps; view equality | H "subnormal survives", "empty table: every read 0", "out-of-bound value refused". 2**53+1 (4960): **GAP 4**. Batch-vs-rows plumbing: DROPPED(carrier) |
| (4967-4997) | packed mixed plan = legacy; frame with ids ±2**63 (pandas); insertion of a person keeps records; auto = packed | Exact keys, extremes and order: F checks. Records: DROPPED(pandas/carrier) |
| (4999-5019) | maps packed = legacy; retained between (18.5,…) (5003), states = legacy; interleaved: within (6.5,26.5,120.5) and between (14.5,…) (5017), slopes (53/13, 13/3) (5019); shared draws | F slopes (both arrangements). Product literals (5003, 5017): **GAP 2**. Legacy parity and draws: DROPPED |
| (5020-5026) | noisy check at zCDP 1e14; fit = refit; view rows equal; batch_roles=() refused | DROPPED(carrier/view) |
| (5027-5069) | timed packed plans: slot order, gaps, duplicates, empty person bitwise = legacy; draws differ; calibration tight for both; perturbed readers equal; invalid time not member | DROPPED(carrier/legacy parity). Time range is the table's `key_range` invariant. Calibration tightness: E/F |
| (5070-5093) | malformed offsets/keys/widths raise; zero-width n; overflow words; inserted unit | DROPPED(word-level packing API; tables have no offsets) |
| (5094-5118) | fixed and free row plans: packed = legacy maps; Σ (7,21,21,73,273) (5113); fixed omits public count (5112); y ~ 1 intercept 21/4 (5118); shared draws | H "Σx, Σy, Σx², Σxy, Σy² = 7, 21, 21, 73, 273", "count 4", "y ~ 1 refit intercept = 21/4 exactly", "y ~ x = OLS", both orders and fixed/free. Public count (5112): **GAP 5** |
| (5120-5134) | 8 lanes, cancellation across the sum tree, bitwise = row plan; maps | H "wide: Σ… = correctly rounded exact sum", "wide: the response sums are exact", "wide: empty table fits". Bitwise vs row plan: DROPPED(legacy parity) |
| heterogeneous product (5139-5158) | radius 9, deltas 3 and -8.8125, ≤ 9; calibration tight | DROPPED(view: hand-built reduce request) |
| forward lag spellings (5160-5186) | lag_reduce vs lag: same evaluator; values 3/8, 0, -1/4; adjoint | G "AR(1) on unique-slot windows of fixtures [0]: slope 1.5", "[2]: slope -1.0", "[0, 1, 2]: slope 0.25", "a duplicated slot leaves no window". Spelling/view: DROPPED |
| triangle encoding (5188-5225) | site lag-reduce radius 3, triangle sizes, joint-norm radii, values vs target | DROPPED(view: hand-built lag_reduce requests) |
| covariance views (5227-5313) | consumer reorders equal; isolated radius; maps linear; view values ≤ rounding vs covariance_reference; direct spelling; adjoint identity; noisy aliases answer[80]=answer[d66]=answer[d61], answer[95]=2·forward, d56=d65=0; ideal covariances; width errors | Fitted components on these T/D: E. "No row adjacent to itself" (d56 = d65 = 0): D "D[residual][lag] = D[lag][residual] = 0". Rest: DROPPED(view) |
| invalid lag ops (5315-5326) | three invalid requests rejected | DROPPED(view) |
| wide sparse (5328-5344) | 8th-degree sparse monomial = 0.5, radii 2, 2, 6 | DROPPED(view: degree-16 products are not formula terms) |
| check_joint_second_moments (5383-5397) | compact plan size = compile_fit; maps equal; reordered view rows; baseline = tx; rounding of view values | DROPPED(view). Exact reads: H "wide" |
| (5398-5407) fixed | dist² [a,a]→[a,b] = 4⌊(q+1)²/4⌋; map(1)=map(0); map(2)-map(0) = √expected (rel 1e-15); k limit | I "q={q} fixed: map(per_group 1) = map(per_group 0)", "map(2) - map(0) = √(4⌊(q+1)²/4⌋) (rel 1e-15)", "the change [a,a]→[a,b] is within the map". k limit: DROPPED(view encoding) |
| (5409-5423) free | alpha/A/B encoding constants; map(1)-map(0) = √((q+1)(q+2)/2) rel 1e-15 (5421); Σ tx([a])² = radius² (5422); view rows identity | I "q={q} free: map(1) - map(0) = √((q+1)(q+2)/2) (rel 1e-15)", "adding the all-ones row moves the plan by at most the map". Encoding constants, Σ tx([a])² and rows: DROPPED(view) |
| (5424-5431) | ideal covariances in closed form | DROPPED(view); I "read variance of the mass scales with σ²" |
| (5434-5435) | every corner row has ‖tx‖² ≤ radius² | I "q=3 free: every corner row moves the plan by at most the map" |
| (5437-5465) | one noisy draw: bound fit = retained; decoded values in closed form; projection adjoint; full and projected ridge = numpy solve (2e-12) | I "q=3 noisy: ridge fit = numpy solve on the released reads (2e-12)", "projected y ~ x1 = numpy solve on the same reads (2e-12)". Decoding constants and adjoint: DROPPED(view) |
| (5467-5480) | alias reads under structural exclusions; all view rows single entries | DROPPED(view) |

## Gaps

1. **`priority` (old `pooled_gain`) does nothing, and nonpositive gains are accepted** (old 4681-4749; larger map at 4695; refusals at 4745-4749).
   - The option is parsed into `MomentEquation.priority`, but the compiled plan ignores it. The map is identical for priority 8, 0.5, 0 and -1. On the untimed `y ~ x + t + (1+t | id) + (1 | site)` with per-person bounds (num_groups 1, per_group 3, exclusive) it is 1827.788 every time. The old code gave a strictly larger map and a more precise pooled Gram for gain 8.
   - Gains 0, -1 and the maximum float must be refused; currently they are accepted. Only nan and inf fail, as JSON errors.
   - Reproducer: `Model({"m": F}, columns=COV_COLUMNS, priority=g, **PLAIN).map(PERSON3)` is the same for every g.
2. **No read of per-key normalized products** (old 4823/4837, 5003, 5017): between products (18.5, 60.5, 200.5) and (14.5, 46.5, 152.5), within (6.5, 26.5, 120.5). `Release.read` reaches pooled products only. The slopes that consume these products are checked.
3. **No diagnostics for non-mixed equations** (old 4868-4870, `summary("within")`). Plain, absorbed and between equations return no residual cross products, condition number, R² or Gram noise ratio; `momentFitEquation` emits diagnostics only for mixed equations. The literal `gram_noise_ratio = .125·√2/(21 − 18.5)` cannot be ported. The mixed fits do report condition, residual and R², and E checks them.
4. **Values that are not exact binary64 are silently rounded** (old 4960, "not exactly representable in binary64"). `Model._pack` calls `float(value)`. Reproducer: `exact(Model({"m": "y ~ x"}, columns={"x": 2.**55, "y": 1.}, max_rows=2), [dict(x=2**53+1, y=1.)]).release.read("m", "x")` returns `(9007199254740992, 0)` with no error.
5. **The count of a fixed-size table is released with noise** (old 5112, "Fixed-size plans omit their public count coordinate"). The table invariant makes the count public, but `model.fit(rows, bounds=[{"per_group": 2}], scale=1.)` on `fixed=True, max_rows=4` reads `release.read("m")` as (2.39…, variance 1), not (4, 0). The count's noise and sensitivity are wasted.

Notes:
- The joint-Gram maps match the old closed forms at the old rel 1e-15 once the rounding allowance `map(per_group 0)` is subtracted, as the old test did with `map(1) - map(0)`. This holds for both free and fixed size.
- The old literals of the perturbed mixed fit (.1034…, 1.16205…) are dropped, not gaps. They depend on the old physical layout. The exact estimand matches an independent oracle: cone-constrained least squares on covariance_reference's D and r. It matches within 1e-6 on all 4 datasets, with and without the lag-one component.
