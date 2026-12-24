# d_rows map: test_formula_design_rows (2730-2898), test_formula_factor_rows (2899-3218)

Port: `d_rows.py` (`section_design_rows`, `section_factor_rows`), 144 checks, all pass.
Fixtures: `tests/fixtures/design_rows.csv`, `tests/fixtures/factor_rows.csv` (read in place).

Labels below are prefixes of the `check(...)` labels ("design rows: ..." / "factor rows: ...").

## test_formula_design_rows

The whole function is built on `design_clip` (center/scale/radius clipping of the design vector into an
appended field). The new model has no design clip (no option in `_OPTIONS`, nothing in the JSON spec or
`MomentFormula`), so every clip-dependent number is GAP-1. The clip-independent semantics are ported on the
unclipped design against numpy.

| old (lines) | assertion / property | new |
|---|---|---|
| 2758 | design_terms ((0,0),),((1,0),),((0,0),(1,0)) | DROPPED (old plan field); covered by "OLS terms x1, x2, x1:x2" |
| 2761-2763 | design_rows keeps source fields, appends clipped t = expected_t, output member | GAP-1 (no design clip / row map exposed) |
| 2764 | design_rows.map(d) = d | GAP-1 |
| 2765-2770 | plan = explicit model over mapped field (size 14, same map, same output) | GAP-1; unclipped analogue: "fixed and free plans release the same 13 statistics", "scale-0 release is the plan's output" |
| 2772 | coordinate_system "mapped" | DROPPED (old moments object) |
| 2773 | summary = baseline summary on mapped rows | GAP-1 |
| 2774 | moments.fit == states == plan.fit_from_moments | "a noisy fit is the refit of its own release" (and exact-fit checks) |
| 2775-2778 | coefficients (2,2,-3,1) and (5/18, 283/159, -140/159, 479/477); predictions 8, 9427/954 | GAP-1 (clip literals). Unclipped: "ols/ridge (ridge 0/0.5) y ~ x1*x2 weighted = numpy", "prediction at the last row = X[-1]·b" |
| 2786 | det of clipped Gram = 20 | GAP-1 |
| 2787 | design[-1]·expected[0] = 7 | GAP-1 |
| 2788-2790 | numpy solve on clipped design = coefficients | GAP-1; unclipped numpy comparison as above |
| 2801 | covered size 14, + raw consumer 15 | "a weighted x1:x2 equation aliases the Gram entry (still 13)", "the unweighted equation adds statistics" |
| 2802 | covered map = plan map | DROPPED (consumer plumbing); aliasing covered by count and "shared fit is unchanged" |
| 2804 | raw unweighted Σx1·x2 = 9.5 | "unweighted Σ x1·x2 = 9.5" (+ "weighted Σ w·x1·x2 = 11.5") |
| 2805 | gram view on mapped (clipped) field = 0.5 | GAP-1 |
| 2807-2810 | measurement map = transformation >> gaussian (d = 0,1,2) | "measurement map = plan then Gaussian (per_group=1,2,3)" |
| 2812 | noisy states = retained.fit | "a noisy fit is the refit of its own release" |
| 2813-2816 | moments_from_release(external draw): same noise, same fit | "an external draw of plan>>Gaussian has the plan's length and fits every equation" (noise object / bound-vs-plan equality DROPPED: a draw is plain floats) |
| 2819-2821 | noise view row aliasing; 1/nextafter(√2) clip scale in the row | DROPPED (old noise-view mechanics) / GAP-1 (clip scale) |
| 2825 | different clip center rejected on fit | GAP-1 |
| 2826 | unclipped baseline rejects clipped moments | GAP-1 |
| 2827-2829 | bind_fit with wrong clip / uncertified design rows / missing design rows | DROPPED (bind_fit plumbing) / GAP-1 |
| 2830 | fit_moment_requests refuses clip | DROPPED (old API) |
| 2831-2833 | invalid clips (radius 0/inf, wrong center length, zero scale, NaN) rejected | GAP-1 |
| 2834-2836 | design_clip=None has no design_rows; refuses clipped moments | GAP-1 |
| 2837-2838 | clip with intercept-only model rejected | GAP-1 |
| 2845 | response_gram ((114,-114),(-114,114)) | "response Gram ((114, -114), (-114, 114))" (unclipped; responses are not clipped) |
| 2846 | coef other = -coef y | "other's coefficients are minus y's" (+ "y's coefficients = numpy") |
| 2847 | release.fit == state | "the refit of the multi model from its release is its fit" |
| 2849 | non-response-gram plan fits the response-gram release identically | "the fit without the response Gram is the same state" |
| 2850 | response-gram plan rejects a release without the response Gram | "a response-Gram equation cannot be refitted from a release without it"; "response-Gram release is larger (20 vs 17)" |
| 2854 | projected coordinate_system "mapped" | DROPPED |
| 2855-2856 | response-subset projection: feature_response[1:], coef[1:] | "the response subset other ~ x1*x2 refits to the second response" |
| 2859 | smaller clip projection rejected | GAP-1 |
| 2862 | multi state unchanged beside another block | "the multi equation fitted beside y ~ x1 is the same state" |
| 2866 | through origin intercept 0 (clip scale only) | "y ~ x1 - 1 has intercept 0 and slope Σwxy/Σwx²" (unclipped) |
| 2868 | center with no intercept rejected | GAP-1 |
| 2876 | x:x at 2^600 clipped to [0],[1] | GAP-1; "unclipped x:x with \|x\| ≤ 2^600 does not compile" documents why |
| 2885 | private sklearn fit finite intercept | "private fit at rho=2^32 has a finite intercept and positive scale" |
| 2887-2888 | rowwise predict on inference schema (no y, w) = 8 | GAP-2 (predict needs y, w present) + GAP-1 (8 is a clip value); "prediction does not depend on response or weight values" |
| 2889-2893 | protected rowwise predict as a private query, then Gaussian count | GAP-3 (no private rowwise prediction transformation) |

## test_formula_factor_rows

Factor schema: `factors={"g": {"levels": ["B","C","A"], "reference": "A", "other": "C"}}`, column `g` bound None.

| old (lines) | assertion / property | new |
|---|---|---|
| 2938 | plan size 15 = explicit partition view size | "15 released statistics (fixed=False/True)" |
| 2939 | plan map = partition map | DROPPED (consumer plumbing); "ridge adds no statistic: same plan map as OLS alone" |
| 2941 | released partition [3,2,3, 2,1,1, 4,1,3, -1,7,5, 2,3,7] | partially: "Σwx, Σwy, Σwx², Σwxy = 4, 11, 8, 12" (level sums); per-level products: GAP-4 (read cannot name factor indicators). Pinned indirectly by the coefficient literals |
| 2944 | mass not public, = 8 | "weighted mass 8, exact at scale 0" |
| 2946 | moments.fit == fit_from_moments | "a noisy fit is the refit of its release" |
| 2948 | OLS-only map = OLS+ridge map | "ridge adds no statistic: same plan map as OLS alone" |
| 2951 | names (Intercept), x, factor(g)[B], ... | "terms x, B, C, x:B, x:C" — names are `x, g[4], g[5], x:g[4], x:g[5]` (GAP-5, cosmetic) |
| 2952 | coefficients = full_solutions (alpha 0, 1) | "ols/ridge coefficients = ..." (+ "closed-form literals equal numpy WLS") |
| 2953-2954 | predictions at x=2 for C, unseen, None = 2, 2309/542 | "prediction at x=2 for C, unseen, None" (y, w must be supplied: GAP-2) |
| 2959 | response-gram size 16 | "the response Gram adds one statistic (16)" |
| 2960 | response_gram ((47,),) | "Σwy² = 47" |
| 2968-2969 | extra consumer of e_B² aliases: size 15, same map | "indicator squares alias indicators and cross products vanish (still 15)" |
| 2973 | gaussian map = fitter map | "measurement map = plan then Gaussian (per_group=…)" |
| 2977 | fit == retained.fit | "a noisy fit is the refit of its release" |
| 2978 | external noise == retained noise | "an external draw is accepted at its scale and fits"; noise object DROPPED |
| 2981 | noise rows: alias rows equal, zero product row empty | DROPPED (noise-view mechanics); structural fact covered by the 15-count alias check; per-indicator variance: GAP-4 |
| 2982-2983 | feature_sums[1] = gram[1][1]; gram[1][2] = 0 on the noisy draw | GAP-4 (cannot read indicator products); alias/zero covered structurally by the count |
| 2984-2991 | adjoints, ideal_covariance identities | DROPPED (noise-view mechanics) |
| 2999 | joint and reverse sizes 15 | "joint and reversed models release 15 statistics with the full model's map" |
| 3001 | joint map = reverse map = plan map | same check |
| 3013 | projected fit penalties (0,1)[:1] == target fit == joint state | "refit {formula} at ridge 0 = its joint fit" |
| 3016 | names per target | "{formula} terms" |
| 3017 | expected literals for 5 formulas × alpha 0,1 | "{formula} at ridge {0,1} = …" (+ "{formula} = numpy WLS") |
| 3020 | y ~ 1 projection has only mass | "y ~ 1 is the weighted mean 11/8 with no terms" (summary layout DROPPED) |
| 3022 | y ~ 0 + x coef 1.5 | "y ~ 0 + x has coefficient 1.5" |
| 3023 | y ~ x predicts 3 at x=2 | "y ~ x predicts 3 at x = 2" |
| 3024 | full.fit(0) is the last state; names at alpha 1 | covered by "refit … = its joint fit" and the "y ~ x * factor(g) terms" check |
| 3031 | joint measurement map = plan >> gaussian(1/64) | "joint measurement map = plan then Gaussian" |
| 3033 | reverse fit of the noisy draw = reversed states | "the reversed refit of the noisy release gives the same states" |
| 3035 | each target from the noisy draw = joint state | "noisy refit of {formula} alone = its joint state" |
| 3036-3047 | numpy solve on projected noisy summary = refit (alpha 0, 1) | "noisy y ~ x at ridge {0,1} = numpy on the released reads", "noisy y ~ 1 = released Σwy / Σw"; factor targets: GAP-4 |
| 3055-3070 | projection statistics/indices, view sizes, noise scale/source/shares_draw, `_draw` identity, bitwise views | DROPPED (old projection/noise plumbing; a new release is one draw and refits read it) |
| 3071-3073 | scale-0 moment measurement draw = plan >> gaussian(0) bitwise | "scale-0 draw = plan output = plan>>Gaussian(0) bitwise" |
| 3074-3080 | view rows, adjoints, cross covariance identities, rejected cross-view covariance | DROPPED (noise-view mechanics); "noisy reads carry a positive noise variance" |
| 3081-3082 | projection without noise / external without scale | DROPPED (old moments object) |
| 3083 | projected fit = joint state | "noisy refit of y ~ x alone = its joint state" |
| 3084 | full plan rejects projected (smaller) moments | "y ~ x * factor(g) cannot be refitted from the y ~ x release" |
| 3086-3090 | projection refuses `y ~ 0 + factor(g)`, unweighted, response_gram | `y ~ 0 + factor(g)`: GAP-6 — the old refusal follows from full dummy coding (an A coefficient the release lacks); the new refit succeeds only because it reference-codes, pinned by "y ~ 0 + factor(g) refits (reference-coded, GAP-6): (B, C) = (-1/3, 7/2)". Unweighted: "an unweighted y ~ x cannot be refitted". Response gram: "a response-Gram y ~ x cannot be refitted" |
| 3093 | separate plan states = joint states | "separate fits equal the joint states" |
| 3095 | separate vs reordered+duplicated: same output | "reordered and duplicated equations release the same 9 statistics (as a set) and map" (coordinate order follows equation order now; DROPPED: bitwise layout equality) |
| 3096 | same map | same check |
| 3100, 3107-3112 | check_summary on `y ~ 0 + factor(g) + x:factor(g)` (separate basis, width 15) | "y ~ 0 + factor(g) + x:factor(g) = numpy WLS on (B, C, xB, xC)", "that model releases 10 statistics": GAP-6 (no full dummy coding without intercept) |
| 3123-3125 | absent level, main effects width 11, rank 2, summary = basis products | "absent level B (None → other C): 11 statistics, rank 2", "absent-level main effects = numpy min-norm WLS" |
| 3126-3128 | fixed unweighted: width 11; mass public; 13 statistics | "fixed unweighted main effects: 11 statistics, = numpy OLS", "fixed unweighted mass reads 6"; public mass: GAP-7 |
| 3130 | reordered formula design terms | "terms follow the formula's order", "reordered formula gives the same coefficients by name" |
| 3134 | k levels → 5k | "{k} levels release 5k" |
| 3136-3138 | invalid schemas refused | ["B"] other "C": "'other' not among the levels is refused" (refused only by the host's `levels.index` in `_specification`); ["B", None]: "a None level is refused" (native JSON type error "String expected"); ["B"] without other: DROPPED (other now defaults to the reference); ["B","B"]: GAP-8 |
| 3139-3141 | other vocabulary (C,B,A) rejects the draw | GAP-9 |
| 3142-3146 | uncertified design rows / bind_fit | DROPPED (bind_fit plumbing) |
| 3147-3149 | invalid formulas: g ~ x, y ~ g, factor(x), weight g | factor(x): "factor(x) of a numeric column is refused"; the other three: GAP-10 |
| 3150-3151 | raw level codes .5 → other (C), 0 → B | "level codes .5, 0, 2, 2.5, 1.75, .25 → C, B, A, C, C, C" (native predict on a raw table batch; 2.5 and .25 separate "fraction → other" from rounding) |
| 3153-3156 | vector field Gram entry .25 | "Σ a·b over [[.5, .5]] = .25" (two scalar columns; vector-field layout DROPPED: Model columns are width 1) |
| 3158-3175 | design clip with factors: mapped summary, prediction, clipped encoding | GAP-1 |
| 3177-3184 | `y + z ~ (a:b) * factor(g)` on vector field, size 24, z = -y | "releases 3·7+3 = 24 statistics", "z's coefficients are minus y's" (written `a:b * factor(g)`: GAP-11) |
| 3186-3188 | estimator fit with privacy loss, finite predict | "private fit at rho=2^32 predicts a finite value" |
| 3189-3192 | Context sklearn query fit, finite predict | same check (Context/sklearn plumbing DROPPED) |
| 3196-3199 | rowwise predict on inference schema without y, w; g None → 2 | "refitted prediction at g=None, x=2 is 2" (with y, w supplied: GAP-2) |
| 3200-3203 | private rowwise predict query | GAP-3 |
| 3205-3214 | pandas Categorical inputs | DROPPED (pandas unavailable; the old test returns early too) |

## Gaps

1. **GAP-1 design clipping** (2758-2876 throughout, 3158-3175). No `design_clip` (center, scale, L2 radius on the
   design vector) in the model spec or formula options. Needed: an equation/model option that adds the clip to the row
   map (the Lean row map is said to hold "factor indicators and clip fields", `MomentModel.lean:78`, but nothing
   builds one). Without it: the clip literals (2,2,-3,1), (5/18, 283/159, -140/159, 479/477), predictions 8 and
   9427/954, det 20, the 1/nextafter(√2) noise row, clip validation, and the huge-bound square (unclipped
   `y ~ x:x` with |x| ≤ 2^600 is refused by the compiler) are not reproducible.
2. **GAP-2 prediction needs response and weight values** (2887, 3196-3198). `Fit.predict` packs every table
   column (`row[name]`), so a row without `y`/`w` raises `KeyError('y')`; the old test used an inference schema
   without them. Values are ignored (checked), so only the host packing needs to default absent non-feature columns.
   Repro: `exact(m, rows).predict("e", [{"g": None, "x": 2.}])` → KeyError.
3. **GAP-3 private rowwise prediction** (2889-2893, 3200-3203). No transformation from a protected table to
   predictions (old `_rowwise_transformation` / `sklearn(method="predict")` query); `predict` is public-rows only.
4. **GAP-4 reading factor-indicator products** (2941, 2982-2983, 3036-3047 for factor targets). `Release.read`
   accepts numeric column names only (`numeric?`), so per-level sums, e_B·e_C = 0 and indicator variances cannot be
   read; numpy references for factor fits on a noisy release cannot be built from reads.
5. **GAP-5 coefficient names** (2951, 3016). Factor terms are named by coordinate (`g[4]`, `g[5]`) instead of
   level (`factor(g)[B]`); no intercept entry. Cosmetic but host-visible.
6. **GAP-6 full dummy coding without intercept** (3121). `y ~ 0 + factor(g) + x:factor(g)` gives only the
   non-reference indicators (4 terms, 10 statistics); the old fit coded all three levels (6 terms, 15 statistics).
7. **GAP-7 public mass on fixed-size tables** (3126-3128). With `fixed=True`, no weight, the mass is still
   released noisily: `pub.fit(rows, bounds=ROW, scale=.125).release.read("e")` → `(6.29…, 0.046875)`; the old summary
   marked it public (exact 6, not part of the noisy statistics).
8. **GAP-8 factor schema not validated natively** (3138). `factors={"g": {"levels": ["B","B"], "other": "B"}}`
   compiles and fits. `FitFactor.validSlot` (`OpenDP/Measurements/FactorRows.lean:26`: no duplicates, reference and
   other in range, column radius = width-1) exists but `momentModelSpec?` / `momentModelRowMap?`
   (`OpenDP/Dynamic/MomentModel.lean`) never call it; an out-of-range `other` is caught only by the Python host.
9. **GAP-9 no vocabulary provenance on a draw** (3139-3141). A draw from levels (B, C, A) is fitted without error by
   a model with levels (C, B, A): `other.release(n.release.draw, .125).fit()["e"]` returns a state whose indicator
   meanings are swapped. Needed: the spec (at least factor vocabulary) bound to the release, or a check.
10. **GAP-10 factor column used as numeric** (3147-3149). `g ~ x`, `y ~ g` and `weight="g"` compile and fit on the
    level index (e.g. `y ~ g` gives coefficient 1 on g); the old API refused a factor column outside `factor(...)`.
11. **GAP-11 parenthesized products** (3180). `y + z ~ (a:b) * factor(g)` fails to parse ("expected a numeric
    column or lag(column, positive integer)"); `a:b * factor(g)` works by precedence.

Note: the old `map(d)` checks for d = 0, 1, 2 use per_group 1, 2, 3 here. `map([{"per_group": 0}])` is rounding
slack only (`y ~ 1`: 1.8e-15 vs 1.414 at per_group 1), not a gap.
