# Stage 3 step 3: certificates

This step ports the certificates from `bound_parity.md` ("Certificates to port") into the new compiler. Progress is recorded here, one certificate at a time.

| # | Certificate | Status |
|---|---|---|
| P1 | Field-product bound | **Row moments: done.** The grouped version is deferred (see below). |
| P2 | Fixed-size replacement | **Done**: plain, star, two-field box and joint candidates; fixed-size parity or better everywhere |
| P3 | One-hot factor rewrite and product slice | **Done**: rewrite, then a selective slice (step 4, see below) |
| P4 | Compact Gram off-diagonal scaling | **Done** (ordering-aware S plus compact gains) |
| P5 | Joint row-norm encodings, complete unit-scalar Grams | **Fixed size: done** (parity on 2g, 2h). Free size: deferred (see below) |
| — | Row maps (clip, factor) | **Done** |
| — | Cap-one rewrite | Singleton case already folded by normalization; keyed case deferred |

## P1 for row moments

**Module:** `OpenDP/Transformations/MomentRowBound.lean`, wired into `compileMomentTable?` in `MomentStatCompiler.lean`. Run it with `lake env lean experiments/MomentCompiler.lean`.

**Idea.** A physical request whose terms all have an outer singleton is a sum over rows of one function of the row, φ_c(row) = Σ_t coef_t · m_t(row). Here m_t is the term's monomial, left ++ right. Changing n rows moves the vector (φ_c) by at most n · sup‖φ(row)‖. So the energy of these coordinates is at most T² · S, where S bounds Σ_c φ_c(row)² on every member row.

**The bound S** (`momentRowCertificate?`):

1. **Weighted Cauchy–Schwarz.** φ_c² ≤ (Σ_t |coef_t|) · Σ_t |coef_t| · m_t², for each request.
2. **Regroup by monomial.** Each monomial is read as a list of typed coordinates. Its weight is w_m = Σ over (c, t) with that monomial of L1_c · |coef_t|.
3. **Bound each field class.** Within a class (monomials with the same ordered list of fields), Σ_m w_m · m² ≤ (max w) · Π r_f². The product bound is the complete-product bound `momentProductBasis_energy`. A vector field therefore pays its L2 radius once, rather than once per coordinate.

The compiler does not require an exact selection, unlike `momentPairJointEnergy?`. Elimination can put one monomial into several coordinates, or both orderings x_i·x_j and x_j·x_i, and the bound stays sound.

**How the energy combines.** Coordinates that are not row-only keep their per-term radii. Row-only coordinates take the smaller of two bounds: the sum of their squared per-term radii, or T² · S. Squared norms split across coordinates, so the split loses nothing. The range M is now derived from the closeness theorem against the empty table (`momentStatRows_le`) rather than from per-coordinate radii.

**Proof.** `momentStatRows_cert` gives the T² · S part, and `momentStatRows_close` combines the two parts. `#print axioms OpenDP.compileMomentTable?` gives [propext, Classical.choice, Quot.sound].

**Changes elsewhere.** `momentCoordinates`, `momentDecodeRow` and `MomentStatTerm.supported` moved from the compiler into `MomentRowBound.lean`. The old modules are untouched.

## Results (Part B, bounds `{by: [], per_group: d}`, n = 10⁴, free size)

| Workload | Ideal r², step 2 (d=1) | Ideal r², now (d=1) | Now (d=2) | Person family (d=1) | Row family (d=1) |
|---|---|---|---|---|---|
| 1 scaler, vector X | 81 | **21** | 84 | 33 | 21 |
| 2a Gram, vector X, intercept | 194 | **26** | 104 | 50 | 26 |
| 2b Gram, vector X, no intercept | 176 | **20** | 80 | 32 | 20 |
| 2c Gram + y², vector X | 195 | **27** | 108 | 51 | 27 |
| 2d–2h, 2f scalar Grams | unchanged | unchanged | | parity | parity (2g, 2h: P5) |
| 5 weighted Gram, vector X | 1746 | **234** | 936 | 1746 | 234 |
| 5b, 5c, 6 | unchanged | unchanged | | parity | parity |

- The vector-field workloads go from 1.6–7.5× worse than the person family to equal to the row family.
- The scalar workloads are unchanged: there, S equals the per-term sum.
- The decode checks still pass, and Part A (grouped fixture) is unchanged at 233,865 / 935,460.
- The column "row cert d=1" in the experiment output is a plain Rat computation of S, independent of the proof, and it agrees with the proven energy.

**Changes elsewhere (later steps).** Atoms-as-terms and the keyed/decode helpers for row maps moved from the compiler into `MomentOneHot.lean`.

After P1, the remaining gaps to the row family on free-size Part B were P4 (off-diagonal scaling, about 1.18×) and P5 (2g and 2h, 1.18–1.27×). Fixed-size workloads need P2.

## Row maps

`compileMomentTable?` takes one `MomentBatchRowMap d.schema d.row f`, the existing row map type, and terms read the coordinates of the target `f`. `momentDesignOf` masks non-factor lanes to 0, as `designAt` does, and keys are left unchanged, so closeness of input tables carries over to mapped tables with no extra proof obligation. Range, supported-term and magnitude checks now run over `f`.

- Workload 3 (clipped design, radius 2 of four scalars of radius 10): r² 521, equal to the row family.

## P3: one-hot rewrite

**Module:** `OpenDP/Transformations/MomentOneHot.lean`.

`MomentIndicators m` lists target fields that are indicators of a factor, with a proof on member rows. `FitFactor.appendIndicators?` produces them when it appends a factor. The compiler checks the indicator columns are distinct and proves member rows are one-hot. The rewrite then acts on atoms: e_j·e_k with j ≠ k becomes 0, and e_j² becomes e_j. The layout is certified against `logical.map rewrite`, and the program carries `rewrite_sound`, which says the rewritten request has the same value on member tables.

**Gate (workload 4, factor with 5 levels plus one numeric, simulated before the proof):**

| Option | Width | Ideal r² | Variance |
|---|---|---|---|
| No rewrite | 27 | 9 | 243 |
| Zero + idempotent | 17 | 8 | 168 |
| Plus slicing (Σ e_j = 1) | 17 | 28 | 588 |

The gate sliced every term, which makes the request worse. The first proven version ported only the rewrite: width 17, r² 8, variance 168, against 165 for the row family (1.018×).

**Selective slice (step 4).** The row family releases m·e_j for every level j and decodes m = Σ_j m·e_j. With the rewrite alone the new compiler released m next to m·e_j, so the class K and the class K+[E] both paid, and `structuredFactorSetParity` ran 1.20–1.40× over the old map. The compiler now:

- slices a row term m into Σ_{c∈C} m·e_c only when some m·e_c is already requested (`momentSliceTargets`, `momentSliceSelect`; factors in turn by `momentSlicePlan`);
- proves the slice with `MomentIndicators.partition` (exactly one level is hot on member rows) and `MomentStatRequest.slice_value`, folded into `rewrite_sound`;
- seeds the sliced per-level terms, normalized and deduplicated, as the first physical coordinates (`seed` of `proposeMomentStatViews`), so m is decoded from them instead of released.

Results: workload 4 free r² 5 and variance 165, equal to the row family; fixed 14 and 392 against 448 (0.875). Every Part D fixture is at or below the old map (`family_parity.md`).

## P4: compact Gram scaling

Two parts:

1. **Ordering-aware S.** The row certificate groups monomials by field class and takes, per class, the maximum of w_m divided by the number of orderings of m that keep its field pattern. This is sound because the orderings of one monomial have equal value, and the certificate checks that the orderings listed across a class do not overlap. For a request that includes both x_i·x_j and x_j·x_i the off-diagonal then pays once.
2. **Compact gains.** `MomentTableProgram.compactGains` gives each `.physical` coordinate the gain k / sqrtUpper(k) ≤ √k, where k is its number of orderings. The experiment compiles twice: once to read the layout, then again with these gains. Gains stay an explicit input to the compiler.

## Results after row maps, P3 and P4 (Part B, d = 1)

Variance is map(1)² times the squared decoder weights. The row family is the stage 0 baseline.

| Workload | Ideal r² | Variance | Row family | Ratio |
|---|---|---|---|---|
| 1 scaler | 21 | 189 | 189 | 1.000 |
| 2a Gram, vector X, intercept | 26 | 442 | 442 | 1.000 |
| 2b Gram, vector X, no intercept | 20 | 220 | 220 | 1.000 |
| 2c Gram + y², vector X | 27 | 486 | 486 | 1.000 |
| 2d Gram, unit scalars, intercept | 20 | 400 | 400 | 1.000 |
| 2e Gram, unit scalars, no intercept | 14 | 196 | 196 | 1.000 |
| 2g complete Gram, unit scalars | 21 | 441 | 348.04 | 1.267 |
| 2h complete Gram, 8 features | 55 | 3025 | 2569.16 | 1.177 |
| 2f scalar radius 2 | 245 | 4900 | 4900 | 1.000 |
| 3 clipped design | 521 | 8857 | 8857 | 1.000 |
| 4 factor + numeric | 8 (5 after the slice) | 168 (165) | 165 | 1.018 (1.000) |
| 5 weighted Gram, vector X | 234 | 3978 | 3978 | 1.000 |
| 5b weighted, unit scalars | 180 | 3600 | 3600 | 1.000 |
| 5c weighted, scalar radius 2 | 2205 | 44100 | 44100 | 1.000 |
| 6 IV reduced design | 18 | 324 | 324 | 1.000 |

- Every decode check passes. The "row cert" column (an independent Rat estimate, now ordering-aware) matches the proven energy on every workload.
- The 26 Lean regression files pass. `#print axioms OpenDP.compileMomentTable?` gives [propext, Classical.choice, Quot.sound].
- Remaining gaps: 2g and 2h need P5, and workload 4 is at 1.018×. For fixed-size workloads, see P2 below.

## P2: fixed-size replacement

**Where.** `momentRowSpread`, the `spread` fields of `MomentRowCertificate` and `momentStarShape` are in `MomentRowBound.lean`. `momentStatRows_spread` and the `fixed` argument of `momentStatEnergy` are in `MomentStatCompiler.lean`.

**Idea.** On a domain with a fixed row count (`d.rowCount = some n`), close tables split as x ~ c++a and y ~ c++b with |a| = |b| ≤ ⌊T/2⌋. The changed rows pair up, so the row-only coordinates move by at most ⌊T/2⌋ · sup‖φ(r) − φ(r')‖. The certificate's `spread` bounds Σ_c (φ_c(r) − φ_c(r'))² over pairs of member rows, using the same Cauchy–Schwarz and class regrouping as the one-row bound:

- **Plain.** Each class pays its largest weight per ordering times `replacementSqBound`. Constants cancel (0); a class with a sign certificate pays 2·sq, any other class 4·sq.
- **Star (one center field c).** This generalizes the old `makeStarMomentBlock?`. Let a = |⟨x_c,y_c⟩|/r_c². The replacement change of a complete product is at most 2·sq·(1 − Π normalized dots) (`replacement_normalized_le`). From that:
  - the center's Gram [c,c] moves by at most 2·sq·(1 − a²);
  - a class containing c without a sign certificate moves by at most 2·sq·(1 + a);
  - other classes keep their plain bound.

  The total is quadratic in a, and its exact maximum on [0,1] is `momentStarDiameterSq`. The certificate takes the minimum of the plain bound and every center. Unlike the old star, it does not require every class to be star-shaped.

The energy takes min(per-term, T²·S, ⌊T/2⌋²·spread) on row-only coordinates when the row count is fixed. The range M is still computed without the fixed flag, against the empty table.

**Results (Part C: fixed size, n = 10⁴, d = 2, i.e. one replacement), including P5 below.** Decodes match the row family at 8 rows on every workload.

| Workload | Ideal r² | Variance | Row family | Ratio |
|---|---|---|---|---|
| 1 scaler | 40.5 | 324 | 324 | 1.000 |
| 2a Gram, vector X, intercept | 52 | 832 | 832 | 1.000 |
| 2b Gram, vector X, no intercept | 40.5 | 445.5 | 445.5 | 1.000 |
| 2c Gram + y², vector X | 52.67 | 895.3 | 918 | 0.975 |
| 2d Gram, unit scalars, intercept | 36 | 576 | 1444 | 0.399 |
| 2e Gram, unit scalars, no intercept | 36 | 396 | 784 | 0.505 |
| 2g complete Gram, unit scalars | 36 | 585 | 585 | 1.000 |
| 2h complete Gram, 8 features | 100 | 4650 | 4650 | 1.000 |
| 2f scalar radius 2 | 816 | 15504 | 18544 | 0.836 |
| 3 clipped design | 2000 | 32000 | 32000 | 1.000 |
| 4 factor + numeric | 22 (14 after the slice) | 440 (392) | 448 | 0.982 (0.875) |
| 5 weighted Gram, vector X | 630 | 10710 | 10710 | 1.000 |
| 5b weighted, unit scalars | 630 | 12600 | 14400 | 0.875 |
| 5c weighted, scalar radius 2 | 7650 | 153000 | 176400 | 0.867 |
| 6 IV reduced design | 36 | 531 | 1156 | 0.459 |

Without the star bound, the vector workloads stood at 1.19–1.31×.

- **Below 1.** The scalar workloads and workload 4 do better than the row family, which uses per-term scalar certificates there; the class regrouping applies to replacements too.
- **2a, 2c and 3.** With star alone these stood at 1.04×, 1.04× and 1.008×. The old row family maximizes over two field angles at once (`makeTwoFieldMomentBlock?`). That is now a fourth candidate, the **two-field box**. For a pair of fields (i, j) with every class in {[], [i], [j], [i,i], [j,j], [i,j], [j,i]}, the replacement change is at most 2·Σ_K w_K·(1 − Π normalized dots). That is a quadratic in the two angles u, v, and its exact minimum over [−1,1]² is `momentBoxMinimum`. The certificate tries every pair. With it, 2a gives 52 (the old value), 3 gives 2000, and 2c gives 52.67 against the old 54.

## P5: joint replacement for unit coordinates (fixed size)

**Where.** `momentJointSpread?` is in `MomentRowBound.lean` and is a third candidate for the certificate's `spread`, next to plain and star. `momentJointGain` and the square gains in `compactGains` are in `MomentStatCompiler.lean`.

**Idea.** This is the old `certifyJointReplacement` theorem (`jointReplacement`), applied as a subset bound rather than a pattern match. Suppose the row-only monomials have degree ≤ 2 and read q ≥ 3 coordinates of magnitude ≤ 1. Then:

- non-squares embed injectively into the distinct pairs of (1,x);
- squares embed into the coordinates' squares;
- constants cancel.

With c the largest non-square weight and k = max(1, largest square weight / c) ≤ `jointSquareLimit q`, the spread is at most c·((q+1)² − parity(q)). The bound does not need the request to be a complete Gram, so it also fires on 2d, 2e and 6, which is why they drop well below the row family.

**Gains.** At a fixed row count, `compactGains` gives squares the gain v = L/sqrtUpper(L) ≤ √L, where L = `jointSquareLimit q`. It does so only when the joint value attains the first pass's one-replacement energy; otherwise workload 4 regresses (1.10× instead of 0.98×). Decoded square variance drops by v², which reproduces the row family's 585 on 2g (v = 2) and 4650 on 2h.

**Changes to the old module.** `jointPairs` and `jointSum` in `MomentJoint.lean` lost `private` and gained `@[expose]`, and `jointReplacement` lost `private`. Nothing else in that module changed.

**Free size: deferred.** At free size the row family's gain (1.18× on 2h, 1.27× on 2g, variance only) comes from `planJointDeficit?`. It mixes mass and squares into new coordinates and has its own add-energy proof (`jointAddBound`). Diagonal gains cannot reproduce it: at x = ±1 the add energy is 16 + 5v², which exceeds 21 for any v > 1. Porting it needs a non-diagonal output basis plus a certificate for that one encoding, which is a feature-specific constructor. It is left out deliberately.

## Cap-one rewrite

With an outer singleton, a term whose inner product is constant per row is already folded by normalization. The keyed case (at most one row per group) needs a per-group row-cap invariant on the domain. No current fixture needs it, so it is deferred.

## Deferred

- **Grouped P1** (keyed outer groups with a vector field, which generalizes the Fin 2 lemmas to Fin p): no current fixture needs it. On Part A the new map is already below the old one, which includes `momentPairJointEnergy?`. Port it if a step 4 family fixture regresses.
- The exclusive-diagonal reach (min(T, c·G)) is used only by the per-term bound, not by the row bound. Row moments have an outer singleton, so it does not apply to them.
