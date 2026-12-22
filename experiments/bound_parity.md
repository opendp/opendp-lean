# Stage 0: bound parity and weighted-mass spike

Dec 22, 2026. Base commit `f1f568d` on `moments-fit-consolidation`. This is the risk gate in `MOMENT_MODEL_DESIGN.md`. No production code or tests changed. The three files below run against the existing build (`lake build OpenDP` was a no-op):

```
lake env lean experiments/BoundParity.lean      # parity table, ~15 s
lake env lean experiments/LagWindowMass.lean    # lag-one check
lake env lean experiments/WeightedMassSpike.lean
```

## Summary

- **Parity holds where the row family uses per-term certificates:**
  - scalar fields of any radius;
  - the incomplete unit-scalar Gram;
  - the IV reduced design on scalar fields;
  - weighted Grams on scalar fields.
- **The person family is looser everywhere the row family uses a structured certificate.** Variance ratios at distance 1 run from 1.18× to 8.8×. With a fixed dataset size the ratios at distance 2 reach 13×. The large gaps come from vector-packed fields (the sklearn wrappers), the clipped design field and factor indicators.
- **Five certificates must be ported** before the row family is deleted. The list is at the end.
- **The lag-one check passes.** A windowed term with mass counted over raw rows reproduces `MomentLagAtom.value` on all 490 atom×fixture pairs. Counting mass over complete windows would differ on 220 of them.
- **For unnormalized lag atoms (divisor `none`), the lag contraction certificate does not beat the pair bound.** Pooled pair terms on the complete-window sample decode the same statistics with 0.06–1.0× the variance. Normalized lag atoms remain open until stage 3.
- **The weighted-mass spike succeeded.** With weights in [0, W], inserting a person moves a weighted-mass normalized pair term by at most 3·b·W·A·B. This holds with private keys shared across people. For a structural outer key (outer group = privacy unit) the bound is b·W·A·B. The proof has no `sorry` and uses only the three permitted axioms. Per-key weighted terms can use the normalized-pair route, so the fallback (releasing weighted sums and mass separately) is not needed.

## Method

For each workload the same logical statistics, the row layout's ordered summary monomials, are compiled two ways.

- **Row family.** `ffiMakeFitLayout` on a `.momentRows` space, exactly as production builds it: raw input, clip or factor map, planned blocks, decoder. Ideal block bounds come from `planCertifiedRowMoments?` on the same requests over the mapped domain.
- **Person family.** The monomials are lowered by `bindFitSingletonProducts?` (outer group `singleton`). They are then compiled by `compileEqualityMomentsProfileWithEval?` on the person domain over the mapped fields, with at most one row per person (L1 = 1, `momentDatasetDomain (momentDatasetDomain row 1 false) n fixed`).
- **Clip and factor.** The person side has no clip or factor map. It is compiled on the mapped domain: the clipped vector field with the clip radius, or the appended one-hot field of radius 1. This is the bound the design's "one row map inside each person" would see.
- **Gate.** Each workload decodes an 8-row fixture at scale zero on both sides. The decoded logical statistics agreed (relative 1e-9) for every workload, so both sides compute the same statistics.
  - On a fixed-size domain a dataset must have exactly n rows, so the gate for fixed rows runs the same workload built with n = 8.

**Measures.**

- **map(d):** the stability map at symmetric distance d, including the rounding allowance.
  - With a fixed size, d = 1 is unreachable. That map is only a rounding allowance and is shown as "—"; compare at d = 2.
- **Variance ratio:** (person map² · Σ decoder weight²) / (row map² · Σ decoder weight²), summed over all logical statistics. It is the ratio of total decoded noise variance at equal privacy. This differs from map² when encodings decode with different weights, for example the compact Gram's √2-scaled off-diagonals or the joint row-norm encodings.
- **Ideal squared radius:** the certified add/remove energy before rounding.

The results were run at n = 10⁴ and n = 10⁶. The two agree to six significant digits, because the rounding allowance is negligible at both sizes, so only n = 10⁴ is shown. p = 4 features unless noted. "Vector X" is one field of width 4 and radius 2, as the sklearn wrappers pack it. "Scalar fields" are one field per column, as the formula path packs them.

## Results (n = 10⁴)

| Workload | Size | Row map(1) | Row map(2) | Person map(1) | Person map(2) | Map ratio | Variance ratio | Row ideal r² | Person ideal r² |
|---|---|---|---|---|---|---|---|---|---|
| 1 Scaler: sums and squares, vector X | free | 4.583 | 9.165 | 5.745 | 11.489 | 1.25 | 1.57 | 21 | 33 |
| | fixed | — | 6.364 | — | 11.314 | 1.78 | 3.16 | 20 (repl. 40.5) | 32 |
| 2a Gram, vector X, intercept | free | 5.099 | 10.198 | 7.071 | 14.142 | 1.39 | 2.26 | 26 | 50 |
| | fixed | — | 7.211 | — | 14.000 | 1.94 | 4.48 | 25 (repl. 52) | 49 |
| 2b Gram, vector X, no intercept | free | 4.472 | 8.944 | 5.657 | 11.314 | 1.26 | 2.04 | 20 | 32 |
| | fixed | — | 6.364 | — | 11.314 | 1.78 | 4.02 | 20 (repl. 40.5) | 32 |
| 2c Gram with y², vector X | free | 5.196 | 10.392 | 7.141 | 14.283 | 1.37 | 2.20 | 27 | 51 |
| | fixed | — | 7.348 | — | 14.142 | 1.92 | 4.36 | 26 (repl. 54) | 50 |
| 2d Gram, unit scalars, intercept | free | 4.472 | 8.944 | 4.472 | 8.944 | 1.00 | 1.00 | 20 | 20 |
| | fixed | — | 8.718 | — | 8.718 | 1.00 | 1.00 | 19 (repl. 76) | 19 |
| 2e Gram, unit scalars, no intercept | free | 3.742 | 7.483 | 3.742 | 7.483 | 1.00 | 1.00 | 14 | 14 |
| | fixed | — | 7.483 | — | 7.483 | 1.00 | 1.00 | 14 (repl. 56) | 14 |
| 2f Gram, scalars of radius 2, intercept | free | 15.652 | 31.305 | 15.652 | 31.305 | 1.00 | 1.00 | 245 | 245 |
| | fixed | — | 31.241 | — | 31.241 | 1.00 | 1.00 | 244 (repl. 976) | 244 |
| 2g Complete Gram (with y²), unit scalars | free | 4.583 | 9.165 | 4.583 | 9.165 | 1.00 | 1.27 | 21, joint row-norm | 21 |
| | fixed | — | 6.000 | — | 8.944 | 1.49 | 2.74 | 35 (repl. 36), joint | 20 |
| 2h Complete Gram, unit scalars, p = 8 | free | 7.416 | 14.832 | 7.416 | 14.832 | 1.00 | 1.18 | 55, joint row-norm | 55 |
| | fixed | — | 10.000 | — | 14.697 | 1.47 | 2.51 | 99 (repl. 100), joint | 54 |
| 3 Clipped design (radius 2; 4 scalars of radius 10) | free | 22.825 | 45.651 | 41.629 | 83.259 | 1.82 | 3.91 | 521 | 1733 |
| | fixed | — | 44.721 | — | 83.235 | 1.86 | 4.11 | 520 (repl. 2000) | 1732 |
| 4 Factor with 5 levels, plus one numeric | free | 2.236 | 4.472 | 4.243 | 8.485 | 1.90 | 2.95 | 5 | 18 |
| | fixed | — | 4.000 | — | 8.246 | 2.06 | 3.95 | 5 (repl. 16) | 17 |
| 5 Weighted Gram, vector X, weight ≤ 3 | free | 15.297 | 30.594 | 41.785 | 83.570 | 2.73 | 8.78 | 234 | 1746 |
| | fixed | — | 25.100 | — | 83.570 | 3.33 | 13.04 | 234 (repl. 630) | 1746 |
| 5b Weighted Gram, unit scalars, weight ≤ 3 | free | 13.416 | 26.833 | 13.416 | 26.833 | 1.00 | 1.00 | 180 | 180 |
| | fixed | — | 26.833 | — | 26.833 | 1.00 | 1.00 | 180 (repl. 720) | 180 |
| 5c Weighted Gram, scalars of radius 2, weight ≤ 3 | free | 46.957 | 93.915 | 46.957 | 93.915 | 1.00 | 1.00 | 2205 | 2205 |
| | fixed | — | 93.915 | — | 93.915 | 1.00 | 1.00 | 2205 (repl. 8820) | 2205 |
| 6 IV reduced design (x, d; z1, z2), unit scalars | free | 4.243 | 8.485 | 4.243 | 8.485 | 1.00 | 1.00 | 18 | 18 |
| | fixed | — | 8.246 | — | 8.246 | 1.00 | 1.00 | 17 (repl. 68) | 17 |

Map and variance ratios are at d = 1 for free rows and at d = 2 for fixed rows. The full table, including physical widths and the gate, is printed by `BoundParity.lean`. Physical widths match in every workload except the factor (row 17, person 27).

### Where each gap comes from

1. **Field-product block certificate.** This affects workloads 1, 2a–2c, 3 and 5.
   - The row family certifies every complete product of fields (`MomentProductBlock.energy_le`, `MomentBlocks.lean:341`) at the product of the squared field radii. Examples are [X], [X,y], [w,X] and [w,X,y].
   - The pair family's joint certificate (`momentPairJointEnergy?`) only accepts requests whose left and right monomials have the same field list.
     - Sums (right side empty), cross-products X·y and anything with a weight factor fall back to per-term scalar radii, summed in squares.
     - In 2a this gives 4 × 2² = 16 for the X sums against 4, and the same for X·y, so the ideal radii are 50 against 26.
     - In 5, every term carries w and all 20 coordinates are scalar.
   - On scalar fields the row family also uses per-term certificates. So weighted Grams on scalar fields (5b, 5c) are at parity, and the gap is specific to vector-packed and mapped fields.
   - *Inferred:* with this certificate the person ideal radius in 1, 2a–2c, 3 and 5 equals the row ideal, because the row bound in those workloads is exactly a sum of product-block bounds.
2. **Compact Gram encoding.** This only affects variance.
   - The row family releases a field's Gram with off-diagonals scaled by √2 (`rowGramOffScale`), at the same energy as the symmetric product.
   - Off-diagonals then decode at half the variance: Σ weight² is 17 against 20 in 2a.
   - After item 1, this alone leaves 2a at a variance ratio of about 1.18.
3. **Fixed-size replacement certificate.**
   - The row family certifies a replacement diameter of 2·sqBound for product blocks with nonnegative inner product (`MomentProductBlock.replacement_energy_le`, `CertifiedMomentBlock.replacementSqBound`).
   - The person family has only an add/remove radius, so its map at d = 2 is 2C.
   - Per-term scalar blocks gain nothing from replacement, (2b)² = 4b², so 2d–2f and 6 stay at parity when fixed.
   - The fixed rows of 1, 2a–2c, 3 and 5 show this on top of item 1. For 2a, the variance ratio rises from 2.26 (free) to 4.48 (fixed).
   - `MomentDatasetProgram` has no replacement field, so porting this also changes that structure.
4. **Joint row-norm encodings.** These are `jointRowMoments?` with `planJointDeficit?` and `planJointReplacement?` (`RowMomentPlan.lean:726`).
   - They fire only when every field is `⟨1,1,false⟩`, there are at least 3 fields, and the Gram block is complete, including the mass and y².
   - Free: the map is equal but decoded variance is 1.18–1.27× lower on the row side.
   - Fixed: the replacement encoding gives a 1.47–1.49× smaller map.
   - Without y² (2d, 2e) the encoding does not fire and the two sides are at parity.
5. **One-hot factor identities.** This affects workload 4.
   - The row family reduces factor products by partition identities: e_j·e_k = 0, e_j² = e_j, and product slices (`factorReduce`, `factorFitRequests`, `FactorRows.lean:254`; `rowProductSlice`, `RowMomentPlan.lean:124`).
   - The pair compiler treats indicator products as independent atoms. It releases 27 coordinates against 17, including identically zero e_j·e_k, at an ideal radius of 18 against 5.
   - This is a domain-aware rewrite rule, the same kind as the cap-one rule in the design, plus a slice certificate.

## Lag-one check (`LagWindowMass.lean`)

**Reference semantics.** The windowed term's semantics is written independently of the lag executor:

- **Window:** complete windows over lags {0,1}. A window exists when the anchor row is the only row of its person at time t, and exactly one row of that person is at t+1.
- **Offsets:** the left monomial reads the anchor and the right monomial reads its successor.
- **Inner group:** both rows must agree on the inner group.
- **Mass:** the number of raw rows in the anchor's outer group. A singleton has mass 1. Rows at duplicated times count in the mass but form no window.

**Mapping from `MomentLagAtom`:**

- divisor `none` / `person` / `key` / `dataset` ↦ outer group `singleton` / `privacyUnit` / `key k` / `all`;
- key `some k` ↦ inner group `key k`.

**Fixtures** (copied from `tests/moment_pair_compiler.lean`):

- `regressionFixture` and its reverse;
- `layoutA` and `layoutB`;
- the different-site duplicate;
- a new same-site duplicate time;
- the three single-person deletions;
- the empty dataset.

**Atoms:** all four divisors, with and without a key, × seven monomial pairs.

**Result:**

- 490 checks, 313 of them nonzero.
- With mass counted over raw rows, there are 0 mismatches.
- With mass counted over complete windows, 220 differ. Example: the person-normalized x·lag(y) on `regressionFixture` is 4 with either the lag atom or raw-row mass, and 6 with window mass.

The decided estimand is therefore expressible through the mass extension. The term needs the inner group to compare the two window rows, not only the anchor.

### Lag contraction versus pair bounds (divisor `none`)

The design ports the lag contraction certificate (`momentLagJointEnergy?`) only "if it beats the pair bounds". For divisor `none`, the outer group is a singleton, so raw-row mass and window mass are both 1. This makes the case measurable today.

**Setup.**

- Each symmetric lag contraction l_t·r_(t+1) + r_t·l_(t+1) is compiled two ways on the same timed person domain:
  - as a raw lag request (`MixedFitWorkload.compileRaw?`, the existing lag certificates);
  - as pooled pair terms over window-local fields {x, y at lag 1; x, y current} on the complete-window sample (`PersonFitEqualityWorkload` with `.windows`).
- Fields are x ∈ [−4, 4] and y ∈ [−16, 16]. There are 1,000 people.
- The fixture is the `laggedSiteMoments` batch, which includes duplicate and missing times. It decodes identically on both sides.

| Lag statistic | Row cap b | Lag map(1) | Window-pair map(1) | Variance ratio, window/lag |
|---|---|---|---|---|
| count | 4 | 8 | 6 | 0.56 |
| count | 16 | 32 | 8 | 0.06 |
| x·lag(x) | 4 | 64 | 96 | 0.56 |
| x·lag(x) | 16 | 64 | 128 | 1.00 |
| x·lag(y) | 4 | 512 | 384 | 0.56 |
| x·lag(y) | 16 | 2048 | 512 | 0.06 |
| {1, x, y} lag Gram (6 statistics) | 4 | 1154.2 | 1589.3 | 0.95 |
| {1, x, y} lag Gram (6 statistics) | 16 | 2350.9 | 2119.0 | 0.41 |

**How to read the maps.** Maps are not comparable entry by entry. The two sides scale their physical coordinates differently: the lag side releases one orientation and decodes it with weight 2. The variance ratio is the comparison at equal privacy.

**Conclusion.**

- For unnormalized lag atoms, the pair compiler on the window sample is never worse on these fixtures, and is often much better.
- Normalized lag atoms (divisor `person` or `key`) cannot be compared until the raw-mass windowed term has a certificate (stage 2/3).

## Weighted-mass spike (`WeightedMassSpike.lean`)

**Statistic.** The statistic is the weighted analog of the shared-key normalized pair term, with the convention x/0 = 0:

  Σ_g Σ_h (Σ_{(g,h)} w·a)(Σ_{(g,h)} w·b) / Σ_g w

**Assumptions:**

- Weights lie in [0, W], with no lower bound, so groups of zero mass occur.
- The unweighted endpoints are bounded: |a| ≤ A and |b| ≤ B.

**Proved:**

| Theorem | Statement | Count-case analog |
|---|---|---|
| `weightedInsert_core` | Inserting one row of weight w moves its group's term by at most 3·w·A·B. This covers zero mass before insertion. | `momentGroupedGram_insert_cross` (3·A·B) |
| `weightedGram_insert_row` | The same bound for the whole statistic: only the row's outer group changes. | — |
| `weightedGram_insert_unit_capped` | One person with at most b rows moves it by at most 3·b·W·A·B. Outer and inner keys are shared. | `momentSharedGram_append_cross` |
| `weightedGram_insert_fresh` | A person whose rows form a new outer group (outer = privacy unit) moves it by at most (Σ w)·A·B ≤ b·W·A·B. | The structural factor 1 |
| `weightedGram_roster` | The value is unchanged by any finite superset of the outer and inner keys present: empty groups give 0/0 = 0 and empty buckets give 0. | — |
| `weightedStat_insert_unit` | Headline. The statistic over the dataset's own private keys moves by at most 3·b·W·A·B when one person with at most b rows is inserted. | — |

`#print axioms` reports `[propext, Classical.choice, Quot.sound]` for all of them.

**Correction to the design text.** The design says inserting a person "moves a weighted mean by at most w·B/(M+w) ≤ B (*inferred*)". That is a factor of 2 short: |x − m| can reach 2B. The file includes a numeric counterexample, with M = w = B = 1 and the mean moving by 1 > 1/2. The released statistic is not a mean in any case. It is the normalized product above, and its bound has the count case's shape with W in place of 1. This conclusion is unaffected.

**Limits:**

- Keys are private and shared across people. The roster lemma reduces the statistic over each dataset's own keys to one common roster, so no public key list is assumed.
- It is not wired into `momentPairScalarEnergy?` or a compiler. That is stage 3.
- The tightness of 3·W·A·B was not studied.
- A product-basis (joint) version for weighted mass was not attempted.

## Certificates to port (fixed list)

**Ordering rule.** Priority is set by the variance ratio and by how common the workload is. Ratios are person/row at equal privacy, from the table above.

| # | Certificate (row source) | Workloads | Variance ratio | Priority |
|---|---|---|---|---|
| P1 | Field-product block over pair terms, for any complete field product, including one-sided, mixed-field and weight-prefixed monomials. Source: `MomentProductBlock.energy_le`, `.product` blocks. Generalizes `momentPairJointEnergy?`. Needed for fields wider than one coordinate: vector-packed fits (the sklearn wrappers), the clipped design and factor indicators. Scalar-field formula fits, weighted or not, are at parity. | 1, 2a–2c, 3, 5; the numeric part of 4 | 1.57–8.78 (free) | 1 |
| P2 | Fixed-size replacement diameter. Source: `MomentProductBlock.replacement_energy_le`, `CertifiedMomentBlock.replacementSqBound`. Needs a replacement radius in `MomentDatasetProgram`. | Fixed rows of 1, 2a–2c, 3, 4, 5 | About 2× on top of P1 | 2 |
| P3 | One-hot factor rewrite (e_j·e_k = 0, e_j² = e_j) as a domain-aware rewrite rule, plus the product-slice certificate. Source: `factorReduce`, `factorFitRequests`, `rowProductSlice`. | 4 | 2.95 (free), 3.95 (fixed) | 2 |
| P4 | Compact Gram off-diagonal scaling as per-coordinate gains, certified by a weighted contraction (`momentWeightedContraction?` exists in the pair joint path). Source: `makeCompactGramEncoding?`, `rowGramOffScale`. | 2a–2c, 3, 5 (Gram part) | About 1.18 after P1 | 3 |
| P5 | Joint row-norm encodings for complete unit-scalar Grams. Source: `jointRowMoments?`, `planJointDeficit?`, `planJointReplacement?`. | 2g, 2h | 1.18–1.27 (free), 2.5–2.7 (fixed) | 4 (narrow: needs all-`⟨1,1,false⟩` fields with mass and y²) |

**Not needed:**

- per-term scalar certificates on scalar fields (2d–2f, and weighted 5b, 5c);
- IV on scalar fields (6);
- the lag contraction certificate for unnormalized lag atoms (divisor `none`). The window-pair route decodes the same statistics at 0.06–1.0× the variance.

**One open, conditional item.** Lag contraction for normalized lag atoms (divisor `person` or `key`) is ported only if it beats the raw-mass windowed term's bound on the mixed lag fixtures. That bound does not exist until stage 2/3, so this is decided in stage 3. Apart from this item, the list is fixed.

**Out of scope:** the L0 and L∞ certificates are new theorems, not ports.

**Caveats:**

- One fixture shape per workload, at p = 4 (and p = 8 for 2h).
- The variance ratio sums all logical statistics with equal weight. A solver weights them differently.
- The P1 effect is inferred from the row block bounds. It is not measured, because the certificate does not exist on the pair side yet.

Stopped here for review before stage 1.
