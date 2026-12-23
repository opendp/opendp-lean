# Stage 3 step 2: the compiler pipeline

Module: `OpenDP/Transformations/MomentStatCompiler.lean`. Run: `lake env lean experiments/MomentCompiler.lean` (about 14 s).

## What it builds

`compileMomentTable? d logical allocation` takes a `MomentTableDomain`, a list of logical statistic requests (each a list of `MomentStatTerm`s with coefficients), and the usual allocation. It returns a `MomentTableProgram`, which contains the layout, an energy function, a roundoff allowance, and a `Transformation` from `MomentTableDomain` with `MomentBoundsDistance` to `FloatArrayDomain` with `L2Distance Rat`.

The pipeline:

1. **Normalize.** Each term becomes the representative term of its atom (`MomentTermAtom.toTerm`): a row is an outer singleton, a diagonal is an inner singleton, a pair stays as it is. `representative_value` proves this keeps the value.
2. **Eliminate and check.** Elimination reuses the generic `proposeMomentLinearViews`, which only searches. `certifyMomentStatView?` checks each view it proposes against the term values, so the proof does not depend on the search.
3. **Gains.** `MomentPairAllocation.gains?`, unchanged.
4. **Map.** The map is a function of the bounds set: bs ↦ sqrtUpper(energy bs) + 2E. Energy is the sum, over physical requests, of (Σ|coef|·radius)², where each radius is the step 1 per-term radius. Energy is computed on `momentCapped (2·maxRows) bs`, which appends an `{by: [], per_group: 2·maxRows}` bound so that a total always exists. That bound holds for every pair of members, so the proof needs nothing else.
5. **Execution.** Rows are decoded once from the batch (`MomentTableDomain.rows`). Each term runs through `momentSharedGram` on tagged or paired rows, or through a plain list sum (`MomentStatTerm.run_eq`). Rounding is accounted for once. The range M is `close_le` comparing the batch with the empty batch under the empty bounds set.

The compiler refuses a request when a term is unsupported (weighted mass, or a sample that is not raw rows; that is step 3 work), when a field radius is negative, or when M exceeds `momentMaxFinite`.

`#print axioms OpenDP.compileMomentTable?`: [propext, Classical.choice, Quot.sound].

One change to existing code: four lemmas in `MomentPairStability.lean` are no longer `private` (`momentAbsListSum_le`, `momentGroupedGram_cross_le`, `momentGroupedGram_insert_cross`, `momentSharedGram_append_cross`).

## Part A: grouped fixture

This is the 105-statistic person-lag regression from `tests/moment_pair_compiler.lean`. The table has three equality keys (person, site, time), the same field domain, and a 9-row cap. The bounds are `{by: [person], num_groups: k, per_group: 3, exclusive}`.

Both old and new have physical width 46.

| batch | member | exact decode = dense reference | released decode near reference |
|---|---|---|---|
| fixture | true | true | true |
| empty | true | true | true |
| without person 0 | true | true | true |
| without person 1 | true | true | true |
| without person 2 | true | true | true |

| bounds | old ideal r² | new ideal r² | old map | new map |
|---|---|---|---|---|
| num_groups 1, per_group 3 (old d = 1) | 234829 | 233865 | 484.5916 | 483.5959 |
| num_groups 2, per_group 3 (old d = 2) | 939316 | 935460 | 969.1832 | 967.1918 |

The new map is slightly below the old one at both distances. On this fixture, the per-term radii (the exclusive diagonal reach in particular) beat the old minimum over its two branches. The old map is computed with an old symmetric distance d, which matches `num_groups d` here.

## Part B: stage 0 row-level workloads

The bounds are `{by: [], per_group: d}`, with n = 10⁴ and free size. Decoding was checked on 8 rows against the old row family (`ffiMakeFitLayout`, `fitPlanRows?`). Workloads 3 and 4 need lag and sample features that come in step 3, so they are left out.

| workload | width | decode = row family | ideal r² d=1 | ideal r² d=2 | map d=1 | map d=2 |
|---|---|---|---|---|---|---|
| 1 scaler | 9 | true | 81 | 324 | 9.0000 | 18.0000 |
| 2a Gram, vector X, intercept | 20 | true | 194 | 776 | 13.9284 | 27.8568 |
| 2b Gram, vector X, no intercept | 14 | true | 176 | 704 | 13.2665 | 26.5330 |
| 2c Gram + y², vector X | 21 | true | 195 | 780 | 13.9642 | 27.9285 |
| 2d Gram, unit scalars, intercept | 20 | true | 20 | 80 | 4.4721 | 8.9443 |
| 2e Gram, unit scalars, no intercept | 14 | true | 14 | 56 | 3.7417 | 7.4833 |
| 2g complete Gram, unit scalars | 21 | true | 21 | 84 | 4.5826 | 9.1652 |
| 2h complete Gram, 8 features | 55 | true | 55 | 220 | 7.4162 | 14.8324 |
| 2f Gram, scalars radius 2 | 20 | true | 245 | 980 | 15.6525 | 31.3050 |
| 5 weighted Gram, vector X | 20 | true | 1746 | 6984 | 41.7852 | 83.5703 |
| 5b weighted Gram, unit scalars | 20 | true | 180 | 720 | 13.4164 | 26.8328 |
| 5c weighted Gram, radius 2 | 20 | true | 2205 | 8820 | 46.9574 | 93.9149 |
| 6 IV reduced design | 18 | true | 18 | 72 | 4.2426 | 8.4853 |

At d = 1 the energies equal the Σρ² from step 1 Part B (`term_stability.md`), and at d = 2 they are exactly 4×, as expected. The vector-field rows (1, 2a–2c, 5) are still above the old person and row families (81 vs 33/21 on workload 1, for example). That gap is the missing joint same-field certificate and the P1–P5 blocks. It is step 3 work: nothing runs on the new compiler before step 4, so the gap causes no regression in the meantime.

## Scope

- Raw-row samples with unweighted raw-row mass only (the scope of step 1).
- No row maps (clip, factor) and no cap-one rewrite yet.
- No block certificates (P1–P5). P1 subsumes the joint same-field certificate.
