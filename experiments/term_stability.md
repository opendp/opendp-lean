# Stage 3, step 1: one statistic under the bounds distance

Dec 22, 2026. Module: `OpenDP/Transformations/MomentTermStability.lean`. Experiment: `experiments/TermStability.lean`.

Run:

```
lake env lean experiments/TermStability.lean
```

## What is proved

`MomentStatTerm.close_le`: tables `x` and `y` that are close under a bounds set `bs`, decoded row by row by any `φ`, give term values within `t.radius? bs A B`. It requires every row to have `|left| ≤ A` and `|right| ≤ B`. There is no `sorry`, and it uses only propext, Classical.choice and Quot.sound.

The radius is `factor · reach · A · B`. Here `T` is the derived total (`momentTotal?`) and `G` is the number of groups touched (`momentGroups?`) on the outer key columns.

| term (after normalization) | factor | reach |
|---|---|---|
| outer singleton (row moment) | 1 | T |
| inner singleton (diagonal) | 1 | T |
| diagonal, outer group exclusive | 1 | min(T, c·G), where c = 1 if left = right and 2 otherwise |
| pair, outer ++ inner key columns contain an exclusive grouping | 1 | T |
| pair, otherwise | 3 | T |

### How the bounds are proved

- **Through the unchanged rows.** The proof splits `x ~ c ++ a` and `y ~ c ++ b`. It then bounds the effect of inserting `a` into `c` and of inserting `b` into `c`, and adds the two. Since `|a| + |b| ≤ T`, the result is at most f·T·A·B.
- **Reuse of the existing Grams.** Each value is moved onto an existing occupied-key Gram:
  - pairs onto `momentSharedGram`, by encoding the outer and inner groups as two key columns;
  - diagonals onto `momentGroupedOccupied`.
  - Both Grams are invariant to row order. The shared-group 3× insertion bound is the existing `momentSharedGram_append_cross`, which I made public.
- **New bound for fresh inner buckets** (`momentSharedGram_fresh_cross`). An insertion where no inserted row shares an outer and inner bucket with an old row moves the Gram by at most m·A·B. The arithmetic is m²/(n+m) + nm/(n+m) = m.
  - Exclusivity supplies this condition through `momentExclusive_holds`.
  - The diagonal reaches it by tagging rows with their positions.
  - I checked it numerically first with a brute-force search in scratch (worst ratio exactly 1).
- **New bound for diagonals on exclusive outer groups** (`momentGroupedOccupied_exclusive`). Every touched group holds only changed rows, and its value is an average of products.
  - Each touched group therefore moves by at most 2·A·B.
  - When left = right the products are nonnegative, so each group moves by at most A·B.
  - The count over at most G groups gives the c·G reach. This fixes the person-normalized count (below).

## Part A: every shape against the old person-level radius

- **New bounds:** `{by: (id,), num_groups: k, per_group: b, exclusive}`, where k = 1 is set against old distance 1 and k = 2 against old distance 2.
- **Old radius:** the per-term radius with at most b rows per person, as `momentPairScalarEnergy?` computes it: `min` of the energy branch and `momentPairScalarRadius`. It is scaled by d.
- **Magnitudes:** |x| ≤ 2, |y| ≤ 1.
- **Cells:** read "b = 1 / b = 3".

| outer | inner | monomials | atom | old d=1 | new k=1 | old d=2 | new k=2 | ratio (both d) |
|---|---|---|---|---|---|---|---|---|
| singleton | any | x·y | row | 2 / 6 | 2 / 6 | 4 / 12 | 4 / 12 | 1 |
| all or site | singleton | x·y | diagonal | 5 / 15 | 2 / 6 | 10 / 30 | 4 / 12 | 0.40 |
| all or site | all or site | x·y | pair | 6 / 18 | 6 / 18 | 12 / 36 | 12 / 36 | 1 |
| all or site | person | x·y | pair | 5 / 15 | 2 / 6 | 10 / 30 | 4 / 12 | 0.40 |
| person | singleton | x·y | diagonal | 2 / 6 | 2 / 4 | 4 / 12 | 4 / 8 | 1 / 0.67 |
| person | all, site, person | x·y | pair | 2 / 6 | 2 / 6 | 4 / 12 | 4 / 12 | 1 |
| person | singleton | 1·1 (count) | diagonal | 1 / 1 | 1 / 1 | 2 / 2 | 2 / 2 | 1 |
| person | all | 1·1 | row | 1 / 3 | 1 / 3 | 2 / 6 | 2 / 6 | 1 |
| site | singleton | 1·1 | diagonal | 2 / 6 | 1 / 3 | 4 / 12 | 2 / 6 | 0.50 |

**No shape is worse than before, at either distance.**

- **Better:**
  - diagonals on shared groups (0.40×), because they no longer use the R² energy branch;
  - pairs whose inner group is the person (0.40×);
  - the person diagonal at b = 3 (0.67×).
- **The person-normalized count is at parity.** Before the exclusive-diagonal bound, its radius was T, which at b = 3 is 3× worse.

**What the bounds cover.** Under `exclusive`, an individual who changes any row is charged for all of their rows, both old and new, because their unchanged rows would share an exclusive group with the changed ones.

- `{num_groups: 1, per_group: b}` covers adding or removing one individual with at most b rows. It covers an edit only when old plus new rows come to at most b.
- Replacing all of a b-row individual's rows needs `per_group: 2b`, or `num_groups: 2`.

## Part B: stage 0 workloads at row level

The bounds are `{by: (), per_group: d}`, so T = d. Every statistic is a row moment with factor 1, so the per-term radius is d·A, the same as the old per-term scalar radius. The table sums squared per-term radii, with no joint or block certificates, and compares them with the ideal squared radii of the two old families at d = 1.

| workload | new Σρ² | person ideal r² | row ideal r² | new / person | new / row |
|---|---|---|---|---|---|
| 1 scaler, vector X | 81 | 33 | 21 | 2.45 | 3.86 |
| 2a Gram, vector X, intercept | 194 | 50 | 26 | 3.88 | 7.46 |
| 2b Gram, vector X | 176 | 32 | 20 | 5.50 | 8.80 |
| 2c Gram + y², vector X | 195 | 51 | 27 | 3.82 | 7.22 |
| 2d, 2e, 2f, 2g, 2h unit/radius-2 scalar Grams | = | = | = | 1 | 1 |
| 3 clipped design | 1877 | 1733 | 521 | 1.08 | 3.60 |
| 4 factor, 5 levels | 27 | 18 | 5 | 1.50 | 5.40 |
| 5 weighted Gram, vector X | 1746 | 1746 | 234 | 1 | 7.46 |
| 5b, 5c weighted Grams, scalar fields | = | = | = | 1 | 1 |
| 6 IV reduced design | 18 | 18 | 18 | 1 | 1 |

At d = 2 every new sum is 4× its d = 1 value. Both old maps also double.

**Where Part B has parity, and why the gaps are not losses.**

- **Parity:** wherever the old families certify per term. That covers all scalar-field workloads, including the weighted ones, and the IV design.
- **Gaps:** these come from certificates that combine several statistics, not from the single-term bound.
  - **Person family (1, 2a–2c, 3, 4):** this is the joint same-field certificate (`momentPairJointEnergy?`). The field-product block (P1) subsumes it.
  - **Row family:** these are P1–P5 from `bound_parity.md`.
- Both are step 3 work. Nothing runs on the new compiler before step 4, so step 2 does not need either certificate. P1 brings back the joint one.

## Scope and what is not covered

- **Raw rows with unweighted mass counted over raw rows only.**
  - `radius?` returns `none` for windows, weighted mass, and mass counted on another sample.
  - This leaves out the lag families, normalized lag atoms and weighted-mass normalized pairs. On the stage 0 records that means `LagWindowMass` and `WeightedMassSpike` are not reproduced yet.
- **Fixed-size replacement (P2) is absent.** Fixed-size workloads will be worse than the row family until step 3, as in stage 0.
- **The radius is per term, before the compiler combines terms.**
  - Step 2 will bound atoms. A normalized atom is itself a term: a row is outer singleton, a diagonal is inner singleton.
  - The left = right rule needs a diagonal's factor list split into equal halves. That covers counts and squares.
