# Stage 4: the reader

Done-when (stage 4): every existing projection and refit fixture is answered by the one read operation, and a duplicated statistic has lower reported variance than either copy.

Steps:
1. Release record and read operation.
2. Minimum-variance read.
3. Joint reads and visibility.
4. Port the projection and refit fixtures, and measure performance.

## Step 1: release record and read (`OpenDP/Transformations/MomentReader.lean`)

**Record.** A `MomentRelease` holds:
- blocks, each with physical requests (gains folded in), a draw and a Gaussian scale;
- the rewrite the blocks were compiled under, as data: one-hot fields and factor slices (`MomentTableProgram` now exposes them as `cols`, `slices` and `rewrite_eq`);
- the visible (block, coordinate) columns.

The record is a list of blocks from the start: one compile can already hold dependent coordinates, because a seeded per-level coordinate stays physical even when elimination reduces it to zero.

**Read.** `MomentRelease.read? S` runs these steps in order:
1. Rewrite the request.
2. Propose weights over the visible columns by exact elimination with the columns as seeds. This is search and is not trusted.
3. Check the weights with `certifyMomentStatView?`.
4. Decode only the columns the read uses.
5. Return the value and the variance: σ² times the combined squared weights, with weights on one column combined first.

A read is unavailable when the request is outside the visible span or a column it uses is not finite.

**Theorems** (axioms: propext, Classical.choice, Quot.sound):
- `MomentReading.sound`: the rewritten request equals the weighted columns on every table.
- `MomentRelease.read_value`: the value is the weighted exact decode, every column used is finite, and the variance is the formula above.
- `MomentRelease.ofProgram_read` (replaced in step 4 by `ofBlocks_read`): on a member table of a compiled program, the value is the request's value plus the weighted noise (decoded draw minus noiseless value) of the columns used.

There is no optimality theorem: choosing a read is search, and only the check is trusted.

**Experiment** (`experiments/MomentReader.lean`), on Part A's program (105 statistics, 46 columns) at scale zero:
- every statistic reads back near the dense reference, with the variance of the compile's own decoder row;
- 2·s3 − s17 reads exactly as that combination, with variance 4·1 + 2 = 6;
- Σx³ is unavailable;
- an infinite column fails exactly the reads that use it, and hiding a column makes exactly those reads unavailable (checked for each of the 46 columns);
- two blocks with σ 1 and 2 read the same values;
- all 105 reads take 141 ms with one block.

On a factor table with only per-level Σx released, the total Σx reads through the release's one-hot rewrite, and it is unavailable without the rewrite.

## Step 2: minimum-variance read

**Search.** `MomentRelease.search` runs once per release and returns:
- the identities among the columns: a column that elimination reduces to zero yields one;
- each column's noise variance;
- the inverse Gram matrix of the identities under those variances.

`read? S` takes the first solution w₀. It then moves w₀ within w₀ + N·c to the least Σ σⱼ² wⱼ² (exact generalized least squares) and checks the result. If that check fails, it falls back to checking w₀. Any `S` gives a sound read: the theorems quantify over `S`. The search data is passed explicitly because a `let` inside a closure was recomputed on every read (17.8 s for 105 reads before the change, 0.7 s after).

**Done-when test** (Part A, two blocks at σ 1 and 2):
- all 105 statistics read, with values near the reference;
- every variance is strictly below both copies;
- every variance is exactly 4/5 of the σ = 1 copy, which is 1/(1/1 + 1/4) (s3: 0.8 vs 1.0);
- 105 reads take 725 ms with 92 columns and 46 identities, including the search data.

**Parts and a total** (block 1 releases Σx and Σy, block 2 releases Σ(x+y), σ = 1). One identity is found, and the reconciled variance is 2/3 for each of Σx, Σy and Σ(x+y). Block 1 alone gives 1, 1 and 2.

## Step 3: joint reads and visibility

**Joint read.** `readJoint? S rs` reads each request and returns its value and weights. `momentJointCovariance` returns σ² summed over the columns of the product of the two combined weights. Reading each request separately loses nothing. Least-squares weights are linear in the request, so the vector of separate reads is the jointly minimum-variance read. The covariance is computed from the weights actually used, so it is correct whatever the search returned. Variance is now defined as a read's covariance with itself. `readJoint_spec` says that each entry is the read of its request.

**Visibility.** `project keep` keeps only the listed (block, coordinate) pairs among the visible ones. `project_columns` says that every column of a projection is a kept pair. A pair listed twice in `visible` is now one column. Before this fix it counted as two independent columns, which under-reported the variance.

**Checks** (Part A):
- The joint read of all 105 statistics has the variances on its covariance diagonal.
- For each of the 177 pairs with nonzero covariance, the single read of sᵢ + sⱼ has variance Cᵢᵢ + Cⱼⱼ + 2Cᵢⱼ.
- With two blocks at σ 1 and 2, the joint covariance is exactly 4/5 of one block's, entry by entry.
- Projecting the two-block release to block 0 gives exactly one block's variances, and projecting it to block 1 gives exactly 4 times those.
- Listing every column twice in `visible` leaves the variances unchanged.

Theorems use only propext, Classical.choice and Quot.sound.

## Step 4: blocks on one row map, fixture ports, performance

**Blocks share a row map.** A column is identified only by its symbolic request. Two clips of different radius both append their clip field at the same index, so their columns have equal symbols but measure different data. A record that held both would treat them as copies and average them. `experiments/ReaderPorts.lean` shows this: a raw two-block record reads 2.5 where the radius-1 clip gives 2 and the radius-2 clip gives 3.

Row maps are functions and cannot be compared at run time. So the constraint is carried in types:
- `MomentTableBlock d m` holds a program, its draw and its scale, plus `rows_eq`, which says the program reads the rows of `m`;
- `MomentRelease.ofBlocks` takes blocks on one `m`;
- `compileMomentTable?_rows` says the compiler keeps the map it is given;
- `MomentTableBlock.compile?` returns the program together with that proof.

The theorems:
- `read_noise`: on any data the rewrite is exact on, a read is the request's value plus the weighted differences of its columns from their requests' values.
- `ofBlocks_column`: each column of `ofBlocks` measures, on the rows of `m`, the noiseless coordinate of its own block (`MomentTableBlock.exact`, the ideal `momentStatExact` its transformation is released around). The proof uses that block's `rows_eq`.
- `ofBlocks_read`: on a member table, a read is the request's value plus Σ w × (the column's decoded draw − its own block's noiseless coordinate). So every term is a block's noise, not a bias.

Blocks on different maps are separate releases. The step 2 and step 3 two-block tests now build their releases with `ofBlocks`, and their results are unchanged.

**Fixture ports** (`experiments/ReaderPorts.lean`). Each port compiles the fixture's statistics on the table and releases them. The old consumer then asks for its logical statistics by index, and the new reader answers each one.

| fixture | result |
|---|---|
| `unitParity`, gain 1 / interleaved / gain 0.5: panel projection (mask 6) and refit | 9 panel statistics read exactly. The old consumer (`groupedPanelStatesValue?`) gives within / between slopes 5 / 19/5, and 53/13 / 13/3 interleaved, equal to old. The between statistics are exactly [18.5, 60.5, 200.5], or [14.5, 46.5, 152.5] interleaved. Variance at equal privacy is 1.000× old. |
| `unitParity` overflow branch (gain 0.5) | The largest finite float in any of the 13 columns fails no read; the old path failed the within state, because of its binary64 boundary. An infinite column fails exactly the reads that use it. |
| `unitParity`, `MixedFitLayout.select?` (no intercept, no blocks) | The old selector returns slots [9, 10, 11, 15]. The submodel's own 4 statistics read from the release equal the statistics at those slots, with variance 1.000× old. |
| `rowReleaseSlotChecks`: y1 ~ x and y2 ~ x, project to y2 ~ x | The release is projected to the 2 columns that y2 ~ x uses. On the projection, y2 ~ x reads exactly and y1 ~ x is unavailable. The slope equals the dense value, and variance is 1.000× old. |
| `groupedReleaseSlotChecks`: panel 7, project to pooled, one failed slot | The pooled model read alone equals the panel's pooled state. With the person x·x columns infinite, only the pooled state is available, as in the old test. |
| `fitRowBlockIsolation`: clipped and plain blocks | These are separate releases. The plain release answers 2 of the 5 clipped statistics (mass and Σy, which do not involve the clipped field), each equal to the clipped release's value (checked), and none that use the clip field. The old path refused all 5. |
| `laggedSiteMoments` (reader level, Python temporal data) | The ar1 release reads its own Gram exactly. The raw-row Gram and the lag-2 Gram are unavailable. The ar1 Gram reads exactly from the joint ar1 + gap + ar2 release. Raw and window samples in one release do not alias (n = 14 vs 12 windows). |

**Not ported, by design.** These test the old wire format and host plumbing, which the design deletes:
- kind numbers and malformed tags;
- width checks (`slots.push 0`);
- the `wrongSupport` and `bare` wire shapes;
- the rounded cache;
- `ffiProjectRetainedFit` space and kind arguments.

The roughly 150 Python `project`, `refit` and `project_moments` call sites, in 24 test functions, go through the plan and model host API, which belongs to stages 5 and 6. The reader-level cases they exercise are covered above:
- submodel selection;
- factor totals through the rewrite (step 1);
- panels;
- lags;
- local failure.

Their estimator and host assertions move with stage 5 (estimator fixtures) and stage 6 (host suites against the new exports).

**Performance.** Workload 2h has 55 statistics and 55 columns per block. The release is 1 to 4 copies at scales 1 to 4.

| copies | columns | identities | search | 55 reads |
|---|---|---|---|---|
| 1 | 55 | 0 | 2 ms | 127 ms |
| 2 | 110 | 55 | 278 ms | 692 ms |
| 3 | 165 | 110 | 1.7 s | 1.8 s |
| 4 | 220 | 165 | 5.0 s | 3.5 s |

On one factor block with k levels (per-level Σ1 and Σx, plus totals), the compile has no identities, so the search is negligible:

| levels | columns | identities | search | 3k+3 reads |
|---|---|---|---|---|
| 2 | 5 | 0 | 0 ms | 1 ms |
| 5 | 11 | 0 | 0 ms | 4 ms |
| 10 | 21 | 0 | 0 ms | 14 ms |
| 20 | 41 | 0 | 2 ms | 70 ms |

Part A has 105 reads: 141 ms over one block, and 0.7–1.0 s over two blocks with the search included. The mixed fixtures (13 columns) are instant. The search grows about cubically in the number of identities, because it inverts an exact rational Gram matrix. Reads grow about quadratically. Many re-releases of a large Gram would need a sparse or floating search. That is still sound, because only the check is trusted.

## Stage 4 against its done-when

- Partly met. Every Lean projection and refit fixture is answered by the one read operation. The Python `project`/`refit` call sites are moved to stage 6, whose done-when is those suites.
- A duplicated statistic has lower reported variance than either copy. Two blocks at σ 1 and 2 on one map give exactly 4/5 of the σ = 1 copy for all 105 statistics. Parts and their total reconcile to 2/3. The release behind that test is built with `ofBlocks`, so `ofBlocks_read` covers it, with each column's noise attributed to its own block.
