# Stage 3 step 4: family parity

Done-when (stage 3): for every existing family fixture, the new plan's decoded statistics match at scale zero and its privacy map is no larger at distances 0, 1, 2.

Run with `lake env lean experiments/MomentCompiler.lean` (Parts D–J) and `lake env lean experiments/MomentTemporal.lean` (Part K).

## Stage 3 against its done-when

**Decoded statistics.** Every ported fixture decodes exactly at scale zero (Parts A–K), and the old pipeline's decode agrees wherever it can be read.

**Maps no larger at distances 0, 1, 2.** This holds for the row and joint families (Part D), grouped windows (Part H), the keyed person, grouped and mixed fixtures (Part J, including cap 1 and a two-block mixed model at gain 8), and the temporal fixtures (Part K). Four exceptions remain, each one recorded:

| Where | Size | Cause |
|---|---|---|
| Part F, the whole lag request at person-exclusive k | 1.027× | The metric. New num_groups 1 admits a replacement; old d = 1 is add or remove only. Old d = 2 (a replacement) is 144 against new 74. The person-mean atom alone is 2×; the other atoms are below old. |
| Part J, three person fixtures | about 1e-15 relative | The rounding allowance is formed differently (not traced; left as is). |
| Part K2 at k = 0 | 0.83× (smaller) | Not an exception: listed because the ratio is printed. |
| Part B variance, 2g and 2h (free size) | 1.27×, 1.18× | Variance, not the map: free-size P5 was deferred in step 3. The maps are equal. |

**Not ported, by design.** The packed fixtures `packedTupleParity`, `groupedReleaseSlotChecks`, the timed and factored `packedMixedTupleParity`, `directSumPersonInvocation` and `nativeCalendarLagParity`. Their statistic shapes are in Parts I–K. What they test beyond that is packed key and factor decoding, native kernels (carrier) or release reads and refits (stage 4).

## Row and joint families (Part D)

Each fixture of `tests/moment_pair_compiler.lean` that the row and joint families compile is compiled by both stacks on its legacy row space. Maps are compared at `{by: (), per_group: k}` against the old map at k.

| Fixture | Width | Decode = old | Ratio k=1 | Ratio k=2 | No larger |
|---|---|---|---|---|---|
| rowParity single/joint (free) | 6 | yes | 1.000 | 1.000 | yes |
| packedFactorParity single/joint (free) | 21 | yes | 0.993 | 0.993 | yes |
| rowParity single (fixed) | 5 | yes | 0.559 | 0.972 | yes |
| rowParity joint (fixed) | 5 | yes | 0.559 | 1.000 | yes |
| packedFactorParity single/joint (fixed) | 20 | yes | 0.886 | 0.983 | yes |
| structuredFactorSetParity 1 single | 19 | yes | 1.000 | 1.000 | yes |
| structuredFactorSetParity 1 joint | 19 | yes | 0.905 | 0.905 | yes |
| structuredFactorSetParity 2 single/joint | 33 | yes | 1.000 | 1.000 | yes |

All maps are 0 at k = 0 on both stacks. The 26 Lean regression files pass, and `#print axioms OpenDP.compileMomentTable?` gives [propext, Classical.choice, Quot.sound].

**What it took.** Before the selective slice (`certificates.md`, P3), the structured fixtures ran 1.09–1.40× over the old map: the compiler released m next to m·e_j and paid both the class K and K+[E]. Two fixes:

- the slice rewrites m into Σ_j m·e_j when the per-level monomials are requested, proven by the partition identity of one-hot rows;
- the sliced terms are seeded as physical coordinates, normalized and then deduplicated. Deduplicating before normalization left identical coordinates whose class weight doubled or tripled.

Side effects on Parts B and C: workload 4 (factor) free goes from r² 8 to 5, equal to the row family (it had been 8 against 5, a map regression); fixed from 22 to 14 (variance 0.875× the row family). Every other workload is unchanged.

## Weighted mass (Part E)

Keyed terms whose mass sums a nonnegative weight field, the weight once in each monomial (`MomentWeightedMass.lean`). The weight field's nonnegativity is a domain descriptor (`momentCoordinateNonneg`), and the radius is factor·T·W·A·B: factor 1 for diagonals and exclusive buckets, 3 for shared buckets. On the regression fixture (person exclusive, per_group 3) all five fixtures decode exactly and every map equals the expected radius (site shared 216/432 at k = 1/2, person mean square 54/108, person-site cell 72/144, site diagonal 72/144, site mass 18/36). The old stack has no keyed weighted family, so there is nothing to compare against.

## Windows and lags (Parts F, H)

A window term is compiled through a derived raw-row table (`MomentWindowSample.lean`): one row per input row, same keys. Coordinate 0 holds the window flag, and the other coordinates hold lagged reads. The flag joins every monomial. Mass counted over windows becomes mass weighted by the flag, and raw-row mass stays raw (`MomentStatTerm.derived_value`).

**Stability.** If an exclusive grouping lies inside the series columns (any panel whose series includes the person), the derived tables of close tables are close under the same bounds (`momentDerived_close`), so c_s = 1. A term that only sees window rows (outer singleton, or mass weighted by the flag) is also bounded on the window rows alone (`momentWindows_close`), under bounds whose per-group maximum is lowered by ℓ, the number of distinct nonzero lags, on every grouping inside the series. The reason is that a series of n rows anchors at most n − ℓ windows: the earliest window's lagged rows are earlier, so none of them anchors a window. This is the same cap the old aligned domain carries. Raw-mass keyed terms keep the full bounds, because rows outside any window still change their denominator. Without an exclusive grouping inside the series (a site-level series, or row-level privacy with a time index), a changed row also moves the unchanged rows that read its series at its time or one lag later. That is at most one row per read offset: a row with a neighbour at its own time anchors no window, and derived rows are zero off windows and off the lag set. So the derived tables are close under the total (1 + 2k)·T, where k = |{0} ∪ Λ| = 1 + ℓ (`momentDerived_close_spread`). The radius takes the smaller of this and the row-cap bound (`momentDerived_close_capped`). On Part F with a person bound that is not exclusive, the map is 6.87× the old person-exclusive map, and it is the same at max_rows 9 and 10⁴. The row-cap bound alone grows with max_rows. The old stack has no such case to compare against.

**Lag atoms (Part F).** Window terms must use offsets that are 0 or a lag (`derived?` refuses others). The `packedLagTupleParity` request plus two more atoms, translated as in stage 1 (`ofLag`), on the regression fixture with a time lane. Seven fixtures (fixture, reversed, empty, same-site duplicate time, three deletions) decode exactly, and the decode equals both the term reference and the old `MomentLagAtom.value`.

| Request | Old k=1 | New k=1 | Old k=2 | New k=2 |
|---|---|---|---|---|
| keyed (site) lag, pooled | 36 | 24 | 72 | 48 |
| keyed lag, site mean | 36 | 36 | 72 | 72 |
| unkeyed lag, pooled | 36 | 24 | 72 | 48 |
| person-mean lag x·y | 24 | 48 | 48 | 96 |
| site mean lag x·x | 27 | 27 | 54 | 54 |
| dataset-mean lag y·y | refused | 96 | refused | 192 |
| **whole request** | 72.06 | 74.03 (1.027×) | 144.12 | 148.07 (1.027×) |

The person-mean atom is a metric difference, not a looser bound. The new `num_groups 1` admits one person's rows replaced in place, and a signed per-person mean then moves by 2AB. The old d = 1 is one person added or removed (AB). The old map at d = 2 (one replacement) is 48, equal to the new map at k = 1. For left = right the products are nonnegative and the two agree. The whole-request 1.027× is this atom alone. The pooled atoms fall to 2/3 of the old map through the window-row bound.

**Grouped windows, mass over windows (Part H).** Part A's 105 regression statistics over window fields, against the old windowed grouped pipeline (grouped window map, then the pair reduction on aligned rows). Six fixtures each: the new exact decode equals the term reference, and both the new released decode and the old pipeline's decode are near it.

| Window | Width old/new | Ratio k=1 | Ratio k=2 |
|---|---|---|---|
| lags {1}: x, y, lag(y,1) | 46/46 | 0.9985 | 0.9985 |
| lags {1,2}: x, lag(x,2), lag(y,1) | 46/46 | 0.9982 | 0.9982 |

Before the window-row bound these ran 1.498× and 2.995×, which is exactly per_group/(per_group − ℓ).

## One release, three families (Part G)

One compile holds a lag term (site series, site mean), a weighted site mean and two factor-level sums, on one table: lanes person, site and slot; fields x, t, y, a nonnegative weight and a factor code, with the factor's indicator field appended by the row map. Five fixtures decode exactly. The combined map is 219.49 at k = 1 (438.99 at k = 2), equal to √(Σ alone²) over the four statistics compiled separately (36, 216, 9, 12). The old stack cannot put these in one release: lag, weighted keyed mass and factor rows are separate families there.

## Two models sharing statistics (Part I)

A grouped mixed model (Part A's 105 statistics) and a pooled least-squares fit on the same design (17 statistics, all of them also requested by the mixed model). Compiled alone, the physical widths are 46 and 10; compiled together, 46. The joint map² equals the mixed model's alone (233865 at k = 1), so the OLS fit is free: 0.976 of the separate total in zCDP terms. This is a subset case. A window term never aliases a raw-row term (stage 1), so a lag regression's x·y shares nothing with a pooled x·y.

## Keyed person, grouped and mixed fixtures (Part J)

Each fixture's old workload is compiled with the old stack and its requests are translated with `MomentPairRequest.toTerms` onto a raw keyed table: lanes person (plus site and slot for grouped and mixed), cap rows per person. The map is compared at person distance k: bounds (person, L0 k, L∞ cap). The mixed layouts pass the old layout's priority gain as an allocation.

| Fixture | Width old/new | Decode | Ratio k=1, 2 | Rounding allowance 2E new / old |
|---|---|---|---|---|
| `capOnePairCost` at cap 1: pooled | 1/1 | exact | 1.000000 | equal |
| `capOnePairCost` at cap 1: pooled + person x² | 2/2 | exact | 1.000000 | 6.36e-14 / 2.84e-14 |
| `capOnePairCost` at cap 2: pooled + person x² | 2/2 | exact | 1.000000 | 1.27e-13 / 5.68e-14 |
| `repeatedPriorityAlias`, no gain | 2/2 | exact | 1.000000 | 9.53e-14 / 4.26e-14 |
| `repeatedPriorityAlias`, priority 2 on pooled | 2/2 | exact | 1.000000 | 1.09e-13 / 6.74e-14 |
| `packedGroupingNeighbors`, key (0,1) and key (1) | 1/1 | exact | 1.000000 | equal |
| `mixedBasisStructure`, person slopes {1, x} (and panel 7) | 19/19 | exact | 1.000000 (4.3e-6 smaller) | 8.26e-11 / 7.12e-11 |
| `mixedBasisStructure`, site intercept (panel 7) | 10/10 (13/13) | exact | 1.000000 | smaller |
| `unitParity`, gain 1, interleaved, gain 0.5 | 13/13 | exact | 1.000000 | smaller |
| `packedMixedTupleParity` untimed: site and person intercepts, gain 8 | 16/16 | exact | 1.000000 | smaller |

The ideal radius is equal in every row. The old decodes match the term reference. In the first three rows the new map is larger by about 1e-15 relative (7e-14 absolute), all of it in the rounding allowance. M already uses one table's row cap (maxRows), not the pair cap 2·maxRows. The first explanation, that the new domain lacked a per-person row cap, did not hold: with the maximum group length declared (below), M is unchanged. The old allowance is the person count times one person's range; the new one is the square root of the whole-table energy. The exact difference was not traced further (a 1e-15 relative gap, left as is).

## Temporal fixtures (Part K, `experiments/MomentTemporal.lean`)

Window terms on a table with lanes person, (site,) slot. Old maps come from the Python plans (`plan.transformation.map(d)`) with the current native library, pasted into the file. They are compared at new {by: [person], num_groups: k, per_group: 6, exclusive} against old d = k.

**K1, `check_temporal_regression`.** AR(1), a lag-2 gap model and AR(2) on one response, |y| ≤ 9, 4 persons with 6 rows each, 6 slots. The term values equal the Python test's Grams. The decode is exact and the released floats are exact. The width is 22, as in Python's draw. The checks the Python test makes all hold: reversed input, dropping person 0 (4 windows) and empty input (zeros). A lag beyond the slots gives zeros; lag 0 gives the zero-lag window Gram.

| Plan | Old d=1 | New k=1 | Ratio |
|---|---|---|---|
| AR(1) | 704.38 | 704.38 | 1.000000 |
| gap, lag 2 | 563.50 | 563.50 | 1.000000 (704.38 before the slot range) |
| AR(2) | 796.09 | 796.09 | 1.000000 |
| AR(1), gap, AR(2) in one plan | 1203.10 | 1203.10 | 1.000000 (1.0599 before) |
| raw y ~ 1, window y ~ 1, AR(1) | 987.14 | 987.14 | 1.000000 |

The table now declares the slot range (a key range [6] on the slot lane) and max_rows_per_unit (a maximum group length 6 on the person lane). Before the slot range was used, the gap model was 1.25×; that was the slot range. The old domain knows slots = 6, so lag-2 windows sit at slots 2..5, one per slot: at most 4 per person. The new bound only knows 6 rows per person, which allows 5: slots 0, 2, 4, 6, 8, 10 really give five lag-2 windows when slots are unbounded. At slots = 10^7 the old gap map is 704.38, equal to the new one. AR(1) and AR(2) matched before because there 6 − ℓ = slots − max lag. The window bound now uses the range: a grouping that is the series takes max(min(k − ℓ, C), min(k − 2ℓ, 2C)) for a changed group of k rows, with C = range − largest lag (`momentLowerCount`, proved by `momentUnits_le_range`: one window per time from the largest lag on). The compiler refuses a window whose largest lag reaches the range (`lag(y,6)` on 6 slots). Without a declared range the gap map is 704.38 again, equal to old at slots = 10^7. Membership refuses a person with 7 rows and a slot of 6.

**K2, `check_lagged_covariance`.** y ~ lag(x,1) + (1 | site): 13 persons (one with a missing slot and a duplicated slot), sites 2^54 + {0,1,2}, |x| ≤ 5, |y| ≤ 32, 16 persons max. The statistics are the old mixed layout's for the aligned reference y ~ x + (1 | site) (16 requests), translated to terms on person windows with lags {1}: x one step back, y and the site key at the current row. The width is 10/10 (Python 10). The decode is exact against the term reference. The old Lean release on the Python-aligned rows equals Python's draw and decodes to the same values. The maps are equal: 16392.88 at k = 1, 32785.76 at k = 2.

**K3, `windowFactorReaderParity` data.** A factor's indicators (appended by the row map, with an unseen code falling back to the other level) are read one step back. A duplicated slot removes its windows. The decode is 2, 2, 1, as the old test expects.

**Covered by shape:**
- `laggedSiteMoments`: lag-1 x with the current-row site, a duplicated slot removing a window, and no aliasing between raw rows and windows. This is K2's shape plus the stage 1 sample rule.
- `nativeCalendarLagParity`: lags 0, 1, 2, 9 with values near 2^53. Its lag shapes are in K1; what it adds is the native calendar kernel, which is the carrier's.
- The Python factor model and panel estimands: K2 plus K3.

`personSampleChecks` checks spec binding and per-sample row caps (8 rows, 3 current, 2 windows at 3 slots). The window row cap is the slot-range point above.

## Remaining families

From the fixture inventory (`tests/moment_pair_compiler.lean` and the Python/R suites):

| Family | Fixtures | Status |
|---|---|---|
| Person/pair | 105-statistic regression | Done (Part A, below old) |
| Person/pair | `capOnePairCost` at cap 2, `repeatedPriorityAlias` | Done (Part J; allowance 1e-15 above old) |
| Person/pair | `capOnePairCost` at cap 1 | Done (Part J, maximum group length 1) |
| Person/pair, grouped, mixed | `packedGroupingNeighbors`, `mixedBasisStructure`, `unitParity`, untimed `packedMixedTupleParity` (two blocks, gain 8) | Done (Part J) |
| Person/pair, grouped, mixed | `packedTupleParity`, `groupedReleaseSlotChecks`, timed and factored `packedMixedTupleParity`, `directSumPersonInvocation` | Not ported. Their statistics are the Part J shapes; what they add is key and factor decoding of packed batches, which is the carrier's (stage 2) |
| Temporal, lag views | `packedLagTupleParity` request, regression windows | Done (Parts F, H) |
| Temporal | Python temporal regression, lagged covariance, `windowFactorReaderParity` | Done (Part K), maps equal to old |
| Temporal | `laggedSiteMoments`, `nativeCalendarLagParity`, `personSampleChecks` | Covered by shape (Part K); native kernel and spec checks are carrier-side |
| Weighted mass | keyed (new) | Done (Part E) |

**Maximum group length (built).** `MomentInvariant.maxLength`, Python and R `max_length`, checked by membership. The tables of Part J declare max_rows_per_unit on the person lane. The compiler adds each as a per-group bound: 2L on the map (a pair of tables), L for the magnitude bound of the rounding allowance (`MomentTableDomain.lengthBounds`). Cap 1 now compiles, and a table with two rows per person is refused on it. The 1e-15 allowance difference of the first rows is unchanged (see Part J).

**Slot range (built).** See Part K.
