# Stage 3 step 4: family parity

Done-when (stage 3): for every existing family fixture, the new plan's decoded statistics match at scale zero and its privacy map is no larger at distances 0, 1, 2.

Run with `lake env lean experiments/MomentCompiler.lean` (Parts D–H).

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

**Stability.** If an exclusive grouping lies inside the series columns (any panel whose series includes the person), the derived tables of close tables are close under the same bounds (`momentDerived_close`), so c_s = 1. A term that only sees window rows (outer singleton, or mass weighted by the flag) is also bounded on the window rows alone (`momentWindows_close`), under bounds whose per-group maximum is lowered by ℓ, the number of distinct nonzero lags, on every grouping inside the series. The reason is that a series of n rows anchors at most n − ℓ windows: the earliest window's lagged rows are earlier, so none of them anchors a window. This is the same cap the old aligned domain carries. Raw-mass keyed terms keep the full bounds, because rows outside any window still change their denominator. Without an exclusive grouping inside the series, the derived tables are only close under the row cap (`momentDerived_close_capped`). That fallback is total but loose (594 here, about 8× the old map). On paper a changed row moves at most 3 + 2L derived rows, but this is not proven: every old temporal fixture has the person in the series, so none needs it.

**Lag atoms (Part F).** The `packedLagTupleParity` request plus two more atoms, translated as in stage 1 (`ofLag`), on the regression fixture with a time lane. Seven fixtures (fixture, reversed, empty, same-site duplicate time, three deletions) decode exactly, and the decode equals both the term reference and the old `MomentLagAtom.value`.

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

## Remaining families

From the fixture inventory (`tests/moment_pair_compiler.lean` and the Python/R suites):

| Family | Fixtures | Status |
|---|---|---|
| Person/pair | 105-statistic regression | Done (Part A, below old) |
| Person/pair | `capOnePairCost`, `repeatedPriorityAlias` | Needs a per-group row cap (see below) |
| Person/pair, grouped, mixed | `packedTupleParity`, `packedGroupingNeighbors`, `groupedReleaseSlotChecks`, `packedMixedTupleParity`, `directSumPersonInvocation`, `mixedBasisStructure`, `unitParity` | To port: raw keyed rows, translated with `MomentPairRequest.toTerms` |
| Temporal, lag views | `packedLagTupleParity` request, regression windows | Done (Parts F, H) |
| Temporal, lag views | `nativeCalendarLagParity`, `laggedSiteMoments`, `personSampleChecks`, `windowFactorReaderParity`, Python temporal regression | Not yet ported; expected to need only the term shapes of Parts F and H (not checked) |
| Weighted mass | keyed (new) | Done (Part E) |

**Row cap.** `capOnePairCost` relies on a domain where each person has at most one row, so the person statistic equals the pooled one. The new carrier only has exact length tables, which need the keys. The natural fit is a per-grouping maximum group length as a domain descriptor (Polars' `max_length` margin), checked by membership. It changes the stage 1 carrier, so it is listed here before it is built.
