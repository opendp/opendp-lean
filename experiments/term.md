# Stage 2: the statistic term

MOMENT_MODEL_DESIGN.md, stage 2. **Work:** an extended term with sample, offsets and mass; a reference value; normalization. **Done when:** existing pair, window and lag-one fixtures are expressible and their reference values agree.

Result: **done**, pending review. Run with `lake env lean experiments/MomentTerm.lean`. Nothing is committed.

| Family | Existing reference | Checks | Nonzero | Mismatches |
| --- | --- | --- | --- | --- |
| Pair terms | `momentPairValue` on `momentPairProtectedData` | 1232 | 1120 | 0 (also proved for all data) |
| Grouped windows | `momentPairValue` on `MomentWindow.alignGrouped` output | 2464 | 1964 | 0 |
| Lag-one atoms | `MomentLagAtom.value` | 511 | 331 | 0 (one documented exception, below) |

Every check also compares the term with its normalized atom. The four theorems below use only `propext`, `Classical.choice` and `Quot.sound`.

## What was built

`OpenDP/Transformations/MomentTerm.lean` is a new module and is Lean only. It adds no exports, registry entries or host code, and it changes no existing module. `OpenDP.lean` imports it.

The structure is named `MomentStatTerm` because `MomentTerm` is already taken (`MomentTerms.lean`).

**Data.** `MomentTermData n` holds the logical rows of a table: key lanes and coordinate values, read after any row map. `ofRows` builds it from keyed rows. There is no person structure.

**Term.** A term has the following fields:

| Field | Values |
| --- | --- |
| `sample` | `rows`, or `windows series time lags` |
| `outer`, `inner` | `keys columns` (a list of key columns, as in the bounds; `all` is the empty list) or `singleton`. `privacyUnit` is gone. |
| `left`, `right` | Lists of `MomentFactor {field, offset}` |
| `mass` | `{sample, weight : Option field}` |
| `coefficient` | A rational |

`MomentStatTerm.valid` requires offsets of 0 on raw rows and offsets in the lag set on windows.

**Reference value.** The value sums over ordered pairs of sample units in the same outer and inner group. Each pair contributes `left(i)·right(j)` divided by the mass of `i`'s outer group. That mass is the sum of weights (1 if unweighted) over the units of the mass sample in the group. A group of zero mass contributes 0.

**Window convention.** A window is anchored at its current row `i` at time `t`. It exists under three conditions:

- `i` is the only row of its series (rows sharing `i`'s values in the `series` columns) at `t`;
- for each lag `h`, `h ≤ t` and exactly one row of the series is at `t − h`.

A factor with offset `h` reads the row at `t − h`. Groups and weights are read from the current row, as in `MomentWindow.alignGrouped`.

## Theorems

| Theorem | Statement |
| --- | --- |
| `MomentStatTerm.ofPair_value` | With raw rows, zero offsets and unweighted raw-row mass, the term equals `momentPairValue`, with the protected unit as key lane 0 and key `k` as lane `k+1`. `MomentPairRequest.toTerms_value` lifts this to requests. |
| `MomentStatTerm.normalize_sound` | A term's normalized atom has the same value. |
| `MomentStatRequest.terms_sound` | The symbolic form used by the view certifier (`momentMonomialsValue`) is exact, as for pair requests. |

## Normalization

Atoms are `row`, `diagonal` and `pair`. Each atom's identity includes its sample, and the normalized atoms also include their mass. Each rewrite is gated where the new attributes make it false:

| Rewrite | When it holds |
| --- | --- |
| Outer singleton → row moment | Only for unweighted mass counted over raw rows or the term's own sample. Otherwise the term becomes a diagonal with the singleton's mass, and the inner group no longer matters. |
| Inner singleton → diagonal | Always. |
| Inner equal to outer → inner `all` | Always. |
| Swap left and right into canonical order | Always, because mass depends only on the outer group. |
| Sort and deduplicate group columns, series columns and lags | Always (`momentTermValue_canon`). |
| Intercept cancellation | Only for unweighted mass on the term's own sample. It is false for the lag-one estimand (windows with raw-row mass) and for weighted mass. |

These identity checks pass:

- raw rows and current-slot windows are different atoms;
- windows with lags {} and {1} are different atoms;
- an unweighted pooled intercept cancels, while weighted and lag-mass intercepts do not;
- reordered or repeated columns and lags give the same atom.

## Findings

- **Backward, current-row windows reproduce the lag atom.** Stage 0 anchored at the earlier row and read forward. The checks agree after re-anchoring at the current row, as the existing window code does.
- **A lag within one site uses the series (person, site).** One case differs from today's lag code: a person with two rows at the same time in different sites. Today's code treats that time as a duplicate for the person and forms no window; the term keeps each site's window. This is a deliberate simplification. Keeping today's behaviour would need an extra window field ("columns the window's rows must agree on") for this one case. The fixture "duplicate time, other site" is the only one that differs (24 keyed checks), and its keyed checks are excluded from the table above.
- **The two masses are different statistics.** Counting mass over complete windows instead of raw rows differs on 256 lag checks. This confirms stage 0's finding with the real term.

## Deferred to stage 3

- **Row map.** A term does not yet name the row map it reads through. The reference value reads coordinates after the map.
- **Certificates and bounds.** No certificate or sensitivity bound exists for the new term, including the bound for the raw-mass windowed term that decides the normalized lag contraction.
- **`value_perm`.** Order independence is clear from the definition (sums over all indices, with groups read from keys) but is not stated as a theorem. Stage 3's bound works on the multiset difference from stage 1 and may need it.

## Design doc

The term section now records:

- the window sample's fields (series, time, lags) and groups as lists of key columns;
- the one case where the lag statistic changes;
- that the mass group is the outer group;
- the backward, current-row convention;
- the `MomentStatTerm` name;
- that row-map attachment moves to stage 3.
