# Stage 1: the table carrier

MOMENT_MODEL_DESIGN.md, stage 1. **Work:** a table domain with invariants per
grouping, a bounds distance of (grouping, L0, L∞) pairs, and one packing path
per host. **Done when:** row fixtures pack with no offsets; membership and
evaluation agree with the old row path; at `{(): per_group k}` the map equals
the old map at `k`; derived bounds are sound on keyed fixtures.

Result: **done**, pending review. The table path agrees with the old `.rows`
batch path on membership, bitwise evaluation and privacy maps:

| Check | Result |
| --- | --- |
| Lean (`experiments/MomentTable.lean`) | 0 failures |
| Python (`experiments/moment_table.py`) | 51 checks, 0 failures |
| R (`experiments/moment_table.R`) | 24 checks, 0 failures |

Derived bounds are proved, and checked on keyed fixtures against the explicit
multiset symmetric difference. Nothing is committed.

**First attempt, rejected in review.** It built a `MomentPersonDomain` with
offsets, per-person L0/L1/L∞ margins and checks of those margins against the
data. It was removed for three reasons:

- The domain need not separate people.
- Contribution bounds belong in the input distance, as in OpenDP Polars, and
  are not worth checking.
- A person id is an ordinary key column with its own L0/L∞ pair.

## The model

- **Domain** (`MomentTableDomain`). It holds a schema (`MomentInputSchema`, unchanged), the field bounds, a row cap and a list of public invariants. The carrier is `MomentBatch` with `offsets = none`. There are no ids and no person structure.
- **Invariant** (`MomentInvariant`). Each invariant is on one grouping, a list of key lanes that may be empty. It may carry a key range on index lanes, a table of exact group lengths, or both. A fixed row count is the length table `[([], n)]` on `[]`.
- **Distance** (`MomentBoundsDistance`, distance type `List MomentBound`). A bound is `{lanes, groups := L0, perGroup := L∞}`, and either field may be absent. There is no L1.
- **Closeness.** `MomentBoundsClose x y bs` holds when `x ~ c ++ a`, `y ~ c ++ b` as multisets of keyed rows, and every bound holds on `D = a ++ b`. `per_group` counts insertions plus deletions in a group, so a replacement is 2 on `∅`.
- **No checks.** The data is never checked against the bounds. `d_in` is the analyst's claim, as in Polars.

**Derivation** (all proved):

| Derived | From | Theorem |
| --- | --- | --- |
| Total row change | `per_group` on `∅`, or L0·L∞ on any grouping | `MomentBound.total_le`, `momentTotal_le` |
| `per_group` on `G′` | `per_group` on any coarser `G ⊆ G′`, or the total | `momentPerGroup_le` |
| L0 on `G` | L0 on any finer `G′ ⊇ G`, or the total; L0 on `∅` is 1 | `momentGroups_le` |
| Distance order (`covers`) | Every bound of the larger set is implied by the smaller one | `momentBoundsCover_holds`, `MomentBoundsClose.weaken` |

Maps must be total, so a bound set with no derivable total is refused by
`Value.validDistance`. The typed bridge falls back to `2·maxRows`, which is
sound because any two members are row-close within it
(`symmetricClose_of_length`).

## What was built

All of it is additive. No existing definition changed behaviour.

**Lean: `OpenDP/Transformations/MomentTable.lean`** (new).

- The domain, invariants and distance described above.
- `memberDecidable`.
- `check?`, which requires:
  - lanes in range and distinct;
  - key ranges only on index lanes, with the right arity;
  - length tables with keys of the right arity, each group listed once.
- The derivation and its theorems.
- The oracle bridge, deleted with `MomentBatchDomain.rows` in stage 7:
  - `ofRows` builds a table from an old row domain.
  - `toRows` goes from `MomentTableDomain`/`MomentBoundsDistance` to `MomentBatchDomain.rows`/`SymmetricDistance`. Its eval is `id` and its map is `momentTotal?`.
  - `ofRows_member_iff` proves that membership agrees.
  - `toRows_rowBound` proves that the map at `{(): per_group k}` is `k`.

**Lean: `OpenDP/Dynamic/MomentTable.lean`** (new). Exports:

| Export | Returns |
| --- | --- |
| `odp_lean_domain_moment_table(row_domain, roles, invariants)` | A table domain built from a row domain |
| `odp_lean_value_moment_bounds(space, words)` | A bound-set value, checked against the table's key columns |
| `odp_lean_space_moment_table_schema(space)` | The packing layout, in the batch schema's shape |
| `odp_lean_make_moment_table_rows(space)` | The bridge transformation |

`odp_lean_value_moment_bounds` takes the table space and rejects a bound that groups by a column that is not a key column of the table. Python and R pass the space through one helper (`_encode_distance` / `.encode_distance`) used by `map`, `check` and odometers.

Key words in length tables are decoded per role, exactly as `MomentBatch.decode?` decodes key columns. Equality keys use zigzag, so negative ids work.

Word layouts:

- A bound: `k`, then the `k` lanes, then an optional L0, then an optional L∞.
- An optional value: `0`, or `1` followed by the value.

**Registry and ABI.** Additions only:

- carrier code `momentBounds` (30);
- domain key `momentTable` (carrier `momentBatch`);
- metric `MOMENT_BOUNDS` (selector 81);
- cases in `Value.validDistance` and `Value.distanceLE`;
- codes in `ffi/Describe.lean`.

**Hosts.**

- **Python (`_backend.py`):**
  - `_moment_table_space(space, roles, factors=, invariants=)` and `_moment_table_rows(space)`.
  - A `MOMENT_BOUNDS` branch in `_encode`, so `map` and `check` accept `[{"by": (...), "num_groups": g, "per_group": k}]`.
  - `_encode_moment_batch` falls back to the table schema.
- **R (`fitting.R`, `framework.R`):** the same, written as `list(list(by=..., num_groups=..., per_group=...))`.
- Both hosts pack a table with the existing unsegmented batch encoder, so there is no new packing path.

## Checks

### `experiments/MomentTable.lean`

Run with `lake env lean experiments/MomentTable.lean`. 0 failures.

**Row workloads.** Five workloads, each run free and at a fixed size of 8 rows:

- scalar Gram;
- vector Gram plus y², with an equality lane;
- radius-2 Gram, with equality and index lanes;
- weighted Gram;
- clipped design.

For each run:

- Membership agrees three ways (old invoke, table invoke, `memberDecidable`) on five cases: n rows, n−1, n+1, empty, and a field out of bound.
- `make_moment_table_rows ≫ fit` equals the old fit bitwise.
- The maps at `{(): per_group k}` equal the old maps for k = 1, 2, 3. On a fixed domain the map is 0 at k = 1 and the same at k = 2 and 3, as on the old path.

**Keyed fixtures.**

- Lane 0 is an id (equality, including negative ids) and lane 1 is a period (index).
- Five pairs, each against six bound sets:
  - drop one id's 3 rows;
  - drop one id and change a row of another;
  - replace one row;
  - add one row;
  - reorder only.
- Closeness is computed on the explicit multiset symmetric difference.
- Every derived total, `per_group` and L0 is checked against that difference for all four groupings.
- Eight expected verdicts hold, including:
  - a replacement is not within `{∅: 1}` but is within `{∅: 2}`;
  - dropping an id is within `{id: L0 1, L∞ 3}`;
  - a changed row breaks `{id,period: L∞ 1}`.

**Derivation, reading and covers.** 23 checks, including a bound on a non-key column rejected:

- the total from L0·L∞, and the tighter of two derivations;
- a finer `per_group` and a coarser L0;
- a read round trip, with trailing words and bad option tags refused;
- underivable sets invalid: L0 only, L∞ on a non-empty grouping only, and the empty set;
- `covers` in both directions.

**Invariants.** 11 checks:

- A length table with a negative id: matching data is a member; a short group or an extra group is not.
- A key range on an index lane is accepted and enforced.
- Refused: a key range on an equality lane, the wrong arity, an out-of-range lane, a repeated group.
- A batch with offsets is never a member.

**Axioms.** `toRows`, `MomentBoundsClose.symmetric`, `momentPerGroup_le`, `momentGroups_le`, `ofRows_member_iff` and `ffiMakeMomentTableRows` use only `propext`, `Classical.choice` and `Quot.sound`.

### `experiments/moment_table.py`

51 checks, 0 failures.

**Scalar Gram and factor workloads**, each free and fixed:

- bitwise equal to the old batch fit and to the public plan;
- membership agrees on n−1, empty and n+1;
- maps agree at k = 1, 2, 3;
- on the factor lane, the L0·L∞ total and the tighter of two bounds;
- underivable bounds rejected;
- `check`.

**Invariants on a factor lane:**

- a length table gates data through the bridge;
- a key range on a factor lane is refused.

### `experiments/moment_table.R`

24 checks, 0 failures.

- The same round trip as Python. R cannot decode exact fit-map radii, so maps are compared through the zCDP δ of a chained Gaussian.
- A negative equality key in a length table, encoded as an exact decimal word.

### Regressions

Everything listed passes on this tree:

| Suite | Result |
| --- | --- |
| `lake build OpenDP` | Passes |
| `tests/*.lean` (15 files) | All pass |
| Stage 0 experiments | All pass |
| `scripts/build-r.sh` (`tests/r_api.R`, `tests/r_parity.R`) | Passes |
| `tests/python_search.py`, `tests/temporal_regression.py` | Pass |
| `tests/python_api.py` | Passes, except 9 checks skipped because pandas is not installed |
| `cargo check --no-default-features` | Passes |

`scripts/build-native.sh` stops at the same pandas import in `tests/python_api.py`. The steps before that import passed, including `tests/ffi.py`.

## Notes for stage 2 onward

- **No routing through `toRows`.** The new compiler must read the table and `d_in` directly. The bridge exists only so the old stack can serve as an oracle.
- **Pair-compiler insertion factor.** Today's factor of 1 or 3 becomes `num_groups` on the term's key, taken from `d_in`. Certificates that use general L0/L∞ bounds are stage 3 work.
- **`MomentPairGroup.privacyUnit`.** It is dropped in favour of `key k` on the id column.
