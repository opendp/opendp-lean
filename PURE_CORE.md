# Pure core design

Status: Phase A pilot implemented for integer Laplace and pure-DP
accounting; broader migration remains proposed. Baseline is `c899ee5` on
`inductive-core`. Lean signatures below are design sketches.

The pilot is in [`OpenDP/PureCore.lean`](OpenDP/PureCore.lean). Its sampler
machines derive their protocols from execution. One constructor, `compose`
(`OpenDP/PureCore/Accountant.lean`), builds every concurrent composite from
an `Accountant`, whose `sound` field is the closure theorem stated once for
any child family and any ledger carrying its state. Four accountants
instantiate it: pure-DP filter and fixed slots (`DP.lean`), and
approximate-zCDP filter and fixed slots (`ZCDP.lean`). The zCDP instances
carry positive slack: their proof builds mechanism-level mixture witnesses
from each admitted child's own contract (`RosterLeafPrivacy.strongZCDP` in
`OpenDP/RosterLeaves.lean`), with good protocols chosen once per catalogue
index by `concurrent_strongRenyi`. So the open catalogue does keep mixture
witnesses uniform over analysts and horizons, with no premise.

`tests/pure_core.lean` checks closed theorems, with adaptive public report
turns, for a fixed pure-DP parent of pure-DP filters and for a fixed
approximate-zCDP parent (δ > 0) of approximate-zCDP filters (δ > 0), both
over an open Laplace catalogue. `adaptiveZCDPPrivacy` is the case the
catalogue question was about: the parent's open catalogue lets the analyst
choose each child's (ρ, δ) cap with δ > 0 after any history. The experimental Python entry point is
`opendp.pure_core.open_filter` via [`ffi/pure_core.h`](ffi/pure_core.h). It
opens pure-DP or approximate-zCDP filters, single or nested; the budget is
parsed into the same accountants the theorems use.

Not done: the Python context and `Dynamic` paths are not retired; the pilot
still uses `Measurement … Id Sampler`; odometers, Rényi tables and the
general `Data`/`Request` ABI are not migrated. `Accountant.reportAt_replay`
shows that every reachable registry state's ledger is the one replayed from
the public transcript, so a served report is public postprocessing; that the
native cell holds that registry state is the trusted disjoint-cells
assumption. Busy, poisoned and infrastructure
failures are runtime replies outside the observation model. Entropy,
disjoint cells, atomicity and host transport remain trusted.

This document is the built-in core. Two companions build on it and are not
needed to read it:

- [PURE_CORE_FOREIGN.md](PURE_CORE_FOREIGN.md): user-defined components.
- [PURE_CORE_ABI.md](PURE_CORE_ABI.md): the foreign function interface.

**The core depends on neither.** The foreign layer is an extension that can
fail or be redesigned without touching anything here.

## Goal

A Lean analogue of the OpenDP Programming Framework that keeps the generality
of differential privacy with the smallest sound architecture. Two failures of
earlier iterations must not recur:

- **Vacuity.** A theorem whose premise cannot be met, or an object whose
  existence proves nothing.
- **Unproven surface.** An exported path whose guarantee is stated only for a
  separately maintained model of it.

The central decision: **the verified object is the executed object.** The
mathematical semantics of a computation is derived from its executable
definition. There is no second implementation to refine.

## What is wrong at the baseline

1. **Interactivity is implemented in IO and refined to mathematics.**
   `Protocol` is a non-executable law. `PackedQueryable` is an `EIO` closure
   over `Std.Mutex`. Relating them takes `OpenDP/Dynamic/` (about 29k lines,
   about 1,000 of the library's 3,900 theorems) and 19 `*Runtime` / `*Frame`
   premise structures over `Void IO.RealWorld`. Those premises quantify over
   opaque primitives and cannot be discharged inside Lean. The theorems are
   permanently conditional and the trusted base does not shrink.
2. **Certification is a `Prop` flag.** `certified : Prop` with
   `sound : certified → …`, and `obligation` / `Premise` on `Measurement` and
   `Transformation`, mean that holding an object proves nothing. The flag is
   erased, so bindings cannot observe it.
3. **Theorems are per shape.** Pair, flat roster, two-level, recursive and
   mixed, each multiplied by startup, submit, reports and ownership, and
   again by accountant.
4. **The interactive contract does not compose.** `InteractiveMeasurement`
   promises `TranscriptPrivate`; concurrent composition needs
   `StrongMixture`.

The mathematical layer is sound and stays: privacy definitions, samplers,
mechanisms, transformations, accountants, and the adaptive and concurrent
composition results.

## Architecture

| Component | Representation |
|---|---|
| Transformation | Pure stable function |
| Ordinary measurement | Normalized `Sampler` |
| Accounting compositor (filter, fixed budget, odometer) | Pure admission and reporting policy over costs |
| Stateful private mechanism | Executable sampler-based state machine |
| Mathematical interaction | `Protocol`, derived from the above |
| Runtime shell | Entropy, state ownership, atomic mutation, transport |

Uniform correctness does not require uniform internal representation.

### The public object and its contract

One public abstraction covers ordinary and interactive measurements. An
ordinary measurement is the case with a startup observation and no further
queries (the existing `Measurement.reveal` embedding).

```lean
structure Machine (X Q A : Type) where
  State : Type
  init : X → Sampler State
  step : X → State → Q → Sampler (State × A)
  init_normalized : …
  step_normalized : …

structure InteractiveMeasurement (D K Q A) … where
  inputDomain : D
  inputMetric : K
  inputCompatible : MetricSpace.compatible inputDomain inputMetric
  machine : Machine (ValidInput inputDomain) Q A
  map : Metric.Distance K → Option PrivacyGuarantee
  advertised : ∀ d g, map d = some g → g.Nonempty
  private' : ∀ x y d g, MetricSpace.close inputDomain inputMetric x.val y.val d →
    map d = some g → InteractivePrivacy machine.protocol x y g
```

- **The private input is not part of the state.** `step` takes `X`, as
  `Protocol.ofSampler` already does. The state stays small and children
  share the parent's data.
- **The contract is its own composition invariant.** `InteractivePrivacy`
  is a placeholder name, defined today as `RosterLeafPrivacy`
  (`OpenDP/ConcurrentProduct.lean`): the view bound plus the `StrongMixture`
  witnesses for each positive-slack approximate-DP, Rényi and zCDP field.
  `concurrent_composition_privacy` both consumes and returns it. Clients use
  only its closure lemmas and never unfold it, so the deferred guarantee
  redesign does not reopen the public contract.
- **A startup observation is the answer to a distinguished first query.**
  `Protocol.view` and the composition theorems stated on it are unchanged.
  The `Protocol.startupView` results relate the two forms.
- **No all-`none` maps.** `advertised` requires at least one present fact,
  so constructors can fail. A constructor with a calibration distance also
  proves its map is defined there. This guards only against the empty map: a
  fact with δ = 1 or infinite ε is still vacuous by definition.
- **An odometer** carries the same machine with no map; its contract is the
  pointwise and compensated-moment statements in
  `OpenDP/Odometer/Definitions.lean`. It has no declared guarantee to
  reserve, so it is a root and cannot be a child. A nested context is a
  filter with a finite cap.

### Proof as a field

`Measurement`, `Transformation` and `InteractiveMeasurement` carry their
proof unconditionally. A built-in object is sound because it exists. Remove
`MeasurementEffect`, `TransformationEffect.Premise`, `obligation` and the
packed `certified` flags once Phase A confirms nothing needs them. Packing
for the FFI preserves the checked object existentially instead of keeping a
parallel certification hierarchy (`PackedObservation`).

Errors that can depend on private data are values in the output type
(`Sampler (Except E A)`), so the privacy statement covers them.

### Accounting compositors are pure policies over costs

A filter or fixed-budget compositor holds no private randomness. Its policy
is stated over the cost, not the request:

```lean
admit  : State → PrivacyGuarantee → Option State   -- existing `charge`
report : State → Distance → Report
```

The request is a typed, proof-carrying object one universe above the state:

```lean
inductive Request (D K) : Type 1
  | release (m : Measurement D K A) (encode : A → Data)
  | spawn   (m : InteractiveMeasurement D K Q A)
```

The existing reservation primitives in `OpenDP/Queryable.lean`
(`reserveBudgetSlot`, `commitBudgetSlot`, `finishBudgetSlot`,
`runReservedQuery`) sequence admit, run and finalize, and remain the single
shared driver. `measurementFilter` (`OpenDP/AdaptiveMeasurements.lean`) and
`budgetDriverSampler_run` (`OpenDP/QueryableRefinement.lean`) are the
existing proof model. The ledger keeps each submitted map, a pure Lean
function, so a report at another permitted distance re-evaluates it.

**One theorem over an accountant interface.** The target is closure of the
contract stated once for filters and fixed budgets against an accountant
structure (state, `charge`, the emitted map and its soundness lemma),
building on the generic `budgetProtocol`. Odometers need their own
statement, so expect two theorems. If the single statement cannot be
reached, the matrix over accountants is inherent, and Phase A finds out.

### Stateful private mechanisms are sampler machines

`Protocol.ofSampler` and `viewSamplerProtocol_law` (`OpenDP/Protocols.lean`)
derive the protocol and transcript law. `concurrentSamplerStep` and
`concurrentSamplerView_law` (`OpenDP/QueryableRefinement.lean`) give the
executable dispatcher with its law. The work is to promote this proof model
into the implementation.

### Data and handles

The core has a first-order data universe, `Data`, with no closures and no
handles. A handle appears in a transcript only as an index. Laws sum over
`Data`, and state is comparable and replayable in tests. No value in the
core contains a function that runs foreign code.

### Live handles and ownership

A pure step cannot allocate a cell. In the proof model a start returns a
`Nat` index into a registry (`ConcurrentState`, `OpenDP/Concurrent.lean`).
The executable does not keep that registry: each handle references its own
cell, because a parent reserves a child's entire declared guarantee at
admission and never reads the child's later expenditure.

This rests on one named trusted assumption, stated once and not proved:

> **Disjoint cells realize the product machine.** A set of independently
> owned cells, each mutated only by serialized submissions to its handle,
> behaves as the logical registry of the derived protocol, with the handle
> standing for the registry index.

- No theorem is stated about `Std.Mutex`.
- Aliases are covered logically: an alias is the same registry index.
  Native token identity is not verified.
- A handle reports its own ledger. A parent's report charges each child its
  reserved cap. **Scope cut:** reports addressed through a parent by logical
  path (`DescendantReports.lean`) are replaced by reporting on the child's
  handle.
- The pure state is never exposed: a copyable state allows branching from an
  earlier budget. Direct Lean use of `Machine.step` on a public state is
  outside the theorem.

### Universes

`Protocol.State : Type`, but the derived protocol of a filter that admits
interactive children holds heterogeneous child states indexed by a `Type 1`
request.

**Preferred: an open catalogue.** `ConcurrentState` already indexes child
states by a small type (`child : I → Protocol X Q A`). State the composition
theorem for an arbitrary small catalogue `catalogue : I → Request D K`. The
registry stores indices and child states; adding a mechanism changes no
central type. The obligation is that this covers dynamically selected
requests (for example by indexing the catalogue by public transcripts) with
mixture witnesses uniform over analysts and horizons. This has not been
checked against the `StrongMixture` definition.

**Fallback: a closed universe** of machine-state codes. It keeps the
registry in `Type` but makes every new mechanism a change to a central type.

### Failure

- **Accounting nodes.** Admission is one atomic pure transition, committed
  before the private computation runs. The charge is kept whatever follows.
- **Sampler machines.** A step in progress holds the state. If it ends by
  entropy failure or interrupt, the handle is **poisoned**: every later
  submission is rejected and the charge is kept.
- **Declared failures** are proved: they are values in the normalized
  observation law, charged correctly, and converted to the intended
  Lean-level outcome (`Release.raiseOutcome` is the existing conversion).
  Transport through C and Python is trusted. Infrastructure failures are
  excluded explicitly.

### Privacy guarantees

`PrivacyGuarantee` stays a bag of facts in its current representation. Its
meaning is the conjunction of its facts on a pair of laws.

## Composition

**Concurrent composition is the default** for everything interactive.
`concurrent_composition_privacy` returns the contract at the emitted map, so
a composite is again an eligible leaf, and
`concurrent_composition_occurrences_privacy` handles repeated operands. An
adaptive-sequence argument for nested accounting is kept only if measured
cheaper.

- Composition **drops the profile and Gaussian fields**: their obligations
  are closed by contradiction, so the emitted guarantee omits them. A
  composite whose children advertise only those fields has nothing to
  advertise, and its constructor fails.
- The theorem covers a fixed roster of two or more distinct positions.
  Dynamically growing rosters rely on registry results, some in `Dynamic/`.
- Each composition theorem states whether it requires independent kernels.

## Claims and their assumptions

| Claim | Remaining assumptions |
|---|---|
| Built-in machine privacy | None beyond Lean's foundations |
| Native execution realizes the machine | Entropy, disjoint cells, atomicity, primitive realization |
| Python observations have the declared guarantee | Native realization, FFI and host fidelity |

`#print axioms` checks the first row only.

## Supported execution model

| Execution pattern | Guarantee |
|---|---|
| Serialized submissions to one handle, including aliases | Covered |
| Arbitrary logical interleaving of independent child handles | Covered by concurrent composition |
| Overlapping submissions to the same handle | Outside the verified observation model |

A busy or success reply to an overlapping submission can depend on how long
a private computation runs. It is a limit on the theorem's scope. Busy
rejection stays as a runtime safeguard.

## What is verified

| Verify | Do not verify |
|---|---|
| Privacy definitions against textbook forms, with a negative example each | Mutex frames, allocation freshness, native token identity |
| Sampler law equals the target distribution and is normalized | Short reads, refill chains, world tokens |
| Each constructor's map, including conservative float rounding | Transport of an outcome through C and Python |
| Each transformation's stability | Per-shape transcript theorems |
| Combinators, filters and odometers against the derived protocol | Timing and resource failures |
| Sampler run on iid bytes has its law (exists) | |
| FFI decode yields the checked object that runs | |
| Declared failures | |

**Nonvacuity.** Shared hypothesis structures are jointly inhabited in the
test suite, and each distinct public verification path has a closed example.

**Guardrails**, checked in CI for the new core:

- No `IO.RealWorld`, `Std.Mutex` or `EIO` in a theorem statement. The shared
  driver's sequencing equations live in the shell module, outside the core.
- No import of `OpenDP/Dynamic/` or of the foreign layer.
- No `Prop`-valued structure field that is not itself the proof.
- No theorem named for a composition shape or for one accountant where the
  interface statement applies.
- No function-typed field or constructor argument that holds foreign code.

## Plan

### Step 0. Extract mathematics from `Dynamic/` on demand

Some theorems in `OpenDP/Dynamic/` are mathematics, not runtime
correspondence. They move to the kept layer as the migrated case needs them.
Nothing is deleted until a phase passes. Starting list:

- `fixedDPStart_rosterLeaf`, `scalarDPFilterStart_rosterLeaf`,
  `fixedZCDPStart_rosterLeaf`, `scalarZCDPFilterStart_rosterLeaf`
  (`PackedBudgetLeaves.lean`); `fixedRDPStart_rosterLeaf`,
  `exactRDPFilterStart_rosterLeaf` (`PackedRDPLeaves.lean`);
  `rdpCap_rosterLeaf` (`RecursiveMixedRDP.lean`);
- the `*_asChild` and `*_contextualAsChild` selection theorems;
- the registry results for dynamically growing rosters.

### Phase A: built-ins (go/no-go)

One question: does the proof architecture work for built-ins. Phase A
mentions no resumable machine, suspension or component identifier.

Through Python, with the minimum ABI, one implementation of:

- a privacy filter with a built-in Laplace measurement;
- a nested filter with independently owned state, using the open catalogue
  (or the closed universe if the catalogue obligation fails);
- aliases, denial, admitted failure, subsequent success, and reporting at
  another permitted distance;
- the filter theorem against the accountant interface, for at least two
  accountants;
- no accounting mutex held during the private computation;
- privacy for arbitrary finite adaptive interactions, derived from the
  executable definitions.

Acceptance:

1. **Closed privacy theorem.** No external mathematical premises.
2. **Single implementation.** The exported path executes the verified
   definitions, and the superseded implementation is retired.
3. **No accidental independence assumptions.**
4. **Minimal state.** Accounting nodes hold no private machine state,
   registry or execution history beyond what their semantics require.

Record against the baseline: retained trusted base, new implementation and
proof size, and which modules the migrated case no longer imports.

### Phase B: foreign components

See [PURE_CORE_FOREIGN.md](PURE_CORE_FOREIGN.md). Its spike gates Phase B,
not Phase A.

## Scope of change

Estimates from reading definitions, not from a port. Line counts are `wc -l`
over `OpenDP.lean` and `OpenDP/**/*.lean`; theorem counts are lines matching
`^(private )?(theorem|lemma) `. Baseline at `c899ee5`, not rebuilt: 120,676
Lean lines; `OpenDP/Dynamic/` 28,947 lines and 1,003 theorems.

| Area | Lines | Expectation |
|---|---|---|
| Samplers, Measurements, Transformations | ~53k | Kept |
| Probability, Measures, Metrics, Domains, Numerics, PLD, Math, Accounting, Reporting | ~12k | Kept |
| Protocols, Adaptive, Concurrent, filter privacy | ~10k | Kept |
| Core | ~900 | Contract simplified |
| `Queryable.lean` | ~190 | Reservation driver kept; handles rebuilt on it |
| Dynamic | ~29k | Codecs, descriptors, FFI entry points and mathematics kept or moved; runtime correspondence retired as cases migrate |

Removing the effect parameters touches 4 Core files, 9 Dynamic files and
`Queryable.lean`, plus about 170 mechanical `Id Sampler` type applications.
The implementer may delete abstractions that become unnecessary. Deletion
follows a passing phase.

## Deferred

- Redesign of the guarantee representation.
- Overlapping submissions to one handle.
- Parent reports reflecting a child's realized expenditure; odometers as
  children.
- Any wholesale core rewrite beyond what the phases require.

## Open questions

- How much of `OpenDP/Dynamic/Core.lean` (5,016 lines) is codec and dispatch
  versus proof.
- Whether dynamically growing rosters are covered once the registry
  mathematics is moved out of `Dynamic/`.
- Performance of driving releases through `Sampler` for large outputs.
