# Pure core design

Status: proposal. No code on this branch implements it yet. Baseline is
`c899ee5` on `inductive-core`. Lean signatures in this document are
unchecked sketches that fix intent, not final declarations.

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
   opaque primitives (`IO.FS.Handle.read`, `Std.Mutex`) and cannot be
   discharged inside Lean. The theorems are permanently conditional and the
   trusted base does not shrink.
2. **Certification is a `Prop` flag.** `certified : Prop` with
   `sound : certified → …`, and `obligation` / `Premise` on `Measurement` and
   `Transformation`, mean that holding an object proves nothing.
   `PackedMeasurement.certified` is `False` for every interactive tag. The
   flag is erased, so bindings cannot observe it.
3. **Theorems are per shape.** Pair, flat roster, two-level, recursive and
   mixed, each multiplied by startup, submit, reports and ownership.
   `INTERACTIVE_COVERAGE.md` is a matrix because no single statement covers
   the cases.
4. **The interactive contract does not compose.** `InteractiveMeasurement`
   promises `TranscriptPrivate`; concurrent composition needs
   `StrongMixture`. Every accounting node therefore needs its own witness
   theorems.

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
| Composite containing a foreign call | Resumable pure machine that yields at the call |
| Mathematical interaction | `Protocol`, derived from the above |
| Foreign component | Parameter with an explicit history-independent contract |
| Runtime shell | Entropy, state ownership, atomic mutation, callback invocation, transport |

**Uniform correctness does not require uniform internal representation.**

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

Decisions this fixes:

- **The private input is not part of the state.** `step` takes `X`, as
  `Protocol.ofSampler` already does. The mutable state stays small, children
  share the parent's data, and a step never copies the dataset when a cell's
  reference is not unique.
- **The contract is its own composition invariant**, which answers problem
  4. It is named abstractly (`InteractivePrivacy` below stands for that name)
  and defined today as `RosterLeafPrivacy` (`OpenDP/ConcurrentProduct.lean`):
  the view bound plus the `StrongMixture` witnesses for each positive-slack
  approximate-DP, Rényi and zCDP field. `concurrent_composition_privacy`
  both consumes and returns it. Clients use only its closure lemmas and never
  unfold it, so the deferred guarantee redesign can change the definition
  without reopening the public contract.
- **Startup observations are the answer to a distinguished first query.**
  `Protocol.view` is a law over histories and every kept composition theorem
  is stated on it. `init` stays hidden as in `Protocol.ofSampler`; a machine
  with a startup observation reserves one query value for it. `Protocol.view`
  is not changed. The `Protocol.startupView` results in
  `OpenDP/Protocols/Startup.lean` relate the two forms.
- **No all-`none` maps.** Every `DirectionalGuarantee` field is optional, so
  a map that returns no facts satisfies `Holds` trivially. `advertised`
  requires at least one present fact, and each constructor proves the field
  it advertises is present. This is only a guard against the empty map. A
  present fact with δ = 1 or infinite ε is still vacuous by definition; no
  notion of a "nontrivial" fact is introduced. Constructors can therefore
  fail: see Composition for the case that forces this.
- **Soundness, availability and eligibility are separate.** A map that
  returns `none` at every distance satisfies `advertised` and proves
  nothing useful.

  | Property | Meaning |
  |---|---|
  | Soundness | Every emitted fact is true (`private'`) |
  | Availability | At least one supported distance yields the promised representation |
  | Eligibility | The requested accountant can consume the guarantee |

  A constructor with a declared calibration distance proves availability at
  that distance. A composition proves availability under its compatibility
  conditions. Eligibility is checked by the accountant at admission.
  Mathematically legitimate trivial bounds are not prohibited.
- **An odometer** carries the same machine with no map; its contract is the
  pointwise and compensated-moment statements in
  `OpenDP/Odometer/Definitions.lean`. It has no declared guarantee to
  reserve, so it cannot be admitted as a child. A nested context is a filter
  with a finite cap. An odometer is a root.

### Proof as a field

`Measurement`, `Transformation` and `InteractiveMeasurement` carry their
proof unconditionally. A built-in object is sound because it exists. Remove
`MeasurementEffect`, `TransformationEffect.Premise`, `obligation` and the
packed `certified` flags if the experiment confirms nothing needs them. The
effect machinery is referenced in 4 Core files, 9 Dynamic files and
`Queryable.lean`, plus about 170 mechanical `Id Sampler` type applications.
Packing for the FFI preserves the checked object existentially instead of
maintaining a parallel certification hierarchy (`PackedObservation`).

A foreign object cannot carry an unconditional proof. Its theorem has the
shape `contract → private`, the same shape as the baseline's
`checked : Premise obligation → Sound`. What differs:

- the premise is a fixed schema (see Foreign components), not an arbitrary
  `Prop` chosen by the constructor;
- it names a registered component and appears in the runtime-visible
  dependency list;
- no built-in can acquire one: a built-in's list is empty by type.

Errors that can depend on private data are values in the output type
(`Sampler (Except E A)`), so the privacy statement covers them.

### Accounting compositors are pure policies over costs

A filter or fixed-budget compositor holds no private randomness. Its policy
is stated over the cost, not the request:

```lean
admit  : State → PrivacyGuarantee → Option State   -- existing `charge`
report : State → Distance → Report
```

The request is a typed, proof-carrying object and lives one universe above
the state:

```lean
inductive Request (D K) : Type 1
  | release (m : Measurement D K A) (encode : A → Data)
  | spawn   (m : InteractiveMeasurement D K Q A) (kind : MachineKind)
  | foreign (c : ComponentId)
```

A foreign request carries an identifier, never a function (see No foreign
closures in pure values).

**One theorem over an accountant interface.** The baseline multiplies
theorems by accountant (approximate DP, zCDP, RDP table) as well as by shape.
The target is `RosterLeafPrivacy` closure stated once for filters and fixed
budgets against an accountant structure (state, `charge`, the emitted map and
its soundness lemma), building on the generic `budgetProtocol`. Odometers
have a different contract and need their own statement, so expect two
theorems, not one. If the single statement cannot be reached, the matrix over
accountants is inherent, and Phase A should find that out.

The existing reservation primitives in `OpenDP/Queryable.lean`
(`reserveBudgetSlot`, `commitBudgetSlot`, `finishBudgetSlot`,
`runReservedQuery`) sequence admit, run and finalize, and remain the single
shared driver. `measurementFilter` in `OpenDP/AdaptiveMeasurements.lean` and
`budgetDriverSampler_run` in `OpenDP/QueryableRefinement.lean` are the
existing proof model.

### No foreign closures in pure values

At the baseline `ForeignCallback` is declared as a pure
`Value → Option Value` (`OpenDP/Dynamic/Core.lean`) while calling into the
host. It sits inside user domains, user metrics and foreign maps, so
admission and descriptor comparison are not actually pure, and the compiler
may duplicate, drop or reorder the calls.

Rules:

- No value in the core contains a function that runs foreign code.
- Every foreign operation is a `Yield.call` by `ComponentId`.
- Ledgers store data: tabulated costs, identifiers, or pure Lean maps of
  built-ins. Never foreign functions.

A filter evaluates a submitted map at its one fixed distance, so a foreign
cost is tabulated once at admission, before that measurement's private
computation runs. This **narrows** the data-dependent-map attack: a map can
no longer read what its own measurement retained. It does not remove it: a
map can still read state retained by an earlier foreign measurement that has
already run. The public-accounting-operation contract and its negative
example stay.

Reporting at another permitted distance needs the submitted maps, not one
tabulated cost. For built-ins the ledger keeps the map, which is a pure Lean
function. For a ledger containing a foreign submission, **a report at any
distance other than the admission distance is rejected** as a usage error.
Yielding a call at report time is a possible later extension.

### Data and handles

`Value` lives in `Dynamic/` and contains `PackedQueryable`, an `EIO` closure.
The core instead has a first-order data universe, `Data`, with no closures
and no handles. A handle appears in a transcript only as an index. Laws sum
over `Data`, and state is comparable and replayable in tests.

**Host-owned values.** Private data is often a host object, such as a data
frame, and so is the output of a user transformation. At runtime these are
opaque tokens; their mathematical meaning comes from the component's model.
Rule: **an opaque token is never an observation.** It may appear in call
arguments and in state. Anything a built-in consumes or the analyst sees is
decoded to `Data` at the boundary, and that decoding is part of the foreign
transformation's contract.

### Universes

`Protocol.State : Type`, but the derived protocol of a filter that admits
interactive children must hold heterogeneous child states indexed by a
`Type 1` request. The executable avoids this because children own their
state; the derived protocol does not.

**Preferred: an open catalogue.** `ConcurrentState` already holds
heterogeneous child states indexed by a small type
(`child : I → Protocol X Q A`). State the composition theorem for an
arbitrary small catalogue of checked requests:

```lean
I : Type
catalogue : I → Request D K
```

The large request objects stay outside the registry, which stores catalogue
indices and child states. Adding a new interactive mechanism then changes no
central type. The proof obligation is that this covers the dynamically
selected requests the exported interface permits (for example by indexing
the catalogue by public transcripts, since an analyst's strategy is a
function from transcripts to requests) while keeping the mixture witnesses
uniform over analysts and horizons. This is a spike objective.

**Fallback: a closed universe.** Child machine states are drawn from a closed
universe of codes (`MachineKind`). It keeps the registry in `Type` but makes
every new mechanism a change to a central type, decoder and proofs, which
works against extensibility. Making `Protocol.State` universe-polymorphic is
the other alternative and would ripple through the kept composition layer.

`MachineKind` in the `Request` sketch above stands for whichever of these is
adopted.

### Stateful private mechanisms are sampler machines

`Protocol.ofSampler` and `viewSamplerProtocol_law` in
`OpenDP/Protocols.lean` derive the protocol and transcript law.
`concurrentSamplerStep` and `concurrentSamplerView_law` in
`OpenDP/QueryableRefinement.lean` give the executable dispatcher with its
law. The work is to promote this proof model into the implementation.

### Live handles and ownership

A pure step cannot allocate a cell. In the proof model a start returns a
`Nat` index into a registry (`ConcurrentState` in `OpenDP/Concurrent.lean`).
The executable does not keep that registry: each handle references its own
cell, because a parent reserves a child's entire declared guarantee at
admission and never reads the child's later expenditure.

This rests on one named trusted assumption, stated once and not proved:

> **Disjoint cells realize the product machine.** A set of independently
> owned cells, each mutated only by serialized submissions to its handle,
> behaves as the logical registry of the derived protocol, with the handle
> standing for the registry index.

No theorem is stated about `Std.Mutex`. Aliases are covered as a logical
matter (an alias is the same registry index, and submissions through it are
serialized with the original); native token identity is not verified.

Reporting follows from ownership. A handle reports its own ledger. A parent's
report charges each child its reserved cap at admission
(`concurrentTranscriptCost`). **Scope cut:** the baseline's reports addressed
through a parent by logical path (`DescendantReports.lean`,
`RecursiveMixedReports.lean`) are replaced by reporting on the child's own
handle. A parent report that reflects a child's realized expenditure is out
of scope.

The pure state is never exposed to the analyst: a copyable state allows
branching from an earlier budget. Handles are opaque. Direct Lean use of
`Machine.step` on a public state is outside the theorem; the guarantee is
for interaction through a state-owning handle.

### Mixed composites: resumable machines

A foreign callback cannot be embedded in `Compact.Sampler`, whose executable
definition is a pure cursor transition. One submitted measurement such as

```text
compose([builtin, foreign, pair(builtin, foreign), filter])
```

must still be evaluated by one implementation, preserving execution order,
conditional sampling, failures and startup observations.

Primary design: a composite is a **resumable pure machine** that yields at a
foreign call, as `Sampler`'s `Chunk` already yields for an entropy refill.

```lean
inductive Yield (A S : Type)
  | done (a : A)
  | call (c : ComponentId) (arg : Data) (resume : S)

structure Resumable (A : Type) where
  State : Type
  calls : Nat                                   -- bound on the number of calls
  start : Sampler (Yield A State)
  resume : State → Data → Sampler (Yield A State)
  bounded : …                                   -- no run yields more than `calls` times
```

The bound is required. Without it a machine can yield forever, and neither
its law nor its normalization is defined without fuel or a limit argument.
One natural-number bound is a restriction: `bind` can select a continuation
whose number of calls depends on the sampled result, so sequencing needs a
uniform bound over continuations. That holds for statically assembled
pipelines, which is the supported case.

An ill-typed reply to `resume` is a declared failure value, not undefined
behaviour. The shell performs the call and resumes. The executed object is the pure
definition; the trusted part is one small loop. The law of a composite is
defined by folding the machine against a history-dependent environment for
its foreign components. This is the `Machine` above with the foreign
component in the analyst's seat. It is not a syntax tree.

**Substitution lemma.** The kept composition theorems are stated on plain
laws (`reply : X → Q → Law A`). They are reusable only if, under the
fixed-kernel contracts, the law of a resumable machine equals the chain of
`Law.bind` obtained by substituting each component's model kernel at its
call sites. The lemma is stated at the level of laws, not samplers: a
foreign model is a kernel with no sampler. With no `call`, it reduces to the
sampler's law. If this lemma is short, nothing in the kept layer is
restated. If it is not, every composition result has to be redone for
resumable machines.

**Sequencing law.** The general form, and the decisive result for the
spike, is a law for `bind` on resumable computations:

```lean
law env (p.bind f) = (law env p).bind (fun a => law env (f a))
```

under the fixed-kernel contracts, the history interpretation and the
uniform call bound. A substitution proof specialized to one composite could
pass without establishing the architecture; this one cannot.

Rejected as the primary design: writing combinators once against draw and
call and instantiating them at both laws and the release monad. The proof
would concern one instantiation and execution another. Lean has no
parametricity theorem linking them, so the link is either trust or a
`Release.Refines`-style refinement, which this design removes. It is also
the baseline's `MeasurementEffect F S` again, and built-in operands inside a
mixed composite would inherit the gap.

Sequencing equations that follow from unfolding the monad (the existing
`submit_apply` and reservation equations) are kept for the shared driver.
Nothing is claimed about the semantics of native primitives.

A two-day spike on `Resumable` precedes the experiment (see below).

### Suspension protocol

**Two kinds of suspension.** Every foreign operation yields, including
privacy maps and descriptor comparisons, and a cost cannot be charged before
it is obtained.

| Suspension | Budget status | Argument |
|---|---|---|
| Public preparation (map, comparison) | Uncharged | Public data only |
| Authorized private computation | Charged | May be private |

A submission with a foreign map suspends for preparation, then is admitted
against a snapshot, as `reserveBudgetQueryWith` in `OpenDP/Queryable.lean`
already does: the commit is rejected if the generation has moved.

**Resumptions are single-use.** A charged suspension is an already
authorized computation; resuming it twice would yield two releases for one
reservation. The reservation ticket enforces:

- exactly one successful consumption of each suspension;
- binding to the owner, the generation and the expected component;
- rejection of stale, duplicated and mismatched resumptions;
- no repeated private execution after a rejection.

This is accounting policy. It is stated as pure transitions and
machine-checked. Physical atomicity of the mutation is trusted.

**Suspension traffic is private.** Three parties are distinguished: the
trusted execution environment, the registered user component, and the
analyst. The privacy claim is about the analyst's observations. A charged
suspension can carry the private input or an unprivatized intermediate, and
the sequence and identity of calls can itself depend on private data. The
driving loop therefore belongs to the trusted execution environment: it is
binding-internal, it is counted in the trusted shell, and nothing it
receives is exposed through the public API. "An opaque token is never an
observation" is necessary but not sufficient, since a loop may also receive
decoded private values.

### Failure of a step in progress

- **Accounting nodes.** Admission is one atomic pure transition and the
  charge is committed before the private computation runs. The charge is
  kept whatever happens afterwards.
- **Sampler machines and suspended composites.** A step in progress holds
  the state. If it ends by entropy failure, interrupt or host exception, the
  handle is **poisoned**: every later submission is rejected, and the charge
  is kept.
- **Abandonment.** A suspended handle is busy, so further submissions are
  rejected. Freeing a suspension without resuming it poisons the handle with
  the charge kept. No separate mechanism is needed.

### Privacy guarantees

`PrivacyGuarantee` stays a bag of facts, and stays in its current
representation through the experiment. Its meaning is the conjunction of its
facts on a pair of laws. Separating that meaning from efficient accounting
and lazy reporting representations is deferred.

## Foreign function interface

Changes here alter signatures, so they are fixed before Phase A.

- **Resumption is the ABI primitive.** A submission can return "call
  component `c` with this argument" to the host, and the host calls a resume
  entry point with the reply. No Lean frame is on the stack during host
  code. This removes callback retain and release, interpreter-lock re-entry
  and thread attachment inside callbacks. Each binding has one small driving
  loop; a C convenience loop can sit on top.
- **One outcome type for every entry point.** Phase A needs only released,
  denied and charged failure; the full type arrives with resumption in
  Phase B.

  | Outcome | Charged | Handle after |
  |---|---|---|
  | Released | Yes | Live |
  | Denied | No | Live |
  | Declared failure | Yes | Live |
  | Infrastructure failure | Yes | Poisoned |
  | Usage error | No | Live |
  | Suspended for preparation | No | Live; commit checks the generation |
  | Suspended for private computation | Yes | Busy until resumed |

- **A small generic interactive surface:** `submit`, `resume`, `report`,
  `dependencies`, `free`, and a version handshake. The dependency list and
  the guarantee are readable through it.
- **Accounting is native only.** Every report comes from the native ledger.
  The host-side allocation reports in Python and R are a second accounting
  implementation and are removed for migrated cases.
- **Entropy interface.** The shell takes entropy through one `fill` function
  (buffer in, bytes out, no handle). The interface is fixed in Phase A so
  the trusted loop is measured against its final form. Implementing `fill`
  with a platform primitive in place of opening `/dev/urandom` by path is a
  separate issue.

A host callback can submit to another live handle while it holds a
suspension. That is outside the verified model and nothing prevents it. A
later option: the shim records which thread holds an outstanding suspension
and rejects a submission from that thread to any other handle. It catches
the accidental case, not a determined one.

Tracked as separate issues, not part of this design: the cost of marking
newly created object graphs on each crossing, and releasing a handle from a
thread that has not been attached.

## Composition

| Computation | Reasoning |
|---|---|
| Ordinary measurements | Existing sampler privacy |
| Nested accounting and interleaved stateful mechanisms | Concurrent composition on `RosterLeafPrivacy` |

**Concurrent composition is the default** for everything interactive.
`concurrent_composition_privacy` returns `RosterLeafPrivacy` at the emitted
map, so a composite is again an eligible leaf, and
`concurrent_composition_occurrences_privacy` handles repeated operands. An
adaptive-sequence argument for nested accounting over ordinary measurements
is kept only if the experiment measures it cheaper.

Composition **drops the profile and Gaussian fields**: in
`concurrent_composition_privacy` those two obligations are closed by
contradiction, so the emitted guarantee has them as `none`. That is sound. A
composite whose children advertise only those fields emits an empty
guarantee and cannot satisfy `advertised`, so composition constructors can
fail.

Known gaps in the kept layer:

- `concurrent_composition_privacy` covers a fixed roster of two or more
  distinct positions. Dynamically growing rosters are covered by the
  registry results, some of which live in `Dynamic/`.
- Filter-level `RosterLeafPrivacy` closure (`fixedDPStart_rosterLeaf`,
  `scalarDPFilterStart_rosterLeaf`, `exactRDPFilterStart_rosterLeaf` and
  relatives) lives in `Dynamic/PackedBudgetLeaves.lean` and
  `Dynamic/PackedRDPLeaves.lean`. It is mathematics and must move, not be
  retired.

The accounting invariant is stated against the actual accountant: direction,
mixture slack, covered distances and conservative rounding. Each composition
theorem states whether it requires independent kernels or permits adaptive
dependence.

## Foreign components

Verification of user-defined components is conditional. That is not
vacuity, provided the condition is about the component only.

| Component | External contract |
|---|---|
| Transformation | A fixed, total, stable function with no observable private side effects |
| Ordinary measurement | A fixed conditional kernel satisfying its map, realized on every invocation given prior execution |
| Postprocessor | Depends only on permitted observations and public information |
| Interactive measurement | A stateful protocol satisfying the interactive contract at its declared map |
| Public accounting operation | A fixed function, independent of private execution history |

Contracts are stated against a **history-dependent environment**: a foreign
measurement is modelled as a function from prior execution and input to a
law, and its contract is

```
∀ h x, eval h x = K x
```

The history is the full prior execution, including every callback's inputs
and unreleased outputs, not the public transcript. Contracts constrain
observable behaviour only: caching and buffer reuse are permitted.

This contract is about a **model** of the callback. That the registered
callback behaves as its model is part of native realization, not of the
mathematical theorem.

**Public accounting operations.** A foreign measurement supplies an
executable privacy map as well as an evaluator (`extrinsicMeasurementProgram`
in `OpenDP/Dynamic/Core.lean`). A filter's ledger retains submitted maps and
re-evaluates them when reporting at another distance
(`PackedOdometer.report`). A map that consults private execution history can
leak through a report even when the output satisfies the fixed-kernel
condition. The contract therefore covers foreign privacy maps and stability
maps, descriptor and distance comparisons, and reporting callbacks.

Three constructions must be provably excluded:

- **Shared randomness.** `M₁(x) = R`, `M₂(x) = R ⊕ x`. Each is marginally
  zero-DP; together they reveal `x`.
- **Leaking transformation.** A transformation retains a private intermediate
  that a later callback releases.
- **Data-dependent map.** A measurement always returns zero, retains its
  input, and uses it to choose between two valid conservative bounds when its
  map is later queried.

Runtime checks are defence in depth. An output-domain check does not
discharge totality: a failure that depends on private data is itself a
release.

Each object carries a runtime-visible list of the foreign components it
depends on and their declared contracts, derived from the construction, with
a theorem that the listed contracts suffice. A filter built from built-ins
can later admit a foreign measurement, so the dependencies of a transcript
are cumulative over submissions.

Verification dependencies are not the same set as accounting provenance. A
foreign map that is evaluated for a submission that is then denied has still
influenced an observable response, so its contract is a dependency of the
transcript although it is absent from the expenditure ledger. The ledger is
reused where possible; every foreign operation that was evaluated is
recorded, admitted or not.

A general shared-state oracle model is deferred. A foreign callback that
itself submits queries needs an interactive contract or is out of scope.

## Claims and their assumptions

| Claim | Remaining assumptions |
|---|---|
| Built-in machine privacy | None beyond Lean's foundations |
| Mixed machine privacy | Hypotheses naming each foreign component's model contract |
| Native execution realizes the machine | Entropy, disjoint cells, atomicity, primitive realization, each callback behaves as its model |
| Python observations have the declared guarantee | Native realization, FFI and host fidelity |

`#print axioms` checks the first row. For the second row it shows only that
no axiom was added; the hypotheses are read from the theorem statement and
must match the dependency list. It cannot establish the last two rows.

## Supported execution model

| Execution pattern | Guarantee |
|---|---|
| Serialized submissions to one handle, including aliases | Covered |
| Arbitrary logical interleaving of independent child handles | Covered by concurrent composition |
| Overlapping submissions to the same handle | Outside the verified observation model |
| Reentrant callbacks accessing live handles | Outside the verified observation model |

A busy or success reply to an overlapping submission is an API response that
can depend on how long a private computation runs. It is a limit on the
theorem's scope. Busy rejection stays as a runtime safeguard.

## What is verified

| Verify | Do not verify |
|---|---|
| Privacy definitions against textbook forms, with a negative example each | Mutex frames, allocation freshness, native token identity |
| Sampler law equals the target distribution and is normalized | Short reads, refill chains, world tokens |
| Each constructor's map, including conservative float rounding | Transport of an exported outcome through C and Python |
| Each constructor's advertised fact is present | Per-shape transcript theorems |
| Each transformation's stability | Foreign callback execution |
| Combinators, filters and odometers against the derived protocol | Timing and resource failures |
| Sampler run on iid bytes has its law (exists) | |
| FFI decode yields the checked object that runs | |
| Composition and admission preserve the dependency list exactly | |
| Declared failures (see below) | |

### Observable failures

- **Proved.** A declared failure is a value in the normalized observation
  law, is charged correctly, and is converted to the intended Lean-level
  exported outcome. `Release.raiseOutcome` in `OpenDP/Dynamic/Release.lean`
  is the existing terminal conversion.
- **Trusted.** Faithful transport of that outcome through C and Python.
- **Excluded explicitly.** Infrastructure failures outside the modeled
  execution assumptions, such as entropy source or allocation failure.

### Nonvacuity

- Shared contracts and hypothesis structures are **jointly** inhabited in the
  test suite.
- Each distinct public verification path has a closed example.
- Substantive negative examples exist for each contract.

Instantiating every theorem on a closed term is not required.

### Mechanical guardrails

Checked in CI for everything under the new core:

- No `IO.RealWorld`, `Std.Mutex` or `EIO` in a theorem statement. The shared
  driver's sequencing equations are about `EIO`; they live in the shell
  module, outside the new core.
- No import of `OpenDP/Dynamic/` from the new core.
- No `Prop`-valued structure field that is not itself the proof (no
  `certified`, `obligation` or `premise` fields).
- No new theorem named for a composition shape (pair, flat, two-level).
- No function-typed field or constructor argument in the core that holds
  foreign code.

## Plan

### Step 0. Extract mathematics from `Dynamic/` on demand

Some of the 1,003 theorems in `OpenDP/Dynamic/` are mathematics, not runtime
correspondence. They are moved to the kept layer as the migrated case needs
them; there is no up-front classification, and nothing is deleted until a
phase passes. Starting list of mathematics already identified:

- the `*_rosterLeaf` theorems: `fixedDPStart_rosterLeaf`,
  `scalarDPFilterStart_rosterLeaf`, `fixedZCDPStart_rosterLeaf` and
  `scalarZCDPFilterStart_rosterLeaf` in `PackedBudgetLeaves.lean`;
  `fixedRDPStart_rosterLeaf` and `exactRDPFilterStart_rosterLeaf` in
  `PackedRDPLeaves.lean`; `rdpCap_rosterLeaf` in `RecursiveMixedRDP.lean`;
- the `*_asChild` and `*_contextualAsChild` selection theorems;
- the registry results for dynamically growing rosters.

A mechanical pass by token use finds 15 files (84 theorems, 3.4k lines) with
almost no runtime vocabulary. It is a hint for where to look, not a
classification.

### Step 1. Spike

Three objectives, in this order:

1. **Compositional semantics for resumable computations.** Define
   `Resumable` with its call bound and its law against an environment, and
   prove the sequencing law for `bind`. The substitution lemma and the
   foreign-free reduction follow from it. `compose([builtin, foreign])` with
   a closed privacy theorem under the foreign contract is the smoke test.
2. **Suspension behaviour.** Pure transitions for preparation and charged
   suspensions, with the single-use ticket properties proved. A host-driven
   loop that keeps suspension traffic out of the public API.
3. **An open catalogue.** The composition theorem over an arbitrary small
   catalogue of requests, covering dynamically selected requests with
   uniform witnesses, as the alternative to `MachineKind`.

The original two-day box covered a narrower spike. With three objectives the
box needs resetting before starting; objective 1 alone is the two-day item.

**Kill criterion.** Stop and reconsider the representation before Phase A if
any of these holds:

- the sequencing law is not short, so kept composition theorems would need
  restating;
- the single-use properties cannot be stated on the existing reservation
  transitions;
- the shell loop cannot be kept free of policy.

Failing objective 3 is not a kill: the fallback is the closed universe.

This document is revised from what the spike finds. Its signatures are
unchecked and are expected to change.

### Step 2. Phase A: built-ins (go/no-go)

Phase A answers one question: does the proof architecture work for
built-ins. It uses the minimum ABI (`submit`, `report`, `free`). Resumption,
the full outcome type and the rest of the generic surface are Phase B.

Through Python, one implementation of:

- a privacy filter with a built-in Laplace measurement;
- a nested filter with independently owned state;
- aliases, denial, admitted failure, subsequent success, and reporting at
  another permitted distance (built-in maps, kept in the ledger);
- an outcome that distinguishes released, denied and charged failure;
- every report taken from the native ledger;
- entropy through the `fill` interface;
- the filter theorem stated against the accountant interface, for at least
  two accountants;
- no accounting mutex held during the private computation;
- privacy for arbitrary finite adaptive interactions, derived from the
  executable definitions.

Proposed thresholds, to be confirmed before starting:

| Measure | Bar |
|---|---|
| Premises of the final privacy theorem | None |
| Imports of `OpenDP/Dynamic/` by the migrated case | Codec and descriptors only |
| New implementation plus proof for the case | At most 2,000 lines |
| Trusted shell, including each binding's driving loop | At most 150 lines, no policy decisions |
| Superseded native policy code for the case | Deleted |
| Time box | Two weeks |

The bars are diagnostic targets. Missing one is a finding to report, not
something to proof-engineer around.

### Step 3. Phase B: mixed and stateful

- Resumption as the ABI primitive, the full outcome type, and the generic
  interactive surface with the dependency list.
- A user-defined measurement under its contract, submitted to the filter.
- A user transformation feeding a built-in measurement, with a host-owned
  intermediate value that is never an observation.
- Mixed composition inside a single submitted measurement: built-in and
  foreign operands, a nested pair of both, and a filter.
- A mixed composition returning both an ordinary value and a live handle.
- A machine with a startup observation.
- Rejection of a report at another distance once a foreign submission is in
  the ledger.
- Poisoning on a failed or abandoned suspension, with the charge kept.
- The three negative examples.

### Acceptance criteria

1. **Closed privacy theorem.** Built-ins need no external mathematical
   premises. Mixed computations need only named component contracts.
2. **Single implementation.** The exported path executes the verified policy
   and computational definitions. The superseded implementation for the
   migrated case is retired.
3. **Negative examples.** The shared-randomness pair, the leaking
   transformation and the data-dependent map provably violate their
   contracts.
4. **No accidental independence assumptions.** Each composition result states
   whether it needs independent kernels.
5. **Minimal state.** Ordinary accounting nodes need no private machine
   state, registry or execution history beyond what their semantics require.

### Measurements

Against the baseline, record: retained trusted base (including assumptions
moved into the runtime shell), new implementation size, proof size, and
which existing modules the migrated case no longer imports.

Baseline at `c899ee5`: 120,676 Lean lines in total; `OpenDP/Dynamic/` 28,947
lines and 1,003 theorems; 19 runtime or frame premise structures. The
baseline was not rebuilt at that commit.

## Scope of change

Estimates from reading definitions, not from a port.

Counts in this document are reproducible: line counts are `wc -l` over
`OpenDP.lean` and `OpenDP/**/*.lean`, and theorem counts are lines matching
`^(private )?(theorem|lemma) `. No count is quoted without its command.

| Area | Lines | Expectation |
|---|---|---|
| Samplers, Measurements, Transformations | ~53k | Kept |
| Probability, Measures, Metrics, Domains, Numerics, PLD, Math, Accounting, Reporting | ~12k | Kept |
| Protocols, Adaptive, Concurrent, filter privacy | ~10k | Kept |
| Core | ~900 | Contract simplified |
| `Queryable.lean` | ~190 | Reservation driver kept; handles rebuilt on it |
| Dynamic | ~29k | Codecs, descriptors, FFI entry points and mathematics kept or moved; runtime correspondence retired as cases migrate, after Step 0 |

The implementer may delete foundational abstractions that become
unnecessary, including ones earlier handoffs said to preserve. Deletion
follows a passing phase, not precedes it.

## Deferred

- Redesign of the guarantee representation (lazy expression, compaction).
- A general shared-state oracle model.
- Overlapping submissions to one handle and reentrant callbacks.
- Parent reports reflecting a child's realized expenditure; odometers as
  children.
- Reports at other distances for ledgers containing foreign submissions.
- Any wholesale core rewrite beyond what the phases require.

## Open questions

- How much of `OpenDP/Dynamic/Core.lean` (5,016 lines) is codec and dispatch
  versus proof.
- Whether a closed `MachineKind` universe is acceptable for child states, or
  `Protocol.State` must become universe-polymorphic.
- Whether dynamically growing rosters are covered by the kept concurrent
  layer once the registry mathematics is moved out of `Dynamic/`.
- Performance of driving releases through `Sampler` for large outputs.
