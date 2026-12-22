# Pure core design

Status: proposal. No code on this branch implements it yet. Baseline is
`c899ee5` on `inductive-core`.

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
| Accounting compositor (filter, fixed budget, odometer) | Pure admission and reporting policy |
| Stateful private mechanism | Executable sampler-based state machine |
| Mathematical interaction | `Protocol`, derived from the above |
| Foreign component | Parameter with an explicit history-independent contract |
| Runtime shell | Entropy, state ownership, atomic mutation, callback invocation, transport |

One public measurement abstraction covers all of these. **Uniform correctness
does not require uniform internal representation.**

### Proof as a field

`Measurement` and `Transformation` carry their privacy or stability proof
unconditionally. A built-in object is sound because it exists. Remove
`MeasurementEffect`, `TransformationEffect.Premise`, `obligation` and the
packed `certified` flags if the experiment confirms nothing needs them.
Packing for the FFI preserves the checked object existentially instead of
maintaining a parallel certification hierarchy (`PackedObservation`).

Errors that can depend on private data are values in the output type
(`Sampler (Except E A)`), so the privacy statement covers them.

### Accounting compositors are pure policies

A filter or fixed-budget compositor holds no private randomness. Its interface
is:

```lean
admit  : State → Request → Option State
report : State → Distance → Report
```

The submitted measurement supplies the private computation. The existing
reservation primitives in `OpenDP/Queryable.lean` (`reserveBudgetSlot`,
`commitBudgetSlot`, `finishBudgetSlot`, `runReservedQuery`) sequence
admit, run and finalize, and remain the single shared driver.

This avoids a recursively typed machine whose queries are proof-carrying
measurements one universe above its state.

### Stateful private mechanisms are sampler machines

```lean
structure Machine (X Q A B : Type) where
  State : Type
  start : X → Sampler (State × B)        -- B is the startup observation
  step  : State → Q → Sampler (State × A)
  start_normalized : …
  step_normalized  : …
```

Its protocol is `Protocol.ofSampler`, and the transcript law is
`viewSamplerProtocol_law`. Both exist in `OpenDP/Protocols.lean`.
`concurrentSamplerStep`, `concurrentSamplerView_law` and
`budgetDriverSampler_run` in `OpenDP/QueryableRefinement.lean` already give
the executable dispatcher and budget driver with their laws. The work is to
promote this proof model into the implementation.

### Independently owned state

A parent reserves a child's entire declared guarantee at admission and never
reads the child's later expenditure. Each handle therefore references its own
state. There is no root lock, no state tree and no path-based addressing.

The pure state is never exposed to the analyst. A copyable or immutable
state would allow branching from an earlier budget. Handles are opaque and
own their state.

### Combinators are polymorphic, not a DSL

Combinators are written once against the primitive operations they need, in
the style of `concurrentStep` in `OpenDP/Concurrent.lean`. Agreement between
the sampler interpretation and the law interpretation is proved per
combinator. No program syntax or interpreter tree is introduced unless the
experiment shows it is needed.

Combinators are not instantiated at `IO`. Built-in paths produce a sampler
that the shell drives with the existing buffered driver. Paths with a foreign
call are sequenced by the shared driver as pure admit, call, pure finalize.
Sequencing equations that follow from unfolding the monad (for example the
existing `submit_apply` and reservation equations) are kept. Nothing is
claimed about the semantics of native primitives.

### Privacy guarantees

`PrivacyGuarantee` stays a bag of facts, and stays in its current
representation through the experiment. Its meaning is the conjunction of its
facts on a pair of laws. Separating that meaning from efficient accounting
and lazy reporting representations is deferred.

## Composition

| Computation | Reasoning |
|---|---|
| Ordinary measurements | Existing sampler privacy |
| Nested accounting over ordinary measurements | Adaptive composition with an accounting invariant |
| Arbitrarily interleaved stateful private mechanisms | Concurrent composition with the stronger witness (`StrongMixture`) |

The accounting invariant is stated against the actual accountant: direction,
mixture slack, covered distances and conservative rounding. "Expenditure
below a cap" is not sufficient.

Whether the second row is cheaper than routing everything through concurrent
composition is an empirical question for the experiment. Two parallel
infrastructures are not wanted if one handles both economically.

Each composition theorem states whether it requires independent kernels or
permits adaptive dependence.

## Foreign components

Verification of user-defined components is conditional. That is not
vacuity, provided the condition is about the component only.

| Component | External contract |
|---|---|
| Transformation | A fixed, total, stable function with no observable private side effects |
| Ordinary measurement | A fixed conditional kernel satisfying its map, realized on every invocation given prior execution |
| Postprocessor | Depends only on permitted observations and public information |
| Interactive measurement | A stateful protocol satisfying its declared transcript and applicable composition guarantees |

Contracts are stated against a **history-dependent environment**: a foreign
measurement is modelled as a function from prior execution and input to a
law, and its contract is

```
∀ h x, eval h x = K x
```

The history is the full prior execution, including every callback's inputs
and unreleased outputs, not the public transcript. Contracts constrain
observable behaviour only: caching and buffer reuse are permitted.

Two constructions must be provably excluded:

- **Shared randomness.** `M₁(x) = R`, `M₂(x) = R ⊕ x`. Each is marginally
  zero-DP; together they reveal `x`.
- **Leaking transformation.** A transformation retains a private intermediate
  that a later callback releases.

Runtime checks are defence in depth. An output-domain check does not
discharge totality: a failure that depends on private data is itself a
release.

Each object carries a runtime-visible list of the foreign components it
depends on and their declared contracts. The list is derived from the
construction, with a theorem that the listed contracts suffice. Built-ins
have an empty list. It is not a second certification system.

A general shared-state oracle model is deferred until a concrete use needs
it. A foreign callback that itself submits queries needs an interactive
contract or is out of scope.

## Claims and their assumptions

These four claims are documented separately.

| Claim | Remaining assumptions |
|---|---|
| Built-in machine privacy | None beyond Lean's foundations |
| Mixed machine privacy | Named user component contracts |
| Native execution realizes the machine | Entropy, state ownership, atomicity, primitive realization |
| Python observations have the declared guarantee | Native realization, FFI and host fidelity, user contracts |

`#print axioms` checks the first two. It cannot establish the last two.

## Supported execution model

| Execution pattern | Guarantee |
|---|---|
| Serialized submissions to one handle, including aliases | Covered |
| Arbitrary logical interleaving of independent child handles | Covered by the applicable composition theorem |
| Overlapping submissions to the same handle | Outside the verified observation model |
| Reentrant callbacks accessing live handles | Outside the verified observation model |

A busy or success reply to an overlapping submission is an API response that
can depend on how long a private computation runs. It is a limit on the
theorem's scope, not a timing side channel to be waved away. Busy rejection
stays as a runtime safeguard.

## What is verified

| Verify | Do not verify |
|---|---|
| Privacy definitions against textbook forms, with a negative example each | Mutex frames, allocation freshness, handle aliasing and ownership |
| Sampler law equals the target distribution and is normalized | Short reads, refill chains, world tokens |
| Each constructor's map, including conservative float rounding | ABI error codes and terminal outcomes |
| Each transformation's stability | Per-shape transcript theorems |
| Combinators, filters and odometers against the derived protocol | Foreign callback execution |
| Sampler run on iid bytes has its law (exists) | Timing and resource failures |
| FFI decode yields the checked object that runs | |
| Composition preserves the dependency list exactly | |

Standing rule: every hypothesis structure has an inhabitant in the test
suite, and every published theorem is applied to a closed term.

## The vertical experiment

One implementation supports all of:

- A native executable privacy filter.
- A nested filter with independently owned state.
- A built-in Laplace measurement.
- A user-defined measurement under an explicit conditional contract.
- A mixed composition returning both an ordinary value and a live handle.
- Aliases, denial, admitted failure, subsequent success, and reporting at
  another permitted distance.
- Execution through Python without holding an accounting mutex during the
  private computation.
- Privacy for arbitrary finite adaptive interactions, derived from the
  executable definitions.

### Acceptance criteria

1. **Closed privacy theorem.** Built-ins need no external mathematical
   premises. Mixed computations need only named user contracts.
2. **Single implementation.** The exported path executes the verified policy
   and computational definitions. The superseded implementation for the
   migrated case is retired.
3. **Negative examples.** The shared-randomness pair and the leaking
   transformation provably violate their contracts.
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

| Area | Lines | Expectation |
|---|---|---|
| Samplers, Measurements, Transformations | ~53k | Kept |
| Probability, Measures, Metrics, Domains, Numerics, PLD, Math, Accounting, Reporting | ~12k | Kept |
| Protocols, Adaptive, Concurrent, filter privacy | ~10k | Kept |
| Core | ~900 | Contract simplified; ripple into constructors not yet measured |
| `Queryable.lean` | ~190 | Reservation driver kept; handles rebuilt on it |
| Dynamic | ~29k | Codecs, descriptors and FFI entry points kept; runtime correspondence retired as cases migrate |

The implementer may delete foundational abstractions that become
unnecessary, including ones earlier handoffs said to preserve. Deletion
follows a passing experiment, not precedes it.

## Deferred

- Redesign of the guarantee representation (lazy expression, compaction).
- A general shared-state oracle model.
- Overlapping submissions to one handle and reentrant callbacks.
- Any wholesale core rewrite beyond what the experiment requires.

## Open questions for the experiment

- How much of `OpenDP/Dynamic/Core.lean` (5,016 lines) is codec and dispatch
  versus proof.
- How far removing the effect parameters ripples into mechanism and
  transformation constructors.
- Whether nested accounting is cheaper by the adaptive-sequence argument or
  by concurrent composition.
- Performance of driving releases through `Sampler` for large outputs.
