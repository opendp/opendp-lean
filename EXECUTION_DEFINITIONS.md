# Execution correspondence review surface

Read this alongside [PRIVACY_DEFINITIONS.md](PRIVACY_DEFINITIONS.md).
The mathematical review asks **whether the stated law is private**. This review
asks **whether the modeled native observation has that law**, and which external
contracts are needed to apply that result. Neither is a whole-system security claim.

## Unified measurement design: implemented scope

- `Measurement` and `Transformation` each retain executable fields with erased
  correctness proofs. Packing retains the typed object; the boundary checks
  descriptors before using the shared combinators.
- `extrinsicMeasurement_assumptions` and `extrinsicTransformation_assumptions`
  state what the supplied host code owes. FFI admission does not discharge
  either premise. `ffiMeasureInvoke_contextual_privacy` relates the actual
  one-shot ABI return to the law used by a successful privacy-map claim under
  `NativeSession.Opened` and the packed measurement's assumptions.
- Native finite-tape replay remains separate evidence. It is neither an admission
  requirement for live callbacks nor a substitute for the live-session contract.

These are the core migration claims. The checked serial and routed transcript
results below extend that interface to particular interactive protocols. They
are not prerequisites for one-shot composition and do not cover arbitrary
host errors, unmodeled effects, or overlapping submissions.

## Human-reviewed specifications

Import `OpenDP.ExecutionDefinitions` for the execution definitions together.
This is a review entry point, not a minimal executable dependency closure:
observations deliberately refer to the actual entry points in `Dynamic.Core`.
Existing imports and declaration names remain available.

| Source | Exact review targets | Responsibility |
| --- | --- | --- |
| [Samplers/Definitions.lean](OpenDP/Samplers/Definitions.lean) | `Sampling.Byte`, `Tape`, `readByte`, `Causal`, `Trace`, `weight`, `denote`; `Compact.Cursor`, `Cursor.view`, `Cursor.read`, `cursor`, `viewResult`, `Causal`, `FiniteSampler.logical`; `Chunk`, `Chunk.result`, `Sampler` (especially `stateCausal`, `resume`), `Sampler.spec`, `run`, `logical`, `law`, `Normalized` | Finite bytes, consumed prefixes, unused suffixes, resumable execution and the induced subprobability law. Shared with the mathematical review; no second sampler specification. |
| [Samplers/Entropy.lean](OpenDP/Samplers/Entropy.lean) | `openSource`, `Stream`, `slice`, `Reads`, `Opens`, `Session`, `CursorAt`, `Follows` | Primitive entropy contract and pathwise observation. `Reads`/`Opens` are external premises; `Follows` is proved for built-ins, not assumed per mechanism. |
| [Samplers/EntropyLawDefinitions.lean](OpenDP/Samplers/EntropyLawDefinitions.lean) | `uniformByte`, `iid`, `cylinder` | Independent uniform bytes and finite-prefix events. The ideal distribution is specified on the **source**, not assumed on the output. |
| [Dynamic/Release.lean](OpenDP/Dynamic/Release.lean) | `Release`, `Release.Refines`, `samplerRelease`, `runRelease` | Actual release effect, buffered driver and pathwise correspondence. |
| [Dynamic/Definitions.lean](OpenDP/Dynamic/Definitions.lean) | `MeasurementRefines`, `SpaceKey.MeasurementRefines`, `lowerTransformation`, `Packed.assumptions`/`valid`, `PackedMeasurement.assumptions`/`valid`; sampler-specific `.sound` witnesses | Packed typed payload, descriptor/map agreement and erased premises and theorems. |
| Same module | `PackedDomain`, `PackedSpace`, `PackedQueryable`, `PackedOdometer`, `Value` | Selected descriptors, stored private input, shared reservation action and tagged releases. An interactive handle is not a one-shot private release. |
| [Dynamic/StateDefinitions.lean](OpenDP/Dynamic/StateDefinitions.lean) | `SerialMutex`, `SerialMutex.frames`, `snapshotFrame`, `transitionFrame`, `ChildAllocation`, `NativeReferences` | External cell semantics, noninterference of untouched allocations, initialization/fresh names, and client-token retain/release semantics. These do not assert admission, output laws or privacy. |
| [Dynamic/ObservationDefinitions.lean](OpenDP/Dynamic/ObservationDefinitions.lean) | `nativeReleaseLaw`, `resultWorld`, `submissionResult`, `submissionLaw`, `submissionResponse`, `observedSubmissionStepLaw`, `submissionStepLaw`, `liveRegistryAt` | Actual return events and joint state/answer observations, without conditioning on success. `none` represents the supported denial tag only after its phase has been established. |
| [Dynamic/SerialDefinitions.lean](OpenDP/Dynamic/SerialDefinitions.lean) | `SerialRequest`, `publicMap`, `sampler`, `SerialBudgetState`, `serialSlot`, `SerialOdometerRuntime`, `FixedBudgetRuntime` | Checked request scope and call-boundary coupling. External fields specify entry heap, conditional fresh entropy and parent-cell frames, not a desired transition law. |
| [Dynamic/OwnershipDefinitions.lean](OpenDP/Dynamic/OwnershipDefinitions.lean) | `ReferenceAction`, `remaining`, `OwnershipRequest`, `OwnershipQuery`, `OwnershipAnswer`, `OwnershipHistory`, `ownershipPolicy`, `ownershipClient`, `ownershipCalls`, `OwnershipBoundary.replayReference`, `ClientCounts`, `ownershipReplay` | Public ownership turns, deterministic routing and token-count replay. Acknowledgements do not expose physical reference counts. |

The mathematical protocol observation remains `History`, `Analyst`, `Protocol`,
`Protocol.run` and `Protocol.view` in
[Protocols/Definitions.lean](OpenDP/Protocols/Definitions.lean), together with the
interactive measurement and odometer contracts in the mathematical guide.
These are not replaced by native observations. Public report/ownership turns use
`Protocol.withPublicTurns` and `publicTurnCalls` in
[Protocols/PublicTurns.lean](OpenDP/Protocols/PublicTurns.lean),
`Protocol.rewriteQueries` and `canonicalClientQueries` in
[Dynamic/RegistryRetirement.lean](OpenDP/Dynamic/RegistryRetirement.lean), and the
ownership definitions above. Their correspondence proofs remain in
[Dynamic/OwnershipTranscript.lean](OpenDP/Dynamic/OwnershipTranscript.lean).
Their query/answer alphabets and routing determine what the modeled analyst sees.

### Representation and transport

Review `Code`, `Code.denote`, `Code.tag`, `Error`, `Error.codeNat`, `Error.code`,
`DomainSpec`, `MetricSpec`, `DomainKey.spec`, `MetricKey.spec`, and the `SpaceKey`
carrier/distance/instance projections in
[Dynamic/Registry.lean](OpenDP/Dynamic/Registry.lean), together with `Value.tag`
in [Dynamic/Core.lean](OpenDP/Dynamic/Core.lean), against the public ABI schema. They select the mathematical carrier behind a descriptor;
registry construction and dispatch are not additional privacy axioms.
[Numeric representation](OpenDP/Numerics/Definitions.lean) is shared with the
mathematical review. Lean decoding/conversion in
[Dynamic/Interchange.lean](OpenDP/Dynamic/Interchange.lean), `Value.as`/`read`,
`PackedSpace.readMember` and `Value.readDistance` in
[Dynamic/Core.lean](OpenDP/Dynamic/Core.lean) has checked soundness results;
the C/host transport of those values is external.

## Machine-checked correspondence, not additional trusted assumptions

| Checked connection | Proof / covered implementation |
| --- | --- |
| Finite refills preserve result and unused entropy | `replayFrom_eq`, `BufferedRun.sound`, `BufferedRun.bind`, `runBuffered_follows` in [Samplers.lean](OpenDP/Samplers.lean); covers the actual buffered driver, compaction, short reads and resumption. `BufferedRun` is an intermediate proof relation, not an OS axiom. |
| Native release composition preserves pathwise correspondence | `samplerRelease_refines`, `Release.Refines.pure`, `bind`, `map`, `traverseMapped` in [Dynamic/Core.lean](OpenDP/Dynamic/Core.lean); covers lowering, sequential releases and traversal. |
| Arbitrary certified compositions retain typed witnesses | `packTransformation_certified`, `packMeasurement_certified`, `chain_certified`, `thenMeasurement_certified`, `pair_certified`, `compose_certified`, `postprocess_certified`, `ffiMakePoisson_certified`, candidate-selection certificate preservation in `Dynamic/Core`; covers the same checked native constructors used by the ABI. |
| Source law transfers to actual native results | `trace_suffix`, `Follows.law` in [Samplers/EntropyLaw.lean](OpenDP/Samplers/EntropyLaw.lean); `runRelease_law`, `ffiMeasureInvoke_law`, `PackedMeasurement.native_privacy`, `native_acceptedApproxDP` in [Dynamic/EntropyLaw.lean](OpenDP/Dynamic/EntropyLaw.lean). |
| Tagged deterministic computation preserves the typed contract | `Packed.native_stability`, `Packed.native_check`, membership and decoding soundness in `Dynamic/Core`. |
| Admission and finalization implement public accounting | Operational equations in `Dynamic/Core`, `SerialMutex.reserve`/`finish`, `serial_submit_law`, and native ledger replay in [Dynamic/QueryableRefinement.lean](OpenDP/Dynamic/QueryableRefinement.lean). Pure `BudgetSlot`, `commitBudgetSlot`, `finishBudgetSlot` and the drivers in [Queryable.lean](OpenDP/Queryable.lean) are covered implementations, not independent runtime assumptions. |
| Local joint kernels preserve adaptive transcripts | `Protocol.StateRefinement.view_eq`; `SerialOdometerRuntime.view_eq`, `FixedBudgetRuntime.view_eq`, roster and recursive registry refinements, covered report and ownership transcript theorems. See the [coverage map](PRIVACY_DEFINITIONS.md#native-odometer-boundary). |

In particular, `RegistryObservation.refines`, `BudgetChildMode.Call.localLaw`,
`RegistryExecution.call` and `RecursiveNode.observe` are **proof interfaces**.
They must be discharged by their constructors; supplying the desired equality as
an unexplained hypothesis does not establish native correspondence. The concrete
filter/fixed leaf and recursive branch constructors derive these facts from
shared entropy, mutex, initialization and frame contracts. The associated
runtime plan structures record the selected calls, bindings and external frames.
They are not new mechanism-specific distribution assumptions.

Mechanism-specific sampling, normalization, privacy and certificate-preservation
proofs grow with the library. The external execution contracts above do not.
Adding a built-in must use typed packing or prove preservation for **any**
certified child interpretation; a matching name, tested output or asserted output
law is insufficient. No new execution axiom is needed for a new mechanism.

### Mixed native and callback releases

Import [`OpenDP.Dynamic.NativeSession`](OpenDP/Dynamic/NativeSession.lean) for the
contextual contract for normalized discrete releases. `Realizes` composes using
ordinary `Release` bind. `Good` tracks the live cursor, including prefetch, and
asserts the joint law of unused native and host prefixes on each measurable
history. `of_refines` lifts an existing native `Release.Refines` certificate
with a normalization proof. `of_local` requires the callback to realize its
conditional law and restore the invariant; agreement on the callback's output
marginal alone is not enough (`peek_marginal`, `peek_fails`).

`Opened` couples two ideal streams to the entry worlds: it is an external
premise, not a claim about the OS. `sandwich_law` relates the actual `runRelease`
result to the joint PMF for a native draw, a host callback and a second native
draw depending on both prior answers. `successful` proves almost-sure success,
not a law conditioned on success. `supported_sandwich` handles pointwise support
separately. Public errors with positive probability and other observable effects
need separate modeling. This is an execution proof, not a privacy accountant or
an unconditional certificate for FFI callbacks.

Run the integration check with `lake build +OpenDP.Dynamic.NativeSession` and
`lake env lean tests/native_session.lean`. It exercises the live entropy driver
and `hostPostprocessStep`; the runtime test checks cursor/answer threading, not
statistical independence.

### Proof-bearing transformations and measurements at the FFI

[`Transformation`](OpenDP/Core/TransformationDefinitions.lean) owns both the
executable functions and their erased membership and stability theorem. Native
constructors use the `Id` specialization and prove that theorem unconditionally.
Checked code uses `Except` and can carry a premise about successful evaluation
and mapping. The host constructor takes no proof: it records the exact stability
contract for the adapted callbacks. `Transformation.chainWith` supplies the same
chaining rule in both cases. Dynamic packing retains the typed theorem rather
than duplicating it.

[`Measurement`](OpenDP/Core/Definitions.lean) likewise owns the program and
its erased theorem. The `Id`/`Sampler` specialization proves normalization and
privacy for the sampler law directly. In the checked `Release` specialization,
[`ContextualLaw.lean`](OpenDP/Dynamic/ContextualLaw.lean) ties one `PMF` per valid
input to execution and to the full directional `PrivacyGuarantee` for every
successful map result. `PackedMeasurement` retains that typed measurement under
its space key; it does not store a second contextual theorem. The internal
program projection is used to state execution and refinement equations.
Native leaves derive the live contract from sampler evidence. Foreign leaves
record `CallbackContract`, which asks for the local execution law and the
privacy map claim. Installing a callback proves neither.
The FFI delegates proof-bearing construction to `Contextual.ofCallback`,
`Contextual.preprocess`, `Contextual.pair` and `Contextual.postprocessWith`
after adapting the inputs and checking descriptors. These typed operations
carry the transformation, measurement and renderer premises into the result.
Successful preprocessing requires output membership and stability. Pairing
and flat composition use the existing `PrivacyGuarantee.product` accounting.
Flat composition proves the law of the existing list traversal, including its
singleton case, and requires the premises of each child. Recording an
approximate-DP reporting bound preserves the original execution law and premises.

Packing retains the typed object under its space key. A successful chain checks
both the key and the descriptors. For built-ins, these checks prove typed
equality. For host descriptors, token identity alone does not prove equality:
`SpaceKey.DescriptorAgreement` records it as an additional premise.
`ffiMeasureInvoke_contextual` connects a successfully decoded invocation at the
exported entry point to the same private law under `Opened`.
`ffiMeasureInvoke_contextual_privacy` states the resulting guarantee directly:
a successful `ffiMeasureMap` bounds the normalized actual return laws on two
valid, close inputs under the explicit source and callback premises.
`ffiMeasureInvoke_contextual_kernel` expresses the same observation as a
Mathlib Markov kernel and measures actual successful returns in each measurable
set. [Kernel.lean](OpenDP/Probability/Kernel.lean) checks that this
interpretation agrees with discrete event bounds and PMF sequencing.
It also proves pure-DP composition for kernels whose continuation may depend
on both the private input and the preceding answer. The runtime bridge takes
its kernel from a PMF, including mechanisms that round a continuous draw.
A live contract for genuinely continuous outputs still needs a measurable
execution model and an observable output representation.

The one-shot law measures successful returns without conditioning on success.
A release that declares public errors can carry `Except Error A` as its output.
`runTerminalOutcome` translates those errors at the terminal IO boundary and
`Contextual.observedTerminalOutcome` accounts for both tags. For the packed
ABI, `packOutcomeMeasurement` encodes a declared outcome as a boolean tag and
a payload. `ffiMeasureMap_outcome` checks that the public map is the typed
measurement's map, and `ffiMeasureInvoke_outcome` relates its law to the tagged
returns. An exception from an existing foreign callback still follows the
ordinary ABI error path.

`PackedMeasurement.oneShot_protocol` derives the same `ProtocolMapSound`
interface used by serial filters from the packed release's existing
checked contextual contract. It fixes a single initial draw before the
analyst or horizon is chosen. The ABI publishes that draw immediately;
`revealProtocol` models optional subsequent reads as deterministic reuse,
not execution of another measurement. `oneShot_contextual_startup_privacy`
bounds the joint law of the actual return and every such public
continuation, including zero turns, under checked decoding and source
coupling. This does not make an ordinary return a native queryable.

Single-attempt candidate selection preserves the child's live premise:
it runs the child once and postprocesses the result. Poisson sampling at every
supported rate also preserves the child's live premise. At interior rates,
`poissonSampleThen_contextual` establishes the execution law using only the
child's law on reachable samples. `poissonSampleThen_law` identifies the
resulting PMF with the mixture used by the common privacy accountant, including
its profile and Rényi bounds. Native children additionally retain finite-tape
replay evidence. All supported candidate-selection plans preserve the child's
live premise, as stated by `PackedMeasurement.selectPrivateCandidate_assumptions`.
For Poisson and negative-binomial counts, `countedCandidateRelease_contextual`
proves the actual maximum and early-stopping loops, and
`CandidateCountPlan.kernel_sound` applies the shared law-level accountant.
First passing has the law of a binary-score maximum followed by filtering;
execution still stops at the first hit. For geometric threshold selection,
`NativeSession.retry_realizes` proves that the actual retry loop has
the shared conditioned law: the disjoint first-acceptance stages account for
all probability and agree with the runner on its returned value and cursor.
The same law feeds the pure-DP and directional Rényi accountant. Native
children retain their separate replay evidence.

### Packed interaction observations

`PackedMeasurement.ViewRefines` is indexed by the packed object, typed
space, specified protocol and observation law. It is not stored in the ABI
object. `ViewRefines.native_privacy` uses a successful decoded map at the
neighboring distance; it cannot certify an out-of-radius error. Review the
following additional proof-side observations alongside the [map coverage](PRIVACY_DEFINITIONS.md#packed-transcript-claims).

| Boundary | Observable behavior and execution premises |
| --- | --- |
| `PackedMeasurement.oneShot_view` | Actual `ffiMeasureInvoke` return value supplies `reveal` initialization and the single public read, under valid decoding and the existing ideal source. No native queryable is created. |
| `PackedMeasurement.oneShot_contextual_view` | The live contract supplies the same reveal protocol for native and host-backed releases under `Opened`. Repeated reads use the first returned value. |
| `ContextualQuery.filter_view_bound` | The proof-side serial filter uses successful exported maps to price queries. It bounds the entire finite transcript, including denials, when each admitted request invokes its one-shot measurement in a fresh coupled session. |
| `ContextualFixedRuntime.rawStep_eq`, `approxDP`, `approxZCDP`, `renyi` | The exported queryable call observes the live release and the finalized allocation jointly. With the actual descriptor check, successful public map, independent conditional sources and the parent-cell frame, admission finalizes one charge and denial preserves the idle slot without running the release. These steps give the native fixed cap on every finite adaptive transcript for the corresponding accountant. |
| `ContextualOdometerRuntime.odometer_startup`, `filter_startup`, `rawStep_eq`, `ffiReport_after_prefix` | The exported constructors initialize the slot each serial session actually uses. Each admitted live release records its public map before finalization. An exported odometer report at a reachable idle boundary replays those maps and propagates a public map error. The uncapped pure-DP theorem bounds each transcript by its realized costs. The capped approximate-DP, approximate-zCDP and common-grid Rényi filters bound every finite adaptive transcript using their native admission rules. |
| `packOutcomeMeasurement`, `ffiMeasureInvoke_outcome` | A typed measurement can invoke through the existing Value ABI with a tagged pair carrying either the answer or the declared error code. Both tags are outcomes in the same law used by the public map, and ordinary source and evaluator failures remain at the ABI error boundary. |
| `SerialChildRequest.invoke_allocated`, `RegistryLaunch`, `RecursiveBranch.packed_scalarApproxDP` | Opening and allocating the root returns the binding used by the configured registry. Conditional call plans, mutex and frame contracts derive later starts and routed submissions; they do not assume the desired law. The reachable scalar root uses remaining additive budget and retained good mass. Direct root submissions, reports, and ownership have separate observation boundaries. |
| `NestedFixedSchedule.boundaries`, `approxDP` | Actual capped root and fresh fixed slot; charge the full child cap once at admission, then charge the ordinary release to the remaining parent ledger while preserving the child's cell. Observe the ordinary answer and subsequent child answers/denials under the conditional source, allocation, and frame premises. Successful start receipts are public logical positions; no physical handle, timing or report is part of this view. `exhausted_additive` derives rejection of further positive additive cost from the two charges and exact exhaustion. |
| `Packed.thenMeasurement_view` | Successful native start has the same value, handle and return world as the original operation at the one transformed input. Descriptors are checked; the partial map is evaluated at the stability distance. The same argument applies before any covered continuation. |
| `PackedMeasurement.ordered_invoke`, `binary_invoke`; `Release.Traverses.splitAt`, `frame` | The flat list and pair use the same positional traversal with their own encodings and maps. At any occurrence the trace splits into exact before and after cursors and worlds, and gives the actual output at that position. A frame proved by each remaining action propagates to the final world; the trace alone does not establish the local frame premises or entropy freshness. |
| `rosterInitial`, `rosterCall`; `Protocol.startupView` | Immediate values retain their positions; a call plan for a native child uses the `ffiQueryableEval` of the object returned at that position. A fixed proof-side startup prefix is part of the view even at zero continuation calls. After initialization, the translated analyst uses the initial observation and subsequent responses without replaying startup. This does not by itself connect the joint native laws to the mathematical roster. |
| `MixedFixedRuntime.view_eq` / `privacy` | The mixed proof exposes the ordinary answer before any child query (even at horizon zero), and ties the returned second slot to the conditional child experiment using the allocation and mutex premises. |
| `SerialChildRequest.startupStep`, `Release.Traverses.startup`, `PackedMeasurement.listStartup_law`, `binaryStartup_law` | With local heap frames and an ideal source, the actual flat-list or binary invocation realizes the visible product startup law. Each allocation preserves the cursor it receives and contributes no visible value. Each ordinary release uses the cursor from the preceding occurrence. The result retains the raw roster and final frame for subsequent routing; it does not yet establish the joint law of routed continuations. |
| `PackedMeasurement.listStartup_jointLaw`, `LiveRegistry.rosterCall_protocol_step`, `Protocol.startupView_refinement` | A startup frame that determines the initial logical state gives a joint law of visible output and projected state. Each routed step can be lifted from the selected child's joint kernel to the actual ABI call, using that returned queryable and a frame for the other cells. `LiveRegistry.AlignedRoster` preserves this positional connection when a call updates its slot, including when the roster has ordinary values between live children. Matching the joint startup law and the local kernels on reachable states suffices for all finite adaptive continuations, including when the first query depends on a startup answer. The constructor must still establish those local premises. |
| `FlatRosterRuntime.run_eq`, `startupView_refines`; `PackedMeasurement.flatRoster_nativePrivacy` | A conditional plan receives the exact raw registry at the complete continuation history. The live branch measures the selected ABI call and frames the untouched slots; an ordinary read reuses its startup value. All witnesses in a joint startup fiber have the same continuation law, so the startup marginalization need not put a discrete distribution on host handles or real-world tokens. This gives full mapped privacy for the flat-list observation under local primitive startup and call contracts. It does not establish those contracts for every constructor. |
| `FilterRosterRuntime.packed_zCDPRoster`, `packed_zCDPPair` | An actual mutex-allocation trace and final ownership premises establish the native startup result. The positional call plan equals the actual exported submission for the same cell at every prior history. This covers arbitrary nonempty flat lists of scalar zCDP filters with distinct allocations, possibly unequal rho caps, and a shared slack; the paired encoding is also covered for the two equal-cap case. The existing roster frames support interleaving while aliases of one position address the same cell. |

`ContextualOdometerRuntime.report_pureDP` identifies the reported pure-DP
cost with the exponent in the transcript bound when each submitted query
was admitted and supplies a finite pure-DP map at the reported distance.

For scalar approximate DP and approximate zCDP, the `strongApproxDP` and
`strongApproxZCDP` theorems for `ContextualFixedRuntime` and
`ContextualOdometerRuntime` give one good protocol per direction before the
analyst or horizon is selected. The witnesses use the public slot or filter
admission rule, including denials. The same accounting lemmas apply to both
live requests and finite-tape requests. The `strongRenyi` and
`strongRenyiTable` theorems give the corresponding witnesses for fixed
single-order slots and validated common-grid filters. The grid theorem uses
the same witness at every order in the grid.

`RecursiveNode.contextualFixedLeaf` and `contextualFilterLeaf` connect live
releases to the recursive registry. Each call uses the selected child's
bound handle and observes its reply and finalized slot in the same world.
The ancestor and sibling frame extends that observation to the full registry.
The two `strongApproxDP` leaf theorems supply the child premise of
`RecursiveBranch.packed_scalarApproxDP`, which accounts for starts and
routed calls together. The routed fixed and filter leaves also supply both
strong approximate-zCDP bounds. For a routed Rényi filter, the strong grid
bound retains the exact coordinate caps. A parent can charge an enclosing
table on the same grid with the child's configured slack without choosing
new witnesses per order, analyst, or horizon.

`RecursiveBranch.mixed_view_eq` extends recursive execution correspondence
 to arbitrary finite interleavings of checked direct root submissions,
child starts, and routed calls. `MixedDirectRequest` ties the direct charge
and ledger entry to the actual packed map and carries the normalized reply
law used by accounting. `Context.Direct.ofFilter` and `ofContextualFilter`
derive the same observation interface from the replay and live serial
runtimes, respectively, at the root's actual binding. The live plan assumes
fresh coupled sources and a frame for the installed subtrees. It retains the
exact finalized slot and ABI return. `mixed_prefix_replayedRoot` reconstructs the public
ledger at every supported prefix: direct releases advance the generation
and add their maps, but do not create child positions.
`RecursiveBranch.mixedAccounting_view_eq` matches this logical view to a
proof-only concurrent roster, using a public table to route around the
internal one-shot slots. Its admission and immediate reveal simulate one
logical direct submission even when the next query depends on its answer.
`mixed_packed_view` provides the same native execution and checked-map
bridge to `mixed_packed_scalarApproxDP`, `mixed_packed_scalarZCDP`,
and `mixed_packed_exactRDP`. Only the accounting proof depends on the
chosen cap.

The contextual serial results require a checked public map, successful
conditional source opening and the parent-cell frame. Foreign releases also
require their local callback contract. Routed live leaves additionally
require the enclosing frame in the child's return world. The mixed-root and
flat-roster results use their native call premises. Concurrent calls and
races through aliases remain deployment concerns.

The packed ABI value no longer stores an arbitrary `Prop` as a protocol
certificate. `SerialChildRequest.ObservationSound` ties the exact executable
initializer to its initial slot, actual partial map, and checked one-shot
submission observation. `BudgetChildMode.Binds` checks that the returned
closure uses the certified charge and preparation radius on that cell. `SerialObservationSound` identifies
a successful packed result with such an initializer. The six checked scalar
approximate-DP/approximate-zCDP and Rényi starts prove this typed obligation;
`protocolMap` specializes their shared policy to the checked request catalogue.
The `_approxDP_view` and `_approxZCDP_view` theorems for
`ffiMakeScalarPrivacyFilter` and `ffiMakeAdaptiveComposition` use this
obligation and connect the ABI startup to the cell used by the serial runtime.
`ffiMakeAdaptiveRenyi_view` uses the exact decoded order;
`ffiMakeExactRDPFilter_view` uses the validated initial state and a joint
privacy table for the entire decoded grid. Allocation and runtime coupling
remain separate premises. These certificates cover checked submissions, not
reports, nesting, or overlap, and the raw packed type alone does not certify
these or other interactive observations.

### Fixed-roster proof boundary

**Serialized composition has a conditional refinement theorem.** The old
mixed-roster adapter and its universal heap-write premise were removed,
along with the adapters that assumed freshness against arbitrary named
registries or resumption for arbitrary cell observers. The scoped experiment in
[tests/mixed_roster_execution.lean](tests/mixed_roster_execution.lean) derives
native startup and successive serialized calls under `NativeHeapStepsWithin`.
That contract tracks only the budget cell types and permits only the roster's
initial allocations, checked charges, and matching finalizers. This is a
conditional execution theorem, not a certificate stored by the measurement
constructor. The reference interpreter does not construct the opaque IO worlds
or establish the native heap, source, and ownership premises.

`PackedMeasurement.flatRoster_nativePrivacyWithin` is the endpoint: a
successful ABI privacy map bounds startup and every finite adaptive sequence
of serialized direct calls to the returned child handles. Its `worldStartupView`
starts from the unfiltered result of `ffiMeasureInvoke`. The startup fibers and
determinism show that almost every raw result has a roster interpretation at
that same return world. Flat lists and typed pairs share `worldStartupRaw`;
the runner takes the encoding-specific reconstruction of the ABI value from the
positional results. Deterministic preprocessing uses the same raw boundary. A roster position
identifies an actual returned child, not a route through a native parent.
Calls must not overlap; this is not an API-wide publication guarantee.

The proof unfolds the Lean code down to its opaque runtime primitives.
Their effects and the source law are premises, not conclusions of this proof.
A deployment still needs evidence that they hold together for one execution model:

- **Allocation, refs, and mutexes.** The scoped proof derives initialization
  and freshness, reservation and finalization, and preservation of other live
  cells from the primitive operations on one heap view. Reservation and
  finalization provide evidence that their writes are in scope.
- **Source open and read.** `NativeEntropyHeap` states how successful open
  and read affect the same heap view. Allocation must preserve the source
  offset. `RefillsWithin` supplies the driver's successful read schedule
  for the terminating trace only. The Lean driver reuses prefetched bytes.
  Denied calls need no entropy. The Lean proof derives the startup and
  submission laws and their observable fibers, rather than assuming them.
- **Ideal entropy.** The source law is coupled to the open after the actual
  reservation on an admitted call. `WorldLink` anchors the next experiment
  to the actual predecessor and preserves its live heap observations; it is
  not equality of complete world tokens. The flat-roster runner integrates
  raw results from all linked entries, not just from the entry chosen by its
  reference plan. `WorldCall.allLinked` requires each such call to yield the
  same discrete outcome and a framed successor. The exact return worlds may
  differ; each continuation starts at its own return world.
  `WorldCall.linkedFinalization_of_frameWithin` derives that agreement
  from pointwise submission frames and finite-prefix source evidence at
  every linked entry on one almost-sure set, not a separate almost-sure
  claim for each entry. One logical trace supplies the common reply, while
  reservation and finalization keep each entry's own world. A public denial
  needs no release trace. `WorldCall.linkedFinalization_of_heapWithin`
  derives the per-entry frames from the native snapshot/commit path and
  the shared open/read heap frames; it does not assume a frame at the
  end of the release. The fixed and serial budget drivers expose
  pointwise reserve/finalize equations for this interface. The backend
  still has to supply live entries and finite-prefix sources together on
  one almost-sure set.
  `Session.not_opensFor_identityResume`
  explains why equality is insufficient when successful traces need entropy.
  This is an assumption about the ideal experiment, not a property of the OS.

**Stopping rule.** The execution boundary is the explicit serialized
transition and the shared `runReservedQuery` driver.
`runReservedQuery_model_ready` matches reserve/execute/finalize at an idle
boundary; `runBudgetCursor_eq` uses that driver with a cursor. Native
refinement is an optional, scoped adapter: supply actual entry/return paths,
source coupling for admitted draws, and heap and ownership frames. The
transition theorem does not establish those premises. The mixed fixture is
not deployment evidence, and further full-world refill constraints are out
of scope unless they discharge an adapter premise. For constructor-level
claims and gaps, see [interactive coverage](INTERACTIVE_COVERAGE.md).

The scoped mixed-roster proof specializes to `[fixed, ordinary, fixed, filter]`.
Its `nativeExportedMap_privacy` theorem bounds the joint law of the startup
view, the finite adaptive transcript, and the accounting state. It integrates
continuations at the actual return from each exported call. Denials, reports,
and handle operations use the previous return world directly. An admitted
draw uses a conditionally fresh IID stream and a linked entry world carrying
the same live slots and ownership. Startup and draw contracts allow short
reads and cover the successful trace rounded up to whole 4096-byte refills.

**Reference execution on the same observation.** In the mixed-roster test,
`runExperiment` starts with an empty typed cell store and no tokens. It
allocates the first fixed owner, draws the ordinary Laplace answer, then
allocates the second fixed owner and the filter. The allocation proof checks
freshness, preservation of existing cells and tokens, and absence of dangling
token targets. The ordinary answer does not allocate a cell. The run interprets
the existing reservation and finalization driver with `runBudgetCursor`, threads one cursor, and uses
the real child maps and filter ledger. Retain and drop change token bindings,
not budgets. A completed declared failure exercises the reference driver's
exceptional finalizer, then the observer encodes it as the same public
application-level value returned by the native example. It is neither a
failed entropy read nor a native IO exception. `driverReference` proves that
the executable observation is normalized, terminates almost surely at each
finite horizon, and leaves idle slots. On one almost-sure set, every finite
cursor representation of the same consumed prefix and a supplied suffix
reaches the same state and history with precisely that suffix remaining.
`Entropy.runTurns_add` lets any further horizon resume from that return without
repeating startup. The joint probability of an observation and a specified
unused byte prefix is the observation's probability times the IID prefix probability.
`resumedEvent_mass` extends this to two adaptive horizons: the joint mass
factors into the first observation's mass, the normalized continuation's mass
from its returned state and history, and the remaining IID prefix mass. The
experiment runs the continuation from the actual returned cursor; it does
not open a second reference source. `resumedEvent_replay` checks the composed
execution for every buffer representing those bytes.
`driverMap_privacy` bounds this law using the successful ABI map, including
at horizon zero. `nativeExperiment_eq_driver` compares the scoped native run
to that same joint law, without identifying physical cursors or world tokens.

The difference between the two runs remains explicit: `StartupSource` supplies
the actual open, the offset after the first allocation, and finite read paths.
It does not supply a heap frame. The first actual allocation establishes the
cell, and the same `NativeEntropyHeap` contract used for later admitted calls
carries it through the ordinary draw. The later allocations preserve it via
`NativeHeapStepsWithin`. `ExperimentBackend.owns` relates the three returned
closures to the initial native token store. The startup integral first takes the raw ABI result and
only then interprets its handles using a certificate for that exact value and
return world. The trace proof and determinism of `ffiMeasureInvoke` establish
almost-sure success and coverage for every raw completion; the raw relation
itself admits errors. `NativePort` requires every
permitted retain/release return to preserve its frame, and submissions and
reports to preserve tokens.
For reached admitted draws, `TurnBackend.source` requires at least one linked
entry and couples **every** linked entry to the fresh stream, relative to the
preceding ABI return. The source contract gives reads at the actual reservation
world, not an already-framed release result. The reservation establishes the
charged frame; successful opens and reads preserve it via `NativeEntropyHeap`.
Denial needs no source. `actualTurnReturns` records completed calls at these
entries without filtering on ideal replies or return frames.
`turnReturns_ae_eq` derives the planned reply and frame for every such return
almost surely. The roster supplies a one-turn `Entropy.TurnRefines` proof at
reached entries. `Entropy.runWorldTurns_eq` then integrates the unfiltered
relation and proves the finite adaptive law, passing the exact return world
to each continuation. The mixed experiment and the flat roster both use
`Entropy.runTurnIntegrals_eq` for finite adaptive iteration. They supply their
own one-turn laws and successor invariants; the shared proof does not depend
on the roster layout, charging rule, or command type. This still assumes the
deployment's resumption behavior is represented by the link and satisfies
these premises; it is not a joint witness for the native contracts.

`SeededDeployment` is one sufficient **assumed** adapter for the fixture.
It couples startup and each reached admission to a stream, on both
neighbors, with actual open/read paths and the live heap and tokens.
Its fields refer to the opaque Lean runtime primitives on `Void IO.RealWorld`.
A joint native inhabitant therefore needs primitive correspondence for a
single deployment, including seeded entry worlds and actual reference,
mutex and file-handle steps. The [seeded heap model](tests/seeded_heap_model.lean)
inhabits the shared primitive heap, entropy frame, finite open/read and
`ReferenceSteps` contracts with a single pure world. Its startup reads the
ordinary refill between the two allocations and returns those bytes. An
admitted call returns bytes from the read after reservation and the world
following finalization; a second call uses exactly that return world.
`driverFromRead` relates a sampler run on those exact bytes to the shared
`runBudgetCursor`: on success or completed sampler error, it returns the
same finalized slot and the sampler's residual cursor. It still returns
`none` on buffer exhaustion; a raw refill is not evidence of a completed
sampler run. The reached port preserves live cells during reference
operations and token counts across admitted calls. Every owned cell is
unlocked and ready between reached calls. A budget report reads it without
changing the world; denial and vacancy return the entry world without opening a source.
An explicit token table agrees with the world's ownership counts and
resolves token IDs before submission or reporting. Dropping an ID leaves
other aliases live, but later retains cannot reissue the dropped ID. The
fixture checks both a dropped token with surviving aliases and one whose
cell has no remaining owners, without relying on reclamation or spent budget.
An additional mixed fixture allocates a third, typed filter cell after the
ordinary read and second allocation. It uses `scalarDPFilterCharge`,
`recordBudgetCharge`, `runBudgetCursor`, and `reportBudgetLedger`: a successful
charge records the request once, a denial keeps the exact entry world, and
filter and fixed-cell submissions preserve each other's slots. All three
cells share one token book; `mixedReachedMatches` proves it stays in sync
with ownership counts through mixed startup, retains, releases, and both
kinds of submission. The filter checks token liveness before submission
or reporting, independently of the cell's remaining budget. The fixed cells
store lists of approximate-DP slots and use `fixedDPCharge` on the supplied
public guarantee. Rejection by that accountant leaves the entry world
unchanged even if slots remain. Mixed startup runs the roster's typed
scale-one discrete Laplace measurement on the first refill, between the two
fixed allocations. It only publishes the ordinary answer and three logical
handles when the sampler completes, preserving its residual cursor.
`mixedStartupObservation` identifies this finite run with a run of the
normalized startup sampler on the same buffer; this does not assert that
one refill suffices almost surely. Fixed and filter calls now route the same
typed Laplace answer and declared-error requests through their respective
accountants, using the typed measurement's radius-one map. The filter ledger
stores the maps evaluated at that radius, not general distance lookups.
`typedRelease_observation` recovers the typed sampler's public value and
exact cursor from a completed call; denial and exhaustion are separate.
The fixture is a consistency check, not a second transcript model.
`runWorldTurns_eq` requires a completed return almost surely at every
reached turn. `boundedLaplace_not_turnRefines` in
`tests/execution_boundary.lean` shows that a return relation requiring the
scale-one Laplace draw to finish within a fixed byte cap cannot satisfy
`TurnRefines`. The sampler has infinitely many positive-mass outputs, and
only finitely many buffers fit a fixed cap. A successful trace for an output
missing from those buffers supplies an exhausting prefix of positive IID
mass. Thus enlarging the fixed cap (including 4096 bytes) is not enough.
In the same boundary test, `ReplayWorld.replayWorld_eq` instantiates
`runWorldTurns_eq` with the existing `Sampler.replay` over arbitrarily many
bounded chunks. Successful replay returns advance a logical byte counter
by the consumed trace length, excluding any prefetched suffix. Each turn
uses a fresh IID stream. Separately, `chunkedDriverMap_privacy` in
`tests/mixed_roster_execution.lean` uses one shared stream for the existing
pure mixed-roster experiment: bounded-chunk replay has exactly the original
`driverEvent` fibers (including the unused suffix), so `driverMap_privacy`
applies unchanged. `chunkedDriver_resume` also gives the exact split
identity for a completed prefix: replay continues from its roster state,
analyst history and unused bytes followed by the additional chunks, without
repeating startup. Neither replay result establishes correspondence to the
seeded fixture's heap or native handles.
The native specializations still leave runtime correspondence and ABI handle
ownership as deployment premises. Separately, the mixed-roster C ABI test
in `tests/ffi.py` exercises startup, admission, aliasing and release on the
shipped path; those concrete runs furnish no Lean deployment witness.
The fixture's four-byte Laplace trace and first-refill injectivity lemmas
are sanity checks on that premise, not shared driver proofs. The executable
reference run does not inhabit the native adapter, and neither the adapter
nor its sanity checks establish anything about OS entropy.
`NativeHeapStepsWithin` supplies the primitive effects of
`Std.Mutex.new`, lock/unlock and reference get/set. `fixedAliasCalls` checks
two successive exported submissions through aliases under those premises;
it does not justify native retention, source coupling, or the heap model.
Raw addresses, identity beyond modeled aliasing, overlapping calls, and
source failures are outside this comparison.

`Entropy.DiscreteObservation` records countable, almost-sure measurable
fibers from finite sampler traces. The startup traversal now proves
this property for the joint visible/initial-state observation. The
`DiscreteObservation.integrateLiftedReturns_eq` and `WorldCall.lintegral_return`
lemmas integrate continuations evaluated at the actual return world, then
eliminate world tokens using pointwise refinement on each observed fiber. `worldRun_eq`
iterates the one-call integral for a finite adaptive run, and
`worldStartupView_eq` puts it under the native startup integral. The
proof integrates the recursive tail at each exact return world before
forgetting it. It transports probability mass, not just support.
`Packed.thenMeasurement_start` proves equality of complete invocations
on checked inputs after a verified deterministic transformation. The
list and binary startup predicates accept the invocation as an effect,
so this equality preserves the returned registry and the actual world
used for every subsequent call, without resampling or a new coupling.
For an ordinary roster position, `StartupRoster.ordinaryStep_encoded`
uses the sampler's pathwise range to show that a non-live encoder cannot
install a queryable. `revealProtocol_rosterStartupLeaf_encoded` identifies
the startup law when the public read agrees with the model on encoded
values, without requiring injectivity. The same adapter handles a
checked in-session callback whose result is an ordinary value.
On the scoped path, `NativeHeapStepsWithin.allocation` follows
`Std.Mutex.new` through `IO.mkRef` and `Std.BaseMutex.new` and preserves
already tracked cells. `NativeHeapStepsWithin.mutex` interprets the actual
mutex operations with approved writes. `RosterCallPlan.ofBudgetFrameWithin`
uses the constructor's finalizer equation to derive the joint return and slot
law for the library roster adapter. At a completed serialized boundary, the
lock has been restored; preservation of other idle cells is about distinct
budget references, not distinct client handles.

### Native integration evidence

This evidence is not a refinement proof. In the pinned Lean 4.36.0
runtime ([`io.cpp`](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/runtime/io.cpp),
[`mutex.cpp`](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/runtime/mutex.cpp)),
`lean_st_mk_ref` allocates and initializes a reference object; `Ref.set`
uses `lean_st_ref_swap` on that object. On the multithreaded reference
path, `lean_st_ref_get` temporarily takes the value and restores it
before returning. The observation of preservation is at the primitive
return, not at every C++ instruction. `lean_io_basemutex_new` wraps a
new mutex, and lock/unlock act on that mutex. Open uses `open` and
`fdopen`; read uses `fread` into a separate byte array and can return
an error or zero bytes at EOF. This inspection supports the direction
of the serialized heap contracts, not the success, nonempty progress,
or IID clauses of the entropy model. It is not a verification of object
lifetimes, the allocator, or the C++ runtime.

`tests/ffi.py` also exercises the native flat list `[fixed, ordinary,
fixed, filter]`, using the same measurement pointer twice. It checks the
map and takes direct calls through the returned children after freeing the
result list and composite. Spending through a retained alias exhausts its
original handle but not its sibling; the filter has its own budget. These
checks cover concrete admission and lifetime behavior, not statistical
privacy or the universal runtime contracts.

### Flat and binary correspondence lemmas

`PackedMeasurement.flatRoster_views_eq` isolates execution correspondence
from map accounting. It applies to any nonempty native list composition,
including a singleton or a list that allocates the same child more than
once. It equates both the world-indexed execution and its discrete
observation with the same abstract startup and continuation, without
asserting privacy. Separately, `flatRoster_nativePrivacy` proves the
bound for lists of two or more occurrences, including repeated labels.
Accounting tags occurrences by position only in the proof and then
removes the tags from the view; the native handles are unchanged.
`PackedMeasurement.binaryRoster_nativePrivacy` uses the same proof-side
selection by position for both native binary encodings. `binaryStartup_rosterLaw` recovers the
joint startup law from the original traversal and retains the actual
pair return token; it neither invokes a shadow list nor reconstructs
raw allocations by decoding the pair value.

## What remains externally trusted

* **Foundations and compilation:** Lean kernel and its logical foundations,
  imported mathematical semantics, proof erasure, compiler, native code,
  runtime/GC and standard-library primitive implementations. Kernel checking
  does not verify the compiler or OS.
* **Entropy:** Successful opens and reads realize the theorem's source
  contract under the ideal IID law (`Opens` in unrestricted results;
  `OpensForAt` at the fixed-roster boundary). Interactive sessions need
  the stated coupling to the actual predecessors. The file API alone
  does not establish IID behavior. Reads may be short; their lengths
  need not be independently distributed.
* **State and allocation:** mutex primitive semantics, correct aliasing and
  initialization, fresh live identities, synchronization/serial scheduling,
  and the explicitly supplied heap frames. Different public names alone do
  not establish disjointness. Native reference contracts count client tokens,
  not physical reference counts or reclamation.
* **Native value transport:** [ffi/generate.py](ffi/generate.py),
  [ffi/opendp.c](ffi/opendp.c), generated wrappers and Python/R/Rust adapters
  must preserve descriptors, tags, numeric bits, ownership and entry-point
  identity. No stale-pointer, memory-safety or arbitrary foreign ABI theorem
  is claimed. Export/axiom checks and integration tests are useful evidence,
  not proofs of this transport.
* **Explicitly trusted computations:** extrinsic domains/metrics, foreign
  transformations, measurement callbacks and host callback postprocessing
  require the caller's asserted contracts, including private failure behavior.
  They do not acquire a finite-tape certificate merely by being installed.
  `ffiMeasurementPostprocess_assumptions` splits the live premise into the
  parent's premise and a local contract for the renderer: it must realize a
  single total function of the released value and restore the session
  invariant. The parent's privacy map is unchanged. For terminal use,
  `ffiMeasurementPostprocess_native` needs only agreement with that function
  at the parent's actual return world; it does not justify chaining inside
  the session. For a renderer that issues fresh host tokens,
  `ffiMeasurementPostprocess_consume_sound` instead checks one named
  continuation: the renderer and consumer together must realize one function
  of the original release and restore the session invariant. The guarantee
  resumes at the consumer's output, not at the intermediate token. Reading
  token identity, retaining aliases, or mutating a payload is not covered
  merely by treating two tokens as the same payload.
  `ffiMeasurePair_self_diagonal` shows why: at a valid input and under the
  stated source coupling, two uses of one raw contextual contract must
  assign positive mass to any test that accepts equal representations.
  If the actual ABI pair has zero mass for equal tokens, that raw contract
  cannot hold, even for a constant decoded payload. The Python regression
  checks distinct live tokens and identical decoded payloads, including
  after dropping the pair handle; it is not a proof of the Python registry
  or a claim of a leak through decoded payloads.
  `ffiMeasurePair_projected_sound` and `ffiMeasureCompose_projected_sound`
  apply the ordinary contextual privacy law to pure payload observations
  of the actual pair and list returns. Each operand supplies a contextual
  law for its payload on the shared entropy session. The list law visits
  every occurrence in the execution and map order.
  For the Poisson candidate selectors, `ffiSelectPrivateCandidateBest_poisson_projected_sound`
  and `ffiSelectPrivateCandidateAtLeast_poisson_projected_sound` use a checked
  law of projected scored draws and prove privacy of the projected output at
  the actual map. `selectNegativeBinomialCandidate_projected_sound` reuses
  the same counted-driver proof; `selectSingleCandidate_projected_sound`
  reduces to deterministic thresholding of one projected draw.
  `ffiMeasurementPostprocess_projectedScored` connects a checked renderer
  and its named observer to the selectors' child premise. The counted loop
  commutes with a pure payload projection: scores, latest-wins ties, early
  stopping and cursor threading are unchanged. For thresholded geometric
  selection, `ffiSelectPrivateCandidateAtLeast_geometric_projected_sound`
  uses projected trials to certify the actual unbounded retry runner. Hits
  agree at the same trial, cursor and return world: the coin still comes
  first, a passing candidate takes precedence, and a stopped rejection is
  still `none`. Neither proof commutes an effectful lookup through the loop
  or establishes a fixed projection for Python's registry.
  `ffiMeasurementPostprocess_refines` separately states the conditions for
  finite-tape replay. Feature opt-ins establish none of these callback premises.

## Applying the guarantee

For an arbitrary certified built-in one-shot computation, check its constructor
provenance and `certified` proof (not a runtime flag), lossless decoding of valid
neighboring inputs and distance, and the claimed mathematical domain/metric/map.
`PackedMeasurement.native_privacy` then gives the returned map's `Holds` and
normalization for the actual `ffiMeasureInvoke` result laws, under only the
shared ideal-session premises. Transformations use `Packed.native_stability`.
Reporting theorems consume these same laws; heuristic report searches are not
extra trusted privacy specifications.

For an interaction, additionally select a covered request catalogue, admission
policy, call schedule, report/ownership observations and runtime coupling. The
serial theorems do not cover overlapping submissions through aliases, busy/stale
responses or scheduler observations. The scalar approximate-DP,
scalar approximate-zCDP, and exact common-grid Rényi filter constructors
certify raw ABI report turns through `ffiMakeScalarPrivacyFilter_approxDP_reportMap`,
`ffiMakeScalarPrivacyFilter_approxZCDP_reportMap`, and `ffiMakeExactRDPFilter_reportMap`.
In each case the exact partial constructor map bounds the augmented protocol,
including reports before the first submission and adaptive requests after a
report. `SerialChildRequest.ffiFilterReport_after_prefix` connects that public
replay to the exported report on the initializer's installed closure at a
represented idle boundary, given the initializer's exact binding. Malformed
or out-of-radius arguments return public errors without taking a snapshot or
changing the world. A covered argument reads the accepted-map ledger,
including public map errors, and preserves the slot and supplied frame.
These are a map certificate and a local ABI
refinement, not a whole native schedule or a deployment witness.
`RecursiveOwnershipRuntime.reportTurns` combines checked submissions,
retain/release, and raw reports on configured recursive paths at represented
serial boundaries. A vacant path is refused by the client replay, with no
ABI report. On a live path, the report refinement uses the selected handle
and preserves the supplied ownership frame; malformed arguments preserve the
whole world. This does not imply unrestricted concurrent ABI security. An
odometer's realized charge is not a fixed transcript-wide DP guarantee.

Invalid-input rejection is not private on a larger domain. Ideal almost-sure
completion is not conditioning real runs on success. Timing, read counts,
allocation/OS failures, interruptions, resource exhaustion, object reclamation
and other side channels are outside the modeled observation. Deterministic
conversion of an already private release (including overflow error) is
postprocessing; conversion of an intermediate private value or access to extra
private state needs its own argument. See
[TECHNICAL.md](TECHNICAL.md#trusted-execution-boundary) for detailed coverage.
