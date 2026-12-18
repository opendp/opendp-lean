# Execution correspondence review surface

Read this alongside [PRIVACY_DEFINITIONS.md](PRIVACY_DEFINITIONS.md).
The mathematical review asks **whether the stated law is private**. This review
asks **whether the modeled native observation has that law**, and which external
contracts are needed to apply that result. Neither is a whole-system security claim.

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
| [Dynamic/Definitions.lean](OpenDP/Dynamic/Definitions.lean) | `Release`, `Release.Refines`, `MeasurementRefines`, `SpaceKey.MeasurementRefines`; typed/executable `SpaceKey` aliases; `Builtin`, `lowerTransformation`, `Packed.sound`, `PackedMeasurement.sound` | Actual effect type, pathwise correspondence, descriptor/map agreement and proof-erased certification. These are constructor proof obligations, not external assertions. |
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

### Packed interaction observations

`PackedMeasurement.ViewRefines` is indexed by the packed object, typed
space, specified protocol and observation law. It is not stored in the ABI
object. `ViewRefines.native_privacy` uses a successful decoded map at the
neighboring distance; it cannot certify an out-of-radius error. Review the
following additional proof-side observations alongside the [map coverage](PRIVACY_DEFINITIONS.md#packed-transcript-claims).

| Boundary | Observable behavior and execution premises |
| --- | --- |
| `PackedMeasurement.oneShot_view` | Actual `ffiMeasureInvoke` return value supplies `reveal` initialization and the single public read, under valid decoding and the existing ideal source. No native queryable is created. |
| `SerialChildRequest.invoke_allocated`, `RegistryLaunch`, `RecursiveBranch.packed_scalarApproxDP` | Opening and allocating the root returns the binding used by the configured registry. Conditional call plans, mutex and frame contracts derive later starts and routed submissions; they do not assume the desired law. The reachable scalar root uses remaining additive budget and retained good mass. Direct root submissions, reports, and ownership have separate observation boundaries. |
| `NestedFixedSchedule.boundaries`, `approxDP` | Actual capped root and fresh fixed slot; charge the full child cap once at admission, then charge the ordinary release to the remaining parent ledger while preserving the child's cell. Observe the ordinary answer and subsequent child answers/denials under the conditional source, allocation, and frame premises. Successful start receipts are public logical positions; no physical handle, timing or report is part of this view. `exhausted_additive` derives rejection of further positive additive cost from the two charges and exact exhaustion. |
| `Packed.thenMeasurement_view` | Successful native start has the same value, handle and return world as the original operation at the one transformed input. Descriptors are checked; the partial map is evaluated at the stability distance. The same argument applies before any covered continuation. |
| `PackedMeasurement.ordered_invoke`, `binary_invoke`; `Release.Traverses.splitAt`, `frame` | The flat list and pair use the same positional traversal with their own encodings and maps. At any occurrence the trace splits into exact before and after cursors and worlds, and gives the actual output at that position. A frame proved by each remaining action propagates to the final world; the trace alone does not establish the local frame premises or entropy freshness. |
| `rosterInitial`, `rosterCall`; `Protocol.startupView` | Immediate values retain their positions; a call plan for a native child uses the `ffiQueryableEval` of the object returned at that position. A fixed proof-side startup prefix is part of the view even at zero continuation calls. After initialization, the translated analyst uses the initial observation and subsequent responses without replaying startup. This does not by itself connect the joint native laws to the mathematical roster. |
| `MixedFixedRuntime.view_eq` / `privacy` | The mixed proof exposes the ordinary answer before any child query (even at horizon zero), and ties the returned second slot to the conditional child experiment using the allocation and mutex premises. |
| `FilterRosterRuntime.packed_zCDPPair` | Two allocations in one invocation return two distinct cells in position order. The same physical slots are used by the conditional roster plans. The existing roster frames support interleaving while aliases of one position address the same cell. |

No additional runtime interpreter, ABI tag, or trust flag is introduced.
These proof additions do not expand coverage to arbitrary concurrent ABI
calls, races through aliases, unbounded-cap claims, or foreign callbacks.

The packed proof suite checks the nested bound with integer Laplace at zero
and positive slack and checks full `Holds` for the mixed product. It also
checks the additional fields actually emitted by that product. The
three-position test has a fixed allocation, an ordinary answer, and a
capped filter at startup. It checks that a call selected by that answer
addresses the correct returned child, not a newly started instance.
It does not certify the joint adaptive law of those children.

## What remains externally trusted

* **Foundations and compilation:** Lean kernel and its logical foundations,
  imported mathematical semantics, proof erasure, compiler, native code,
  runtime/GC and standard-library primitive implementations. Kernel checking
  does not verify the compiler or OS.
* **Entropy:** `/dev/urandom` opening succeeds and reads meet `Reads`/`Opens`
  almost surely under `iid`; interactive sessions are fresh conditional on
  previous observations and hidden state. Real OS entropy is cryptographic,
  not literally an information-theoretic product stream. Nonfailing ideal
  reads may be short; their lengths need not be independently distributed.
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
  They do not acquire the one-shot certificate; compositions do not repair
  an uncertified operand. Feature opt-ins are policy, not privacy proofs.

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
responses or scheduler observations. Configured finite recursive routing and
covered report/retain/release turns have separate checked refinements; they do
not imply unrestricted concurrent ABI security. An odometer's realized charge
is not an ordinary fixed transcript-wide DP guarantee.

Invalid-input rejection is not private on a larger domain. Ideal almost-sure
completion is not conditioning real runs on success. Timing, read counts,
allocation/OS failures, interruptions, resource exhaustion, object reclamation
and other side channels are outside the modeled observation. Deterministic
conversion of an already private release (including overflow error) is
postprocessing; conversion of an intermediate private value or access to extra
private state needs its own argument. See
[TECHNICAL.md](TECHNICAL.md#trusted-execution-boundary) for detailed coverage.
