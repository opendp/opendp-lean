# Mathematical privacy review surface

The privacy specifications, rather than their derived theorems or the
execution and accounting algorithms, are the primary human review surface.
The files follow the Domain, Metric, Measure, Transformation and Measurement
distinctions of OpenDP's framework, including interactive measurements and odometers.

| Review target | Source |
| --- | --- |
| Binary64 and release-format representation | [Numerics/Definitions.lean](OpenDP/Numerics/Definitions.lean) |
| Sampler execution contract, entropy tapes and induced probability laws | [Samplers/Definitions.lean](OpenDP/Samplers/Definitions.lean) |
| Mathematical probability laws, event mass and normalization | [Probability/Definitions.lean](OpenDP/Probability/Definitions.lean) |
| Domain, Metric and MetricSpace contracts | [Core/Space.lean](OpenDP/Core/Space.lean) |
| Built-in domain membership and executable membership decisions | [Domains/Definitions.lean](OpenDP/Domains/Definitions.lean) |
| Built-in metric adjacency, compatibility and certified coverage | [Metrics/Definitions.lean](OpenDP/Metrics/Definitions.lean) |
| Privacy measures, mixture witnesses and the directional MultiDP contract | [Measures/Definitions.lean](OpenDP/Measures/Definitions.lean) |
| Transformations and their stability contract | [Core/TransformationDefinitions.lean](OpenDP/Core/TransformationDefinitions.lean) |
| Measurements and their privacy contract | [Core/Definitions.lean](OpenDP/Core/Definitions.lean) |
| Interactive protocols, transcript semantics and common-good-protocol witnesses | [Protocols/Definitions.lean](OpenDP/Protocols/Definitions.lean) |
| Interactive measurement privacy contract | [InteractiveMeasurement/Definitions.lean](OpenDP/InteractiveMeasurement/Definitions.lean) |
| Odometer reports, transcript costs, compensated moments and censoring | [Odometer/Definitions.lean](OpenDP/Odometer/Definitions.lean) |
| Directional epsilon, log-delta, fixed-order Rényi and tradeoff reporting contracts | [Reporting/Definitions.lean](OpenDP/Reporting/Definitions.lean) |

An odometer is not a measurement with a fixed privacy map. Its report describes
realized public charges. Review the pointwise and compensated-moment contracts,
and the cap-fitting censored-law guarantees; a random realized cost does not
imply an ordinary transcript-wide DP guarantee. The native odometer's admission,
ledger, reporting, and handle identity must refine these contracts. The strong
admission predicates selecting a particular accounting representation are isolated
in [InteractiveMeasurement/Admission.lean](OpenDP/InteractiveMeasurement/Admission.lean).
That module intentionally imports the accountant to refer to the actual cost
selection functions, rather than specifying a second version of admission.

Import `OpenDP.PrivacyDefinitions` to inspect these definitions together.
The existing `OpenDP.Core`, `OpenDP.Domains`, `OpenDP.Metrics` and
`OpenDP.Measures` modules continue to expose their existing declarations
and derived results for compatibility. Elementary checked combinators
and accountant-dependent composition live in separate modules.

## Native constructor and entropy boundary

The private native handle definitions in
[`OpenDP/Dynamic/Definitions.lean`](OpenDP/Dynamic/Definitions.lean) carry
proof-erased certification; their constructors and proofs remain in
[`OpenDP/Dynamic/Core.lean`](OpenDP/Dynamic/Core.lean). The witness for a transformation is a
verified typed transformation with the same execution and map. For a
one-shot measurement, `MeasurementRefines` connects the executable map,
descriptors and release to a typed measurement with normalization and
privacy proofs. Checked built-in compositions preserve certification for
arbitrary certified operands. Foreign computations and interactive state
machines do not have this one-shot certificate.

The complementary [execution review surface](EXECUTION_DEFINITIONS.md) isolates
these correspondence specifications and distinguishes proved obligations from
external assumptions. The explicit external contract is
[`Reads` and `Opens`](OpenDP/Samplers/Entropy.lean):
opening is nonfailing and each positive read advances through one ideal stream
by the bytes it actually returns. [`iid`](OpenDP/Samplers/EntropyLawDefinitions.lean)
is the product law of uniform bytes, not a claim about real OS generator
output. The buffered driver proves `Follows` (value and unused interval of
that stream); [`ffiMeasureInvoke_law`](OpenDP/Dynamic/EntropyLaw.lean)
transfers the normalized sampler law to successful return events at the
native boundary and proves completion almost surely in the ideal model.
`PackedMeasurement.native_privacy` then relates the actual native result
laws to the public map; reporting and acceptance apply to those same laws.
Compiler/runtime fidelity and native value transport are still trusted.
The theorem is not a claim about conditioning on success under real failures.

## Packed transcript claims

Import `OpenDP.Dynamic.PackedMixed` for the proof-side bridges below. The
one-shot `PackedMeasurement.certified` predicate is unchanged. A transcript
bound is not an admission witness: a composition theorem that needs a
common good protocol must use the selected cost, direction, slack and order
grid. `VerifiedMeasurement.reveal_strongApproxDP`,
`reveal_strongApproxZCDP`, and `reveal_strongRenyiCost` supply those witnesses
for a verified ordinary draw. `Protocol.contramap_strong` transports the
same witness; neither a native map check nor a per-view bound supplies one.

| Packed operation | Checked privacy claim and scope |
| --- | --- |
| Certified ordinary measurement | `PackedMeasurement.oneShot_view`: all representations of a successful map for the actual ordinary answer, read once or replayed as public postprocessing. `native_privacy` still gives the direct normalized sampler law. |
| Fixed scalar approximate-DP allocation / scalar approximate-DP filter | `FixedBudgetRuntime.packed_approxDP` / `SerialOdometerRuntime.packed_approxDP`: the actual rounded cap at covered distances, for the checked serial one-shot catalogue. `SerialChildRequest.invoke_allocated` ties initialization to the bound slot. |
| Configured serial registry | `RecursiveRegistryRuntime.packed_view` transfers a proof for the actual successful map and specified protocol. `RecursiveBranch.packed_scalarApproxDP` derives that proof from the actual scalar good-mass charge and strong evidence at each configured child's selected cost. It covers arbitrary finite sequences of checked starts and routed calls; direct ordinary submissions on the root are not part of this registry view. Report and ownership refinements remain separate. |
| Capped scalar approximate-DP parent, fixed approximate-DP child, ordinary answer | `NestedFixedSchedule.approxDP`: for valid budgets, including positive slack, the child's declared map and the ordinary submission's actual cost must both be admitted by the native good-mass accountant. The parent cap bounds the ordinary answer and subsequent child calls, including immediate stopping. `exhausted_approxDP` specializes to the original `(2,0)` parent and fixed `(1,0)` slot. |
| Verified preprocessing | `Packed.thenMeasurement_view`: the same observation and partial claim at the actual stability distance; only the launch input changes. |
| Ordinary answer followed by fixed approximate-DP child; pair or flat two-position list | `MixedFixedRuntime.privacy`: full `Holds` of the successful decoded native map in both directions, including the first answer at horizon zero. Conditional composition follows `withPureZCDP` and `compositionRenyi`, using a common good law for each entire emitted curve. Child calls use the returned slot. |
| Two occurrences of the same scalar zCDP filter; pair or flat two-position list | `FilterRosterRuntime.packed_zCDPPair`: all fields of this specific product map (it emits only zCDP), for arbitrary finite adaptive serial interleaving of the two checked one-shot catalogues. |

**Remaining product obligations.** `PackedMeasurement.pair` and
`PackedMeasurement.compose` keep their original maps (an ordered fold for
lists). Their exports can still construct products whose full transcript
proof is missing. A plugin's opt-in does not stand in for that proof. The scale-1 discrete Laplace and fixed `(1,0)` example now has
approximate DP, zCDP, and Rényi proofs. Its proof uses conditional bind
because the ordinary release completes before any interactive turns; it
cannot justify interleaving multiple live children. For a mathematical
fixed roster, `concurrent_composition_approxDP` and
`concurrent_composition_zCDP` follow the ordered fold for those fields,
assuming the stated directional strong leaf evidence. These results do not
by themselves relate native startup and routed calls to that roster.
`ViewRefines.native_startup_privacy` preserves all fields of the successful
native map when exposing a fixed initialization prefix and the subsequent
adaptive history. Its premise must still be established for the actual
joint invocation and continuation.
`concurrent_composition_renyi` proves the mathematical roster's emitted
curve with a common good protocol across all supported batch queries,
when each proper non-singleton suffix reuses its native Rényi curve and
the head operands keep the field enabled. `VerifiedMeasurement.reveal_strongCompositionRenyi`
supplies this whole-curve guarantee for ordinary leaves directly from the
selected map, without choosing a fixed grid.
For a pure-DP suffix, `compositionRenyi` instead selects an exact curve
that can intersect the suffix's rounded native Rényi, pure-DP, and zCDP
curves. That intersection, and fallback to an aggregate zCDP curve when
an intermediate Rényi field is absent, still need a roster proof. The
native startup and routing correspondence remains open for general rosters. The nested view with a direct ordinary submission
on the parent still covers one admission, one parent submission, and then
child calls, rather than arbitrary interleavings with direct root submissions. These are proof gaps,
not counterexamples. No map was weakened.

### Target: seal public measurement construction

The public measurement contract is the same for all constructors: every
successful map bounds the initial observations and every finite adaptive
continuation of the actual execution. An ordinary measurement is a release
with no live continuation; `VerifiedMeasurement.reveal` embeds its sampler
proof in this observation model. The one-shot implementation can keep its
existing fast path.

Keep the raw executable representation internal. A built-in must establish
this contract before publishing a measurement. In particular, `ViewRefines`
is useful only when its observation is tied to native invocation and routed
calls by execution lemmas. A mathematical specification or an arbitrary
observation supplied by the caller is not a publication witness. Sealing
construction is a Lean invariant, not a new runtime tag or ABI field.

External plugin registration under `honest-but-curious` is the explicit
assumption boundary for the same contract. A compositor must establish its
own correctness with that contract as a premise; registering a plugin
neither proves the callback correct nor bypasses the compositor's proof.
The origin of a contract does not require different runtime measurement
types. Separate strong leaf premises (for example, a common-good protocol
for a mixture) cannot be inferred from a weaker transcript claim merely
because either was trusted.

`PackedMeasurement.ofVerifiedSampler` is the proof-requiring construction
path used by `packMeasurement` for verified ordinary leaves. Its erased
witness proves agreement with a verified sampler, including the actual map
and pathwise execution. Python and R callback-measurement registration
(including the internal spelling) requires `honest-but-curious`;
`unproven` alone is not an opt-in to the privacy contract. This is not yet
an invariant of all native publication paths: bounded interactive builders,
composition, and host callbacks still need to be migrated to the shared gate.

## Native odometer boundary

The executable counterpart is not covered simply by checking the mathematical
definitions. In particular, review these connections to the actual runtime:

| Runtime responsibility | Implementation |
| --- | --- |
| Space and optional reporting radius; shared queryable identity and private state | [`PackedOdometer`, `PackedQueryable`](OpenDP/Dynamic/Definitions.lean) |
| Atomic admission, charging before release, finalization even on release failure | [`recordBudgetCharge`](OpenDP/Accounting/Budget.lean), [`commitBudgetSlot`, `finishBudgetSlot`, `reserveBudgetQueryWith`, `runReservedQuery`](OpenDP/Queryable.lean) |
| Checked child routing and capture of the allocated state | [`PackedOdometer.spawn_allocated`, `PackedQueryable.submit_odometerFilter`](OpenDP/Dynamic/Core.lean) |
| Realized report from the public ledger, including missing or failed maps | [`PackedOdometer.report`](OpenDP/Dynamic/Core.lean), [`reportBudgetLedger`](OpenDP/Accounting/Budget.lean) |
| Radius checks and construction of a capped filter | [`PackedOdometer.filterDistance`, `packOdometerFilter`](OpenDP/Dynamic/Core.lean) |
| Native commit and live snapshot correspondence with replay | [`PackedOdometer.reserve_replay`, `PackedOdometer.report_replay`](OpenDP/Dynamic/QueryableRefinement.lean) |
| Mathematical ledger erasure and report reconstruction | [`concurrentProtocol_withLedger`, `concurrentReplay_reportLedger`](OpenDP/ConcurrentOdometer.lean) |
| Logical interleaving of refined kernels; allocation and named routing | [`concurrentProtocol_refinement`](OpenDP/Concurrent.lean), [`serial_start_filter`, `resolve_boundFilter`](OpenDP/Dynamic/ChildRefinement.lean) |
| Actual call kernel, conditional fresh entropy, serial one-shot transcript law | [`SerialMutex`](OpenDP/Dynamic/StateDefinitions.lean), [`serial_submit_law`](OpenDP/Dynamic/InteractiveRefinement.lean), [`SerialOdometerRuntime.view_eq`](OpenDP/Dynamic/SerialTranscript.lean), [`FixedBudgetRuntime.view_eq`](OpenDP/Dynamic/FixedTranscript.lean) |

The native replay theorems take the mutex linearization and the routing of
admitted operations as hypotheses. They account for an admitted release
before its outcome is known; retaining a charge does not certify the privacy
of timing, resource failures or arbitrary callback outcomes. The serial
transcript theorem covers checked, certified one-shot requests to a
fixed-budget or odometer-backed handle with no overlapping submissions
through any alias. [`FilterRosterRuntime.view_eq`](OpenDP/Dynamic/FilterRoster.lean)
also covers interleaved submissions across an already-live roster, under
its explicit cell and entropy contracts. [`FilterRosterCaps`](OpenDP/Dynamic/FilterRosterCaps.lean)
proves the aggregate approximate-DP and zCDP bounds for scalar filters
with a common slack cap. [`FilterRosterReports`](OpenDP/Dynamic/FilterRosterReports.lean)
connects covered report snapshots to the public prefix; deterministic
report annotations preserve the transcript guarantee.
[`SerialRegistryRuntime.view_eq`](OpenDP/Dynamic/SerialRegistry.lean)
covers dynamic starts and routed one-shot queries for a growing filter and
fixed-budget roster under the serial boundary contract. It preserves the
verified concurrent view, including any common good-protocol witness.
[`RegistryReplay`](OpenDP/Dynamic/RegistryReplay.lean) also permits
adaptation to deterministic annotations from covered root ledger reports.
[`TwoLevelRegistryRuntime.view_eq`](OpenDP/Dynamic/TwoLevelRegistry.lean)
also covers starts through descendant filters and one-shot queries to
filter or fixed-budget grandchildren, preserving both the verified view
and any common good-protocol witness.
[`RecursiveRegistryRuntime.view_eq`](OpenDP/Dynamic/RecursiveRegistry.lean)
extends that result to arbitrary finite depth of configured serial layers,
with checked filter starts and filter or fixed-budget one-shot leaves.
[`RecursiveRegistryReplay`](OpenDP/Dynamic/RecursiveRegistryReplay.lean)
permits deterministic covered root-report annotations even at this depth.
[`DescendantReports`](OpenDP/Dynamic/DescendantReports.lean) extends this
to covered reports at configured branch roots selected by logical paths.
[`FilterLeafReports`](OpenDP/Dynamic/FilterLeafReports.lean) also covers
configured filter leaves, using their accepted one-shot query maps.
[`ReportTranscript`](OpenDP/Dynamic/ReportTranscript.lean) preserves the same
common good protocol for the annotated view.
[`ReportTurns`](OpenDP/Dynamic/ReportTurns.lean) preserves these witnesses
when the analyst schedules standalone covered reports at serial boundaries,
including before the first stateful call.
[`OwnershipTranscript`](OpenDP/Dynamic/OwnershipTranscript.lean) covers
retain and release of descendant client tokens under the serial ABI
ownership and frame contracts. [`OwnershipReports`](OpenDP/Dynamic/OwnershipReports.lean)
adds covered standalone reports to the same adaptive view, including
client-side refusal of vacant paths. These results do not certify object
reclamation or observable scheduler behavior. See the
[trusted execution boundary](TECHNICAL.md#trusted-execution-boundary).

This is the mathematical review surface, not an exhaustive executable
trusted computing base. The sampler's law interpretation and numeric representation are included above;
external mathematical definitions remain dependencies.
The compiler, runtime, FFI, entropy, resource behavior, and asserted
foreign contracts have separate trust assumptions; see [TECHNICAL.md](TECHNICAL.md).
Additional specialized domains, metrics and accounting-dependent admission contracts must
also be reviewed when used.
