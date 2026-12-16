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
