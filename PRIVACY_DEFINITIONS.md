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

## Native odometer boundary

The executable counterpart is not covered simply by checking the mathematical
definitions. In particular, review these connections to the actual runtime:

| Runtime responsibility | Implementation |
| --- | --- |
| Space and optional reporting radius; shared queryable identity and private state | [`PackedOdometer`, `PackedQueryable`](OpenDP/Dynamic/Core.lean) |
| Atomic admission, charging before release, finalization even on release failure | [`recordBudgetCharge`](OpenDP/Accounting/Budget.lean), [`commitBudgetSlot`, `finishBudgetSlot`, `reserveBudgetQueryWith`, `runReservedQuery`](OpenDP/Queryable.lean) |
| Construction of the private state, reservation and reporting closures | [`PackedOdometer.spawn`](OpenDP/Dynamic/Core.lean) |
| Realized report from the public ledger, including missing or failed maps | [`reportBudgetLedger`, `realizedCosts`](OpenDP/Accounting/Budget.lean) |
| Radius checks and construction of a capped filter | [`PackedOdometer.filterDistance`, `packOdometerFilter`](OpenDP/Dynamic/Core.lean) |
| Correspondence between concurrent histories, ledger and report | [`concurrentProtocol_withLedger`, `concurrentReplay_reportLedger`](OpenDP/ConcurrentOdometer.lean) |

The last row is a mathematical correspondence theorem, not a blanket
verification of the native implementation. The implementation must preserve
shared state across handle copies and account for every admitted release,
including failures, without leaking private information through admission or
reporting. Foreign and effectful query execution needs its own refinement
justification.

This is the mathematical review surface, not an exhaustive executable
trusted computing base. The sampler's law interpretation and numeric representation are included above;
external mathematical definitions remain dependencies.
The compiler, runtime, FFI, entropy, resource behavior, and asserted
foreign contracts have separate trust assumptions; see [TECHNICAL.md](TECHNICAL.md).
Additional specialized domains, metrics and accounting-dependent admission contracts must
also be reviewed when used.
