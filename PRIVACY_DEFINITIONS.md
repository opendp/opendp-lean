# Mathematical privacy review surface

The privacy specifications, rather than their derived theorems or the
execution and accounting algorithms, are the primary human review surface.
The files follow the Domain, Metric, Measure, Transformation and Measurement
distinctions of OpenDP's framework, including interactive measurements and odometers.

| Review target | Source |
| --- | --- |
| Mathematical probability laws, event mass and normalization | [Probability/Definitions.lean](OpenDP/Probability/Definitions.lean) |
| Domain, Metric and MetricSpace contracts | [Core/Space.lean](OpenDP/Core/Space.lean) |
| Built-in domain membership and executable membership decisions | [Domains/Definitions.lean](OpenDP/Domains/Definitions.lean) |
| Built-in metric adjacency, compatibility and certified coverage | [Metrics/Definitions.lean](OpenDP/Metrics/Definitions.lean) |
| Privacy measures, mixture witnesses and the directional MultiDP contract | [Measures/Definitions.lean](OpenDP/Measures/Definitions.lean) |
| Transformations, measurements and their soundness contracts | [Core/Definitions.lean](OpenDP/Core/Definitions.lean) |
| Interactive protocols, transcript semantics and common-good-protocol witnesses | [Protocols/Definitions.lean](OpenDP/Protocols/Definitions.lean) |
| Interactive measurement privacy contract | [InteractiveMeasurement/Definitions.lean](OpenDP/InteractiveMeasurement/Definitions.lean) |
| Odometer reports, transcript costs, compensated moments and censoring | [Odometer/Definitions.lean](OpenDP/Odometer/Definitions.lean) |

An odometer is not a measurement with a fixed privacy map. Its report describes
realized public charges. Review the pointwise and compensated-moment contracts,
and the cap-fitting censored-law guarantees; a random realized cost does not
imply an ordinary transcript-wide DP guarantee. The native odometer's admission,
ledger, reporting, and handle identity must refine these contracts. The strong
admission predicates selecting a particular accounting representation remain
in the concurrent composition modules.

Import `OpenDP.PrivacyDefinitions` to inspect these definitions together.
The existing `OpenDP.Core`, `OpenDP.Domains`, `OpenDP.Metrics` and
`OpenDP.Measures` modules continue to expose their existing declarations
and derived results for compatibility. Elementary checked combinators
and accountant-dependent composition live in separate modules.

This is the mathematical review surface, not an exhaustive executable
trusted computing base. The sampler's law interpretation, numeric
representation and external mathematical definitions remain dependencies.
The compiler, runtime, FFI, entropy, resource behavior, and asserted
foreign contracts have separate trust assumptions; see [TECHNICAL.md](TECHNICAL.md).
Additional specialized domains, metrics and accounting-dependent admission contracts must
also be reviewed when used.
