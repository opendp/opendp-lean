# Exported interactive constructor coverage

This is a proof inventory, not a certification flag. A theorem about a
successful constructor or map is not an unconditional theorem about every
ABI execution. All six budgeted ABI paths below attach a checked serial
observation to the packed measurement. Generic interactive combinators do
not transport that evidence.

Packed certification of generic interactive combinators is out of scope for
the serialized ABI contract. Callers needing a guarantee for a composed
interaction use the scoped roster theorems below at the exact constructor,
with the startup, routing and return premises for that experiment. Ordinary
projected releases have their own contextual laws.

## Budgeted measurement constructors

The names are Lean ABI entry points in `OpenDP/Dynamic/Core.lean`. The six
`_view` theorems are in `PackedBudgetLeaves.lean` or `PackedRDPLeaves.lean`.
Each assumes the successful constructor, the decoded parameters and policy
checks in its statement, built-in input descriptors and a successful
self-descriptor check. Startup additionally needs a member input, an actual
successful source open and exact mutex allocation at the runtime cell, and
its initial idle slot. Submit uses the supplied serial runtime with its
source/entry/return premises. It covers the checked submission observation
(including admission denial), not all raw submit errors, source failures,
or concurrent calls. Those wider error surfaces are **unproven** here.

A `_reportMap` theorem certifies the successful constructor map for raw
report turns in a checked catalogue, including initial queries, wrong types,
out-of-radius arguments, and replies used by later queries. Linking a
particular native report at a supported prefix additionally uses
`SerialChildRequest.ffiFilterReport_after_prefix`: exact installed binding,
reached slot, and snapshot frame. The map theorem alone supplies none of
those native premises.

| Export / mode | Startup and submit | Raw reports | Nesting (typed child contract) | StrongMixture on checked protocol |
|---|---|---|---|---|
| `ffiMakeAdaptiveComposition`, mode 0 | Attached `FixedSerialObservation`; `ffiMakeAdaptiveComposition_approxDP_view` links the native run. Fixed nonnegative slot costs and `0 ≤ δ < 1` per slot | No filter report operation on this handle | `fixedDPStart_contextualAsChild` | `fixedDP_strongDP` |
| `ffiMakeAdaptiveComposition`, nonzero | Attached `FixedSerialObservation`; `ffiMakeAdaptiveComposition_approxZCDP_view` links the native run. Same slot checks, zCDP charge | No filter report operation | `fixedZCDPStart_contextualAsChild` | `fixedZCDP_strong` |
| `ffiMakeAdaptiveRenyi` | Attached `FixedSerialObservation`; `ffiMakeAdaptiveRenyi_view` links the native run. Fixed slots, finite decoded order `> 1` | No filter report operation | `fixedRDPStart_contextualAsChild` | `fixedRDP_strong`, one public order |
| `ffiMakeScalarPrivacyFilter`, mode 0 | Attached `FilterSerialObservation`; `ffiMakeScalarPrivacyFilter_approxDP_view`; checked odometer radius, nonnegative cost, `0 ≤ δ < 1` | `ffiMakeScalarPrivacyFilter_approxDP_reportMap` | `scalarDPFilterStart_contextualAsChild` | `scalarDPFilter_strongDP` |
| `ffiMakeScalarPrivacyFilter`, nonzero | Attached `FilterSerialObservation`; `ffiMakeScalarPrivacyFilter_approxZCDP_view`; same parameter checks, zCDP charge | `ffiMakeScalarPrivacyFilter_approxZCDP_reportMap` | `scalarZCDPFilterStart_contextualAsChild` | `scalarZCDPFilter_strong` |
| `ffiMakeExactRDPFilter` | Attached `FilterSerialObservation`; `ffiMakeExactRDPFilter_view`; checked radius and `exactRDPInitial` on the decoded grid, caps and slack | `ffiMakeExactRDPFilter_reportMap` | `exactRDPFilterStart_contextualAsChild` | `exactRDPFilter_strong`, a common witness for the selected table |

For each filter, `packScalarDPFilter_observationSound`,
`packScalarZCDPFilter_observationSound`, or `packExactRDPFilter_observationSound`
identifies the exact checked packed result with its typed start. The startup
and report-map proofs use that start without discarding the attached evidence.

Nesting uses the typed start and the parent's successful map/cost selection
and distance-coverage premises in the named `contextualAsChild` theorem. The
six `_view` results do **not** certify arbitrary nesting or ownership from an
erased ABI handle. For a *represented* recursive schedule, `rawReportTurn_after_prefix`
and `report_after_prefix` link a selected handle to its exact native report.
They require the reached registry/access and snapshot frames, and the latter
also requires ownership/admission replay. The `reportTurns_strongApproxDP`,
`reportTurns_strongApproxZCDP`, and `reportTurns_strongRenyiTable` theorems in
`RecursiveOwnershipRuntime` preserve the strong witness on that combined
observation with the supplied `ReportStable`, decoder and runtime premises.
This is conditional composition, not ownership coverage of every use of
any constructor above. `RecursiveBranch.mixedAdmissionReplay` discharges
count preservation for effective direct requests; it still assumes a checked
decoder for routed returns.

## Other exported ways to obtain or carry handles

| Export | What is proved | What is not proved |
|---|---|---|
| `ffiMakeOdometer` | Produces an odometer **descriptor**, not a private release or live handle. | No transcript privacy claim for the descriptor. |
| `ffiMakeOdometerAt` | Constructs a radius-restricted descriptor after distance decoding. | No transcript privacy claim for the descriptor. |
| `ffiOdometerInvoke` | `ffiOdometerInvoke_allocated` / `ffiOdometerInvoke_stores` identify startup under actual allocation premises. | No standalone privacy map or StrongMixture for unrestricted future submissions; no full raw-error, ownership or nesting certificate from startup alone. |
| `ffiNewUserQueryable` | Wraps a foreign transition in a host handle. | Callback correctness and all transcript/privacy coverage unproven. |
| `ffiMakeExtrinsicQueryableMeasurement` | Wraps a foreign initializer and map. | Interactive startup, submit, errors, reports, ownership, nesting and StrongMixture unproven; callback opt-in is not proof. |
| `make_chain_mt` (`ffiThenMeasurement`) | The packed `chainMT` observation retains the child observation at the exact preprocessed program. `Packed.thenMeasurement_rosterMap` transports the accountant obligation under verified deterministic preprocessing. | The tag is not by itself a complete public-observation or admission certificate; the preprocessor and child must meet the proof's premises. |
| `ffiMeasurePair` | `PackedMeasurement.binaryRoster_nativePrivacy` covers scoped binary startup and turns under its native premises. `ffiMeasurePair_projected_sound` covers pure payload observations of ordinary releases given contextual payload laws for both operands. | Arbitrary handle combinations, raw errors, ownership, nesting and a general packed StrongMixture contract remain outside this scope. |
| `ffiMeasureCompose` | `PackedMeasurement.flatRoster_nativePrivacyWithin` covers scoped flat startup and turns under its native premises. `ffiMeasureCompose_projected_sound` covers a pure elementwise payload observation in execution order, including repeated occurrences. | The roster guarantee is limited to the represented serialized schedule and its checked child contracts. |

`ffiMeasureInvoke` and the eval/report/retain/release entry points execute
existing objects rather than constructing a new protocol. Ordinary host
callbacks can also carry opaque values: they do not acquire an interactive
certificate by returning a handle. Logical payload equality does not prove
native token identity or correctness of Python registry lookup.

## Packed-type acceptance criterion

`PackedObservation` now separates the one-shot contract from
`uncheckedInteractive`. Both use the same executable program field; the
interactive case no longer stores an impossible one-shot obligation.
The one-shot `assumptions` and `certified` queries are inapplicable to that
case, not statements about the privacy of the interaction.

The barrier belongs at construction, not at theorem lookup. The three
fixed-budget builders require the validated slot bounds, and `packFixedRenyi`
also requires evidence for the decoded order. Each attaches an erased
`FixedSerialObservation` indexed by the same program: the membership check,
successful map, exact allocation and installed reservation closure. The policy
is for built-in descriptors; an arbitrary host comparator does not obtain a
privacy guarantee. These ABI paths have no unchecked fallback.

The scalar filters require validated cap and slack; the exact Rényi filter
requires the successful `exactRDPInitial` equation for the decoded joint
table. Each attaches `FilterSerialObservation` to the program that
allocates one ledger-bearing mutex and installs both reservation and
radius-restricted reporting on it. The attached policy bounds the checked
submission catalogue. Report replay and native framing remain separate
proofs, with the premises above. These ABI paths have no unchecked fallback.
Foreign queryables remain explicitly unchecked.

`ffiThenMeasurement_unchecked` shows that `make_chain_mt` preserves the
child's unchecked interactive tag exactly. When a child carries a serial or
`chainMT` observation, the constructor instead retains it in a `chainMT`
observation indexed by the exact executable. Its descriptor equation has a
local comparator premise, automatically discharged for built-in descriptors.
One-shot chaining still uses the existing one-shot contract.

`ffiMeasurePair_unchecked` and `ffiMeasureCompose_unchecked` still give
`uncheckedInteractive` for any interactive operand, even one with an attached
policy. `ffiMakeExtrinsicQueryableMeasurement_unchecked` holds for every
foreign initializer and claimed map. Native entry, source, and frame premises
remain separate from the packed policy witness.

The proof-side `PackedMeasurement.RosterMapSound` obligation is indexed by
an exact packed measurement and quantifies over successful evaluations of
its executable map. It retains common-good protocols before the analyst
or horizon is selected. `oneShot_rosterView` supplies this obligation for
the same sampler used by the certified one-shot native observation.
`thenMeasurement_rosterMap` transports that
obligation along verified preprocessing and identifies the entire invocation
with the child's invocation on the transformed valid input.
`binary_rosterMap` and `compose_rosterMap` combine operand obligations using
the actual emitted map; `singletonList_rosterMap` preserves the operand's
map and witness. Occurrence tags in `compose_rosterMap` are proof-only.
`listRoster_nativeStartupPrivacy` also handles repeated operands and horizon
zero, conditional on its joint startup, reachable-step and closure premises.
It does not derive those premises from a successful ABI constructor call.

The `chainMT` tag does not change `PackedQueryable.submit`.
The ABI checks descriptors and charges the actual child map, but does not
require `RosterMapSound` or prove that the child implements its logical
protocol. In particular, successful reservation of an unchecked foreign
map or a composite with an unchecked interactive observation is not
covered by the proof-side accounting result.
