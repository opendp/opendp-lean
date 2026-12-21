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

Lean host descriptors can supply adjacency on the host carrier. `HostDomain`
supplies a distance-independent relation. A host metric adds a
distance-indexed relation when paired with that domain. A host metric on a
built-in carrier conservatively relates all pairs of members. The existing
foreign ABI constructors supply universal host relations. A caller using a
specific host relation can express the weakening obligation for the exact
packed comparator with `PackedSpace.CoverageSound`. Descriptor identity
and successful runtime comparison alone do not establish that obligation.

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
grid. `Measurement.reveal_strongApproxDP`,
`reveal_strongApproxZCDP`, and `reveal_strongRenyiCost` supply those witnesses
for a verified ordinary draw. `Protocol.contramap_strong` transports the
same witness; neither a native map check nor a per-view bound supplies one.

| Packed operation | Checked privacy claim and scope |
| --- | --- |
| Certified ordinary measurement | `PackedMeasurement.oneShot_view`: all representations of a successful map for the actual ordinary answer, read once or replayed as public postprocessing. `MeasurementRefines.encoded_rosterLeafPrivacy` derives roster accounting from the same checked map and typed witness, independently of the value encoding. `native_privacy` still gives the direct normalized sampler law. |
| Terminal host postprocessing | `ffiMeasurementPostprocess_native` preserves every field of the actual map via pushforward. It requires the parent's privacy and observation contracts and agreement of the actual callback result with one total function of the released value. Callback errors are not conditioned away. This is not a publication gate. |
| Checked host callback inside a release | `postprocessVerifiedCallback` requires pathwise callback refinement on the live entropy session and reuses the actual host postprocessor's invocation and map. It supplies native privacy and discrete fibers, and retains the existing sampler certificate for built-in descriptors. The foreign ABI does not supply this refinement. |
| Fixed scalar approximate-DP allocation / scalar approximate-DP filter | `FixedBudgetRuntime.packed_approxDP` / `SerialOdometerRuntime.packed_approxDP`: the actual rounded cap at covered distances, for the checked serial one-shot catalogue. `SerialChildRequest.invoke_allocated` ties initialization to the bound slot. |
| Configured serial registry | `RecursiveRegistryRuntime.packed_view` transfers a proof for the actual successful map and specified protocol. `RecursiveBranch.packed_scalarApproxDP` derives that proof from the actual scalar good-mass charge and strong evidence at each configured child's selected cost. It covers arbitrary finite sequences of checked starts and routed calls; direct ordinary submissions on the root are not part of this registry view. Report and ownership refinements remain separate. |
| Capped scalar approximate-DP parent, fixed approximate-DP child, ordinary answer | `NestedFixedSchedule.approxDP`: for valid budgets, including positive slack, the child's declared map and the ordinary submission's actual cost must both be admitted by the native good-mass accountant. The parent cap bounds the ordinary answer and subsequent child calls, including immediate stopping. `exhausted_approxDP` specializes to the original `(2,0)` parent and fixed `(1,0)` slot. |
| Verified preprocessing | `Packed.thenMeasurement_nativeObservation` transports a proved native observation across `ffiThenMeasurement` at the actual stability distance. `Packed.thenMeasurement_worldRoster` instantiates it for the joint list startup and finite exact-world continuation; the pair experiment can use the same transport with `binaryStartupAtInvoke`. |
| Ordinary answer followed by fixed approximate-DP child; pair or flat two-position list | `MixedFixedRuntime.privacy`: full `Holds` of the successful decoded native map in both directions, including the first answer at horizon zero. Conditional composition follows `withPureZCDP` and `compositionRenyi`, using a common good law for each entire emitted curve. Child calls use the returned slot. |
| Scalar zCDP filters on one checked space | `FilterRosterRuntime.packed_zCDPRoster`: for any nonempty flat roster with individual rho caps and a shared slack, full `Holds` of the actual successful map (zCDP only) for arbitrary finite serial interleaving of checked one-shot submissions. Startup allocation and per-call frame/entropy premises apply; the proof binds the actual returned child at every position. `packed_zCDPPair` also covers the binary pair encoding for two equal allocations. |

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
the head operands keep the field enabled. `Measurement.reveal_strongCompositionRenyi`
supplies this whole-curve guarantee for ordinary leaves directly from the
selected map, without choosing a fixed grid.
`Protocol.strongCompositionRenyi` handles selection on a suffix whose
full directional view privacy and applicable positive-slack witnesses
have already been established. The exact intersection of the native,
pure-DP, and zCDP curves uses the original protocol as the common-good
witness at slack zero. `concurrent_composition_prefixRenyi_zCDP` handles
an aggregate zCDP suffix followed by any number of outer native Rényi
product nodes that reuse their emitted curves. Its common-good witness
is built directly from the live leaf contracts: the suffix contributes
unrounded zCDP moments, which are bounded by the native curve that rounds
once at the sum of the rhos. Every outer product retains its own rounding.
`ExactRenyiPlan` handles zero-slack intersections on an interleaved
suffix. It certifies leaf-local moment factors on the original child
protocols. The executable batch and entry may select different branches
(native curve, pure DP, or zCDP), but never choose a different protocol.
`concurrent_composition_prefixRenyi_exact` uses such a plan at the native
suffix selection and gives one common-good protocol for the whole roster,
even when the prefix has positive slack. The pure branch permits the
native epsilon to round above the sum of the leaf epsilons.
For scalar zCDP filters over checked one-shot requests,
`budgetProtocol_strongZCDP` builds this witness directly: it fixes one
pair of good answer kernels per admissible query, preserves public
admission, and propagates retained mass through the actual charge rule.
`scalarZCDPFilterStart_rosterLeaf` uses this argument at the successful
native map to supply a full leaf contract for heterogeneous pair/list
composition. `scalarZCDPFilterStart_asChild` also proves that a scalar
zCDP parent selects the child's declared cap, with the same two ordered
good-protocol witnesses. `scalarFilterStart_builder` identifies the packed
initializers for both scalar ABI modes on checked arguments.
`fixedZCDPStart_rosterLeaf` supplies the same contract for fixed scalar
zCDP allocations. It charges the declared slot for accounting, even if
an admitted request costs less. `FilterRosterRuntime.strongZCDP` transfers
the witness through the native roster's state refinement in both directions.
`concurrent_composition_renyi_plan` now derives the plans recursively for
any nonempty flat roster of distinct logical positions. Its premises are
leaf view contracts after pure-to-zCDP promotion and common-good
witnesses for the applicable positive-slack leaf fields. No suffix plan,
field-presence premise, or regrouped composite protocol is required.
`RosterRenyiPlan.strong` gives one common-good protocol below slack one;
`RosterRenyiPlan.holds` handles the emitted Rényi field at all valid
slacks, including one. `concurrent_composition_holds` combines all
emitted fields and both directions for mathematical rosters of two or
more occurrences. `Measurement.reveal_rosterLeafPrivacy` derives
the required leaf contract for ordinary measurements from their one-shot
certificate. `PackedMeasurement.listRoster_viewRefines` connects the
accounting theorem to the actual checked list map: successful decoding
recovers a success for each leaf and preserves the executable right fold.
`concurrent_composition_startup_holds` also covers the fixed public
startup script, followed by any finite continuation chosen using the
startup values. The script admits every position in order and reads the
ordinary releases from the states that sampled them. Its joint law
retains those values together with the initialized registry.
`PackedMeasurement.listStartup_rosterLaw` relates the actual native
list startup to that joint law when each child's abstract startup state
is determined by its visible result. The indexed startup frame tracks
exact returned closures, typed slots, ownership, and freshness through
the declared order. The proof uses local primitive frame contracts;
it does not derive mutex allocation semantics or conditional entropy
for subsequent calls. The native startup-law proof covers mixed
flat rosters and pairs under the local source and heap frame premises.
For one routed call, `LiveRegistry.rosterCall_framedStep` projects the
actual ABI answer and finalized registry to the mathematical router.
The fixed and filter cases use the same `FramedCallExperiment`: the
mutex primitives preserve the other cells, and the filter case retains
the exact ledger. A nonzero-mass outcome preserves the roster alignment
and allocated names, and witnesses the finalized registry in the ABI
return world. Ordinary replay is a read of the startup output, not a
native submission; it is distinct from missing-position denial.
`PackedMeasurement.flatRoster_nativePrivacy` links startup to every
finite adaptive continuation of those ABI kernels and proves the full
successful list-map guarantee for two or more occurrences, even when
labels repeat. `concurrent_composition_occurrences_startup_holds` assigns
unique proof-only tags, charges the original right fold once per
occurrence, and erases the tags by public postprocessing. Live calls
still route by position and new starts after the prefix are still denied.
The native theorem needs local startup and conditional call contracts,
but no caller-supplied composite observation or step equality.
`flatRoster_checkedPrivacy` supplies the same guarantee directly at a typed
stability distance, which `Packed.thenMeasurement_worldRoster` can use
without re-encoding that distance. The regression uses a certified constant
transformation (stability distance zero) followed by a list with a Laplace
release, a capped filter, and two separately routed fixed-budget occurrences.
`PackedMeasurement.binaryRoster_nativePrivacy` proves the same full
bound for the native pair and two-position list encodings. It uses the
successful checked product of the two native maps and the actual
binary invocation's startup and continuation laws.
`binaryRoster_checkedPrivacy` also accepts a typed distance directly, so
`Packed.thenMeasurement_worldBinaryRoster` can use the certified
preprocessor's stability distance without converting it back to an ABI
value. The adaptive continuation starts in the actual return world of
the preprocessed invocation. The mixed fixed-budget/Laplace pair tests
this connection with the native identity preprocessor.
`fixedDPStart_rosterLeaf` and
`scalarDPFilterStart_rosterLeaf` prove the leaf contracts for the exact
successful approximate-DP maps, in both directions. Positive slack
uses a common-good protocol built from the checked requests and their
budget transitions. The mixed fixed/Laplace/filter regression assembles
these leaf proofs with constructor-specific startup steps and ordinary
replay. It also derives the fixed and filter live-call plans from their
primitive framed experiments, preserving the actual closures, idle state,
and filter ledger. A separate support theorem, `startupView_nativeTrace`,
threads exact ABI witnesses from the actual startup return, given an
explicit anchor linking each fresh stream experiment to the preceding
return. The backend anchor and conditional entropy laws remain
hypotheses; support alone does not establish those laws. Countable
measurable fibers now let the proof integrate a continuation at the
actual return world, then recover the existing discrete observation law
when that conditional continuation refines the roster kernel. The
startup traversal supplies the fibers; admitted and denied call adapters
reduce theirs to the certified release and the native wrapper equation.
The finite world-indexed continuation now refines the discrete roster
kernel by induction, and `flatRoster_nativePrivacy` bounds the resulting
world-indexed view whenever `WorldCalls` is supplied. The scoped integration
lemma `flatRoster_nativePrivacyWithin` derives these call certificates from
anchored entries, `NativeHeapStepsWithin`, and trace-bounded source evidence.
The mixed-roster experiment proves a correspondence for all completed calls at
permitted linked entries rather than selecting only suitably framed returns.
Its startup, native reference operations, and fresh-source coupling remain
explicit premises. There is no joint deployment witness or API-wide privacy
claim.

**Fixed-roster proof boundary.** `PackedMeasurement.flatRoster_nativePrivacyWithin`
is the flat-roster endpoint: a successful native map bounds startup and
all finite adaptive sequences of serialized direct calls. Each position
identifies an actual returned child handle, not a native parent router.
Verified preprocessing is handled separately by generic chaining.

**Serialized composition: done under the stated contracts. Deployed-runtime
verification: done: no; out of scope.** The proof stops at the
[opaque Lean primitives and ideal entropy contract](EXECUTION_DEFINITIONS.md#fixed-roster-proof-boundary).
The mixed Laplace regression exercises that boundary with a real sampler.
Neither the theorem nor the regression verifies the deployed runtime or
OS entropy, or covers overlapping ABI calls.

For singleton list composition, `singletonList_nativeStartupPrivacy`
bounds both native observations by the exact unchanged leaf map,
without promotion or common-good witnesses, at every finite horizon.
The optional startup read and all live calls at position zero form one
adaptive leaf view. Denied starts and missing positions are public turns:
they affect the next analyst decision but never advance the leaf state.
`mixedSingletonNativePrivacy` instantiates the result for the packed
Laplace, fixed-budget, and capped-filter leaves under the same primitive
startup and continuation contracts.
For a nested scalar approximate-DP filter with slack below one,
`RecursiveBranch.mixed_packed_scalarApproxDP` bounds arbitrary finite
interleavings of checked direct root submissions, child admissions, and
routed child calls by its actual successful packed map. A direct
submission is modeled in the proof as an internal admission and an
immediate reveal of the same draw. It never allocates a public child
position or exposes an intermediate turn to the analyst. Both start
kinds use the same exact root charge; routing never charges it again.
`mixed_strongDP` gives one good protocol per direction for all analysts
and horizons, so another accountant can use it as a child contract.
[`RecursiveMixedReports`](OpenDP/Dynamic/RecursiveMixedReports.lean) lets
that mixed transcript also include raw report turns. The root replay
includes direct charges and admitted starts; each descendant replay sees
only its routed calls. The checked report uses the same framed native
handle as in routed-only execution. `rawReportTurns_strongMixture`
extends the same good protocol by those public turns when the privacy
bound is closed under their transcript projection.
[`RecursiveMixedOwnership`](OpenDP/Dynamic/RecursiveMixedOwnership.lean)
uses the same scoped token plans in that mixed protocol. Retain/release
preserve the report replay, so the ownership-and-raw-report transcript
also applies to mixed execution. `mixedAdmissionReplay` still requires a
checked count decoder for routed returns; actual direct returns are
proved not to change any count, using the request after client rewriting.
This supplies composition under the local ABI premises, not a native
scheduler or deployment witness.
For live fixed-slot and filter children, `fixedDPStart_contextualAsChild`
and `scalarDPFilterStart_contextualAsChild` supply that contract at the
parent's selected approximate-DP cost. The child's successful startup map
establishes distance coverage and can round epsilon upward; the weakening
keeps the same good protocols.
`mixed_packed_scalarZCDP` uses the same execution bridge and exact mass
ledger with the native zCDP cost extractor. Its `mixed_strongZCDP`
contract uses one good protocol per direction that bounds all real
Rényi orders simultaneously. `mixed_packed_exactRDP` instead uses the
native checked grid initialization and atomic two-direction table update.
Each direction selects the table actually charged by that update and
uses one good protocol for the entire grid, not one per order. The
resulting native map contains the declared rounded cap table, not the
realized ledger. `mixed_strongRDP_asChild` restricts that same common-good
contract to the parent's successfully selected table. A grid that the
child's curve cannot tabulate is not admitted. For a declared cap table,
`rdpCap_selected_grid` requires the exact batch: even a proper subset
of those orders is not supported by that table. `rdpCap_rosterLeaf` also
supplies the full leaf contract for positional pair/list composition.
For a standalone exact-RDP filter over certified ordinary submissions,
`exactRDPFilterStart_rosterLeaf` derives that contract directly from the
checked catalogue and native grid initialization, with no assumed
transcript witness. `exactRDPFilterStart_builder` identifies the same
packed initializer at the ABI constructor on checked arguments.
For routed live requests, `scalarZCDPFilterStart_contextualAsChild` and
`fixedZCDPStart_contextualAsChild` derive the two-direction bound at the
cost the parent selects from the actual startup map. The exact-grid
counterpart, `exactRDPFilterStart_contextualAsChild`, gets finiteness from
successful parent admission and transports the child's common good protocol
to the selected table, including its slack. None of these adapters requires
finite-tape replay for the live child requests. `fixedRDPStart_contextualAsChild`
uses the same admission proof for a live fixed single-order child whose
configured order matches the parent's singleton grid.
`fixedRDPStart_rosterLeaf` covers the separate fixed-budget ABI with a
single public Rényi order: each direction's selected request table fixes
one good kernel per admissible query, and the emitted table accounts for
the declared slots, without extrapolating beyond its order. The
`fixedScalarStart_builder` and `fixedRDPStart_builder` equalities identify
these fixed requests with the corresponding native ABI constructors on
checked arguments. For nested admission, `fixedDPStart_asChild` and
`scalarDPFilterStart_asChild` use the finite epsilon the parent actually
selects from the rounded map; `fixedZCDPStart_asChild` provides the
selected scalar cost and both directional witnesses. `fixedRDPStart_asChild`
and `exactRDPFilterStart_asChild` share `rdpCap_asChild` with recursive
filters: the same good protocol bounds the parent's selected finite table,
with no certificate for a different batch. These theorems do not establish
native continuation freshness.
These packed theorems rely on the configured registry
runtime and child contracts; they do not instantiate the native primitive
backend or establish API-wide publication.

### Target: seal public measurement construction

The public measurement contract is the same for all constructors: every
successful map bounds the initial observations and every finite adaptive
continuation of the actual execution. An ordinary measurement is a release
with no live continuation; `Measurement.reveal` embeds its sampler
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
including before the first stateful call. Its `rawReportTurn_after_prefix`
links a raw report on a represented path to the selected native handle:
argument errors preserve the whole entry world, and a checked report
preserves the tree in its return world. `rawReportTurns_private` extends
ordinary transcript privacy to finite adaptive schedules of these public
turns. Missing paths mean no report operation, not a native error. For a
single allocated filter,
the [scalar](OpenDP/Dynamic/PackedBudgetLeaves.lean) and
[exact common-grid Rényi](OpenDP/Dynamic/PackedRDPLeaves.lean) `reportMap`
theorems cover raw ABI report arguments, including public rejection and
accepted-map errors, with the unchanged constructor privacy map. The
routed raw-turn theorem requires an access plan and frame at each
represented boundary; it is not a native scheduler.
[`OwnershipTranscript`](OpenDP/Dynamic/OwnershipTranscript.lean) covers
retain and release of descendant client tokens under the serial ABI
ownership and frame contracts. [`OwnershipReports`](OpenDP/Dynamic/OwnershipReports.lean)
adds standalone raw reports to the same adaptive view. Public token
replay refuses vacant paths before examining the argument; addressed live
paths use the actual ABI report and preserve the ownership frame. Public
argument errors leave the full world unchanged. The combined view retains
ordinary privacy and the same strong approximate-DP, zCDP, and Rényi-table
witnesses under the ownership, admission replay, access, and frame
premises. These results do not certify object reclamation, arbitrary
native scheduling, or a joint deployment witness. See the
[trusted execution boundary](TECHNICAL.md#trusted-execution-boundary).

This is the mathematical review surface, not an exhaustive executable
trusted computing base. The sampler's law interpretation and numeric representation are included above;
external mathematical definitions remain dependencies.
The compiler, runtime, FFI, entropy, resource behavior, and asserted
foreign contracts have separate trust assumptions; see [TECHNICAL.md](TECHNICAL.md).
Additional specialized domains, metrics and accounting-dependent admission contracts must
also be reviewed when used.
