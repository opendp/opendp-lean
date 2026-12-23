# Pure core design

Status: the core in [`OpenDP/PureCore.lean`](OpenDP/PureCore.lean) follows
the OpenDP Rust library's interactive design. The existing Python library
and `Dynamic` paths still run everything else.

**Objects.**

- `Measurement D K TO` (`PureCore/Measurement.lean`) is stateless: input
  descriptors, `function : ValidInput → Random TO` and
  `map : Distance → Option PrivacyGuarantee`, plus a proof. `TO` may be a
  queryable.
- `Queryable Q A` (`PureCore/Queryable.lean`) is the only object with hidden
  state: a state and an executable `step : State → Q → Random (State × Option A)`.
  `Queryable.eval` returns the next queryable and the answer.
- `Random A` (`PureCore/Random.lean`) is a finite tree of draws from small
  samplers and calls to host components, ending in a value. A queryable
  output therefore does not raise the samplers' universe: `Measurement`,
  `Queryable` and nested compositors all live in `Type 1`.

**Which types are the framework.** There are two `Measurement` types and
two `Transformation` types, and this is the arrangement on purpose:

- `OpenDP.PureCore.Measurement` and `OpenDP.PureCore.Transformation` are
  the framework. Users compose these: chaining, compositors, host
  components, the runtime and the binding all take only these types.
- `OpenDP.Measurement` and `OpenDP.Transformation` hold the checked
  built-in constructors (Laplace, Gaussian, sums, …) and their proofs. They
  are a library of components, not a second framework.
- `Measurement.ofSampler` and `Transformation.ofPure` are the one-way
  bridges from the library into the framework. New combinators go on the
  `PureCore` types only; library constructors are not rewritten against
  `PureCore`, and `PureCore` code does not build on the old combinators.

**Host components.** A `Component` is code the library cannot inspect. It
has a name, a declared `claim` about its reply law, and a proof that some
law satisfies the claim.

- An `Env` gives each component a reply law that meets its claim. Every
  law, `world` and `private'` takes an `Env`, so each privacy theorem holds
  in every environment. `Env.nonempty` shows they are not vacuous.
- The assumption sits outside Lean: native execution realizes some
  environment. Each host call's reply is drawn from its component's law,
  independently of everything else.
- `Measurement.foreign` (`PureCore/Foreign.lean`) builds a measurement
  released by a host component. Its claim is that the declared map bounds
  the replies on close inputs. `hostLaplace` declares the discrete Laplace
  map.
- **Clamping.** The caller writes no proof. Each guarantee the declared map
  returns is clamped field by field into its valid range
  (`PureCore/Clamp.lean`): an ε, ρ, curve point or Gaussian μ below zero
  becomes zero, a log-δ above zero becomes zero, a δ goes into [0, 1]. A
  clamped guarantee holds between a law and itself
  (`PrivacyGuarantee.clamp_holds_self`), so a host that ignores its input
  meets every clamped claim, and `foreignComponent` proves realizability
  from that. Clamping only weakens a claim, and no real mechanism's map
  changes under it.
- Host and built-in releases have the same type, so a compositor admits
  either. The compositor theorems cover both without change.
- `revealProtocol_rosterLeafPrivacy` is the one-shot leaf lemma stated on
  laws. Both the host and the sampler leaves can use it.
- **Rule for host functions.** A host function's reply depends only on its
  argument. It keeps no state across calls, including a cached copy of the
  input. It draws fresh randomness on every call, shared with no other
  component. Each call is modelled as an independent draw from a fixed law,
  so two components that share randomness or state are outside the
  theorems. This is the trust OpenDP's Rust library places in user
  functions.
- **Names.** The runtime dispatches on `Component.name`, but the model keys
  laws on the whole component. Two components with one name and different
  claims are therefore two laws in the model but one function on the host.
  This is sound under the rule above, because one function must then meet
  both claims. The runtime cannot detect it: claims are erased
  propositions, so a registration check could compare names only, not
  claims. `Env` stays keyed by component; distinct names are the host's
  responsibility.
- Trial limits:
  - arguments and replies are `Int`;
  - maps are Lean functions.

**Mixed outputs.** `PureCore/Sum.lean` lets one compositor take children
with different output types, as OpenDP's `AnyMeasurement` does.

- The output type is a sum. `Measurement.inl` and `Measurement.inr` lift a
  child into one side. A lifted release answers queries meant for the other
  side with a fixed default and changes nothing.
- Its observation is the child's observation with constant-answer turns,
  relabelled. `RosterLeafPrivacy.of_simulation` transports the contract
  along any protocol transformation whose views are deterministic
  renderings of the original's views under a translated analyst.
  `inlTurns` and `relabel` are its two instances.
- Sums keep nested compositors in `Type 1`. An erased output type would
  raise the universe at each level of nesting.
- At runtime a sum release is an `Either`. The analyst chose the child, so
  it reads the release with `left` or `right`.
- `tests/pure_core.lean` proves privacy of one compositor whose children are
  a built-in release, a host release and an inner compositor.
  `tests/pure_runtime.lean` runs that session.

**Transformations.** `Transformation D K D' K'`
(`PureCore/Transformation.lean`) is OpenDP's transformation: input and
output descriptors, `function : ValidInput → Random (ValidInput outputDomain)`
and `map : Distance K → Option (Distance K')`. Its proof `stable` says that
in every environment the function returns the value of some function with
probability one, and that function is stable under `map`. The function is
a `Random` only so that a host can compute it.

- `Measurement.chain m t` is `make_chain_mt`; `Transformation.chain t2 t1`
  is `make_chain_tt`. Both take proofs that the spaces match;
  `makeChainMT` and `makeChainTT` check them at runtime and return `none`
  on a mismatch. A chained measurement's privacy is `m`'s privacy at the
  transformed inputs, transported by a state refinement.
- `Transformation.ofPure` takes a checked transformation of the existing
  library. No built-in transformation exists yet; the tests chain a fixture
  that multiplies an integer by a constant.
- `Transformation.foreign` builds a transformation computed by a host
  component. Its claim: the reply is a function of the argument, decodes
  into the output domain, and is stable under the declared map. The caller
  writes no proof:
  - it gives one sample reply; the builder checks decidably that it decodes
    into the output domain and returns `none` otherwise
    (`foreignChecked` takes the membership proof instead);
  - the stability map is clamped by `DistanceClamp`, under which every
    member is close to itself. For `AbsoluteDistance Nat` the clamp is the
    identity. A metric with signed or non-integral distances needs its own
    instance; zero is not always a valid floor.

  A host that always returns the sample then meets the claim.
- **Rule for host transformations.** The host function is deterministic:
  the same argument always gets the same reply, with no randomness and no
  state.
- **Reply check.** `Component.accepts` is a runtime defence outside the
  model. The driver rejects a reply its component does not accept, and
  that poisons the release. A host transformation accepts exactly the
  replies that decode into its output domain. The model maps any other
  reply to the sample, a branch no honest environment takes.
- `tests/pure_core.lean` proves privacy of Laplace after that fixture and after
  a host transformation, and checks that chaining refuses mismatched
  spaces. `tests/pure_runtime.lean` runs the host chain alone and inside a
  compositor, and checks that an out-of-domain reply poisons it.

**Composition.** `makeAdaptiveComposition domain metric _ accountant d_in`
(`PureCore/Composition.lean`) is `make_adaptive_composition`. Its output is a
`Queryable (Measurement D K TO) TO`. Its state is the accountant state
alone: it checks each query's descriptors, charges `query.map d_in`, invokes
the query on the data and returns the output. It keeps no child state and
no output. A compositor is a measurement, so it is a valid query to another
compositor. Accountants (`PureCore/DP.lean`, `PureCore/ZCDP.lean`) give
pure-DP and approximate-zCDP (δ > 0) fixed slots, consumed in order as in
Rust, and filters.

**Odometers and filters.** `PureCore/Budget.lean`, `PureCore/Odometer.lean`,
`PureCore/FullyAdaptive.lean`.

- `PrivacyBudget` is Rust's `PrivacyBudget`: `approxDP ε δ`, `zCDP ρ δ` or
  `renyiDP α ε δ`, with α a float as in Rust. `valid` requires
  non-negative fields, δ < 1 and a finite α > 1 (Rust allows δ = 1; the
  proofs need the strict bound). `allows b g` reads only the field of `b`'s
  kind in both directions of `g`, for Rényi its curve at α; it never
  converts between measures, so a filter rejects a child that would need a
  conversion (a zCDP release under an `(ε, δ)` budget), and that rejection
  halts it like any child that does not fit. Converting inside the filter
  is not covered by either accountant's proof. `toGuarantee` is the budget as a guarantee; a
  Rényi budget certifies ε at every order up to α, as in Rust, which holds
  because Rényi divergence does not decrease with the order
  (`renyiMoment_order_le`, `PureCore/Renyi.lean`, by Hölder).
- `OdometerQueryable Q A QU` is Rust's `OdometerQueryable`: a `Queryable`
  with a pure `loss : State → QU → Option PrivacyGuarantee` and a pure
  `exhausted : State → Bool` (default `false`). Its `Observable` instance
  answers invocations as a queryable does (an output becomes a handle) and
  the two reports with their values, which take no handle and change
  nothing. Rust signals exhaustion through the refused query's error;
  here a refusal is `none` and `exhausted` gives the reason. Both reports
  are covered by the odometer's privacy proof, as the loss is.
- `OdometerQueryable.filter d_in budget` is Rust's continuation rule. Its
  state is the inner state and a live flag. While live, a query runs the
  inner step and keeps it if the new loss at `d_in` is allowed; otherwise
  it withholds the answer, keeps the old state and stops. A stopped filter
  refuses everything and reports itself exhausted. `filter_loss_allowed`: no reachable state reports a
  loss at `d_in` the budget does not allow, given the current one is
  allowed.
- An `Odometer` is Rust's `Odometer`: input descriptors and a function from
  the data to an `OdometerQueryable`. It has no map. Its `private'` states
  that the filtered release (`filteredProgram`) is private at
  `budget.toGuarantee`, for every valid budget and every pair of inputs
  close at `d_in`.
- `makePrivacyFilter o d_in budget` is `make_privacy_filter`: the
  odometer's function mapped through `filter`, with map `budget.toGuarantee`
  at every distance `d_in` covers, if the budget is valid. It is a
  measurement, so it can be the child of any compositor.
- **Loss at other distances.** A loss is reported at `d` only if every
  admitted child's map certifies `d`. Children built for one input
  distance certify nothing beyond it, so a filter over them reports no loss
  at a larger distance, rather than a loss scaled up.
- `makeFullyAdaptiveComposition` is `make_fully_adaptive_composition`. Its
  state is the compositor's ledger of admitted maps, never the children.
  Every child on the space is admitted. Its loss at `d` is defined only if
  every admitted map certifies `d`; it carries the pure-DP sum (rounded up)
  the approximate-zCDP loss (ρ summed, δ composed as `1 - Π (1 - δᵢ)`), and
  a Rényi curve: at each order, the children's ε summed and rounded up,
  with δ composed as for zCDP. A child's Rényi cost is read from its Rényi
  field, or from its zCDP field, after pure DP ε is promoted to zCDP
  ρ = ε²/2. A pure-DP bound ε also caps the cost at ε at every order, so a
  pure child costs `min(ε, ε²α/2)`.
  Its proof compares the filtered release with `fitComposition`, the
  concurrent compositor whose admission is the filter's test on the ledger,
  run under `withSummaryTurns` (`PureCore/HistoryTurns.lean`), a generic
  transformer that answers some turns, here loss queries and queries after
  the stop, from a summary of the public history. Running a refused child
  and withholding its answer has the same law as not running it, so the
  two views are equal (`fullyAdaptive_view`). `fitComposition` is private
  by `dpFilter` (as `toApproxAccountant`) for pure DP, by `zcdpFilter` for
  zCDP, and by the same scalar filter read at α (`toRenyiAccountant`) for
  Rényi DP.
- Both `makeAdaptiveComposition` and `fitComposition` are
  `composition_concurrent`: the compositor for any admission rule whose
  ledger maps onto an accountant state, with each admission a charge. Its
  privacy proof is written once.

**Privacy.** A measurement's proof is stated over everything an analyst can
observe of its release (`MeasurementProgram.world`, from the `Observable`
class):

- a plain value is read in full;
- a queryable answers its queries, and each output it returns becomes a new
  handle that the analyst can query.

The registry of handles exists only in this semantics.
`composition_refinement` proves that the observation of a compositor's
queryable is the concurrent composition of its children's observations, and
the accountant's closure theorem then gives the compositor's guarantee.
Approximate zCDP is concurrent here (through mixture witnesses), so unlike
Rust there is no sequentiality wrapper.

`tests/pure_core.lean` proves privacy of a pure-DP compositor of compositors
and of an approximate-zCDP one (δ > 0 at both levels). It also executes the
nested case: an outer compositor returns an inner compositor, which answers
two Laplace queries and refuses a third.

**Interaction.** `Measurement.interact m x analyst n`
(`PureCore/Interact.lean`) takes the analyst as a value, an `Analyst` from
the protocol definitions, and returns one `Random` of the whole transcript.
It mirrors `Protocol.run` clause for clause, with `Random.bind` in place of
`Law.bind`.

- `interact_law` states that its law is `m.world.view x analyst n`.
- `interact_private` gives the measurement's guarantee for the transcript.
- The analyst never holds a queryable, a `Random` or a state, so neither
  reuse nor replay is expressible.
- `Runtime.interact` draws it once from the system entropy source, with no
  cell and no `Box`. Because a history with large queries cannot leave `IO`,
  a `result` function reduces it first.

Known limits:

- An analyst that does its own `IO` between queries, such as a person typing,
  is not covered. Covering it needs a small query code with a pure decoder,
  or the handle runtime below.
- The horizon `n` is fixed up front, as in `Protocol.view`.
- Whoever runs the result on a tape of their choice is the curator, not the
  analyst. Honest entropy remains the one assumption.

**Runtime.** `OpenDP/PureRuntime.lean` is the boundary that the privacy
theorem assumes, like private fields in Rust. `Runtime.invoke m x` returns a
plain value or a `Handle`, never a `Queryable` or a `Random`.

- Host calls go to a `Host` (component name → `Int → IO Int`) passed to
  `invoke`. A host exception poisons the release like an entropy failure.
- One cell per release holds the root observation state. Each query runs
  `Observable.step` on that state, which is the transition `world` is built
  from. A child handle is its parent's port with `.inr (k, ·)` applied, not
  a separate cell.
- `invoke` owns the entropy source. When a sampler suspends, it is resumed
  on the unused bytes plus fresh ones (`Sampler.runBuffered`, sound by
  `BufferedRun.sound`), never restarted on a longer tape.
  `Runtime.Testing.invokeWith` takes a caller-chosen source, so like
  `Random.run` it can replay a release. It exists for tests.
- A step that fails leaves the cell poisoned. Every handle of that release
  then refuses, and the earlier state is not restored. A query that arrives
  while another is in progress throws `release busy` and leaves the cell
  unchanged.
- The root state and the ports can live in `Type 1`, but `IO.Ref` and `IO`
  results must be in `Type`. `Runtime.Box` is the one trusted primitive that
  bridges the two. It is an opaque size erasure implemented with
  `unsafeCast`, and no equation about it is stated. Per-queryable cells
  would need it too, because a compositor's query type is itself `Type 1`.
- Code that imports `PureCore` can still call `Measurement.invoke`,
  `Random.run` or `Queryable.eval` directly. The boundary is what the runtime
  hands out; nothing enforces it against such code.
- `scripts/check-pure-core.py` keeps refs, `unsafe` and `implemented_by` out
  of `PureCore/`. `tests/pure_runtime.lean` checks:
  - a draw equals the tape semantics, both through the production buffered
    driver and through a test driver at refill sizes 1, 2, 7 and 4096;
  - nested handles route through one cell and are refused once the budget is
    spent;
  - an entropy failure after a charge poisons every handle of the release;
  - a filter's loss starts at zero, rises with each admitted child, is
    unchanged by a refused one; after a refusal a child that would fit is
    refused, and earlier children still answer;
  - a refusal's reason: refused for a child off the space (the filter stays
    live), exhausted past the budget and after, poisoned after a failure;
  - a bare odometer is released and reports its loss.
- `tests/pure_depth.lean` holds the depth-indexed output family for a
  binding: `Deep (n+1)` is a compositor's queryable or a filter's odometer
  queryable, so a filter can be built at a level chosen at run time.
- A query that gets no answer returns `Except Refusal`: `refused` (the
  queryable declined this query), `exhausted` (an odometer queryable that
  refuses everything from now on) or `poisoned` (a step of the release
  failed). `privacyLoss` returns `.ok none` when no loss is certified.
- `OdometerHandle` is the runtime form of an `OdometerQueryable`: `invoke`,
  `privacyLoss` and `exhausted` all go through the root cell as
  `Observable.step`. A refused `invoke` asks `exhausted` in a second step
  to give the reason; a query from another thread in between can only
  exhaust the queryable, so it may report `exhausted` for a plain refusal.
  `Runtime.invokeOdometer o x` releases a bare odometer. It is unbounded,
  as in Rust; only `makePrivacyFilter` makes it a measurement.

**Not done:**

- An `(ε, δ)` filter charges only pure ε, so it also rejects children
  with δ > 0. Charging `(εᵢ, δᵢ)` (`concurrent_scalarDPFilter_of_charge`)
  would admit them.
- Eventually: implicit conversions in filters, and a rejected child that
  refuses without halting the filter. Deferred until the rewrite lands.
- Composition with accumulators: a composed Rényi curve is evaluated by
  reading every child's curve, O(n) in the number of children. Not an
  immediate priority.
- The existing library's float-valued noise mechanisms, once the design
  is settled.
- The foreign interface. The earlier C/Python pilot was removed.

This document is the built-in core. A companion builds on it and is not
needed to read it:

- [PURE_CORE_FOREIGN.md](PURE_CORE_FOREIGN.md): user-defined components.

**The core does not depend on it.** The foreign layer is an extension that can
fail or be redesigned without touching anything here.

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
   opaque primitives and cannot be discharged inside Lean. The theorems are
   permanently conditional and the trusted base does not shrink.
2. **Certification is a `Prop` flag.** `certified : Prop` with
   `sound : certified → …`, and `obligation` / `Premise` on `Measurement` and
   `Transformation`, mean that holding an object proves nothing. The flag is
   erased, so bindings cannot observe it.
3. **Theorems are per shape.** Pair, flat roster, two-level, recursive and
   mixed, each multiplied by startup, submit, reports and ownership, and
   again by accountant.
4. **The interactive contract does not compose.** `InteractiveMeasurement`
   promises `TranscriptPrivate`; concurrent composition needs
   `StrongMixture`.

The mathematical layer is sound and stays: privacy definitions, samplers,
mechanisms, transformations, accountants, and the adaptive and concurrent
composition results.

## Claims and their assumptions

| Claim | Remaining assumptions |
|---|---|
| Built-in measurement privacy | None beyond Lean's foundations |
| Native execution realizes the queryable transitions | Entropy, disjoint cells, atomicity, primitive realization |
| Python observations have the declared guarantee | Native realization, FFI and host fidelity |

`#print axioms` checks the first row only.

## Supported execution model

| Execution pattern | Guarantee |
|---|---|
| Serialized submissions to one handle, including aliases | Covered |
| Arbitrary logical interleaving of independent child handles | Covered by concurrent composition |
| Overlapping submissions to the same handle | Outside the verified observation model |

A busy or success reply to an overlapping submission can depend on how long
a private computation runs. It is a limit on the theorem's scope. Busy
rejection stays as a runtime safeguard.

## What is verified

| Verify | Do not verify |
|---|---|
| Privacy definitions against textbook forms, with a negative example each | Mutex frames, allocation freshness, native token identity |
| Sampler law equals the target distribution and is normalized | Short reads, refill chains, world tokens |
| Each constructor's map, including conservative float rounding | Transport of an outcome through C and Python |
| Each transformation's stability | Per-shape transcript theorems |
| Combinators, filters and odometers against the derived protocol | Timing and resource failures |
| Sampler run on iid bytes has its law (exists) | |
| FFI decode yields the checked object that runs | |
| Declared failures | |

**Nonvacuity.** Shared hypothesis structures are jointly inhabited in the
test suite, and each distinct public verification path has a closed example.

**Guardrails**, checked in CI for the new core:

- No `IO.RealWorld`, `Std.Mutex` or `EIO` in a theorem statement. The shared
  driver's sequencing equations live in the shell module, outside the core.
- No import of `OpenDP/Dynamic/` or of the foreign layer.
- No `Prop`-valued structure field that is not itself the proof.
- No theorem named for a composition shape or for one accountant where the
  interface statement applies.
- No function-typed field or constructor argument that holds foreign code.

## Plan

### Step 0. Extract mathematics from `Dynamic/` on demand

Some theorems in `OpenDP/Dynamic/` are mathematics, not runtime
correspondence. They move to the kept layer as the migrated case needs them.
Nothing is deleted until a phase passes. Starting list:

- `fixedDPStart_rosterLeaf`, `scalarDPFilterStart_rosterLeaf`,
  `fixedZCDPStart_rosterLeaf`, `scalarZCDPFilterStart_rosterLeaf`
  (`PackedBudgetLeaves.lean`); `fixedRDPStart_rosterLeaf`,
  `exactRDPFilterStart_rosterLeaf` (`PackedRDPLeaves.lean`);
  `rdpCap_rosterLeaf` (`RecursiveMixedRDP.lean`);
- the `*_asChild` and `*_contextualAsChild` selection theorems;
- the registry results for dynamically growing rosters.

### Phase A: built-ins (go/no-go)

One question: does the proof architecture work for built-ins. Phase A
mentions no resumable machine, suspension or component identifier.

Through Python, with the minimum ABI, one implementation of:

- a privacy filter with a built-in Laplace measurement;
- a nested filter with independently owned state, using the open catalogue
  (or the closed universe if the catalogue obligation fails);
- aliases, denial, admitted failure, subsequent success, and reporting at
  another permitted distance;
- the filter theorem against the accountant interface, for at least two
  accountants;
- no accounting mutex held during the private computation;
- privacy for arbitrary finite adaptive interactions, derived from the
  executable definitions.

Acceptance:

1. **Closed privacy theorem.** No external mathematical premises.
2. **Single implementation.** The exported path executes the verified
   definitions, and the superseded implementation is retired.
3. **No accidental independence assumptions.**
4. **Minimal state.** Accounting nodes hold no private machine state,
   registry or execution history beyond what their semantics require.

Record against the baseline: retained trusted base, new implementation and
proof size, and which modules the migrated case no longer imports.

### Phase B: foreign components

See [PURE_CORE_FOREIGN.md](PURE_CORE_FOREIGN.md). Its spike gates Phase B,
not Phase A.

## Scope of change

Estimates from reading definitions, not from a port. Line counts are `wc -l`
over `OpenDP.lean` and `OpenDP/**/*.lean`; theorem counts are lines matching
`^(private )?(theorem|lemma) `. Baseline at `c899ee5`, not rebuilt: 120,676
Lean lines; `OpenDP/Dynamic/` 28,947 lines and 1,003 theorems.

| Area | Lines | Expectation |
|---|---|---|
| Samplers, Measurements, Transformations | ~53k | Kept |
| Probability, Measures, Metrics, Domains, Numerics, PLD, Math, Accounting, Reporting | ~12k | Kept |
| Protocols, Adaptive, Concurrent, filter privacy | ~10k | Kept |
| Core | ~900 | Contract simplified |
| `Queryable.lean` | ~190 | Reservation driver kept; handles rebuilt on it |
| Dynamic | ~29k | Codecs, descriptors, FFI entry points and mathematics kept or moved; runtime correspondence retired as cases migrate |

Removing the effect parameters touches 4 Core files, 9 Dynamic files and
`Queryable.lean`, plus about 170 mechanical `Id Sampler` type applications.
The implementer may delete abstractions that become unnecessary. Deletion
follows a passing phase.

## Deferred

- Redesign of the guarantee representation.
- Overlapping submissions to one handle.
- Parent reports reflecting a child's realized expenditure; odometers as
  children.
- Any wholesale core rewrite beyond what the phases require.

## Open questions

- How much of `OpenDP/Dynamic/Core.lean` (5,016 lines) is codec and dispatch
  versus proof.
- Whether dynamically growing rosters are covered once the registry
  mathematics is moved out of `Dynamic/`.
- Performance of driving releases through `Sampler` for large outputs.
