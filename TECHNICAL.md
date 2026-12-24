# Technical notes

Implementation notes for the [OpenDP Lean research prototype](README.md).
These describe experimental interfaces and assumptions, not supported APIs or
production privacy guarantees.

## Build and verification

Install elan, Python 3 and Rust (for the Rust integration tests). On Linux,
run:

```sh
lake build OpenDP
bash scripts/build-native.sh
```

The pinned Lean toolchain and Lake dependencies provide the compiler and
proof library. Linux CI also checks mechanism and numerical proofs,
generates the C, ctypes and Rust ABI declarations from Lean exports,
builds the shared library, and runs native, Python, Rust and R integration
tests. ABI introspection checks transitive axioms against the permitted
Lean foundations (propext, Classical.choice and Quot.sound). The C compiler
checks the exported signatures against emitted definitions.

The Python package can be used by setting `PYTHONPATH=python`; the adapters
load generated declarations from `build/` on import and initialize the
native library lazily. Set `OPENDP_LEAN_LIBRARY` before importing to select
another built library and its accompanying generated bindings. Optional sampler benchmarks are available through
`lake exe noiseBench`.

## Mathematical framework

- Domains and metrics are independent descriptors with associated carrier
  and distance types. MetricSpace defines their compatibility and closeness
  relation. The native domain registry supplies the same decidable
  membership predicate to the executable boundary and language adapters.
- Transformation contains a deterministic computation and stability map;
  Measurement contains a release computation and privacy map. The verified
  variants establish domain preservation and stability, or normalization
  and privacy, respectively.
- Verified and explicitly trusted computations use the same executable
  representations and checked combinators. Composition checks actual
  descriptors, not just carrier types.
- All measurements use MultiDP. Directional guarantees may carry direct
  approximate-DP, analytical profile, Rényi, zCDP and GDP representations.
  Reporting and budget checks use certified numerical bounds where
  available. Unsupported representations do not supply a certificate.
  Stateful accounting retains public accounting state, including order
  grids and, where configured in Lean, PLDs.

The sampler law describes ideal independent uniform bytes. Verified sampler
constructors establish normalization and their release laws. Native lowering
uses buffered entropy acquisition, with a finite-refill correspondence
between the execution and the mathematical sampler. Foreign effects are
outside the replayable sampler; completed releases commit their unused
entropy cursor before subsequent computation.

## Native interfaces

Routine public `make_*` and `then_*` constructors for Python, Rust and R
are generated together from `ffi/generate_constructors.py`. The generator
checks their declared semantic argument conversions against the Lean-exported
ABI. Native carrier and metric tags come from Lean, not language-specific
number tables. Complex combinators and language-specific conversion and
ownership remain handwritten.

The Python and Rust adapters expose typed scalar, vector and map domains,
metrics, identity transformations, additive noise, randomized response,
noisy selection and checked computation composition. Python additionally
exposes MultiDP reporting and budgets, foreign constructors, adaptive composition, privacy filters and odometers. The available operations and carrier/metric
combinations are determined by native constructors. Python and Rust do not
yet expose every Lean operation.

Intentional differences from Rust OpenDP include the unified MultiDP
privacy map, separate integer and floating-point domains, and continuous
noise sampling for floating-point releases. Mechanisms use exact internal
arithmetic and certified release rounding where required. Machine-width
interchange is distinct from the internal mathematical types.

`make_laplace(domain, metric, scale)` and `make_gaussian(domain, metric,
scale)` accept scalar domains with absolute distance and vector domains
with L1 or L2 distance, respectively. Both also have `then_` constructors.
The input carrier and sensitivity dtype are independent: the bindings
support signed and unsigned 8-, 16-, 32- and 64-bit integers and binary32
and binary64 floats. Integer releases saturate to the carrier range;
floating releases use continuous noise with certified rounding instead
of a caller-selected lattice granularity `k`. The privacy map returns
MultiDP guarantees rather than requiring an output measure argument.

Canonical scalar noise is available as `make_canonical_noise` and
`then_canonical_noise` for floating-point domains with absolute distance.
The finite nonnegative sensitivity `d_in` and a privacy guarantee specify
the desired tradeoff. The guarantee is sampled on a finite epsilon grid;
the resulting measurement reports its own certified profile, not the
original RDP, zCDP or GDP certificates. Always account using that map.
The directed affine quantile evaluator and rounded sampler are proved
against the exact reference distribution.

Thresholded noise is available as `make_laplace_threshold` and
`make_gaussian_threshold` (and their `then_` forms). Use a map domain
with integer keys and integer or floating-point values, and the joint
`l01inf_distance` or `l02inf_distance`, respectively. Gaussian also
supports `l01inf_distance`, with an exact majorization bound on
squared L2 sensitivity. The radius is
`(l0, lp, linf)`. Thresholds are exact integers for integer values or
finite numbers in the value's floating-point format. The mechanism
retains the strict upper tail for nonnegative thresholds and the strict
lower tail for negative thresholds. Explicit zero values are equivalent
to absent keys. Integer thresholding precedes saturation; continuous
thresholding uses the canonical rounded release. NaN-enabled float
domains are incompatible; shared infinities remain fixed.

The privacy map returns approximate DP for Laplace and approximate zCDP
for Gaussian. Finite, supported sensitivity bounds calibrate the
shared-support privacy cost and the probability of retaining an
exclusive key. Both integer mechanisms use the same majorization-based
exclusive-support calculation. Gaussian tail accounting uses a conservative
certified envelope rather than exact numerical summation of the Gaussian tail.
A zero scale gives a deterministic thresholded release and certifies
privacy only for distances forcing equality of the zero-padded values.

The generated ABI supplies typed opaque handles; C implements initialization,
ownership transfer and bulk interchange. The native implementation is
authoritative for descriptor compatibility, membership, stability and
privacy accounting. Language adapters handle public constructor syntax,
value interchange and release decoding.

### Moment tables

Moment statistics are released only through models (see "Models" below).
A model's input is a moment table: bounded numeric fields, key columns
(equality or index roles), public invariants per grouping, and contribution
bounds as (grouping, L0, L∞) pairs in the input distance. `OpenDP.lean`
re-exports the dynamic implementation; `OpenDP/Dynamic/MomentTable.lean`
holds the table interchange and `OpenDP/Dynamic/MomentModel.lean` the model
surface. The exported names and signatures do not depend on the
implementation module.

### Models

A model is a mapping of names to formulas over named columns of one moment
table (`MOMENT_MODEL_DESIGN.md`). Parsing, planning, compiling, fitting and
prediction run in Lean (`OpenDP/Dynamic/MomentModel.lean`); hosts pack rows,
send a JSON specification, calibrate the Gaussian scale and display states.

```python
import opendp.prelude as dp

model = dp.Model({"wage": "y ~ x + lag(x, 1) + iv(d, z) + (1 | site)"},
                 columns={"x": 1, "d": 3, "z": 1, "y": 16},
                 keys={"id": "equality", "site": "equality", "t": "index"},
                 max_rows=48, series=(["id"], "t"), penalty={"lasso": 0.05})
fit = model.fit(rows, bounds=[{"by": ["id"], "num_groups": 1, "exclusive": True}],
                privacy_loss=("zCDP", 0.5))
fit["wage"].coefficients
fit.refit({"wage": "y ~ x + (1 | site)"})     # same draw, no privacy cost
fit.predict("wage", public_rows)               # lags from earlier public rows
fit.release.read("wage", "x", "y")             # a released product and its noise variance
```

The grammar covers fixed terms and interactions, `factor(c)` with public
levels (R-style coding: full coding where a factor's margin is absent),
`lag(x, k)` on a declared series, `iv(endogenous, instruments)` (lagged
columns allowed), `offset(o)`, random blocks `(1 + x | id)` (crossed and
nested keys), `absorb(k)` (within) and `between(k)`. Equation options are
`weight`, `penalty` (`ridge`, `lasso`, `elastic_net`, a `matrix`), `rows`
(raw rows instead of complete windows), `residual_lag`, `response_gram`,
`priority`, `levels`, `estimator` (`scaler`, `pca`), `variances` (noise
covariance of the coefficients) and `clip` (a design clip, reported in raw
units).

Contribution bounds are the input distance: a list of (grouping, L0, L∞)
pairs (`by`, `num_groups`, `per_group`, optionally `exclusive`), as in OpenDP
Polars. Public facts about groupings (key ranges, group lengths, maximum group
length) are table invariants and are checked by membership.

Native exports: `compile_model` (specification → the checked plan, a
transformation from the table to the released vector), `model_error`,
`make_model_measurement` (one Gaussian on the plan; every fit is
postprocessing, `makeFitMeasurement_privacy`), `fit_release` (states of the
model or of another model on the same draw), `read_release`, `predict` and
`make_model_inference`. The R package exposes the same calls (`dp_model`,
`model_fit`, `release_fit`, `release_read`, `fit_refit`, `fit_predict`,
`fit_contrast`).

`LinearRegression`, `Ridge`, `StandardScaler` and `PCA` (also under
`dp.sklearn`) are thin wrappers that build a model on columns `x0, x1, …`
(and `y`).

#### Models in a Context

A `Context` built on a model's table space fits there. `Context.sklearn`
accepts a `Model` (the release is a `Fit`) or a wrapper (the release is a
fitted clone; the prototype stays unfitted, and parameters are captured when
the query is built). Each release spends one allocation; resolution spends
none.

```python
model = dp.Model({"m": "y ~ x1 * x2"}, columns={"x1": 3, "x2": 2, "y": 7}, max_rows=100)
context = dp.Context.compositor(model.pack(rows), model.privacy_unit([{"per_group": 1}]),
                                dp.loss_of(rho=1.), domain=model.space, split_evenly_over=2)
fit = context.query().sklearn(model).release()

estimator = dp.LinearRegression()
table = estimator.model(2, bound=3., y_bound=7., max_rows=100)
context = dp.Context.compositor(table.pack(xy_rows), table.privacy_unit([{"per_group": 1}]),
                                dp.loss_of(rho=1.), domain=table.space, split_evenly_over=2)
fitted = context.query().sklearn(estimator).release()
predictions = context.query().sklearn(fitted, method="predict")   # a private rowwise stage
```

The rowwise prediction (`Fit.inference(equation)`, `make_model_inference`)
is a verified transformation from the table to a table: the table's rows,
mapped as the model maps them (factor indicators, clipped designs), with the
prediction appended as a last field clipped to the public bound
`|a| + Σ|b|·Π radius`. Keys and invariants carry over, so its map is the
identity on contribution bounds, and a further model can fit on its output
(`Model(..., space=...)`). An equation with lags is refused, since a rowwise
stage sees one row. Results must pass through a protected measurement before
release.

### Precision for complete scalar second moments

The bounded-row view and fit planners can share a joint certificate when
the whole deduplicated workload contains each sum, square and distinct
pair product for at least three signed scalar fields with bounds
$[-1,1]$. Variable-size workloads also need one unit mass coordinate.
Fixed-size workloads use the public count. The planner checks unit
coefficients, field bounds and all monomial identities after normal
sharing, including squares from separate compact scalar Grams. The
physical order follows field indices. Consumer order, repeated reads
and fit summary layouts follow the original requests. Incomplete or
incompatible workloads, explicit precision allocations, weighted and
interacted designs, and grouped or temporal programs retain their
ordinary plans.

Write $q$ for the number of scalar fields, including the responses.
Under replacement, the sums and distinct products keep unit scale
and the squares share a binary64 scale $s$. Lean checks $s^2 \le
(q+3)/2-\epsilon/q$, with $\epsilon=1$ for even $q$ and $0$ for odd
$q$. The squared diameter is $(q+1)^2-\epsilon$, attained by
balanced sign flips between corners. The proof expands the distance
between the distinct pairs of $(1,z)$ and bounds the contributions of
the deficits $1-z_i^2$. For even $q$, a nearest-sign bound supplies
the parity correction when the total deficit is below one. The
program also certifies the squared row radius $q(q+1)/2+qs^2$.

Under add/remove, the squared row radius remains $(q+1)(q+2)/2$.
The slack in the original energy bounds the joint deficits and the
differences between them. With $M$ the mass, $T=\sum_i S_i$ the sum
of squares and $L=T-qM$, the same positions store
$M'=M-q\alpha L$ and $S_i'=S_i+\alpha L+\beta(qS_i-T)$.
The sums and distinct products are unchanged. The total $M+T$ stays
fixed, the mass contrast $L$ scales by $A=1+q(q+1)\alpha$, and
the square contrasts scale by $B=1+q\beta$. Lean checks the actual
dyadics against $A^2 \le 1+(q+1)(q+3)/2$ and $B^2 \le q+5/2$
and certifies a conservative squared replacement bound of four times
the squared row radius.

The fixed-size inverse divides each square by the exact rational
value of $s$. The variable-size inverse uses parameters
$-\alpha/A$ and $-\beta/B$. Lean checks each inverse row against
the physical polynomials and shares those reads across the generic and
fit paths. Sparse decoding accumulates rational products and rounds
once to binary64. Retained covariance, adjoints, and projected refits
use the inverse for the original physical release.

The evaluator checks that each assembled coefficient is exactly
representable. The stability map includes the certified error from
intermediate products and sums and balanced reduction up to the public
row cap. It keeps its error allowance at distance zero. The decoder
certifies the final binary64 conversion separately. The planner keeps
the original program if a certificate fails, a fixed-size candidate
fails to improve the one-replacement map, or the additional arithmetic
raises the one-addition map by more than 0.1 percent.

### R adapter (experimental)

With R and its development headers installed, run `bash scripts/build-r.sh`
after the native build. This stages and installs a conventional R package
under `build/r-library`, with the native library and its runtime bundled.
The package is named `opendplean` to distinguish it from the existing OpenDP R package.
Use `library(opendplean, lib.loc = "build/r-library")` from the repository root.

```r
d <- int_domain("i32", bounds = c(-10, 10))
s <- make_space(d, absolute_distance())
m <- chain(make_identity(s), then_laplace(scale = 2))
check(m, 1, privacy_budget(approx_dp = c(1, 0)))
invoke(m, 4)
# The existing OpenDP R callable convention is also available:
m(arg = 4)
then_noise <- to_then(make_laplace)
s |> then_noise(scale = 2)
```

R exposes native domains, metrics, spaces, transformations, measurements,
composition, postprocessing, privacy reports and adaptive accounting. Exact
64-bit integers outside the safe R numeric range use decimal strings;
integer vectors containing such values are returned as character vectors.
Map values are lists of key/value pairs, and noisy selection returns native
zero-based indices. Missing values (NA) and classed numeric vectors (including factors and
bit64 integer64) are rejected; NaN is separate.
Public parameter calibration is available through `binary_search`,
`binary_search_param`, and `binary_search_chain`. These functions search
public monotonic predicates and do not execute private computations.
The adapter is single-threaded and must not be unloaded or mixed with a
separately initialized binding in the same process. Foreign R callbacks
require the same feature opt-ins and mathematical contracts as Python. Callback errors produce native failures. Native closures retain their R
callbacks until the last native owner is released. Avoid explicit cross-language
reference cycles (for example, a callback capturing its own measurement). R callbacks must run on
the interpreter thread.

## Extrinsic computations

The Python and R feature flags are independent, disabled by default, and checked
at construction time only:

- `honest-but-curious` permits user-asserted computation contracts and
  standalone privacy bounds and curves.
- `unproven` permits library-maintained computations whose contracts are
  not yet formally verified.

Disabling a feature does not revoke an existing computation. Neither flag
changes a Lean theorem or proves the asserted contract.

Foreign transformations must be deterministic, preserve the output domain
and satisfy the asserted stability map. Foreign measurements must use
independent randomness and satisfy the asserted privacy map. Maps and
privacy curves must be pure, conservative and thread-safe; failures must
not depend on private data. Curves must describe the same pair of laws.
Foreign callbacks can fail without supplying a certificate. Their native
closures retain the foreign context; callbacks borrow their input and
return an owned result or failure. Avoid reference cycles that retain the
callback through its own captured objects, and callbacks during interpreter
shutdown.

Host-language postprocessing is separate: it runs only after a private
release and must depend solely on that release and public state. It does
not grant access to the original private input.

## Privacy reporting boundary

The native reporting soundness theorems in `OpenDP/Dynamic/Reporting.lean`
connect successful acceptance to the requested approximate-DP, zCDP or
fixed-order Rényi proposition in both directions. Numerical reports bound
delta and epsilon above, and tradeoff below, for the selected direction.
Probability and log-probability queries have distinct contracts; a zero
probability is handled through the pure-DP endpoint. The report proofs
transport the certificate through Lean's logical binary64 encoding.
Accountant updates and snapshots preserve the independent-composition
guarantee on the retained order grid.

These statements are conditional on the input guarantee holding for the
pair of laws in question. In particular, foreign callbacks must supply
valid certificates whenever they succeed. Validation of callback shapes
and ranges is not a proof of their privacy claims. Host-language conversions,
compiled execution and callback behavior remain outside the Lean proofs.

## Trusted execution boundary

[EXECUTION_DEFINITIONS.md](EXECUTION_DEFINITIONS.md) indexes the small execution
specifications, checked correspondence results and external runtime contracts.
It complements the mathematical review in
[PRIVACY_DEFINITIONS.md](PRIVACY_DEFINITIONS.md); the coverage details below
are not a list of additional trusted mechanisms.

Mathematical privacy theorems apply to the stated domain, metric, and ideal
release law. Native execution additionally trusts the Lean kernel and
foundations, compiler, runtime, C shim, foreign-language adapters, and OS
entropy. Invalid input rejection is not a private operation on a larger
domain. Foreign execution adds the caller's asserted contracts to the
trusted boundary.

For certified native transformations, `Packed.native_stability` relates the
actual tagged invocation and stability map to domain preservation and the
stated metric bound. `Packed.native_check` also covers an accepted public
output-distance bound. These apply to arbitrarily chained transformations.

The private `Packed` and `PackedMeasurement` constructors carry erased
certification claims and proofs. A transformation witness is a lowering of
verified typed evaluation and accounting; a one-shot measurement witness
relates the native descriptors, map, and `Release.Refines` to a normalized
verified sampler with a privacy proof. Verified leaves enter through typed
packing. Checked chaining and preprocessing, independent pairing, flat
composition, Poisson subsampling, and candidate selection preserve the
claim for certified children, including nested heterogeneous releases.
Lean-defined deterministic postprocessing preserves it as well. No
mathematical witness or certification flag is retained in a native handle.
The exported noise and selection leaves in `OpenDP/Dynamic/Noise.lean` and
moment and calendar transformations in `OpenDP.lean` all use typed packing;
`ffiSpaceIdentity` certifies identity on built-in spaces. Higher-order FFI
constructors use the same native combinators as their preservation proofs.

Host descriptor identity does not prove typed descriptor equality, and
foreign execution and host callback postprocessing are not certified by
this invariant. A composite with such an operand does not acquire the
claim. Interactive measurements and odometers are a separate boundary:
allocating a handle is not the private result, and their guarantees concern
protocol transcripts and accounting, not a one-shot sampler law.

[`Reads` and `Opens`](OpenDP/Samplers/Entropy.lean) state the external
entropy contract: a fresh handle starts at offset zero in an ideal stream;
each positive read returns the next nonempty slice, no longer than requested,
and advances by exactly its length. The ideal stream is the product of
uniform byte distributions. This is a model of `/dev/urandom`, not a claim
of information-theoretic independence for the OS's cryptographic generator.

`Sampler.runBuffered_follows` proves that the actual native IO loop completes
on each successful trace of that stream. It accounts for short reads,
compaction and read-ahead: the returned cursor contains exactly the bytes
between the sampler's stopping position and the physical read head.
`Release.Refines` composes this property across releases sharing a cursor;
its separate `support` field retains the unconditional successful-run
correspondence. Pairing, flat traversal, Poisson subsampling and candidate
selection use this same execution certificate. The unused **logical** suffix
has independent uniform finite prefixes jointly with the completed output
(`trace_suffix`); the buffered bytes or physical read position need not be
unconditionally independent. Separate fresh sessions in an interactive
transcript require fresh ideal entropy relative to the prior history.

[`runRelease_law` and `ffiMeasureInvoke_law`](OpenDP/Dynamic/EntropyLaw.lean)
identify the unconditional output law of a normalized, certified release in
that model and prove almost-sure completion. `PackedMeasurement.native_privacy`
connects the exact guarantee returned by `ffiMeasureMap` to the actual
result laws for valid neighboring inputs. Those laws are normalized, so
existing numerical reporting theorems apply to the returned guarantee;
`native_acceptedApproxDP` connects the exported approximate-DP check directly.
Import `OpenDP.Dynamic.EntropyLaw` to use these theorems; the product
measure formalization is not linked into the native library.
There is no bound on time or entropy usage, and these theorems do not model
allocation failure, interruptions, failing OS reads, timing or other resource
channels. They do not condition actual executions on success.

A release can be representable in Lean but not in a host carrier: in
particular, unbounded natural outputs can exceed the 64-bit interchange
range. A deterministic conversion error of an already private release is
postprocessing (including when it occurs before returning to the host).
This argument does not cover converting an intermediate private value before
the verified release, or an error depending on more than the release and
public state. Foreign functions must satisfy their asserted contracts,
including any private failure behavior.

The host input domain is additionally restricted by lossless ingress:
Python's mathematical `Nat` descriptor, for example, accepts only values
encodable in the 64-bit native input ABI in its host membership test.
Rejecting a larger mathematical natural before noise addition is not
postprocessing. The typed Lean law does not certify the observable input
rejection across that representability boundary.

Private candidate selection is different from final-release decoding.
Invalid score conversions, shapes, NaN scores and ordinary deferred
postprocessing errors are treated as rejected candidates, rather than
conditioning the law on successful conversion. This is deterministic
postprocessing of a completed child release. The guarantee requires
independent normalized child releases and no other observable private
failure behavior. A data-independent marginal failure probability alone
does not establish this contract. Entropy IO, runtime resource failures,
foreign child errors and timing are outside the ideal tape law.

Native callers must initialize once before concurrent use and attach and
detach foreign threads. Returned handles are owned; input handles are
borrowed. Retain an independent reference before sharing ownership, and
keep arguments alive until invocation completes. The shim marks reachable
objects multithreaded before publication. This assumes valid pointers,
lengths and handle kinds, and immutable or properly synchronized objects.
The library is not a sandbox for malicious native callers. Runtime unloading
and reinitialization are unsupported.

### Serial interactive transcript refinement

`OpenDP.Dynamic.SerialTranscript` relates the actual submit kernel of an
odometer-backed handle to `budgetProtocol`. The supported interface
serializes calls through all aliases of that handle and accepts checked,
certified one-shot requests with repeatable public maps. For an admitted
call it requires a fresh ideal entropy session conditional on the prior
history and hidden state, and no intervening writes to the parent slot.
`SerialMutex` states the external snapshot and atomic transition contract;
it does not assume admission outcomes or probabilities. `serial_submit_law`
proves the joint law of the returned value and finalized slot. Public cap
denial returns without a release or a charge; admitted release errors
still finalize the committed generation, but are not covered by the privacy law.

`SerialOdometerRuntime.view_eq` composes these steps for arbitrary analysts
and finite horizons on this interface. The scalar-cap and finite-grid
corollaries use the existing approximate DP, zCDP and Rényi proofs.
`prefix_badLedger` shows that a reachable logical prefix reconstructs the
ledger of its accepted maps. `serial_report` reads exactly this kind of
ledger at a single snapshot; the transcript theorem itself contains
submissions and denials, not report requests. An uncapped odometer still
reports realized accounting, not a fixed transcript guarantee.

`OpenDP.Dynamic.FixedTranscript` covers the separate fixed-budget handle.
The initialization equation follows the exported measurement invocation
into the newly allocated slot. `FixedBudgetRuntime.view_eq` relates
serialized submissions of certified one-shot computations to the
fixed-slot protocol: denial preserves the current slot, admission
consumes the current slot, and unused budget does not carry forward.
The DP, zCDP, and fixed-order Rényi corollaries use the corresponding
published cap. The handle intentionally keeps no realized report ledger.

`OpenDP.Dynamic.ChildRefinement` proves a local nested spawn step: an
admitted filter initialization on the same space charges the parent,
creates a child on the stored input, and installs the child at the next
logical registry index. Both cells satisfy their state relation in the
returned world, after the actual parent finalizer. The same spawn proof
covers a fixed-budget child, with no child report ledger. The contract supplies
allocation initialization, freshness of the live identity, and the frame
for that finalizer on the new cell; different names alone do not imply
that frame. A successful source opening is required, but initialization
consumes no bytes. `resolve_boundFilter` connects an aligned live name to
the child's actual FFI submit and captured cell. The raw odometer FFI
initializer likewise identifies its actual fresh cell.

`OpenDP.Dynamic.RegistryGrowth` threads an entire heterogeneous live
registry through the exported start call. Denial leaves it unchanged;
success leaves the charged parent, old siblings, and freshly bound child
live together after finalization. With a point-mass child initializer,
`ffi_start_step` matches the existing concurrent dispatcher's joint
state-and-index kernel at that boundary. For a live route,
`LiveRegistry.routed_protocol_step` lifts a proved child submission kernel
to the dispatcher's list update while framing other cells and any
ancestors. `RegistryModes` instantiates that child-kernel premise with
both actual serial filter and fixed-budget submissions, over a shared
checked request catalogue at the same input space and radius. A ghost drop
clears a binding without renumbering other members or changing their
logical states; it does not verify physical freeing or stale pointers.

`SerialRegistryRuntime.view_eq` proves finite adaptive view equality for
starts and one-shot submissions in a growing registry: an analyst can
choose which filter or fixed-budget child to start based on all earlier
answers. The root is odometer-backed; an out-of-range logical index is
rejected by the client without making a native call. The execution
contract supplies the checked root boundary, primitive ownership and
allocation frames, fresh conditional entropy sessions, and compatibility
of each supported return world with the next boundary. Each experiment
retains the actual constructed bindings, and its nonzero outcomes have
return-world witnesses. The result transfers a verified transcript bound
and preserves any existing common good-protocol witness. It does not
cover physical frees, arbitrary report scheduling, or visible scheduler
behavior. `RegistryReplay` additionally
checks the root generation, ledger, and registry length at every
positive-weight prefix. For a covered root report at such a boundary,
the exported result is replay of the accepted start maps, independent of
child submissions. The analyst may use deterministic annotations of
these root reports without increasing the verified transcript bound.

`TwoLevelRegistryRuntime.view_eq` extends finite adaptive refinement to
starts through descendant filters. The odometer-backed root starts
filters; each of these may start filter or fixed-budget grandchildren.
The analyst can interleave those starts with certified one-shot queries
to the grandchildren. `RegistryNesting` reuses the shared dispatcher,
updates only the selected subtree, and observes the actual ancestor and
sibling cells across the descendant's reservation, allocation, and
finalization. The checked binding holds on every positive-weight prefix,
and the theorem transfers verified privacy and common good-protocol
witnesses. This specialization uses two levels.

`RecursiveRegistryRuntime.view_eq` extends the result to any finite
number of configured serial layers using `RecursiveBranch.node`. A
branch starts its checked child closure and routes through the existing
concurrent dispatcher. Certified one-shot filter and fixed-budget
leaves retain their own distinct accounting. Within each layer the
children share a public request/answer interface. Each descent frames
all ancestors and off-path branches in the actual return world; there is
no mutex over a subtree and no second executable dispatcher.
`prefix_aligned` verifies checked input bindings and distinct scoped live
names throughout every reachable tree. The finite adaptive theorem
preserves any verified common good-protocol witness, under the stated
ownership, initialization, framing, and conditional entropy contracts.
`RecursiveRegistryReplay` also checks root generation, registry length,
and ledger replay across all nested operations. Covered root snapshots
return that replay, so an analyst may adapt to deterministic root-report
annotations when choosing later starts or queries. `DescendantReports`
uses the verified dispatcher’s local-history replay to do the same for
covered reports at any configured branch root addressed by a path of
logical indices. A snapshot uses the exact selected handle and explicit
frames for the ancestor cells and every other live subtree. The report
catalogue uses `FilterLeafReports` for covered reports on one-shot filter
leaves. It derives the accepted-query ledger from the finalized raw slot
law rather than the projected budget. Fixed-budget leaves have no report
ledger. `ReportTranscript` preserves the same common good protocol under
these annotations for approximate DP, zCDP, and the advertised fixed
Rényi table. `ReportTurns` also allows standalone reports, including
repeated reads and reads before the first submission. A finite analyst
may choose the path and distance after any visible reply. Each report
counts toward the mixed horizon, but consumes no private step. The
mixed transcript is a deterministic rendering of the underlying view,
with the full report order and the analyst's stop decision retained.
At supported prefixes, a checked report plan and a read frame connect
the public reply to the native snapshot and preserve the tree. Missing
or uncovered requests take no native action in this model. This does
not cover physical frees, overlapping calls, raw invalid requests, or
observable scheduler behavior.

`RegistryRetirement` proves the client-side half of retirement. Losing
an addressable binding does not delete or refund its logical slot.
Given a public roster aligned with the ghost registry, a request to a
retired slot is rewritten to the first out-of-range index and denied
without calling the FFI. Surviving names keep their original routes.
The analyst's log keeps the original request, and the rewrite preserves
verified transcript bounds (and strong witnesses with a core closed under
deterministic postprocessing). `ReferenceBoundaries` adds a joint
flat-registry theorem under the external ABI contract: retain leaves one
live binding, releasing a nonfinal alias keeps its route, and releasing
the last client token vacates that binding without changing the logical
state. Surviving cells are framed in the return world. It distinguishes
client ownership from native reclamation and does not prove Lean's C
reference counting. `RegistryAvailability` lifts this boundary to a
registry level with subtrees. Dropping the final token masks that root's
binding without changing its projected slot or removing its descendants.
Recursive call and report plans use that masked observation. They can
route through retired ancestors without reading their mutexes, but an
actual start, one-shot submission, or snapshot requires a live token for
its final target. A retired ancestor's slot is frozen even when a
retained descendant starts a new child. `RecursiveOwnership` lifts an
actual modeled retain or release at a scoped path through every
ancestor. The event retains its exact target name and return world,
updates only that path's token count, and preserves the dispatcher
projection and all still-owned cells. `OwnershipTranscript` iterates
these operations and checked native submissions in one adaptive view.
Each retain or release is a standalone public turn, with no queryable
call or budget change. A vacant path yields a client-side no-op instead
of accessing a stale pointer. Stateful queries use a public routing
policy (for example, rewriting unavailable targets to out-of-range
indices). At positive-weight prefixes the count replay is exact for a
catalogue whose public admission decoder matches its checked query
returns. `AdmissionReplay` constructs that decoder for the configured
recursive catalogue: a start records one token at its fresh scoped
path, a one-shot leaf records none, and a routed receipt is decoded
against the selected child's public local history. The same finite
transcript bounds and common good witnesses
transfer to this view. `OwnershipReports` also admits standalone report
turns in the same schedule. It replays each ledger from the effective
stateful requests and checks the replayed token count before reading a
descendant. A covered report can read a retained descendant through a
retired ancestor without touching that ancestor. Missing or retired
paths take no native report action. The original root is pinned. The
results rely on the serial ABI ownership and framing contracts and do
not certify reclamation, timing, raw stale calls, or arbitrary foreign
ownership.

At the logical concurrency boundary, a `StateRefinement` matches joint
next-state and answer kernels, not just response marginals.
`concurrentProtocol_refinement` closes these refinements under the shared
append-and-route dispatcher, including root ledger erasure and arbitrary
finite interleavings of child requests. Its result is again a local
refinement and can be nested. `StateRefinement.strongMixture` transports
the accountant's single good protocol for all analysts and horizons.
`LiveRegistry` observes heterogeneous cells together in one return world.
`routedMutexSubmissionStepLaw` lifts a real call's joint law to that
observation: it updates the addressed cell and leaves all others fixed
under an explicit untouched-cell frame. `report_after_prefix` proves the
actual ledger snapshot at a reachable serial boundary returns the replayed
public report, and frames other cells. `FilterRosterRuntime.view_eq` lifts
routed one-shot submissions across an already-live roster of filters to
finite adaptive views. Its conditional experiments are indexed by the
whole prior physical request and answer history, including calls to
siblings. A certified transcript guarantee for the selected-member
budget protocol transfers to those views. `FilterRosterCaps` proves
concrete bounds for approximate DP and zCDP scalar filters with a common
slack cap: additive caps sum and declared good weights multiply. It uses
the existing remaining-budget theorems and the native mass-accountant
projection. It does not infer a fixed cap from an uncertified admission
rule or supply a strong concurrent-mixture witness from a per-view bound.
`FilterRosterReports` reconstructs each member's ledger from the complete
roster prefix and connects a covered report to the exported snapshot
operation. An analyst may adapt to deterministic report annotations at
those call boundaries without changing the transcript cap. This
roster-specific proof assumes already-live filters; the recursive report
results above handle dynamically created children.

Native budget queryables share accounting state across copies, reserve
the charge before release, and do not refund it on execution failure.
The reservation driver also runs in Lean's pure state-and-exception monad.
Native operational equations identify the actual snapshot, commit and
finalizer callbacks. Given the slot at each mutex operation's linearization
point, those callbacks extend `ReservationTrace`. Generation-checked
finalizers cannot change the budget or unlock a later reservation. Public
admission is evaluated outside the mutex, and stale snapshots cannot commit.
An odometer report uses one read-only ledger snapshot, which may include an
in-flight or failed release. Given routing and ledger agreement, that snapshot
refines capped replay of the admitted operations and gives the report of their
public maps. Reports can reevaluate those maps at the requested radius.
Refinement to a fixed public replay policy assumes repeatable public maps
and curves; the ABI cannot enforce that contract for foreign callbacks.
Lean's submission and constructor equations route a checked built-in filter
submission to its parent's stored input and identify the allocation captured
by the returned child's reserve and report closures. The exported operations
use the closure from the supplied value. The C retain operation returns the
same handle with an extra reference; it does not construct another queryable.
The runtime must initialize distinct live allocations, synchronize their
updates, and preserve ownership and identity through the ABI. The logical
handle model uses live allocation identities, not numerical pointer values
across frees and reuse. The concurrent composition proofs for nonzero slack
require one common good protocol for the ordered neighboring pair, with
pointwise domination of its transcript laws for every analyst and finite
horizon. For Rényi accounting the good protocol must satisfy
all orders in the selected table simultaneously. An ordinary positive-slack
transcript bound alone is not this premise. Verified leaves and typed
concurrent filters supply witnesses; fixed Rényi slots use the same witness
selection as the grid filter, rather than the reporting predicate. The typed
preprocessing and zCDP-to-Rényi results preserve the appropriate witness.
Exact certificates use the original protocol as the good protocol. Foreign
interactive measurements assert ordinary transcript privacy, so their
native maps retain only zero-slack DP, zCDP and RDP certificates.
Profile and GDP fields remain available for reporting, not admission.
Positive-slack foreign interactive certificates are not used for native
accounting; this restriction also applies after pairing or preprocessing.
Foreign one-shot measurements retain their approximate certificates.

The protocol's privacy
guarantees concern logical interaction, not timing or overlapping calls
on the same handle: a busy response may reveal completion timing. Private failures must themselves satisfy the child's
transcript contract; retaining a charge does not establish privacy of an
arbitrary error. Postprocessing exceptions occur after release. The mutable
Python accountant rejects overlapping updates and returns completed snapshots.

Linux is the routine verification target. Production side-channel
hardening, broader language/platform support (including Windows),
and full OpenDP API parity are outside the current guarantees of the prototype.
