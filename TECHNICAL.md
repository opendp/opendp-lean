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

### Grouped and calendar moment support

`grouped_moments_domain(..., shared_inner=True, time_key=i, slots=s)`
adds a public time axis to the existing key vector on each row. Each
outer record is one protected person. Key `i` must be present in every
row and in `[0,s)`; missing grouping keys other than the time declaration
still follow the ordinary zero-padding convention. Add/remove counts
one person, and replacement counts two edits.

On this domain, `make_moments` and `then_moments` can interleave ordinary
products, pair reductions, signed lags and centered scatter in direct
request order. Products and pair reductions include every row and divide
by the original outer-group count where applicable. Only calendar
kernels project to occupied slots: repeated and missing times contribute
zero to aligned products and do not enter occupied centering.

The [packed `MomentBatch` spike](experiments/moment_batch_transport.md) exercises
one carrier through the generated Python and R bindings for ordinary rows and
whole-person mixed workloads. Packed membership checks field bounds and
slot keys in place, with a proof that it accepts exactly the same inputs as
the logical-row check. Ordinary packed execution and the mixed
rational reducers read tensor coordinates without constructing logical rows
in the fold. Mixed execution reads exact discrete keys by column and preserves
person and row encounter order. Sparse timed mixed fits use the indexed lag
reducer. For a shared plan with native calendar lag blocks, the checked lag
certificates bind an indexed evaluator that reads packed operands by row
number. It preserves the original binary64 pairwise contraction, including
zero operands at gaps and duplicate slots. Native centered blocks instead
share a lazy list of occupied source rows in calendar order, excluding gaps
and duplicate slots from means and scatter. Full, compact scaled, and coupled
encodings reuse the original contractions and rounding, directly reading the
selected packed coordinates. Ordinary slot-major blocks resolve each
field to a public slot and an original field, then read the packed value
or the logical zero. They keep all persons in the original reduction tree,
including empty persons. Packed binding rejects calendar blocks without a
native execution witness; the logical calendar program still accepts them.
The slot-major executor does not extend the requests accepted by public
person fitting. Packed complete-window regression and moment views cache
source row indices for the selected slots. The unchanged exact reducer reads
operands directly from the packed buffer, without copying aligned numeric
rows. Lean proves that the observations and their order match the
logical-row path. The window equality lowering also allows grouping on the
current observation's keys while reading operands from their declared lag
slots. The packed reader does not rebuild key tuples or aligned numeric rows.
The raw-person and complete-window lowerings share the internal
`IndexedPersonMoments` carrier. Each indexed evaluator agrees with the
logical program on the original people. Appending two such blocks adds the
squared sensitivity and numerical-error bounds separately, before building
one stability map. A native fixture checks raw and window counts (`10` and
`4`) in one such workload, including duplicate times and bitwise packed/logical
parity. In a named timed fixed-effect model, Python `LinearModel(...,
sample='rows')` and R `dp_equation(..., sample='rows')` opt an equation into
all original rows of each protected person, including duplicate time slots.
An equation on this sample cannot use lagged terms. The default still uses
complete windows (unique occupied slots even with no lags). Lean lowers raw
terms on the original row cap and windows on their own cap, inside the same
certified workload. The sample is part of retained coverage: two equations
with identical terms on these two samples cannot read each other's moments.

For windowed mixed covariance, `panel_formula` in Python and R binds a
separate raw-row OLS design for the requested panel effects. The covariance
block keeps its complete windows and current-row keys; the panel block uses
all original rows and the original person cap. The two reductions remain
separate. Lean checks their input spaces, rebases the panel decoder, and
certifies a direct-sum stability bound before calibrating one Gaussian draw.
Retained panel views preserve the draw identity and the panel rounding
boundary. Covariance-only projections cannot reopen the panel block. Without
`panel_formula`, the existing same-window path still shares eligible products.
The native covariance constructor accepts a complete-window support
alongside the design and group keys, and retains that support in the checked
release schema for refits. A native fixture checks the moments and privacy
map against manually aligned data. Python and R expose this as one formula,
for example `y ~ lag(x, 1) + (1 | site)`, using current-row grouping and random
axes on the complete window sample. Explicit retained targets must match the
root window support, and can only use the covariance slots in the visible
view. Fixed predictors may interact with categorical terms at current or
lagged slots. Lean checks that all offsets of one categorical source field
use the same vocabulary, reference and fallback, and expands that source
field once before reading its indicators at the requested offsets. The
combination uses unweighted OLS and current numeric random axes; it does
not expose IV or lag-one residual covariance. Optional pooled, within, and
between panel fits use the same complete windows and original protected-person
membership. Within centers the expanded design and response over each person's
eligible windows; between weights each person's eligible-window means by their
window count. People with no eligible windows contribute nothing. Panel reads
share the covariance workload and draw; their tagged summaries preserve the
calendar size, lags, and field/offset references so they cannot be used as
raw-row summaries. Panel prediction takes an already aligned public design
(e.g. a `lag(x, 1)` column for a within change), or design-column means for
a between prediction.
Grouped, mixed, and complete-window planners bind field
references with `MomentFieldDomain.bindCoordinates`. A shared prefix scan
supplies offsets for both binding and packed row reads, using the relevant
layout's widths (including zero-width fields). The scan is proved equal to
the original field offsets; it does not change the released coordinate order.
Internal packed equality and lag view planners check
logical key slots against explicit projections and accept only equality lanes in
a projection. Balanced natural-number pairing preserves tuple equality without
hashing or truncating wide IDs. In lag views, the time axis still binds a
separate physical index lane; tuple projection changes neither duplicate-slot
handling nor which lag edges are available. Separate factor lanes use the
public fallback for invalid positions without changing equality keys or
calendar indices. The internal packed mixed-fit builder also accepts these
projections for random-effect grouping, shares the same covariance and panel
release, and retains the logical slot definitions for projection and refitting.
Ordinary packed formula plans use zero-width numeric placeholders for factor
markers and bind each discrete factor lane to a declared field. The indexed
fold reads the same treatment indicators as the logical expansion, including
multiple factors and chained interactions. A clipped design is computed once
per row. Explicit design transformations can still emit logical rows for
composition. Row adjacency counts changes to factor lanes even when the
numeric payload is identical. Packed mixed fits can combine multiple fixed
factors with physical or checked tuple grouping and a separate calendar
lane. Grouped, temporal, and mixed fits use the same checked composition
for indexed factor reads inside protected units. Each reducer supplies its
own evaluator, and the composition checks domain compatibility and uses
the logical program for its privacy map. Mixed equality, sparse lag, and
native dense calendar reducers keep keys and slots on the original batch. Packed calendar binding checks that every physical block has a
certified indexed executor. The logical mapping supplies the validity and
stability reference, not a runtime fallback. A custom Lean block without an
indexed executor can still use the explicit logical calendar program.

Python and R formula plans use packed input for ordinary rows and shared-person
fits, including mixed and temporal plans. Python standalone person-only fits
on scalar-key grouped domains also use packed input. They retain protected-unit
boundaries and the existing logical fit schema, but do not transmit the
unused scalar row keys. Python direct array fits also use
packed input. Their clipping stage caches each guarded row once and emits a
contiguous batch with unchanged row order and schema. The fold reads that
batch directly. This removes the intermediate logical row list, not the
clipping workspace or the second numeric buffer. Python estimator
`make_measurement` continues to accept the declared logical domain for existing
`Context` compositions. The accountant and any preceding transformation use
that native carrier: equal field bounds do not make a packed measurement
chainable to a logical transformation. The Python estimator fixture checks
both a standalone query and one following a calendar pack with a `2*d`
stability map. They match the packed direct fit's privacy map at the same
allowance and effective distance, but native chaining rejects substituting
the packed fit for the logical stage. Resolving a query reserves nothing;
each authorized execution reserves one allocation. An explicit R packed plan's
measurement exposes its checked packed domain through `input_domain(measurement)`;
use that domain when creating a `Context` for that measurement.

The remaining logical private-input routes are intentional:

| Caller | Why the logical carrier remains |
| --- | --- |
| Python estimator `make_measurement`, including `Context` | It must compose with the caller's declared native domain and preceding transformations. |
| Explicit logical workload constructors and custom Lean calendar blocks | Callers select those carriers explicitly; custom calendar blocks may have no certified indexed executor. A packed calendar never falls back to them. |

Python and R construct fitted measurements through `make_checked_fit`. Lean
binds the requested reader to the checked layout before constructing the
measurement, then attaches it to one Gaussian. `ffiMakeCheckedFit_privacy`
proves that the resulting map and certificate are those of that Gaussian
composed with the original transformation. Ordinary/vector, grouped,
mixed covariance/panel, and complete-window fits still have distinct layout
checks and solver results. Complete-window fits now solve inside the native
measurement; the host only formats the results and optionally keeps the draw.
Temporal refits and IV first stages reuse the same native reader and solver.
Moment-only measurements still do not fit a model. Retained projections check
coverage and preserve the source coordinates without running the destination
solver. An imported raw draw and scale do not establish a fresh measurement
or shared draw identity. Retained noise metadata distinguishes measured scales
from caller-supplied ones. Projections preserve the root's in-memory identity;
separate imports receive different identities, even for bit-identical draws.
Python's `FitMomentNoise.shares_draw` checks identity separately from geometry,
and R carries the opaque identity in `noise$draw_identity`. All retained fit
kinds keep one immutable physical draw with that identity. Ordinary and
standalone grouped releases also keep the checked, rounded logical statistics
already produced by native decoding. This cache preserves the existing fit,
projection, and diagnostic rounding boundaries without decoding a fresh result
again in the host. In particular, a panel or offset computed from previously
rounded statistics is not silently replaced by a one-round physical read.

`OpenDP.lean` re-exports the dynamic implementation. Under `OpenDP/Dynamic/`,
`RowMoments.lean` and `PersonMoments.lean` compile explicit moment workloads,
`RowFit.lean` handles ordinary fit planning and rounded reads, `PersonFit.lean`
binds grouped, temporal, and mixed workloads, and `FitRelease.lean` owns the
shared fitting and retained-release FFI. The exported names and signatures do
not depend on the implementation module.

Formula decoding produces a Lean `LinearModelSpec` for ordinary equations,
window-local equations, grouped effects, and mixed fixed effects. The binder
checks roles before normalization, then canonicalizes each term without
losing repeated factors within it. It preserves coefficient order, expands
public vocabularies in their declared order, and returns a layout checked
against the bounded field domain. Offset and IV roles are checked on the raw
specification; IV instruments must be distinct numeric roles and cannot also
occur in control terms. The family-specific planners still check sample
support, random-effect keys, and estimator options.

Timed fixed-effect, mixed covariance, and explicit temporal moment plans
bind their public sample and local field/lag references through
`PersonSampleSpec`. Original rows and zero-lag unique slots are distinct
sample identities: the former retain duplicate slots and the original row
cap. Fixed effects require the declared lags to match the referenced lags;
explicit moment workloads can require additional lags to restrict eligibility.
Windowed covariance requires a nonempty lag set and keeps current-row group
keys. Retained temporal selection matches the sample before translating
operands; a grouped panel on aligned rows also checks its full window basis.

Lean checks formula eligibility separately from mass handling. Bounded
nonnegative scalar weights are allowed for least squares (including offsets),
not for IV, panel, or covariance plans. An unweighted fixed-size row domain
can supply a public count, never a private sum of weights. The linear solver
and slope-condition diagnostic use the same intercept-centering rule:
ordinary unweighted fits floor the count at one; grouped fits retain any
positive count and otherwise use one; weighted fits require a positive
released weight sum. A no-intercept fit does not center or require that sum.
Status reports use the original released mass, not the adjusted denominator.
These rules do not change panel normalization or the IV rank checks.

Single and joint row layouts derive a `FitRowWorkload` before transport is
chosen. Request inspection, packed and logical compilation, and each block
of a blockwise plan use this same bounded basis and ordered request list.
Extra monomials extend one specified basis; they are not broadcast across
blocks. Grouped pooled and temporal fixed-effect statistics use the same
singleton-product lowering, resolving operands against the bound raw or
aligned basis. Packed grouped fits, temporal fits, and windowed covariance
pass ordered pair requests, precision allocation, and explicit raw or
complete-window support through `PersonFitEqualityWorkload`. Its packed key
reader agrees with the logical reader: unkeyed, legacy physical slots, and
explicit logical projections (including an empty projection) remain distinct.
`MixedFitWorkload` binds the covariance and eligible same-sample panel
requests as one ordered union, with one key plan and one precision policy.
Raw covariance sends that union to the person pair/lag compiler; windowed
covariance accepts only equality requests on its aligned sample and cannot
interpret a residual lag-one request there. The shared compiler returns
ordered sparse decoder rows directly to Lean callers and encodes them as
wire values only for publication. The pair and lag normalizations are unchanged.

When compatible blocks are physically disjoint, `MomentWorkloadBlock`
checks each decoder against its own width before appending. Temporal
partitions, an independent raw panel beside covariance, and blockwise row
plans use the same decoder concatenation: keep the first rows unchanged and
shift the second rows by the first physical width. Temporal plans still add
squared sensitivity and error separately in the dataset program. Already
certified transformations use the direct-sum bound on their actual maps.
Neither operation makes a measurement or aliases across distinct samples.

The fitting boundary has one fresh-fit constructor (`make_checked_fit`).
Fresh fits and moments-only release bind the same checked root layout and
physical decoder. Fitting then checks the requested consumer against that
root before calibration; moments-only release binds no solver. Retained
refits still check the visible schema separately, so root coverage does not
make a hidden statistic readable.
`make_fit_layout`, `make_grouped_linear_layout`, `make_mixed_fit_layout`, and
`make_temporal_fit_layout` still compile
private-input transformations. A plan may instead bind an existing ordinary
workload (`bind_fit_layout` or `bind_mapped_fit_layout`). Statistics-only
execution uses `make_fit_moment_release` for every family. It shares the
retained result format with fresh fits and `decode_fit_moment_release` imports.
The result carries one physical draw and an optional tagged rounded cache.
Ordinary, joint, grouped, mixed, and temporal model views
share the `project_retained_fit` and `refit_retained_fit` wire operations.
Projection never solves. For a rounded cache it returns the selected cached
statistics and their indices; for a physical view it returns decoder rows
without receiving the draw. Ordinary and grouped formula projection encode
only a logical target (`fit_projection_target` or `grouped_projection_target`)
and bind it against the visible release. Mixed panel projection separately
materializes a rounded cache for panel diagnostics without fitting. None of
these paths compile a target transformation or calculate sensitivity.
Temporal formula projection and refit likewise bind public lag windows and
logical equation requirements without compiling a target reduction. Refits
select from the visible windows first, then read the corresponding rows of the
original physical draw; hidden root windows are not eligible. Covariance and
windowed refits share `MomentReleaseSelection` for this visible-to-root
lookup. All four fitting routes use `MomentReleaseLayout` for the physical
width and sparse decoder. The shared carrier check rejects nonfinite draws;
rounded consumers keep per-slot unavailability, while covariance reads the
exact rational values of the same physical draw. Estimator-specific support
and visibility checks still run before selecting decoder rows.
Covering formula candidates are compared by design, clip, and factor metadata
rather than request order; the fitting results still follow request order.
Retained refits solve without reading private input or drawing noise.
Ordinary formula refits pass public consumer specifications and either their
target space or their explicit checked plan to `refit_retained_fit`. Both bind consumer requirements against
the visible tag before solving and read the summaries in that release's
basis, without first materializing a target projection.
Named row and temporal penalty paths send one target and a list of penalties
to Lean. Every penalty reads the same selected moments. The temporal path
rounds the requested physical slots once for all penalties.
Row, grouped, mixed, and temporal summaries use the same Lean diagnostic
calculation. For mixed fits the residual component's exact cross-products
supply fixed-effect conditioning, residual cross-products, and R-squared.
The covariance-component report describes its separate component solve.
The standalone Python vector `ReleasedMoments.fit`
uses `fit_released_moments` for a decoded vector summary without a plan
handle; it uses the same vector solver and cannot open a measurement. IV is
an ordinary checked consumer on both fresh and retained paths; the unused
standalone `fit_iv` wire entry point was removed, not the IV solver.
`OpenDP/Measurements/MixedFitLayout.lean` owns the typed covariance axes,
request order, covariance selection and panel coverage. When binding a planned panel mask, it
records the panel slots as it reconstructs the source workload: a reused
statistic has a certified alias, and a new statistic reads its appended slot.
An alternate mask must match requests in that same workload. Fresh mixed
fits and combined refits bind covariance and panel reads to one parsed
root decoder before decoding the physical draw once. Both paths return
independent result slots. Panel-only refits bind the grouped consumers directly
to their checked sparse rows and round each read locally. A restricted covariance read composes its
visible-to-root indices before selecting decoder rows, and a covariance-only
projection cannot reopen panel access.
Temporal projection and refitting share the checked partition binding in
`OpenDP/Measurements/TemporalFitLayout.lean`. The wire layer parses the schema;
the typed binding checks decoder width and window coverage. Each partition
records its logical offset and term index; the field remap
for a matching window is reused to check consumer coverage and select slots
in target order. A refit checks the target against the visible windows, then
composes that selection with the root decoder. It rounds only the requested
target statistics and uses the bound readers for fitting and diagnostics,
just as a fresh fit does. It needs no host projection call and cannot reopen
a dropped window or a dropped term within an otherwise matching window.
Temporal formulas reuse the ordinary factor design compiler within each
window. The native planner binds its window-local indicator fields to the
checked person-wise factor map. Packed execution reads those indicators from
the selected current or lagged row without materializing expanded rows.
The retained tag records the ordered coding so projection and refit reject a
changed vocabulary even if its indicator coordinates have the same shape.
`MomentDecoder` supplies the exact sparse read and binary64 rounding used by
projections and grouped panel reads. A finite physical draw can yield a
logical statistic outside binary64 range. Decoded ordinary and grouped
releases mark that slot as NaN, not as a saturated number. A projection requiring the unavailable slot fails, but disjoint
projections and refits still work. A multi-consumer fit reports unavailability
per consumer; for example, a scaler may still read the diagonal when PCA
cannot read an off-diagonal. The marker never passes as a physical input or
as a number in a summary. Mixed covariance, within-panel noise,
and ordinary contrasts share physical alias accumulation; each diagnostic
keeps its own scaling and availability policy.

**Revision 2 acceptance evidence.**

- **A — Packed execution.** `check_packed_moment_batch` in `tests/python_api.py`
  exercises the generated ABI with signed/wide keys, malformed buffers,
  same-width schema mismatch, offsets and insertion of an earlier unit.
  `tests/moment_pair_compiler.lean` checks indexed versus logical execution
  and maps, including factor, clipping, lag, occupied and slot-major paths.
  The fixed-factor tests cover untimed, dense and sparse calendars. The
  calendar fixture rejects a logical-only block at packed binding.
  [`moment_batch_transport.md`](experiments/moment_batch_transport.md)
  separates packing, copy, membership, reduction and fitting. Native
  intra-call allocation peaks remain deferred; the stage timings and live
  snapshots are not peak measurements.
- **B — Binding and release.** `experiments/NumericsAxioms.lean` audits the
  exported routes transitively. The Lean fixtures check sparse cancellation
  and local overflow, and compare the privacy map at a test scale and its
  binary64 predecessor. The Python and R parity fixtures check same-draw
  refits, solver-independent projection, restricted visibility, draw
  identity and retention when every equation is unavailable. Temporal
  fixtures check both dropped fields within a window and dropped windows
  that shift the offsets of the remaining partitions. The logical routes
  described above are deliberate exceptions to one packed private-input
  carrier.
- **C — Ordinary coverage.** Python and R check distinct weight fields,
  inherited and explicit unweighted equations, public versus private mass,
  noisy fits against independently decoded equations, and reverse regression
  with and without the required square. Reordering equations preserves the
  encoding; repeating an equation does not add a coordinate or privacy cost.
  The vector/formula fixtures check the requested compact union and isolation
  of an unavailable PCA fit.
- **D — Grouped composition.** The four-row oracle checks contiguous and
  interleaved assignments in Lean, Python and R. The person-intercept
  workload already covers the panel reads; the site workload needs three
  additional person products. The Lean certificate fixture rejects using a
  row product in place of a normalized person product, or vice versa, even
  with identical operands. The mixed fixtures check independent result
  slots and direct versus nested restricted reads.
  [`mixed_panel_composition.md`](experiments/mixed_panel_composition.md)
  compares fused, direct-sum and split releases at equal privacy loss. It
  reports availability and errors, including the noisy between-fit outlier;
  no utility improvement is assumed from a smaller width alone.

### Checked moment workloads in Python

`dp.t.compile_moment_views(domain, metric, consumers=...)` returns one
deterministic transformation and a mapping of consumer names to
`MomentView` objects. It accepts the following request families on
symmetric distance.

| Domain | Requests |
| --- | --- |
| Bounded rows from `moments_domain` | Product blocks, polynomial coordinates, aligned groups and structured scatter or channel blocks |
| Standalone or grouped calendars from `moment_calendar_domain` | Slot-major row requests, signed lags and occupied scatter |
| Bounded groups from `grouped_moments_domain` | Grouped products, pair reductions, ordinary products and polynomial coordinates |
| Timed shared-person groups | Grouped reductions interleaved with signed lags, occupied scatter, lag reductions and covariance requests; separate complete-window workload |

Occupied scatter supports `within`, `between` and `total` views.
A total view requires the within and between modes in the plan. Signed
lags preserve the caller's endpoint order. Explicit scatter precision
requests retain the encoding specified by their request. At least one
request is required. Unsupported domain or request combinations, invalid
axes and rejected layout proposals fail during construction, before the
transformation reads any records.

The mapping follows the supplied name order. Each view concatenates
logical scalars in the consumer's request order, with the ordering of
each request defined by `make_moments`. The count is `len(view)`.
The common encoded width is `tx.output_domain.size` or `view.size`.
Python marshals requests and proposes sharing. Lean checks symbolic
equivalence, actual spans and scale ratios and certifies the selected
native evaluator and its stability map. Consumer registration order
does not determine the physical layout.

Compose the transformation with a measurement and check its privacy map
before releasing data. Under symmetric distance, adding or removing a
protected person costs one edit. Replacing a person costs two, including
on fixed-size domains. This example calibrates a Gaussian for one edit
and decodes three consumers from the same draw.

```python
import math
import opendp.prelude as dp

domain = dp.grouped_moments_domain(
    [(1, 3.), (1, 4.), (1, 4.)],
    max_units=4, max_rows_per_unit=3, shared_inner=True, time_key=1, slots=4,
)
design = [[], [0], [1], [2]]  # Intercept, x, slope covariate, response
components = [
    ("unit", [(1, [], [])]),
    ("unit", [(1, [1], []), (1, [], [1])]),
    ("unit", [(1, [1], [1])]),
    (0, [(1, [], [])]),
    ("row", [(1, [], [])]),
    ("lag_one", [(1, [], [])]),
]
consumers = {
    "model": [{"covariance": (design, components)}],
    "forward": [{"lag": (2, 2, 1)}],
    "site": [{"lag_reduce": [(0, "key", [], [], 2)]}],
}
tx, views = dp.t.compile_moment_views(domain, dp.symmetric_distance(), consumers=consumers)
sigma = math.nextafter(float(tx.map(1)), math.inf)
measurement = tx >> dp.m.then_gaussian(scale=sigma)
assert measurement.check(1, dp.PrivacyBudget(zCDP=(0.5, 0.0)))

records = [[([0, 0], [[1.], [0.], [2.]]), ([0, 1], [[2.], [1.], [3.]])]]
z = measurement(records)
answers = {name: view(z) for name, view in views.items()}
site = views["site"]
site_variance = site.ideal_covariance([1], site, [1], scale=sigma)
```

`view(z)` uses the native decoder. `view.exact(z)` evaluates the sparse
view with exact rational arithmetic on the supplied finite binary64
values. Both check the encoded width. The native decoder checks that the
rounded result is representable. `view.adjoint(u)` gives the exact
encoded coefficients of a logical contrast with `len(view)` weights.
For views from the same plan and the same draw,
`view.ideal_covariance(u, other, v, scale=sigma)` returns
$\sigma^2\langle L^\top u,L_{\mathrm{other}}^\top v\rangle$.
This is ideal isotropic noise uncertainty. Sampling uncertainty and the
rounded sampler law are separate.

The certified encoded L2 evaluation error is `E = tx.map(0) / 2`.
For contrast `u`, a conservative rational bound is
`E * sum(abs(w) for w in view.adjoint(u))`.
The separate decoder rounding bound on a released vector is
`sum(abs(ui) * ei for ui, ei in zip(u, view.rounding_error_bounds(z)))`
for finite representable results. The privacy map already accounts for
the native encoded error. Decoder rounding is postprocessing.

### Lag-one covariance operations

On a timed shared-person domain, a `lag_reduce` request is one scalar
contraction. Each term has the form
`(same_key, divisor, left, right, coefficient)`. The optional
`same_key` is an ordinary private-key index. Use `None` for all
within-person forward edges. The divisor is `None`, `"unit"` for the
person's original mass, or `"key"` for the original mass of the
specified key across the dataset. Endpoint monomials use flattened
scalar field indices, with an empty monomial denoting the intercept.

A `covariance` request takes `(design, components)`. The design lists
the endpoint monomials of $W$. Each component is
`(support, [(coefficient, left, right), ...])`. The support is an
ordinary equality grouping expression or `"lag_one"`. Equality probes
divide by the original outer mass and the lag-one probe has unit
divisor. A dataset-wide divisor on lag edges is unsupported. The
compiler expands $W^\top Q_a W$ in component order, row-major within
each matrix, and then expands $D_{ab}=\operatorname{tr}(Q_aK_b)$ in
row-major order. The second kernel exchanges endpoints and the
outer probe retains its divisor. Lag-one covariance terms count both
orientations. A matching ordinary forward-lag block can supply one or
both orientations through a checked sparse view.

The time bucket is selected before any key restriction. Only unique
neighboring slots in one person's calendar create an edge. Duplicate
slots and gaps suppress edges. All original rows count toward the
person and key denominators, including rows with zero outgoing or
incoming edges. The forward executor visits the original rows and
looks up the current and next slot in that person's occupied buckets.
It pools exact contributions across keys and rounds each selected
physical statistic once.

A shared forward lag between two scalar fields and its equivalent
unnormalized reduction share a unit-scale coordinate. The planner
chooses the row-capped exact reduction when the row cap is smaller than
the number of possible adjacent slots. Otherwise it uses the existing
calendar block. Wider rectangular lags retain their joint field
certificate and signed orientation.

For one vector field of radius $R$, a selection of distinct unscaled
symmetric lag entries has Frobenius insertion radius at most $2bR^2$,
or $2R^2$ with a person divisor. Lean checks the selected coordinates,
including the doubled diagonal, against the actual encoded polynomials.
Other contractions use their certified scalar bounds when those bounds
are tighter or when the projection check does not apply.

For a person of at most $b$ rows, the directed count changes by at
most $2b$ on insertion or deletion. The same-key count divided by key
mass has radius $b$. For a touched key of old mass $n$ and incoming
mass $a$, the forward-edge contributions lie in $[0,1]$. Their
average changes by at most $a/(n+a)$, or $a/2$ when $n+a\ge 2$.
A newly occupied singleton key creates no same-key edge. Summing over
touched keys and counting both orientations gives the radius $b$.
Signed contractions have their own endpoint-product bounds. The
compiler composes squared physical radii and numerical allowances
before applying the existing $dC+2E$ stability map.

For equality reductions, a row product with endpoint bounds $A$ and
$B$ changes by at most $bAB$ on a one-person edit. A person-normalized
product obeys the same bound, including products restricted to inner
key buckets. The squared bucket counts sum to at most the squared
person count before normalization. The nonempty-person count changes
by at most one. Shared outer keys retain their previous certificate.
The evaluator, checked aliases and rounding allowance are independent
of this selection of a tighter insertion radius.

These statistics define estimating equations for a lag-one covariance
basis. Higher-lag covariance terms and fitted parameters are outside
this contract.

### Private estimators and Context

Use a public adjacency and privacy allowance to fit an estimator. One
contribution is one symmetric edit. One replacement costs two edits.
Pass an even edit bound for a fixed-size dataset. A public row cap alone
defines a variable-size domain.

```python
import numpy as np
import opendp.prelude as dp

unit = dp.unit_of(contributions=1)
loss = dp.loss_of(epsilon=1., delta=1e-6)
X = np.array([[1., 2.], [4., 12.], [2., 3.], [0., 0.]])
y = np.array([6., 120., 25., 0.])
model = dp.LinearRegression(clip_norm=10., y_bounds=(0., 100.), max_rows=10_000)
assert model.fit(X, y, privacy_unit=unit, privacy_loss=loss) is model
predicted = model.predict([[1., 2.]])
```

The matrix shape supplies public feature width. Set `n_features` for
matrices without a public shape attribute. The native row transformation
clips feature vectors to the L2 ball and responses to their intervals.
It preserves alignment and has an identity stability map under symmetric
edits. The raw matrix domain requires finite numeric values and a bounded
row count.

With a free intercept (`LinearRegression` or `Ridge`, including standardized
ridge), explicit `y_bounds` also recenter each clipped response at a public
midpoint. For a tighter input domain, clip both endpoints of its scalar range
to `y_bounds` before finding the midpoint. The midpoint is rounded once to
binary64. Lean rounds each exact clipped difference to nearest-even and
checks the target radius and sign against the rounded endpoint images around
that stored midpoint. For example, `[0, 100]` becomes `[-50, 50]`, and a raw
response of `120` contributes `50`.

Calibration uses the full encoded joint workload in those centered units,
including unchanged coordinates and the finite-precision allowance. The
final allowance check precedes the single private invocation. After solving
(and restoring predictor units in standardized ridge), postprocessing adds
each midpoint to its fitted intercept with one binary64 addition, rejecting
non-finite results. This is the response shift for an unpenalized intercept;
slopes do not need a correction. The returned state and both prediction paths
are in original units. Predictions are not clipped.
Without an intercept or without explicit response intervals there is no shift.
Formula bounds remain field radii, and reusable moment plans and releases
stay in their declared coordinates.

```python
import pandas as pd
import opendp.prelude as dp

df = pd.DataFrame({"x1": [0., 1., 2.], "x2": [1., 2., -1.], "y": [2., 3., 1.]})
model = dp.LinearModel("y ~ x1 * x2", bounds={"x1": 2., "x2": 3., "y": 10.},
                       max_rows=10_000)
model.fit(df, privacy_unit=dp.unit_of(contributions=1),
          privacy_loss=dp.loss_of(rho=.5))
coefficients, intercept = model.coef_, model.intercept_
```

```r
library(opendplean)

df <- data.frame(x1=c(0,1,2), x2=c(1,2,-1), y=c(2,3,1))
model <- dp_lm(y ~ x1 * x2, data=df,
               bounds=c(x1=2, x2=3, y=10), max_rows=10000,
               privacy_unit=unit_of(contributions=1),
               privacy_loss=loss_of(epsilon=1, delta=1e-6))
coef(model)
predict(model, data.frame(x1=1, x2=0))
```

Formula bounds declare the permissible field values. When using an explicit
bounded domain, supply records in its field layout or use the estimator's
public named schema. Calibration supports approximate DP with positive
`delta` and zCDP. R searches the actual measurement check using
`binary_search_param` through `binary_search_chain`.

```python
import opendp.prelude as dp

domain = dp.moments_domain([(2, 5.), (1, 10.)], max_rows=8, fixed=False)
rows = [[[1., 2.], [3.]], [[0., 1.], [1.]], [[2., 1.], [4.]]]
context = dp.Context.compositor(
    rows, domain=domain, privacy_unit=dp.unit_of(contributions=1),
    privacy_loss=dp.loss_of(rho=1.), split_evenly_over=2,
)
prototype = dp.LinearRegression()
fitted = context.query().sklearn(prototype).release()

private_predictions = context.query().sklearn(fitted, method="predict")
count, _ = dp.t.compile_moment_views(
    *private_predictions.output_space,
    consumers={"count": [{"blocks": [(1., [])]}]},
)
released_count = (private_predictions >> (count >> dp.m.then_gaussian(scale=16.))).release()
```

Each authorized Context release spends one allocation in the native
queryable and returns a new fitted clone for training queries. The training
measurement uses the preceding transformation's mapped distance, and
postprocessing failures retain their charge. The estimator prototype
and earlier fitted clones are independent. The implementation follows
the upstream estimator and query lifecycle on Lean row domains.
[OpenDP estimator mixins](https://github.com/opendp/opendp/blob/1aac147934053327a47dca3f84444ae25c35d19c/python/src/opendp/extras/sklearn/_estimator.py#L18-L98),
[OpenDP Query.sklearn](https://github.com/opendp/opendp/blob/1aac147934053327a47dca3f84444ae25c35d19c/python/src/opendp/context.py#L820-L884).

Private rowwise inference uses a certified native transformation.
Scaling and PCA replace the feature field and retain the targets.
Prediction appends a prediction field. The output domain is computed from
the released state, input bounds and final rounding allowance. A model whose
range cannot be represented fails during query construction. Rowwise
results must flow through a protected measurement before release.

### Advanced fitting from checked row moments

`dp.fitting` exposes `StandardScaler`, `Ridge` and `PCA` for unweighted
bounded row domains under symmetric distance. Declare feature and response
fields by zero-based index. Ridge requires a distinct scalar response field.
Plans snapshot public settings and can explicitly return tagged moments
alongside fitted states. They support custom calibration and joint
workloads with unrelated statistics.

For standalone scaling the planner encodes sums and diagonal squares.
PCA adds the full symmetric Gram and ridge adds the response sum and
feature-response products. Joint requests share these blocks, including
the diagonal of the compact Gram. The count is public on a fixed-size
domain. On other domains it is an encoded coordinate. Adding scaling or
PCA to a ridge fit leaves the common physical plan and its calibration
unchanged.

The following example uses public synthetic records to demonstrate two
ways of building a fitting measurement.

```python
import math
import opendp.prelude as dp
from opendp.fitting import PCA, Ridge, StandardScaler, compile_fit

domain = dp.moments_domain([(2, 6.), (1, 6.)], max_rows=4)
rows = [[[0., 1.], [1.]], [[1., 0.], [1.]], [[2., -1.], [2.]], [[0., 0.], [4.]]]
metric = dp.symmetric_distance()
budget = dp.PrivacyBudget(zCDP=(0.5, 0.0))
distance = 2

scaler = StandardScaler()
single = compile_fit(domain, metric, models=[scaler], feature=0)
sigma = math.nextafter(float(single.transformation.map(distance)), math.inf)
state, = single.fit(rows, scale=sigma, d_in=distance, budget=budget)

joint = compile_fit(
    domain, metric, models=[StandardScaler(), Ridge(alpha=1.), PCA(1)],
    feature=0, response=1,
)
sigma = math.nextafter(float(joint.transformation.map(distance)), math.inf)
measurement = joint.make_measurement(scale=sigma, retain_moments=True)
assert measurement.check(distance, budget)
(scaling, regression, components), released = measurement(rows)
assert joint.fit_from_moments(released) == (scaling, regression, components)

public = [[1., 2.]]
ordinary_prediction = regression.predict(public)
projection = components.transform(public)
standardized, = released.fit(Ridge(alpha=1., standardized=True))
standardized_prediction = standardized.predict(public)
```

Use `fit_moment_requests` to add the sufficient statistics to a general
workload. A transformation from `compile_moment_views` can also be bound
to a fit later if its existing coordinates supply the required statistics
as exact scaled aliases. The check uses each coordinate's native terms
and the transformation's public bounds and count convention. Requests may
be reordered and the release may include other consumers' coordinates.

```python
import math
import opendp.prelude as dp
from opendp.fitting import PCA, Ridge, StandardScaler, bind_fit, fit_moment_requests

domain = dp.moments_domain([(2, 3.), (1, 4.), (1, 2.)], max_rows=5, fixed=False)
metric = dp.symmetric_distance()
models = (Ridge(alpha=1.), PCA(1), StandardScaler())
roles = {"feature": 0, "response": 1}
requests = fit_moment_requests(domain, metric, models=models, **roles)
tx, views = dp.t.compile_moment_views(domain, metric, consumers={
    "sum_u": [{"blocks": [(1., [2])]}],
    "model_statistics": requests,
    "feature_sum_alias": [{"blocks": [(1., [0])]}],
})
fit = bind_fit(tx, models=models, **roles)
sigma = math.nextafter(float(tx.map(1)), math.inf)
measurement = tx >> dp.m.then_gaussian(scale=sigma)
assert measurement.check(1, dp.PrivacyBudget(zCDP=(0.5, 0.0)))

rows = [[[0., 1.], [1.], [.5]], [[1., 0.], [3.], [1.]], [[2., -1.], [2.], [-1.]]]
draw = measurement(rows)
sum_u, = views["sum_u"](draw)
feature_sums = views["feature_sum_alias"](draw)
released = fit.moments_from_release(draw, scale=sigma)
regression, components, scaling = fit.fit_from_moments(released)
refitted, = released.fit(Ridge(alpha=2.))
```

Use `make_moment_measurement` to release just the reusable moments.
The tagged release includes the public domain bounds, feature and response
roles, count convention, and Gram layout. `moments_from_release` expects a
draw from the exact transformation passed to `bind_fit`. `fit_from_moments` checks the tagged
descriptors against the target plan. `released.fit` uses the roles in the
release and checks that it contains the requested statistics. A released
scaler or PCA state transforms public rows, and both ridge variants predict on
public rows in their original units. Applying these operations to private
rows requires a protected downstream release.

Reconstruction uses effective mass `m = max(1, n)`. Scaling clamps
population variances at zero and uses unit scale when the rounded variance
is zero. PCA symmetrizes centered scatter, sorts eigenpairs by decreasing
eigenvalue, and divides clamped eigenvalues by `max(1, m - 1)`. At ties
the deterministic Jacobi ordering supplies a basis of the tied subspace.
Its particular directions may change under small perturbations. Ridge uses
the same centered eigenpairs, clips negative eigenvalues, solves in the
resulting basis with the positive sum-of-squares penalty, and adjusts the
unpenalized intercept. PCA and ordinary ridge reuse one eigensystem per fit.

Standardized ridge uses the released scaler's actual center and scale.
It computes the affine block products $G' = A^\top G A$ and $B' = A^\top B$
with effective mass in $G_{00}$, in exact rational arithmetic on the
decoded values. Ridge applies PSD repair in the standardized coordinates
and converts its coefficients and intercept to original units before rounding.
A new clipping pass or a nonlinear feature transform generally calls for
different statistics or a new measurement.

Lean checks the row-moment stability map, exact view ratios and rational
decoding, and the composition of one Gaussian with deterministic native
postprocessing. Solver accuracy is numerical. Jacobi rotates a scaled
binary64 matrix until couplings are small relative to their local diagonal scales,
with a limit of 64 sweeps. Small gaps and badly conditioned released
systems limit numerical accuracy. A nonfinite, unrepresentable or
nonconvergent reconstruction yields a failure result after the Gaussian
release, which retains the same privacy charge. Python reports the
failure without installing learned state. The generated
`odp_fit_released_moments` ABI uses the same reconstruction on tagged
released statistics. The R check exercises that ABI on a fixed fixture.

### General numeric linear models

Python's `LinearModel` and R's `dp_lm` use the same native weighted
least-squares and ridge solver. Declare the bounded fields and symmetric
adjacency before planning. A weight is a separate nonnegative scalar
field. Python accepts a public mapping from names to zero-based field
indices or `(field, component)` pairs. A list of names declares scalar
fields in order. R's named bounds declare scalar fields for a data frame.
Numeric formula terms support `x1 + x2`, `x1 * x2` and
`x1:x2`. Star includes the main effects and the interaction. An
intercept is implicit. Use `1` for an intercept-only fit and
`0 + x1` or `x1 - 1` to omit the intercept. Specify multiple responses
with `y1 + y2` or `y1, y2` in Python and `cbind(y1, y2)` in R.
Python also accepts explicit lists of response references and product
terms. R inspects the formula without evaluating its expressions.


#### Formula fits with a protected-person intercept

Use `(1 | person)` for a pooled OLS fit with two moment variance
components. Supply `person` separately as the public name of the
protected person's identifier column. For a data frame, ingestion packs
each value of that column into one outer record before invoking the
measurement. For an already grouped carrier, each supplied outer
record must represent one complete protected person. The formula's
group must match that declaration. Supply public `max_units` and
`max_rows_per_unit` or a bounded grouped domain. Symmetric distance
counts edits of these records. The planner uses equality reductions
on the existing grouped carrier and needs no time key.

A person random intercept uses the same mixed covariance workload and
consumer as random slopes and crossed effects. Its moments include the
ordinary Gram $T_I$, the person-divided Gram $T_P$, the row count $N$,
and the nonempty-person count $g$.
Empty groups contribute zero. The fitted fixed effects come from
the ordinary native OLS solver. With $c=(-\widehat\beta,1)$ the
variance fit minimizes
$\|D\theta-(c^\top T_Pc,c^\top T_Ic)^\top\|_2^2$ for
$\theta\ge 0$ and $D=[[N,g],[N,N]]$. The native solver compares the
feasible raw solution, both nonnegative axis solutions and zero.
Counts with $g\le0$ or $g\ge N$ make person-intercept variance
unavailable. The common mixed consumer also withholds components on
rank or noise-screen failures; the fixed fit remains available when
its own solve succeeds. A feasible variance estimate can still have
large error.

Grouped fixed-effect and panel designs can use multiple public factors,
including hierarchical interactions such as `x * factor(g) * factor(h)`.
They use the ordinary factor coding rules and require an intercept when
more than one factor is used. Packed execution reads indicators directly
from the factor lanes; the reference path applies the same checked maps
within each protected person. These maps do not regroup or remove rows.
Mixed covariance supports one response and requires unit weights and
zero penalty. Its fixed design follows the same factor rules. Grouped design
clipping is not supported. Prediction uses the fixed coefficients and
requires only the public predictor inputs. The state includes no
person identifiers or person-specific predictions.

Here `rows` has columns `person`, `g`, `x` and `y`. Several
person records can have the same factor level.

```python
import pandas as pd
import opendp.prelude as dp

rows = pd.DataFrame({
    "person": ["A", "A", "B", "B", "C", "C", "C", "C"],
    "g": ["low", "low", "high", "high", "low", "low", "high", "high"],
    "x": [-1., 1.] * 4,
    "y": [-1., .5, -.5, 0., 0., 1.5, .5, 1.],
})
unit = dp.unit_of(contributions=1)
loss = dp.loss_of(rho=1e8)
fit = dp.LinearModel(
    "y ~ x * factor(g) + (1 | person)",
    bounds={"x": 1., "g": None, "y": 2.},
    schema={"g": {"levels": ["low", "high"], "other": "high"}},
    person="person", max_units=12, max_rows_per_unit=4, retain_moments=True,
).fit(rows, privacy_unit=unit, privacy_loss=loss)
slope = fit.refit("y ~ x + (1 | person)")
intercept = fit.refit("y ~ 1 + (1 | person)")
fixed = fit.refit("y ~ x")
ridge_path = fit.refit("y ~ x", penalties=(0., .25, 1.))
population_mean = fit.predict(pd.DataFrame({"x": [.25], "g": ["low"]}))
```

Projection selects both Gram axes using the original roles and
grouped schema. It keeps the source's sparse decoder, physical
coordinates, and scale. A fixed-only projected fit selects ordinary
moments and uses the fixed-effect solver. Explicit plans are available
through `LinearModel.plan()` and `dp_lm_plan()` for inspecting the
workload or binding a supplied physical release.

#### Experimental composed covariance fits

`y ~ x + t + (1 + t | id) + (1 | site)` fits one correlated person
block and one independent site block. `0 + t` makes a slope-only block;
`site:team` uses tuple equality, so teams with the same label in different
sites are distinct. A person can visit several sites, and sites can recur
across people. `person` still declares the protected outer record, not the
statistical grouping. Use numeric products for random terms; fixed terms
can include several declared categorical factors and their hierarchical
interactions, such as `x * factor(g) * factor(h)`, using the ordinary public
coding rules. These fits require one unweighted response, pooled OLS, and no
offset, penalty or design clipping.

Supply `time`, public `slots` and `residual_covariance="lag_one"` to add
adjacency of uniquely occupied consecutive slots of the same person.
Missing or duplicated slots suppress edges, not equality products. Time and
random slope values need not be the same. This is **tridiagonal residual
covariance**, not AR(1) or response-lag regression. Group keys are only
used for equality; no private labels, counts or group coefficients are
returned as fit outputs. An opt-in retained draw contains *noisy* aggregates
and the decoder, including trace entries that depend on group sizes.

The checked pair/calendar workload measures one sparse physical basis for
$T_a=W^\top Q_a W$ and $D_{ab}=\operatorname{tr}(Q_aK_b)$, where $W=[X,y]$.
Equality probes $Q_a$ divide by the original group size. The identity
probe gives pooled OLS. For $n$ endpoints and $q$ components, the logical
covariance prefix stores $q n(n+1)/2$ upper-triangular $T$ entries followed
by $q^2$ ordered $D$ entries. Reordered views canonicalize the endpoint pair
in $T$, but never transpose $D$: its normalization depends on the outer
component. The sparse physical basis still shares requests only via checked
moment identities. Mixed tag 13 identifies the triangular layout; tag 11
still reads the original square layout, including its original panel offset.
In the four-endpoint, six-component regression fixture, this reduces the
logical decoder from 132 to 96 rows without changing the 61-coordinate
physical draw or its calibrated scale.
The fit minimizes $\|D\theta-r\|_2^2$, with
$r_a=c^\top T_a c$ and $c=(-\widehat\beta,1)$. The objective constrains
random blocks to PSD and residual variance to $v\ge 0$ (or $v\ge2|h|$
with lag covariance $h$). The latter bound suffices for any allowed
occupancy but is conservative. Plugging in fitted rather than true fixed
effects, then using noisy $T$ and $D$, introduces bias. This is not
REML, GLS, unbiased estimation or a posterior.

Inspect status, component rank and column-scaled conditioning before
interpreting covariance estimates. The noise ratio compares decoder-implied
RMS perturbation of the weakest normalized $D$ direction with its singular
value, accounting for reused physical coordinates. A ratio of one or more
withholds the estimates; smaller values do not establish identification or
inference validity. The solver also reports insufficient fixed/component
rank, nonconvergence and boundary solutions. Usable fixed estimates survive
covariance failure. Correlations require positive marginal variances.
Only population predictions are returned. `fixed_status` reports an
`invalid_mass` (the intercept fit used its nonpositive-mass fallback),
`fixed_rank`, or both. These flags do not remove the returned population
coefficients, but either one withholds covariance estimates.

Composed fits accept the experimental public option `pooled_gain`.
The compiler scales every physical coordinate supporting the pooled normal
equations, including mass and intercept sums, and globally updates all
aliases of those coordinates. This happens **before** rounding and Gaussian
calibration; the same checked release remains the source for refits and
panels. A gain larger than 1 generally buys better fixed-effect precision at
the expense of other moments. The default 1 retains the original encoding.
The supported gain interval is `[2^-32, 2^32]`, subject to the scaled domain's
finite-range check. See the [precision experiment](experiments/mixed_precision_simulation.md)
and the [original utility experiment](experiments/mixed_regression_simulation.md).

For a scalar product with shared outer and inner keys, the insertion
certificate uses $3bAB$, where $b$ bounds rows per person and $A,B$
bound the two feature products separately. It bounds the normalized Gram
entry directly instead of projecting a whole-Gram norm bound. The compiler
still compares applicable joint certificates, and the finite-range and
rounding checks are unchanged. See the [equal-privacy comparison](experiments/mixed_product_sensitivity.md).

```python
import pandas as pd
import opendp.prelude as dp

rows = pd.DataFrame({
    "id": [0,0,0,1,1,2,2,2], "site": [0,1,0,0,1,1,0,1],
    "slot": [0,1,2,0,3,2,3,1], "x": [2,1,2,0,1,1,0,3],
    "t": [-1,0,1,-1,2,1,2,0], "y": [1,2,4,3,1,2,-2,1],
})
fit = dp.LinearModel(
    "y ~ x + t + (1 + t | id) + (1 | site)", person="id",
    bounds={"x": 3., "t": 4., "y": 4.}, max_units=3, max_rows_per_unit=3,
    time="slot", slots=4, residual_covariance="lag_one", retain_moments=True,
).fit(rows, privacy_unit=dp.unit_of(contributions=1), privacy_loss=dp.loss_of(rho=1e8))
print(fit.variance_components_)
print(fit.predict(pd.DataFrame({"x": [1.], "t": [1.]})))
fixed = fit.refit("y ~ t")                 # no further privacy charge
effects = fit.refit(panel=("within", "between"))
```

```r
library(opendplean)
rows <- data.frame(id=c(0,0,0,1,1,2,2,2), site=c(0,1,0,0,1,1,0,1),
                   slot=c(0,1,2,0,3,2,3,1), x=c(2,1,2,0,1,1,0,3),
                   t=c(-1,0,1,-1,2,1,2,0), y=c(1,2,4,3,1,2,-2,1))
fit <- dp_lm(y ~ x + t + (1 + t | id) + (1 | site), rows,
             unit_of(contributions=1), loss_of(rho=1e8), person="id",
             bounds=c(x=3,t=4,y=4), max_units=3, max_rows_per_unit=3,
             time="slot", slots=4, residual_covariance="lag_one", retain_moments=TRUE)
summary(fit)
predict(fit$model, data.frame(x=1,t=1))
fixed <- dp_lm_refit(fit, formula=y ~ t)
effects <- dp_lm_refit(fit, panel=c("within", "between"))
```

Refitting selects both $D$ axes and the covered $T$ entries on the original
physical draw. A fixed-only formula selects the pooled Gram. Within and
between views require person-intercept products; an external group
intercept or person slope alone does not cover them. Projection does not
run a solver. A mixed formula projection narrows coverage for subsequent
refits and keeps the original draw, decoder coordinates and scale. Use
the original mixed release for panel requests. For a panel refit, an
out-of-range rounded statistic makes only dependent effects unavailable.

To fit covariance and panels together, supply `panel=("pooled", "within", "between")`
in Python or `panel=c("pooled", "within", "between")` in R when planning the
composed covariance formula. The result is named `mixed`, `pooled`, `within`,
and `between` (or just the requested subset following `mixed`). All consume
one draw. A covariance failure does not discard the panel fits. The planner
adds only uncovered person products; it does not add a person random effect
to the covariance model. For `y ~ x + (1 | site)` in the four-row test, three
person products extend the release from 10 to 13 coordinates. At two rows per
person and bounds 4 and 16, the distance-one certified bound is 1672.31 for
site-only and 1753.90 jointly. For `y ~ x + (1 + x | id)`, adding the three
panels leaves the encoding, decoder and privacy map unchanged. An
[equal-loss simulation](experiments/mixed_panel_composition.md) compares
fusing with direct-sum and separately accounted releases. The fused release
improved covariance RMSE on that seed but had a large between-slope outlier.

On the ragged calendar test fixture, the high-level plan and the low-level
covariance workload both produce 61 physical coordinates and identical
sparse decoder rows. Their sensitivity maps at distances 0, 1 and 2 are
approximately `1.9132e-11`, `1876.40534` and `3752.81068`. At whole-person
add/remove distance one and ρ=1, both checks pass at Gaussian scale
`1326.8189401723341` and fail at the preceding binary64 value.

For ordinary formulas, request `response_gram=True` or
`response_gram=TRUE` when residual cross-products are needed.
The additional response block is included in Gaussian calibration
unless its coordinates already share the existing workload. The
native postprocessor evaluates the actual residual Gram
$Y^\top WY-B^\top X^\top WY-Y^\top WXB+B^\top X^\top WXB$ from
the released statistics and the returned coefficients. This expression
also applies to ridge and to clipped designs in their training
coordinates. Noise can leave the result indefinite.

```python
from itertools import product

rows = pd.DataFrame(
    [(x, z, 1+x+2*z, 2-x+z, 1+(x > 0)) for x, z in product((-1., 1.), repeat=2)],
    columns=["x", "z", "a", "b", "w"],
)
fit = dp.LinearModel(
    "a + b ~ x * z", weight="w", bounds={"x": 1., "z": 1., "a": 5., "b": 5., "w": 2.},
    max_rows=8, response_gram=True, retain_moments=True,
).fit(rows, privacy_unit=unit, privacy_loss=loss)
ridge_path = fit.refit(penalties=(.25, 2.))
projected = fit.project("b ~ x * z", response_gram=True)
ridge_b, = projected.fit(2.)
residual_crossproducts = projected.residual_crossproducts(ridge_b)
```

#### Explicit row workload examples

The examples use public synthetic rows, an explicit privacy allowance and
one Gaussian draw per example. Prediction takes public inputs.

```python
import math
import opendp.prelude as dp
from opendp.fitting import LinearModel, bind_fit, fit_moment_requests

columns = ["x1", "x2", "y1", "y2", "u"]
domain = dp.moments_domain([(1, 2.), (1, 2.), (1, 6.), (1, 3.), (1, 1.)], max_rows=4)
ols = LinearModel("y1 + y2 ~ x1 * x2", columns=columns)
ridge = LinearModel("y1 + y2 ~ x1 * x2", columns=columns, alpha=.125)
requests = fit_moment_requests(domain, models=[ols])
tx, views = dp.t.compile_moment_views(domain, dp.symmetric_distance(), consumers={
    "linear": requests,
    "sum_u": [{"blocks": [(1., [4])]}],
})
plan = bind_fit(tx, models=[ols, ridge])
distance = 2
budget = dp.PrivacyBudget(zCDP=(.5, 0.))
sigma = math.nextafter(float(tx.map(distance)), math.inf)
measurement = tx >> dp.m.then_gaussian(scale=sigma)
assert measurement.check(distance, budget)

rows = [[[-1.], [-1.], [1.], [0.], [.25]], [[-1.], [1.], [2.], [-1.], [.5]],
        [[1.], [-1.], [4.], [3.], [0.]], [[1.], [1.], [0.], [2.], [-.5]]]
draw = measurement(rows)
sum_u, = views["sum_u"](draw)
released = plan.moments_from_release(draw, scale=sigma)
least_squares, reg = plan.fit_from_moments(released)
new_ridge, = released.fit(.25)
predictions = new_ridge.predict([{"x1": 2., "x2": -1.}])
named = reg.named_coefficients
```

Use `compile_fit` for a standalone plan with explicit moment retention.
Ordinary estimator `fit` returns the estimator itself and installs its
released state only on success.

```r
library(opendplean)

domain <- moments_domain(c(x1=2, x2=2, y1=6, y2=3), max_rows=4)
formula <- cbind(y1, y2) ~ x1 * x2
plan <- dp_lm_plan(formula, domain)
budget <- privacy_budget(zCDP=c(.5, 0))
sigma <- binary_search_param(function(scale) dp_lm_measurement(plan, scale), 2, budget)
measurement <- dp_lm_measurement(plan, sigma, retain_moments=TRUE)
stopifnot(check(measurement, 2, budget))

rows <- data.frame(x1=c(-1,-1,1,1), x2=c(-1,1,-1,1), y1=c(1,2,4,0), y2=c(0,-1,3,2))
fit <- invoke(measurement, rows)
ridge <- dp_lm_refit(plan, fit$moments, alpha=.125)
named <- coef(ridge)
predictions <- predict(ridge, data.frame(x1=2, x2=-1))
```

`dp_lm_plan` and `dp_lm_measurement` expose manual calibration and moment
retention in R. For an existing R monomial workload, pass its transformation
to `dp_lm_plan` and tag the noisy vector with `dp_lm_moments`. A plan can
include additional monomials through `extra`. Use `dp_moment_view` for their
answers on that same vector. To specify weights in either language,
declare the weight field nonnegative and pass its public name as `weight`.

Fitting requests the feature Gram and feature–response cross-products.
An intercept also requires the total weight or count and the feature and
response sums. Fixed-size unweighted plans use their public count. Weighted
plans use the released mass even below one. A nonpositive released weighted
mass with an intercept is a reconstruction failure after release and carries
the original privacy charge. R and Python surface this failure without
retrying. Rows are never dropped.

The native solver centers the released moments for an intercept, shares
one eigensystem across responses and penalties, and clips negative scatter
eigenvalues for ridge. The penalty applies to the sum-of-squares objective
and the intercept is unpenalized. At zero penalty the solver returns the
minimum-norm solution in directions with eigenvalues strictly above
`max(1, p) * max(abs(eigenvalues)) * 2^-46` in scatter units. Effective rank
counts those directions. Near that threshold or in ill-conditioned
problems, numerical errors and release noise can change rank and coefficients.

The native checker validates each statistic against the actual physical
monomial and its scale, choosing the largest absolute coefficient among
compatible single-coordinate aliases. Tagged releases record the domain,
response and predictor roles, count convention and weight. Lean checks
moment stability, alias semantics and preservation of the Gaussian map
and certification. The eigensolver and accuracy of fitted parameters are
validated numerically.

#### Joint formula fits

On ordinary bounded rows, a named mapping of formulas in Python or named
list of formulas in R can be fitted from one Gaussian moment release. If a
requested formula covers all consumers, the existing covering plan is used.
Otherwise the joint plan retains the union of requested weighted products.
Term identity includes all factors and their multiplicities, including any
weight, but does not depend on predictor or response roles. For example,
`y ~ x` with a retained response square can supply `x ~ y` on the same rows.
Joint equations may use different weights and different subsets of the public
factor columns. A public row count never substitutes for a private weight sum.
A clipped union requires an identical ordered basis and clipping map.

Bare formulas inherit the outer `alpha`, `penalty_matrix` and `response_gram`.
A Python single-formula `LinearModel` or an R `dp_equation()` owns those
options, including zero and false. A configured equation inherits the shared
weight unless it selects another declared nonnegative scalar field or opts out
with `weight=False` in Python or `weight=NULL` in R. Other settings belong on
the shared fit.
Configured equation results are named in plan order, and a numerical failure
is represented by `None`/`NULL` without retrying or disturbing other solves.

```python
models = {"a": dp.LinearModel("y ~ x + z", response_gram=True),
          "b": "u ~ x + w", "ridge": dp.LinearModel("y ~ x + z", alpha=2)}
fit = dp.LinearModel(models, bounds=bounds, max_rows=1000, retain_moments=True)
fit.fit(data, privacy_unit=unit, privacy_loss=loss)
coefficients = fit.named_coefficients
refit = fit.refit("y ~ x", alpha=1.)
```

```r
models <- list(a = dp_equation(y ~ x + z, response_gram=TRUE),
               b = u ~ x + w, ridge = dp_equation(y ~ x + z, alpha=2))
fit <- dp_lm(models, data, unit, loss, bounds=bounds, max_rows=1000, retain_moments=TRUE)
coef(fit$model$a)
dp_lm_refit(fit, formula=y ~ x, alpha=1)
```

Each projected noise view retains its sparse decoder into the same physical
draw. For decoder rows `L1` and `L2` and Gaussian scale `sigma`, ideal
cross-covariance is `sigma^2 L1 L2ᵀ`.

#### Instrumental variables

An ordinary unweighted formula may contain one `iv(d, z1 + z2)` or
`iv(d1 + d2, z1 + z2 + z3)` term. Controls and an optional intercept enter
both designs. Endogenous fields, response and excluded instruments must be
distinct numeric columns, with at least as many excluded instruments as
endogenous fields. IV rejects weights, penalties, design clipping,
and grouped domains. Its reduced-form summary contains only the
instrument Gram and its cross-products with the endogenous variable and
response. Other equations may share that release.

```python
from itertools import product
import pandas as pd
import opendp.prelude as dp

data = pd.DataFrame(product((-1., 1.), repeat=4), columns=["x", "z1", "z2", "v"])
data["d"] = data.x + data.z1 + 2*data.z2 + data.v
data["y"] = 1 + 2*data.x + 3*data.d + 2*data.v + 2*data.z1 - data.z2
bounds = {"x": 1., "z1": 1., "z2": 1., "d": 5., "y": 21.}
equations = {"iv": "y ~ x + iv(d, z1 + z2)",
             "first": "d ~ x + z1 + z2", "ols": "y ~ x + d"}
fit = dp.LinearModel(equations, bounds=bounds, max_rows=16, retain_moments=True)
fit.fit(data, privacy_unit=dp.unit_of(contributions=1), privacy_loss=dp.loss_of(rho=1e8))
iv = fit.state_["iv"]
one_instrument = fit.refit("y ~ x + iv(d, z1)")
```

```r
library(opendplean)
data <- expand.grid(x=c(-1,1), z1=c(-1,1), z2=c(-1,1), v=c(-1,1))
data$d <- with(data, x + z1 + 2*z2 + v)
data$y <- with(data, 1 + 2*x + 3*d + 2*v + 2*z1 - z2)
bounds <- c(x=1, z1=1, z2=1, d=5, y=21)
equations <- list(iv = y ~ x + iv(d, z1 + z2), first = d ~ x + z1 + z2, ols = y ~ x + d)
fit <- dp_lm(equations, data, unit_of(contributions=1), loss_of(rho=1e8),
             bounds=bounds, max_rows=16, retain_moments=TRUE)
coef(fit$model$iv)
coef(dp_lm_refit(fit, formula=y ~ x + iv(d, z1)))
```

The native solver uses symmetric eigensolves for the instrument Gram and
projected structural Gram. Every eigenvalue must exceed the existing cutoff
`max(abs(eigenvalue)) * max(1, dimension) / 2^46`. An indefinite or singular
system produces an unavailable IV result while other equations remain
available. This numerical rank check does not assess instrument strength or
validity. Prediction uses the observed endogenous variable and controls.
Request `response_gram` for structural residual cross-products. The original
noisy structural Gram is retained and used for that calculation. No IV
standard errors or weak-instrument diagnostics are provided.

#### Additional regression consumers

| Consumer | Python | R | Requirements |
| --- | --- | --- | --- |
| Descriptive summary | `fit.summary("a")` | `summary(fit, equation="a")` | Retention for conditioning; equation-local response Gram for residuals and R² |
| Prespecified linear contrast | `fit.contrast([0, 1, 0], equation="a")` | `dp_lm_contrast(fit, c(0,1,0), equation="a")` | Retained, full-rank, ordinary unweighted OLS; positive residual degrees of freedom and response Gram for intervals |
| Offset | `"y ~ x + offset(o)"` | `y ~ x + offset(o)` | Ordinary single-response least squares, numeric bounded offset |
| Quadratic penalty | `LinearModel(..., penalty_matrix=P)` | `dp_lm(..., penalty_matrix=P)` | Finite symmetric PSD matrix in ordered expanded slope axes |
| Person panel | `panel=("pooled", "within", "between")` | `panel=c("pooled", "within", "between")` | One unweighted response on a protected-person domain |
| Conditional temporal regression | `LinearModel("y ~ lag(y, 1) + x", person="id", time="slot", slots=12, ...)` | `dp_lm(y ~ lag(y, 1) + x, ..., person="id", time="slot", slots=12)` | Whole-person adjacency; complete windows; numeric OLS, ridge and 2SLS; public history prediction only |
| Composed covariance (experimental) | `LinearModel("y ~ x+t+(1+t \| id)+(1 \| site)", person="id", ...)` | `dp_lm(y ~ x+t+(1+t \| id)+(1 \| site), ..., person="id")` | Unweighted pooled OLS; private numeric slopes, crossed and nested grouping, optional lag-one residual covariance |

### Conditional temporal regression

`lag(y, 2)` means the value exactly two public slots earlier in the same
protected person's record, not two rows earlier. Every required slot,
including the target, must occur exactly once. A lag of two does not by
itself require lag one. Equations with different required offsets use
separate samples, but share one calibrated Gaussian release. This is not
`residual_covariance="lag_one"`, raw pairwise occupancy, or Yule–Walker.

Lean aligns each person independently, using a sparse occupied-slot
index with duplicate markers. Packed windows cache source row indices and
read each operand through the same checked field reader used by calendar
reductions. For positive offsets `L`, public row cap
`b` and slot count `S`, the aligned cap is `min(S - max(L), b - |L|)`
(with subtraction truncated at zero and `max(∅) = 0`). The earliest usable
target has `|L|` distinct predecessors before every usable target. The
aligned row count is private. The checked grouped moment compiler
shares selected products within each offset set and combines the plans
on the input person domain before calibration. Python's
`compile_moment_views` also accepts `{"window": (lags, factors)}` on that
domain, where a factor is `(field_index, component_index, offset)` and an
empty factor list requests complete-window mass. Compile these separately
from raw calendar requests.

Retained temporal reads first match the whole sample, then translate each
factor of a requested product to the source field basis. Lean checks the
selected source term against that translation, retaining repeated factors
and target order. Thus a reordered weighted equation can reuse the same
draw; an equation requiring a different set of offsets cannot read those
statistics as if they came from its own sample.

```python
fit = dp.LinearModel(
    {"arx": "y ~ lag(y, 1) + x", "ar2": dp.LinearModel("y ~ lag(y, 1) + lag(y, 2)", alpha=.25)},
    person="id", time="slot", slots=12, max_units=1000, max_rows_per_unit=8,
    bounds={"y": 4., "x": 1.}, response_gram=True, retain_moments=True,
).fit(rows, privacy_unit=dp.unit_of(contributions=1), privacy_loss=dp.loss_of(rho=1.))
fit.predict_temporal([(4, {"x": .2})], [(3, {"y": 1.})], equation="arx")
fit.refit("y ~ lag(y, 1) + x", alpha=.5)
```

```r
fit <- dp_lm(list(arx=y ~ lag(y,1) + x, ar2=dp_equation(y ~ lag(y,1) + lag(y,2), alpha=.25)),
             rows, unit_of(contributions=1), loss_of(rho=1),
             person="id", time="slot", slots=12, max_units=1000, max_rows_per_unit=8,
             bounds=c(y=4,x=1), response_gram=TRUE, retain_moments=TRUE)
dp_lm_predict_temporal(fit, data.frame(slot=4,x=.2), data.frame(slot=3,y=1), equation="arx")
dp_lm_refit(fit, formula=y ~ lag(y,1) + x, alpha=.5)
```

Numeric interactions, multiple responses, contemporaneous nonnegative
weights and quadratic penalties use the existing least-squares semantics.
With publicly declared factor levels and fallback, use `factor(g)` or
`factor(lag(g, 1))`, including in interactions such as
`x * factor(lag(g, 1))`. The ordinary factor coding and hierarchy rules
apply to these terms. Factors may be controls in 2SLS; the endogenous
variables and excluded instruments must still be numeric.
Named equations can inherit, override, or opt out of the shared weight.
Temporal IV is unweighted and unpenalized and can share a draw with weighted
least squares; `first_stage=True` (R: `TRUE`)
in a retained IV refit uses the same windows. Lagging a regressor or
instrument does not establish exogeneity or remove omitted-person bias.
A natural AR(1) refit cannot reuse an AR(2)-only draw: it needs its own
window support. Compatible projections preserve the original draw,
decoder and scale. Summaries describe the released conditional fit;
`invalid_mass` flags a nonpositive noisy mass. Independent-row contrasts
and private rowwise prediction are unavailable.

Public forecasts accept explicit target times, exogenous inputs and
history for one trajectory per call. If the declared person column is
supplied, its identifiers must agree across targets and history. The
forecasts return results in input target order and flag missing or
ambiguous history. Opt-in recursive prediction feeds back earlier
predicted responses within the same equation, not observed responses at
forecast slots. It uses no retained histories and does not imply
stationarity. No joint random effects, dynamic-panel correction or
confidence intervals are provided for temporal formulas. See the
[paired joint-versus-split simulation](experiments/temporal_regression_simulation.md)
for utility at equal whole-person privacy loss.

An offset fits the contrast `y - o` of the released response columns and
adds `o` back for public named-row prediction. It has no coefficient axis.
`offset_moments(state)` / `dp_lm_offset_moments(moments, model)` provide the
selected contrast statistics and their composed decoder. Certified rowwise
offset prediction is not supported. The response Gram, if
requested, includes the cross-product needed to evaluate the residual on
that same contrast. The quadratic penalty uses the ordinary repaired
scatter, unpenalized intercept, and solver rank cutoff. Symmetry and PSD
are checked **exactly** on the supplied binary64 matrix, with no PSD
validation tolerance. Scalar multiples of the identity use the scalar
ridge path. Changing only the penalty consumes no extra privacy budget.

Panel fits use the same grouped protection and caps as `(1 | person)`.
Between replaces the within-row Gram by the person-sum Gram weighted by
inverse group size; its regression on group means is weighted by group
size. Within subtracts those products from pooled products and drops the
intercept algebraically. No person coefficients or identifiers are
returned. Within only predicts paired changes (`predict_change` /
`dp_lm_predict_change`); between predicts from means of **expanded design
columns** (`predict_group_means` / `dp_lm_predict_group_means`), not from
products of raw means. A matching retained random-intercept release can
supply all three. A pooled-only release cannot supply person products.
Within summaries report deficient rank and, when the retained decoder and
scale are available, the relative Gram-noise diagnostic. This implementation
does not directly measure precomputed demeaned cross-products, so no such
equal-budget utility comparison is reported.

Contrasts target the regression of the bounded training variables and
assume a fixed design specification, independent homoskedastic rows, and
independent mechanism noise. Weights follow coefficient order (intercept
first). The native solver differentiates against the selected upper
triangle, scatter-adds through the retained decoder, and returns the
physical derivative; these derivatives add for contrasts of the same draw
before squaring for noise variance. No cross-equation sampling covariance
is estimated. The DP component needs no response Gram. Sampling variance
needs public or retained mass (no-intercept variable-size plans do not
retain mass) and a usable response Gram. Unknown noise scale is not zero.
The plug-in interval is first-order normal at nonzero scale and Student at
known zero scale under Gaussian errors (Python uses optional SciPy).

The screen requires an unchanged full-rank positive solve, and rejects a
contrast when the RMS Frobenius Gram perturbation is above 5% of the
smallest eigenvalue after diagonal equilibration. It also withholds
intervals when the first-order residual scatter noise SD exceeds 10% of
released residual scatter. These are observable heuristic screens and
can affect coverage; they do not establish finite-sample coverage or
support adaptive inference. See the [simulation report](experiments/regression_contrast_simulation.md).
Raw residuals can be indefinite; descriptive
R² is unavailable for invalid scatter, and uses uncentered response
squares for no-intercept fits.

#### Joint vector and formula fits

`compile_fit` accepts vector and formula models together on ordinary rows
without factor expansion or design clipping. If no requested layout covers
all consumers, the planner compiles one union of their weighted products.
A full Gram supplies its diagonal without adding duplicate squares. A
scaler or PCA can share a release without declaring a response. Vector
models use `feature` and `response`, with an explicit scalar response
required for vector ridge. A weighted formula can share the release, but
its weighted products do not stand in for unweighted products. Each
consumer keeps its ordered axes and solver options, including the intercept
and standardization. Fresh fits and refits of multi-consumer plans keep
unavailable estimators (such as a PCA variance outside binary64 range or a
fit with nonpositive noisy weight mass) as `None` in their original positions.
This also applies to vector-only and formula-only collections (R named
formula lists use `NULL`). A valid requested retained draw is returned even if
all fits are unavailable, including for standalone strict fits. In that case a
strict fit without retention still errors; a malformed physical result is not
returned as a retained draw. Nothing is sampled again. A projected summary
can refit only the consumers it still covers; it keeps the original draw's
decoder coordinates and scale.

```python
import opendp.prelude as dp
from opendp.fitting import LinearModel, PCA, Ridge, StandardScaler, compile_fit

rows = [[[0., 1.], [1.]], [[1., 0.], [3.]], [[2., -1.], [2.]],
        [[0., 0.], [0.]], [[1., 1.], [2.]], [[-1., 1.], [1.]]]
domain = dp.moments_domain([(2, 4.), (1, 6.)], max_rows=6, fixed=True)
linear = LinearModel("y ~ x1 + x2", columns={"x1": (0, 0), "x2": (0, 1), "y": 1},
                     alpha=.125)
plan = compile_fit(domain, models=[StandardScaler(), linear, PCA(1), Ridge(.125)],
                   feature=0, response=1)
assert plan.transformation.output_domain.size == 8

# One Gaussian draw on public example rows, with optional retention.
states, moments = plan.make_measurement(scale=.125, retain_moments=True)(rows)
assert states == plan.fit_from_moments(moments)
formula, = compile_fit(domain, models=[linear]).fit_from_moments(moments)
assert formula.coef_ == (states[3].coef_,)
```

To include unrelated statistics, pass `fit_moment_requests` and the other
consumers to `dp.t.compile_moment_views`, then call `bind_fit` on the
resulting transformation. `moments_from_release` tags the checked fit
statistics from that workload's noisy vector, and the other views can
read their coordinates from the same vector.

The bounded-row planner uses the same native requests for standalone fitting
and shared workloads. A polynomial view of a single monomial can reuse a
coordinate already emitted by a structured block. For example, the reversed
product `x2*x1` can read the compact Gram entry for `x1*x2`. Its decoder uses
the exact rational inverse of the encoded off-diagonal scale. A list of
polynomial coordinates can reuse those entries and request new ones together.
Distinct explicit field-block allocations keep their calibrated scales.

#### Precision for complete scalar second moments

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

#### Factors with public levels

Declare each categorical slot and its ordered string vocabulary in the
bounded-row domain. The first level is the default reference. The required
fallback `other` can be any declared level. It receives all missing and
unmatched labels, including labels from a dataframe categorical column.
The adapters use labels, independent of dataframe category codes or order.
They retain unused public levels and every row. The vocabulary and bounds
are public and must be chosen before accessing the data.

```python
import opendp.prelude as dp
from opendp.fitting import compile_fit

schema = {"g": {"levels": ["B", "C", "A"], "reference": "A", "other": "C"}}
bounds = {"g": None, "x": 2., "y": 4., "w": 2.}
rows = [{"g": g, "x": float(x), "y": float(y), "w": float(w)}
        for g, x, y, w in [("A", -1, -1, 1), ("B", 0, -1, 2), ("C", 1, 3, 1),
                           ("A", 1, 3, 2), ("C", 0, 4, 1), ("B", 2, 1, 1)]]
domain = dp.moments_domain(bounds, max_rows=8, fixed=False, nonnegative=["w"], schema=schema)
model = dp.LinearModel("y ~ x * factor(g)", weight="w", alpha=1.)
plan = compile_fit(domain, models=[model])
assert plan.transformation.output_domain.size == 15
model.fit(rows, domain=domain, privacy_unit=dp.unit_of(contributions=1),
          privacy_loss=dp.loss_of(rho=2.**16))
print(model.predict([{"g": "C", "x": 2.}]))
```

```r
library(opendplean)
schema <- list(g = list(levels = c("B", "C", "A"), reference = "A", other = "C"))
rows <- data.frame(g = c("A", "B", "C", "A", "C", "B"),
                   x = c(-1, 0, 1, 1, 0, 2), y = c(-1, -1, 3, 3, 4, 1),
                   w = c(1, 2, 1, 2, 1, 1))
domain <- moments_domain(c(g = NA, x = 2, y = 4, w = 2), max_rows = 8,
                         fixed = FALSE, nonnegative = "w", schema = schema)
model <- dp_lm(y ~ x * factor(g), rows, domain = domain, alpha = 1, weight = "w",
               privacy_unit = unit_of(contributions = 1), privacy_loss = loss_of(rho = 2^16))
predict(model, data.frame(g = "C", x = 2))
```

With an intercept, a factor main effect contributes nonreference indicators
in declared level order. Without an intercept it contributes all indicators.
A matching global numeric product makes its interaction contribute
nonreference deviations. A standalone interaction contributes a slope for
every level. The planner collects and normalizes terms before applying
these rules. Predictor groups follow formula order, with `*` inserting both
main effects before the interaction and an explicit `:` denoting a product.
The example names are `(Intercept)`, `x`, `factor(g)[B]`, `factor(g)[C]`,
`x:factor(g)[B]`, and `x:factor(g)[C]`. The grammar accepts categorical and
numeric products, including repeated numeric factors. Weights and
responses must refer to numeric columns.

Ordinary row formulas can use multiple declared factors, for example
`y ~ factor(g) * factor(h)`. These models require an intercept and
hierarchical interactions: all lower-order terms obtained by removing a
factor must be present. Lean checks this per equation, before building a
joint workload. Two no-intercept equations with one factor each can share a
joint workload even though a single equation using both would require an
intercept. Joint row formulas use the union of their factors in public
source-column order, with one set of certified factor maps. Unclipped row
workloads with scalar numeric fields can use structured partitions across
several factors. The existing polynomial planner remains the fallback for
non-scalar numeric components or an oversized partition.

```python
schema = {"g": {"levels": ["A", "B"], "other": "B"},
          "h": {"levels": ["C", "D"], "other": "D"}}
domain = dp.moments_domain({"g": None, "h": None, "y": 10.},
                           max_rows=8, fixed=False, schema=schema)
model = dp.LinearModel("y ~ factor(g) * factor(h)", retain_moments=True)
```

The adapter supplies exact binary64 codes 0 through K−1 in a dedicated
scalar slot. Lean interprets any fractional or invalid code as the same
public fallback. `FitFactor.makeRows?` appends a nonnegative, radius-one
field and preserves the source fields and symmetric edit bound.
`FitFactor.row_identities` verifies sum one, squared norm one, idempotence
and pairwise exclusivity. The mapped fit binder checks the row-map origin,
field positions and vocabulary before using those identities. A generic
radius-one vector can represent soft memberships and keeps all its products.
A tagged summary records the vocabulary, reference, fallback, field roles
and expanded design so refits require compatible labels as well as shape.

The workload groups required monomials by their numeric factors, including
any weight. Within each group it allocates partitions only for maximal
observed indicator supports; unrelated factor sets do not induce a joint
Cartesian product. A pooled-only monomial, such as an ungated response
square, stays pooled. Repeated occurrences of one indicator share a
statistic, and a product of distinct levels of the same factor uses an
empty decoder row. The sparse decoder checks each partition read and uses
the one-hot identities to certify reads that sum over unused levels. Gated products use whole partition blocks with the
existing angular and numerical bounds. Selected vector components use a
certified slice of a product, which evaluates one coordinate per level
and uses the full product geometry only in the certificate. Pooled-only
terms keep their allocation. For example a main-effects fit needs level
mass, x and y sums, plus pooled x² and xy. Fixed unweighted mass remains
public. In the weighted example the complete interaction uses five
coordinates per level and the pooled response Gram adds one coordinate.

The exact sparse decoder lifts the partitioned statistics into the
requested coefficient basis before solving. Pooled statistics can sum
noisy level entries and may have greater variance than a separately
allocated pooled statistic. Repeated entries share the physical Gaussian
coordinate and cross-level zeros have zero ideal noise variance. These
identities concern exact monomials and ideal noise. The native evaluation
and final decoding have their own binary64 rounding. Ridge penalizes the
requested coefficients with only a declared intercept exempted. The
physical release grows linearly in K for the complete scalar interaction.
The logical Gram and solver can still be dense.

On the weighted two- and three-factor fixtures in
`tests/moment_pair_compiler.lean` (64 bounded rows, response Gram included),
the structured basis matched the polynomial fit moments exactly on the
fixture inputs. For both the single and joint layouts, the physical width
and certified one-addition L2 map were:

| Factors | Physical width, polynomial → structured | L2 bound, polynomial → structured |
| --- | ---: | ---: |
| 2 | 53 → 33 | 97.719 → 64.133 |
| 3 | 127 → 61 | 130.042 → 64.133 |

These are workload and calibration checks, not timing or estimator-utility
measurements.

A mapped joint layout records the bounded input, factor coding, and any
ordered terms and affine parameters used for clipping separately from the
consumer summaries. A certified joint row map can therefore bind a workload
for different responses when its map is identical. Matching output bounds
alone is not enough: for example, different centers with the same clipping
radius produce different maps. Lean still reads the legacy mapped-joint tag.

When a bounded row specification needs different maps (for example, two
clipping radii, or clipped regression and unclipped PCA), Lean groups
compatible consumers into blocks. It checks each block's workload on the
same input space and concatenates the physical vectors before one Gaussian
measurement. Each direct sum uses an outward-rounded square root of the sum
of the squared child stability bounds at that input distance; these bounds
already include each child's numerical allowance. A multi-map release has
`blockwise` coordinates. Each projection selects a complete compatible
summary from one visible block and keeps its original noise coordinates. It
cannot use the retained physical draw to recover siblings. The packed path
checks the shared lane-to-marker binding before compiling any block, then
reads the original buffer and exact discrete lanes by row index. The moment
program's physical layout, rounding schedule, and certified map are unchanged.
Factor readers cache levels rather than one-hot row arrays. Clipped blocks
still evaluate the needed logical fields for each row and cache the derived
clipped field; they do not build a full logical input row list. This is not a
claim of fused reduction or improved timing across maps. A multi-map plan does not expose a single
`design_rows` transformation or accept extra monomials with unspecified map.

In Python use `plan.mapped_requests` with `plan.design_rows.output_space`.
In R use `dp_moment_workload(output_domain(plan$design_rows),
requests = plan$mapped_requests)`. On packed input, explicit `design_rows`
decodes and transforms one row at a time, materializing only the final
logical-row dataset when called directly. A custom workload can add consumers
and bind back using the same certified `design_rows`. For a supported packed
design and native row moment program, the binder uses Lean evaluator proofs
to run that exact program on indexed operands, without constructing the final
logical-row dataset. The physical blocks, rounding order, stability map,
and decoder are unchanged. Other transformations retain ordinary checked
composition; decoder metadata alone does not qualify a workload for indexed
execution. The mapped requests
expose primitive partition coordinates for other consumers. Use the
fitting summary to access the treatment reconstruction. For predictions
on protected rows, Python's Context accepts `query.sklearn(model, method="predict")`
with a fitted estimator or a refitted linear state. R exposes `dp_lm_predict_rows(model, domain)` for composition into a protected
query. Both prediction paths use the fitted label mapping and original
predictor terms. With `design_clip`, the factor map runs first, the complete
expanded design is clipped, and the final vector uses the ordinary compact
Gram without factor-specific rewrites. The clipping center and scale follow
the same expanded predictor order.

#### Fit submodels from a retained release

A covering formula can supply compatible predictor and response selections
in any target order. The planner chooses a covering formula from the
requested models, wherever it appears, and retains its layout as the release
tag. A covering or joint source builds one term index for its consumers.
Coverage checks and fits share that index, but each read still verifies the
ordered weighted products it selects. An exact duplicate term resolves to
the first source slot. Each fit selects the needed sums and matrix entries
before centering and spectral repair. Equal target layouts share an
eigensystem across penalties.
Ordinary and grouped linear penalty paths preserve their order and report
unavailable fits as `None` (Python) or `NULL` (R). For example, an OLS
coefficient outside binary64 range does not prevent a finite ridge fit
on the same draw. A strict single-penalty refit can still raise.
In R, make one covering release and pass it to each target plan.

Using the public weighted factor example above, the full interaction covers
the numeric-only model, the factor main effects and the intercept alone.

```python
smaller = dp.LinearModel("y ~ x", weight="w")
joint = compile_fit(domain, models=[smaller, model])
states, source = joint.make_measurement(scale=.125, retain_moments=True)(rows)
target = compile_fit(domain, models=[smaller])
assert target.fit_from_moments(source) == states[:1]
projected = target.project_moments(source)
assert len(projected.statistics) == 5 and projected.noise.view.size == 15
(slope_fit,) = projected.fit(1.)
predictions = slope_fit.predict([{"x": 2.}])
```

```r
covering <- dp_lm_plan(y ~ x * factor(g), domain, weight = "w")
source <- invoke(dp_lm_measurement(covering, .125, retain_moments = TRUE), rows)$moments
target <- dp_lm_plan(y ~ x, domain, weight = "w")
fitted <- dp_lm_refit(target, source)
projected <- dp_lm_project(target, source)
stopifnot(length(projected$statistics) == 5, projected$noise$size == 15)
predict(dp_lm_refit(target, projected, alpha = 1), data.frame(x = 2))
```

Refits and projections use the retained release alone. Lean checks the
original domain, roles, weight, count convention and expanded design. An
intercept requires its sums, and a response Gram requires its source block.
Factor terms require the same source column, vocabulary, reference and fallback.
An unclipped formula can select any covered subset of factors, including when
the indicators have different appended field positions in the target.
Noncovering joint equations share the physical coordinates they request, but
do not authorize additional cross-equation statistics. For example, a joint
release for `y ~ factor(g)` and `u ~ factor(h)` does not authorize
`y ~ factor(h)`. Clipped formulas can share a release only if the full ordered
predictor basis, factor definitions, center, scales and radius agree. They
share the clipping map before computing moments; projection never re-clips
rows. A projection can only select entries still present in its source.

Ordinary, joint, and grouped fits bind the visible rounded cache through
one checked reader. It checks the cache width and coordinate validity before
selecting slots, keeps unavailable coordinates local to their readers, and
uses the same ordered release selection as physical decoder views. It does
not recompute cached statistics from the draw. Projection copies the logical
binary64 statistics and selects the same rows
of the source's sparse decoder. For source decoder `L` and selection `P`,
the projected decoder is `PL`, with the original physical width and Gaussian
scale. Projections from the same draw have ideal cross-covariance
`sigma² P1 L Lᵀ P2ᵀ`. Their pooled statistics can retain noise from several
factor levels. The standalone target workload can allocate different
coordinates and have a different covariance.

#### Bounded formula design rows

Set `design_clip` to bound the expanded numeric predictors by one public L2
radius before computing moments. Expansion happens first, so `x1*x2` can
contribute the three ordered predictors `x1`, `x2`, and `x1:x2`. Supply center
and scale vectors in that normalized order. Defaults are zero center and
unit scale. Python exposes the order in `plan.design_terms` as field/component
pairs. R exposes it in `plan$term_columns`. The original rows still need to
satisfy the declared source domain.

```python
import opendp.prelude as dp
from opendp.fitting import LinearModel, bind_fit, compile_fit

domain = dp.moments_domain([(1, 3.), (1, 2.), (1, 7.), (1, 2., True)], max_rows=5)
model = LinearModel("y ~ x1*x2", columns=["x1", "x2", "y", "w"], weight="w",
                    design_clip={"radius": 1.5, "center": [1., 0., 2.],
                                 "scale": [2., 1., 2.]})
plan = compile_fit(domain, models=[model])
raw = [[[3.], [2.], [7.], [1.]]] * 5
assert plan.design_rows(raw)[0][-1] == [.5, 1., 1.]

# The mapped product reads a weighted entry of the compact feature Gram.
mapped_cross = {"coordinates": [[(1., [(3, 0), (4, 0), (4, 1)])]]}
workload, views = dp.t.compile_moment_views(*plan.design_rows.output_space,
    consumers={"fit": plan.mapped_requests, "cross": [mapped_cross]})
joint = bind_fit(workload, models=[model], design_rows=plan.design_rows)
assert joint.transformation.output_domain.size == plan.transformation.output_domain.size
```

In R use `dp_lm_plan(y ~ x1*x2, domain, weight="w", design_clip=list(radius=1.5,
center=c(1,0,2), scale=c(2,1,2)))`. The same option is available in `dp_lm`.
A configured plan exposes its row transformation as `plan$design_rows`.
Additional requests can refer to original fields or to the appended field.
When binding an existing mapped workload, supply the certified row
transformation explicitly. Matching field shapes alone cannot establish
which design produced a workload or a retained summary.

For the expanded row `z`, the transformation computes `u = D⁻¹(z − c)` in
exact rationals, where `D` contains the public scales and `c` is the center.
Outside the radius, it contracts all coordinates by the same factor using
an outward rational square root. Each coordinate is rounded toward zero
to binary64. The resulting vector `t` belongs to the L2 ball and the effective
training row in original units is `c + Dt`. The rounded contraction can be
slightly smaller than the exact Euclidean projection. A smaller radius can
reduce sensitivity and increase clipping bias, changing the training
estimand. The intercept, responses and weight stay outside the design clip.

A clipped release has `coordinate_system` equal to `"mapped"`. Its summary
and exact noise views describe `t`. The solver applies the selected feature
scales before fitting so ridge penalizes original-unit slopes. The returned
intercept includes the public center adjustment. Prediction evaluates
the original terms, including interactions, on inference rows. For residual
diagnostics in the mapped coordinates, use intercept `a + cᵀβ` and slopes
`Dβ`, where `(a, β)` is the returned fit.

#### Selected summaries and residual cross-products

Set `response_gram=True` in Python's `fit_moment_requests`, `compile_fit`
or `bind_fit`, or `response_gram=TRUE` in R's `dp_lm_plan`, to include
$Y^\top W Y$. The responses and weight come from the model design. Moment
retention uses the plan's existing selection. Both bindings expose the
same named `summary` fields. An omitted block is `None` in Python or
`NULL` in R. `feature_squares` is available from either a diagonal-only
release or a feature Gram. `feature_response` is response-major. Both
Gram matrices are symmetric. `mass` is the original released count or
weight total, or the fixed public row count when selected and unweighted.
`mass_is_public` identifies the public count. `statistics` remains the
flat tagged release order.

The summary uses the rows entering the moment transformation, including
any public response centering applied to those rows. Given the expanded
design $Z$ with its fitted intercept column, form $A = Z^\top W Z$,
$B = Z^\top W Y$ and $C = Y^\top W Y$. With one column per response in $H$,
the residual cross-product is $C-B^\top H-H^\top B+H^\top A H$.
A noisy residual cross-product can be indefinite. The examples use the
public weighted fixture and a zero Gaussian scale from the repository root.

```python
import csv
import numpy as np
import opendp.prelude as dp
from opendp.fitting import LinearModel, compile_fit

with open("tests/fixtures/linear_models.csv", newline="") as file:
    reader = csv.reader(file)
    columns = next(reader)
    rows = [[[float(value)] for value in row] for row in reader]
domain = dp.moments_domain([(1, 2.), (1, 2.), (1, 6.), (1, 3.), (1, 1., True)], max_rows=6)
model = LinearModel("y1 + y2 ~ x1 * x2", columns=columns, weight="w", alpha=1/8)
plan = compile_fit(domain, models=[model], response_gram=True)
(state,), release = plan.make_measurement(scale=0., retain_moments=True)(rows)
s = release.summary
sx = np.array(s.feature_sums)
A = np.block([[np.array([[s.mass]]), sx[None, :]], [sx[:, None], np.array(s.feature_gram)]])
B = np.vstack((s.response_sums, np.array(s.feature_response).T))
H = np.column_stack((state.intercept_, state.coef_)).T
residual = np.array(s.response_gram) - B.T @ H - H.T @ B + H.T @ A @ H
np.testing.assert_allclose(residual, [[11/54, 91/5400], [91/5400, 23/540]], atol=2e-12)
```

```r
library(opendplean)

rows <- read.csv("tests/fixtures/linear_models.csv")
domain <- moments_domain(c(x1=2, x2=2, y1=6, y2=3, w=1), max_rows=6, nonnegative="w")
plan <- dp_lm_plan(cbind(y1, y2) ~ x1 * x2, domain, weight="w", response_gram=TRUE)
fit <- invoke(dp_lm_measurement(plan, 0, retain_moments=TRUE), rows)
s <- fit$moments$summary
A <- rbind(c(s$mass, s$feature_sums), cbind(s$feature_sums, s$feature_gram))
B <- rbind(s$response_sums, t(s$feature_response))
H <- unname(coef(fit$model))
residual <- s$response_gram - crossprod(B, H) - crossprod(H, B) + crossprod(H, A %*% H)
stopifnot(isTRUE(all.equal(residual, diag(c(25/156, 0)), tolerance=2e-12)))
```

Each release carries `noise` metadata from the actual bound workload.
In Python, `release.noise.view.size` is the physical width and
`release.noise.view.rows` is the checked sparse decoder $L$ in
`statistics` order, with exact rational coefficients. R provides
`release$noise$size` and `release$noise$rows`. R entries use zero-based
physical indices and store the coefficient sign and little-endian 64-bit
numerator and denominator limbs. A public count contributes zero noise.
The symmetric copies of a Gram entry use the same released scalar.

`noise.scale` in Python and `noise$scale` in R record the known Gaussian
standard deviation. For an external vector, supply `scale` to
`moments_from_release` or `dp_lm_moments` when known. An omitted scale
is unknown, distinct from a known scale of zero. A caller-supplied scale
is recorded as provided. Refitting uses the released statistics alone.
The source release carries its original noise metadata across refits.

For two contrasts $u$ and $v$ of one draw, Python's
`release.noise.ideal_covariance(u, v)` computes
$\sigma^2\langle L^\top u,L^\top v\rangle$ using coefficients in
`statistics` order. A physical coordinate scaled by $3/4$ has decoder
coefficient $4/3$. Its logical variance is $16/9$ times the encoded
variance, and the difference of two identical aliases has zero variance.
This covariance describes ideal encoded Gaussian noise before numerical
rounding and excludes sampling uncertainty. Independent draws have
separate noise even when they use the same plan.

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
