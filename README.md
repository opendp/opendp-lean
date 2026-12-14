# OpenDP Lean

Experimental Lean-native implementation of the OpenDP framework, with
machine-checked mathematical contracts and native language bindings.
This is a research prototype, not a production DP release.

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
builds the shared library, and runs native, Python and Rust integration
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

The Python and Rust adapters expose typed scalar and vector domains,
metrics, identity transformations, additive noise, randomized response,
noisy selection and checked computation composition. Python additionally
exposes MultiDP reporting and budgets, foreign constructors, and fixed
pure-DP adaptive composition. The available operations and carrier/metric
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

The generated ABI supplies typed opaque handles; C implements initialization,
ownership transfer and bulk interchange. The native implementation is
authoritative for descriptor compatibility, membership, stability and
privacy accounting. Language adapters handle public constructor syntax,
value interchange and release decoding.

## Extrinsic computations

The Python feature flags are independent, disabled by default, and checked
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

## Trusted execution boundary

Mathematical privacy theorems apply to the stated domain, metric, and ideal
release law. Native execution additionally trusts the Lean kernel and
foundations, compiler, runtime, C shim, foreign-language adapters, and OS
entropy. The finite-refill theorem does not verify OS randomness,
allocation failures, interruptions, timing or other observable resource
behavior. Invalid input rejection is not a private operation on a larger
domain. Foreign execution adds the caller's asserted contracts to the
trusted boundary.

Native callers must initialize once before concurrent use and attach and
detach foreign threads. Returned handles are owned; input handles are
borrowed. Retain an independent reference before sharing ownership, and
keep arguments alive until invocation completes. The shim marks reachable
objects multithreaded before publication. This assumes valid pointers,
lengths and handle kinds, and immutable or properly synchronized objects.
The library is not a sandbox for malicious native callers. Runtime unloading
and reinitialization are unsupported.

The native fixed-budget queryable shares its remaining allocation across
copies, reserves an allocation before release, and does not refund it on
execution failure. Postprocessing exceptions occur after the private
release. The mutable Python accountant rejects overlapping updates and
returns snapshots of completed accounting states.

Linux is the routine verification target. Production side-channel
hardening, broader language/platform support (including R and Windows),
and full OpenDP API parity remain future work.

### Verified field moments

The row-major binary64 domain describes aligned fields by public
(width, L2 radius) pairs and a maximum number of rows. The exact
row count is public by default; use `fixed=False` to allow a variable
number of rows up to the cap. Membership checks whole rows, and
symmetric distance counts row insertions and deletions.

```python
import opendp.prelude as dp

domain = dp.moment_rows_domain([(2, 2.), (1, 1.)], max_rows=2)
moments = dp.t.make_field_moments(
    domain, dp.symmetric_distance(),
    blocks=[dp.t.MomentBlock((0,)), dp.t.MomentBlock((0, 1)),
            dp.t.MomentBlock((0,), off_scale=1.414213562373095)],
)
release = moments >> dp.m.then_gaussian(scale=2.)
```

Input is a flat row-major sequence of binary64 coordinates. The blocks
select full field products (including count, first moments and cross
products) or compact upper-triangular Grams. Their public coefficients
allocate precision. The verified stability map includes both row-product
and sequential summation roundoff. The Gaussian mechanism remains the
existing native mechanism. No extrinsic feature is needed.
