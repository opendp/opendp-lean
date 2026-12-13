# OpenDP Lean — consolidated vertical slice

Experimental candidate for a native, verified OpenDP implementation.
This branch supersedes the earlier finite-seed, list-sampler and indexed
compact-sampler experiments. It has no compatibility obligations to them.
The old branches remain available as historical comparisons.

## Build and test

Install elan and Python 3, then run `bash scripts/build-native.sh` on
Linux or macOS. The pinned Lean toolchain and Lake dependencies supply
the compiler and proof library. GitHub Actions checks the proofs, emits
native C, builds the shared library, checks the generated ABI and runs
Python integration tests. The ABI introspection audits transitive axioms
(only propext, Classical.choice and Quot.sound are allowed).

## Core

- Domain and Metric: independent concrete descriptors, with associated carrier and distance types. MetricSpace supplies relational semantics and value-level compatibility for their pairing.
- Transformation: a deterministic function, stability map, preservation
  and stability proofs.
- Sampler: a compact cursor program with a direct causality proof.
  List traces describe the law; they are not a second implementation.
  Causality, bind, total finite-tape iteration, the Kraft bound and
  normalization are separate results.
- Measure: a directional relation on laws and a guarantee type.
- Measurement: a sampler-valued function with normalization and privacy
  proofs. Independent composition accepts an accounting rule with a
  proof, rather than dispatching on the privacy definition.

Measurements use a single MultiDP guarantee type with independently optional
approximate-DP, analytical profile, Rényi, zCDP and GDP representations.
GDP has mathematical tradeoff semantics; certified executable GDP reporting
is not yet connected. Curves are batched with length-indexed outputs. Approximate DP has a
certified binary64 epsilon and exact rational slack; pure DP uses zero slack.
Budget checks use exact decoding of finite epsilon values. Pure-DP composition
adds the finite pure certificates with
upward rounding of epsilon. zCDP certificates store exact rational rho and
compose by exact addition. Unsupported combinations produce no certificate.
The initial ratio-based accounting representation has been removed.

Domain membership is a mathematical precondition. The current ABI checks cheap bounded scalar membership at the entry
boundary; general membership need not be decidable or efficiently
checkable. Rejecting invalid inputs is not a private operation on a
larger domain.

## Mechanism development

The existing count, clamp and bounded sum are regression fixtures, not the
target aggregation architecture. New mechanism work first establishes reusable
probability lemmas: deterministic maps, independent repeated samples, loop
unfolding, and restart normalization. The arbitrary-width uniform and rational
Bernoulli implementations in `OpenDP/Samplers/Uniform.lean` are the first
clients of these lemmas. A parameterized randomized-response constructor in
`OpenDP/Measurements/RandomizedResponse.lean` follows Rust PR #3329: one
fixed eight-byte Bernoulli block, an exact grid threshold decoded from the
public binary64 parameter, and precomputed epsilon. Its likelihood-ratio proof produces a zero-slack MultiDP fact. The native
fixture uses the same constructor and accounting interface. The parameterized binary64 constructor is exported alongside the fixed fixture.

## Native slice

The FFI supports runtime-composed transformations and measurements.
The numerical example clips each natural-number row at a public bound
and accumulates exactly, under insertion/deletion distance. Count and
bounded sum compose with a fixed-scale discrete Laplace measurement:
two independent geometric draws (mass 2^(-k-1)), subtraction and
clamping the release at zero. The proof bounds the likelihood ratio by 2^d; the map converts this bound to a certified epsilon.
Randomized response exercises heterogeneous carriers and paired releases.
The tests also check compatibility, domain errors, budget checks,
ownership, concurrent foreign invocation, and packed f64 array copies.

Typed computations store their actual domain and metric descriptors and erased correctness proofs. Native checked combinators compare intermediate descriptors; dynamic dispatch reifies only the supported descriptor type pairs and delegates to the same combinators. All runtime measurements use MultiDP, so there is
no separate measure descriptor or generic measure parameter. The generated C and ctypes declarations
come from the Lean exports, and unsupported ABI shapes fail the build.
The C compiler checks low-level signatures by including the emitted C
in the shim's translation unit. Bulk copies and initialization remain
handwritten.

Initialize once before concurrent use; attach/detach each foreign
thread. Returned handles are owned, inputs borrowed. Retain an
independent reference before sharing ownership. Do not release the
last reference during invocation. The shim marks the reachable object
graph multi-threaded before publication. This assumes immutable or
properly synchronized objects, correct handle kinds, valid pointers and
lengths, and no runtime unloading or reinitialization. It is not a
malicious-native-caller sandbox.

## Limits

This is a research prototype, not a production DP release. The Lean
kernel, compiler, native runtime and C shim are trusted. The mathematical
finite-tape law assumes independent uniform bytes; the driver has a
finite refill correspondence result, not a verification of OS entropy,
resource failure or side-channel behavior. No caller-selected seed is
exposed. The current list input ABI is a correctness slice, not bulk
integer ingestion. The fixed-scale count fixture still constructs an integer likelihood ratio
that grows exponentially with the privacy parameter.
Floating-point stability, foreign execution, Rényi/interactive accounting,
R and Windows support remain outstanding.

The CKS20 exponential-Bernoulli implementation starts in `OpenDP/Samplers/CKS20.lean`.
The coin handles arbitrary nonnegative rational parameters using short-circuit
composition of unit-interval coins. Proofs establish normalization and the exponential law by contraction
and a telescoping series.

`OpenDP/Samplers/Geometric.lean` generalizes success-count sampling to any consuming coin.
`OpenDP/Samplers/Laplace.lean` implements an exact-rational-scale block/residue sampler
and a difference-of-geometric-magnitudes Laplace draw. Normalization, the magnitude shift identity, and the absolute-distance integer
measurement privacy theorem are in the sampler and measurement modules.
The constructor has an exact-rational scale and conservatively rounded epsilon.
The dynamic constructor accepts binary64 scale bits and uses signed integers
with absolute distance. The signed 64-bit interchange uses two's-complement
bits; unpacking rejects out-of-range releases without constraining the sampler.

For native sampler throughput, run `lake exe noiseBench`. This measures actual
Laplace draws at four scales with amortized entropy reads, not Python FFI overhead.
The benchmark has not yet been run. The integer measurement also accepts a finite
positive binary64 scale by exact rational decoding; floating-point *data* is not
supported by this constructor.

The discrete Gaussian sampler in `OpenDP/Samplers/Gaussian.lean` uses CKS20
rejection sampling with exact integer acceptance arithmetic. The normalization and PMF proofs are separate from the real-order Rényi
bound in `OpenDP/Measurements/Gaussian.lean`, which uses Poisson summation
for the shifted Gaussian lattice sum. The signed integer measurement and
exact rational zCDP budget check are exported through the existing ABI.
`OpenDP/Accounting.lean` connects the fixed-order Balle–Canonne bound to
certified rational log-space budget checks. Specialized zCDP order selection is independently certified and exposed through
the dynamic budget interface. Batched log-delta reporting intersects direct
certificates, zero-slack analytical profiles and approximate zCDP. RDP uses shared adaptive order batches for forward and inverse reporting,
certifying the actual sampled bound. Positive profile slack, tight approximate-DP
certificate conversion, GDP reporting and general profile inversion remain outstanding.
Specialized zCDP inversion solves the fixed-order inequality directly in log
space; the resulting epsilon is rounded upward. The inverse batch API also
considers direct approximate-DP certificates and accepts finite log budgets.
Positive zCDP mixture slack is handled by certified forward log bounds and
inverse residual log-budget bounds; the exact zero-slack path stays in log space.
