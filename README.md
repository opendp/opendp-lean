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

The current runtime uses a conjunction of MultiDP facts. Its first fact
is approximate DP with exact integer likelihood ratio and rational
slack. The implemented composition rule is pure DP (zero slack);
unsupported combinations produce no certificate. The budget check
tests for an independently sufficient fact. A negative check need not
imply that the privacy requirement is violated.

Domain membership is a mathematical precondition. The current ABI checks cheap bounded scalar membership at the entry
boundary; general membership need not be decidable or efficiently
checkable. Rejecting invalid inputs is not a private operation on a
larger domain.

## Native slice

The FFI supports runtime-composed transformations and measurements.
The numerical example clips each natural-number row at a public bound
and accumulates exactly, under insertion/deletion distance. Count and
bounded sum compose with a fixed-scale discrete Laplace measurement:
two independent geometric draws (mass 2^(-k-1)), subtraction and
clamping the release at zero. The certified ratio at distance d is 2^d.
Randomized response exercises heterogeneous carriers and paired releases.
The tests also check compatibility, domain errors, budget checks,
ownership, concurrent foreign invocation, and packed f64 array copies.

Typed computations store their actual domain and metric descriptors and erased correctness proofs. Native checked combinators compare intermediate descriptors; dynamic dispatch reifies only the supported descriptor type pairs and delegates to the same combinators. All runtime measurements use MultiDP, so there is
no separate measure descriptor. The generated C and ctypes declarations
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
integer ingestion. Integer likelihood ratios may grow exponentially
with the privacy parameter and are not a final accounting representation.
Floating-point stability, foreign execution, general-scale noise,
Rényi/interactive accounting, R and Windows support remain outstanding.
