# General sampler comparison

A native Lean port of the CKS20 algorithm used by OpenDP 0.16.0, with
exact Rat scales and arbitrary precision Nat/Int. The exponential
Bernoulli routine compares unreduced integer ratios directly, and the
uniform sampler uses buffered byte draws. The proposal constants are
computed outside the per-sample function where possible. No floating
point arithmetic is used in the sampling loop.

This is benchmark code, not verified distributional correctness. The
previous cursor and fuel design is reused; the progress of each nested
loop and causal preservation still need proofs. Inputs are positive
scales or zero. OS random bytes are now read on demand in the timed region on Linux. The benchmark validates every output and final entropy
position against full-tape evaluation. The lattice benchmarks return
arbitrary-precision integers, not rounded f64 outputs, and exclude FFI.
The experimental driver preserves the exact prefix and grows its buffer
on exhaustion. The driver itself has not been verified.

The original OpenDP algorithm is CKS20 (Canonne, Kamath, Steinke,
arXiv:2004.00010), as implemented in OpenDP v0.16.0
rust/src/traits/samplers/cks20/mod.rs. No claims about compiler speed
follow from this comparison because buffering and arithmetic differ.

The second coin implementation compares binary digits of a uniform
fraction to n/d. Each comparison resolves with probability 1/2 (or
terminates at a rational endpoint); the expected number of fair bits is
at most two. The arithmetic remainder identity is checked in Lean, but
probabilistic correctness still needs formalization. A separate benchmark
uses the same CKS20 algorithm with this coin instead of full-width uniform
integers. Skipping the deterministic first success when x=1 also ensures
that every continuing expUnit iteration consumes entropy.

The final benchmark includes real /dev/urandom acquisition, preserves
unused entropy across samples, and runs three trials. The largest scale
uses 10,000 samples to keep CI cost reasonable, with normalized ns/sample.
The pure full-tape/replay cross-check is now a separate small test.
