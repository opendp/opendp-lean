# Measurement integration experiment

Use a proof-carrying total finite tape, general causal bind and entropy-progress iteration, normalized trace mass and event-wise DP. Mathlib is a proof-time dependency; the runtime initializer and linker should exclude the meta phase. The native driver uses hidden OS entropy, replays the exact prefix, and never returns a caller-selected seed. This is an experiment: the real entropy source, FFI memory boundary, failure/side-channel model and driver correspondence remain trusted or unproved. The current tape is a list of Fin 256, not the optimized compact cursor. No claims of production readiness.

Measures are relations on mathematical mass functions, not on executable
sampler representations. The generic normalization-of-bind theorem and
finite-refill replay theorem isolate probability composition and driver
semantics from individual mechanisms. The finite replay model is not a
verification of OS IO or resource failures.
