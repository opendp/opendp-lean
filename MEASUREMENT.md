# Measurement integration experiment

Use a proof-carrying total finite tape, general causal bind and entropy-progress iteration, normalized trace mass and event-wise DP. Mathlib is a proof-time dependency; the runtime initializer and linker should exclude the meta phase. The native driver uses hidden OS entropy, replays the exact prefix, and never returns a caller-selected seed. This is an experiment: the real entropy source, FFI memory boundary, failure/side-channel model and driver correspondence remain trusted or unproved. The current tape is a list of Fin 256, not the optimized compact cursor. No claims of production readiness.

Measures are relations on mathematical mass functions, not on executable
sampler representations. The generic normalization-of-bind theorem and
finite-refill replay theorem isolate probability composition and driver
semantics from individual mechanisms. The finite replay model is not a
verification of OS IO or resource failures.

Domains are propositions: input membership is a precondition, not an
implicit runtime scan or private test. Dynamic invocation validates the
carrier code; users must ensure private inputs satisfy their declared
domain. Measures quantify over output types independently of budgets.
The subprobability bound uses the library's Kraft inequality on the union
of all successful traces. This does not yet prove the infinite-stream
correspondence or general rejection normalization. The existing list tape
and capped replay driver are unchanged in this review unit.

The ABI introspection step also audits all imported OpenDP.Dynamic
declarations for transitive axiom dependencies, allowing only propext,
Classical.choice and Quot.sound. This checks logical axioms, not the
correctness of the compiler, extern implementations or native runtime.
