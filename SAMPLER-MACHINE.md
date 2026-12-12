# Alternative sampler architecture

Independent experiment, based on native-viability rather than random-stream.
A sampler is a hidden state and a total transition function. The transition
either returns, makes a deterministic step, or requests a byte. The same
pure bounded driver used by the proofs runs against finite entropy chunks;
the IO driver only refills on a blocked request and resumes saved state.
No foreign probabilistic combinators, partial algorithm definitions, syntax
tree or replay of consumed bytes.

The logical Returns relation describes precisely the consumed byte trace.
The bounded driver has soundness, completeness and time-slice composition
theorems. These are not yet a proof of the IO refill driver or the
distributional semantics of bind and loop. Native tests use scripted input;
no production entropy source is implemented.

The generic bind and loop recompute the dependent continuation/body when
stepping its state. This is a potential overhead and a reason to benchmark
before adopting the machine as a universal monad. One can also write a
direct state machine for a hot primitive. This prototype uses lists rather
than a compact byte buffer. It does not establish a global optimum.

SamplerComparison.lean additionally compares direct total tape recursion,
a direct machine, and a generic machine on the same scripted discrete
Laplace workload. Buffered variants simulate 64-byte initial refills with
unused suffix reuse; replay doubles the additional requested size, whereas
the machine uses fixed refills. These timings exclude OS entropy and do not
establish the performance of a production ByteArray representation. The
workload's byte transitions are shared but the implementations are not yet
formally proved equivalent. The replay runner is a bounded benchmark helper,
not a production sampler.
