# Random stream experiment

The same polymorphic executable sampler runs in a pure finite-tape state
transformer or in IO with a byte supplier. Lean's standard MonadTail /
partial_fixpoint machinery supplies the recursion equations; no sampling
primitive is replaced by foreign code. No AST, interpreter, or replay is
needed at runtime. The test uses scripted bytes, not a production entropy
source.

The pure tape model proves the consumed-prefix property of pure, read,
bind and Bernoulli(1/3), and counts the byte classes. Under independent
uniform bytes the probabilities of a true/false return on draw k are
85/256^k and 170/256^k, respectively, and the probability of still
rejecting after k bytes is 256^(-k). Summing gives 1/3 and 2/3. RandomStreamSemantics.lean defines the mass of an output by summing the weights
of its terminating traces, proves preservation of bind by a trace bijection,
and proves the pure and uniform-byte equations. The general subprobability
bound, Bernoulli distribution calculation, preservation of recursive
iteration, and IO correspondence remain to be formalized. The partial
fixpoint equation alone does not prove that an effect morphism preserves
recursion. The semantic module imports Mathlib, but the native sampler
does not import the semantic module.

The IO runner takes a supplier argument. A release implementation must
use a cryptographic entropy source with explicit failure handling. The
standard IO.getRandomBytes documentation does not guarantee cryptographic
security. The runtime/entropy/FFI and side channels remain separate
verification concerns.

Run lake exe random_test. The native test exercises both interpretations,
including a long rejection sequence and exact suffix preservation.
