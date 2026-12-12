# Typed FFI experiment

The mathematical core is parameterized by spaces carrying arbitrary carrier
and distance types, not by the FFI universe. A packed transformation retains
its typed evaluator and stability map. Composition checks the intermediate
space specification once, and transports along the resulting equality proof.
Both transformation chaining and transformation-to-measurement chaining use
one generic implementation; the compiler erases type and proof arguments.
The build prints emitted C bodies for inspection.

The example composes FloatArray/length-distance (Nat), natural numbers with
directional distance bounds (Nat × Nat), and Bool/discrete-distance (Bool).
The runtime constructor for nonzero matches only a natural-number space;
identity works for any reified space. Dynamic distance values use the same
recursive type codes as data values. No intermediate downcast or table of
carrier/distance combinations is needed.

The measurement experiment uses finite uniform laws over four seeds, with an
event-wise multiplicative privacy bound, and proves randomized response
before composing it with the transformations. The caller-supplied seed
entry point is TEST ONLY, not a private release API. Production must use
hidden independent uniform randomness, and model failures and side channels.
The length-only and directional metrics are illustrative, not a complete
relational adjacency model. The general probability sampler is not integrated.

The C shim remains a trusted memory/ownership boundary; handles and buffers
must be valid, and the original single-thread/no-unload contract holds.
Bulk f64 input/output uses packed FloatArray with a copy in each direction.
This experiment does not solve binding generation, thread safety, portable
runtime packaging or arbitrary backend equivalence.
