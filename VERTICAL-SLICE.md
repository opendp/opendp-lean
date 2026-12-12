# Consolidated vertical slice

Base: compact-consolidation (passing Linux/macOS CI), with the generator
shape validation from ffi-shapes. The executable sampler is a cursor
function, with its list semantics derived in the proof layer.

The native path is array → count → clamp → nonzero → randomized response,
including independent pairs of complete measurements. A ratio of 3 per
release composes to 9; zero-distance ratios are 1. This is a minimal
nonadaptive composition example, not the full MultiDP accountant.

The typed core consists of Space, Transformation, Measure, Measurement
and Sampler. The dependent runtime descriptors/handles are separate.
At entry from the untyped ABI, bounded-domain membership is checked
against the very predicate used in the proof; intermediate values use
the transformation's validity theorem. The C ABI still assumes correct
handle kinds, ownership and thread attachment. The entropy model assumes
independent uniform OS bytes; the runtime driver and resource failure
behavior are not yet fully verified.

The branch deliberately does not introduce a protocol hierarchy,
numerical DSL, foreign tensor runtime or additional sampler abstraction.
Next substantive gaps: a useful exact scalar noise mechanism (including
normalization), certified accounting beyond integer likelihood ratios,
and the remaining runtime/entropy correspondence. Neither empirical
sampling tests nor passing native builds prove those missing claims.
