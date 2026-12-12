# General protocol semantic experiment

A closed protocol (one fixed input) packages an existential State, a
normalized initialization sampler, and a normalized state transition
sampler. Unlike the restricted prior prototype, state updates can be
random even given the public reply; the hidden state may retain the
original private input. Only the public transcript is observable.
A deterministic adaptive analyst may stop, and every view has a finite
fuel bound. The view sampler is normalized by generic bind.

Two protocols with distinct query and answer types can be interleaved
via Sum tags, with independent initialization and randomness from the
sampler's bind semantics. No shared mutable runtime, queryable recursion,
or generic concurrent execution engine is required.

This verifies executable transcript semantics and normalization, not a
concurrent privacy theorem. In particular exampleProtocol has no
claimed finite lifetime privacy budget. The next step is to instantiate
strong mixture semantics on this view family after reviewing the exact
V222 definitions and finite-history assumptions; then verify a genuinely
private interactive mechanism (e.g. PTR) and its adaptive filter.
Native handles, randomized analysts, session initiation, and unbounded
interaction are not implemented here.

Whole-protocol mixture selects a private branch once during initialization.
Its finite view law is the mixture of the original view laws for every
analyst and horizon. The construction has sum state and does not resample
the branch at each query. This is a building block for strong approximate
privacy semantics, not the concurrent composition theorem itself.
