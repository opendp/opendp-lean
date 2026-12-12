# Native compact replacement

A replacement branch from the probability-foundation baseline. The measurement
eval field now returns the compact sampler; native invocation calls its packed
buffer driver. The original list definitions are retained as proof infrastructure,
not as a second measurement API. Compact execution and logical laws are linked
by erased refinement proofs. Entropy refills grow geometrically; the cursor
preserves the suffix within a call. Cross-invocation buffering and coarse
checkpointing are deliberately not introduced yet. OS entropy and observable
failures remain outside the proven ideal model. The native test exercises the
existing measurement ABI, not a special sampler test interface.

This is an integration experiment: the old list proofs and indexed Impl
construction remain in source. Further consolidation should reduce the
implementation rather than expose both APIs. Inspect emitted native code to
establish whether proof-level list construction is absent from execution.
