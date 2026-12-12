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

The finite replay theorem now also covers committing a completed draw
before running a continuation. A native benchmark compares whole-batch
replay to per-draw checkpoints using identical scripted bytes, checking
both the output count and the first unused byte. This is a control for
execution granularity, not a Gaussian throughput benchmark or a proof of
OS IO behavior. No test-only randomness is exposed in the public ABI.
