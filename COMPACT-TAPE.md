# Compact tape experiment

Cursor reads a packed ByteArray by index. Its logical view is a list of
the remaining bytes. Impl is indexed by a verified logical sampler and
carries a compact runner and two erased proofs: equal logical results
(including failure and unused entropy), and preservation of the physical
buffer and monotone cursor. Pure, byte, and bind are generic refinement
constructors. Randomized response is the first example. This tests a
proof-level interpretation instead of replacing all existing trace proofs.

The stronger replay theorem includes unused entropy and unread chunks,
which is necessary for sequential execution. It is a deterministic
correspondence theorem, not yet the IID stopping-time proof. The compact entropy-progress loop and a candidate buffered IO driver
are also implemented. The driver preserves returned cursors and grows
available entropy geometrically, bounding individual reads rather than
total refill increments. Actual OS-driver correspondence, proof erasure
inspection, and bulk execution benchmarks remain outstanding. The main
native measurement ABI still uses the existing driver.
