# Compact buffer benchmark

This is a separate experimental commit on the comparison stack. Compare
finite-tape replay and chunk-resumption on the same compact ByteArray
and cursor. The script exposes more of an existing array on refill (zero
copy; favorable to replay), checks every output and final entropy
consumption, and times only sampling. No OS entropy is used. The
discrete Gaussian target is proportional to 2^(-z^2), sampled by a
geometric-difference proposal proportional to 2^(-|z|), accepted with
probability 2^(-(z^2-|z|)). This mathematical argument is not a checked
distributional proof. The generic loops use fuel sized by the remaining
bytes, with sampler-specific progress still to prove. In particular a
blocked result from arbitrary Chunk code is not yet certified to consume
the whole chunk. Do not use this code in production. The existing list
experiments remain intact; compare before choosing the final abstraction.

The checkpoint variant commits the state after a completed loop body and
replays only an interrupted proposal. It shares the exact pure proposal
function with full replay. This tests whether a single effectful loop driver
can replace generic resumable composition in common rejection samplers.
The forced-rejection workload isolates the cost of replaying prior proposals.
All benchmark fuel bounds are diagnostic, not justified production limits.

Timing includes validation of the output array and consumed position to force
evaluation before the end timestamp. Pure computation alone can be moved
past the end timestamp by the Lean compiler; the initial run reported zero.

The direct IO baseline specializes a MonadTail/partial_fixpoint program to
StateT Cursor IO, fetching more scripted bytes on demand. It has no replay
or suspended-state interpreter. The recursion equation is checked, but the
probability semantics and cross-monad correspondence are not established.
This is a native speed baseline, not a soundness-equivalent competitor.
