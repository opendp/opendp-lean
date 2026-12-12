# Compact sampler consolidation

This alternative replaces the intermediate dependent Impl wrapper. The
runtime sampler has one executable cursor function and erased proofs of
logical correspondence, physical-buffer preservation and causality.
The existing list trace semantics remain as proof infrastructure, but
no second executable sampler interface is used by measurements. The
generic compact bind and loop prove correspondence directly.

The branch is based directly on probability-foundation, so it can be
compared with the initial native compact implementation rather than
stacking a corrective PR. The native ABI and existing tests are unchanged.
No new entropy model, new mechanism or new public binding is introduced.
The refactored proofs require CI verification.
