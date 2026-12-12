# Compact-primary experiment

The public sampler has a single executable cursor function. Its logical
list interpretation is derived by executing on a canonical cursor, with
an erased witness of causality and independence from the physical layout.
Existing Impl combinators are reused as proof infrastructure rather than
adding a second independent executable sampler API. The logical function
and proof-level sampler should not enter native execution; inspect emitted
code before relying on erasure. No changes to the main measurement ABI.
Compare total complexity against the original Impl approach before
consolidating; this is a migration experiment, not a final architecture.
