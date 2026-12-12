# Chunked sampler experiment

A total, proof-carrying transducer runs until it returns or consumes the entire
chunk. Its chunk law says that splitting input into chunks is identical to
concatenating them. A prefix law additionally prohibits looking ahead into
or manufacturing the returned suffix; chunk invariance alone is insufficient. Unlike the prior machine, deterministic work
and individual byte reads do not cross a generic interpreter boundary. Unlike
replay, it retains only a suspended algorithm state. Bind composes chunks;
the proof fields are erased. The loop currently supports byte-at-a-time
transitions; a general multi-byte loop needs a progress proof or a well-founded
deterministic state measure. The benchmark uses the same linked-list input
and geometric workload as the other experiments, excluding system entropy.
Distributional semantics and an actual entropy backend are not implemented here.
