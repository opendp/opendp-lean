# Vector sampling experiment

On the passing compact-native integration baseline, a byte-progress loop
automatically proves termination on a finite tape for continuing iterations
which start with a byte. Independent pairs have an exact product law and
finite batches preserve normalization of their scalar sampler.

The Gaussian candidate uses a base-2 discrete Laplace proposal (difference
of two geometric draws) and acceptance probability 2^-(z²-|z|). Its intended
scale is sqrt(1/(2 ln 2)); this is a restricted throughput test, NOT a certified
Gaussian mechanism. Scalar distribution, normalization, vector privacy and
general rational scale proofs are outstanding. The candidate is not exposed
to the FFI. The scripted comparison checks all outputs and the next unused
byte, not a formal full OS-driver correspondence. Real entropy benchmarks
are included separately. No new probabilistic execution representation.

The acceptance coin now also has a candidate exact law proof by induction
and finite byte counting, together with normalization. This still leaves
the geometric proposal law and the outer rejection loop distribution.
