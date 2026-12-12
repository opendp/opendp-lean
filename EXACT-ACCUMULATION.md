# Numerical experiment

Decode finite IEEE binary64 using Lean's logical unpacking, truncate toward zero
on a public dyadic lattice, and clamp integer coefficients. Nonfinite inputs map
to zero (an explicit experimental policy). Exact integer list sum has an
add/remove stability bound b*d, with b the public coefficient bound. The packed
array candidate uses the same coefficient function; list/array equivalence and
the exact real interpretation of all unpacked floats still need proofs. Compare
lattices -1074, -50, -20 on identical million-element arrays against native
floating accumulation. No noise, rounding of private outputs, or accounting
numerics yet. The native floating sum is a throughput baseline, not a sound DP
implementation or equal-utility comparison. Timings include accumulation but
exclude data generation and list conversion.

A second candidate extracts the exponent, fraction and sign using native
UInt64 operations instead of compiling the logical unpacking routine.
Its outputs are compared against the reference on diverse bit patterns and
on full sums. This is a benchmark candidate, not an equivalence proof.

The third candidate clips to [-1,1] and multiplies by an exact power of
two before native truncation to Int64. Each 4096-element block fits in a
signed word for the benchmarked exponents 20 and 50, then merges into
an arbitrary-precision integer. The benchmark compares exact output
coefficients; the conversion and word-sum correspondence proofs remain
outstanding. This is a restricted experiment, not a general constructor.

A monomorphic loop also tests whether the generic FloatArray fold boxes
word accumulators. This is a throughput experiment, not a replacement for
the still-required accumulator refinement proof.
