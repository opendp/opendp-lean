# FloatLib numerical experiment

Part of the vertical slice. FloatLib 4.5.0, Lean and Mathlib 4.36.0 are pinned.
The numerical experiment is provisional until the integration and benchmark checks pass.

Run `lake exe cache get`, then `lake build numericsBench && lake exe numericsBench`.
The CI also checks transitive axioms and attempts the original native build.

- Direct rational-to-binary64 upward rounding, used for a Laplace arithmetic kernel.
- One fixed-order Balle–Canonne formula, instantiated with native Float search
  and FloatLib rational enclosures; certificate recomputes an exact rational
  zCDP bound at the same binary64 order.
- Progressive exp(-q) enclosures and a GDP log-delta tail kernel at rational x,y.
- No RDP conversion theorem, GDP parameter conversion, PSRN sampler, new
  measurement, or native floating-point reduction proof is claimed. The
  enclosure theorems establish arithmetic correctness, not these DP claims.
- The grid search is deliberately a benchmark workload, not a port of the Rust
  batched optimizer. Native reduction proof and certified native interval
  throughput remain follow-up experiments.
