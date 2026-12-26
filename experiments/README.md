# Experiments and records

The moment stack as built is described in `../MOMENTS.md`; this folder holds its checks and the
record of how it was built.

## Checks that run

Run by `scripts/regression.sh` and compared with `baselines/` (timings masked):

| File | What it checks |
| --- | --- |
| `MomentTable.lean` | the table domain, bounds distance and membership |
| `MomentTemporal.lean` | windows, lags and group-length bounds on temporal fixtures |
| `MomentModelBlocks.lean` | random-effect blocks and their reads |
| `MomentReader.lean` | the one reader: minimum-variance reads, visibility, timing |
| `MomentAcceptance.lean` | the design's acceptance model, compiled (`lake exe momentAcceptance`) |
| `MomentFormula.lean` | the formula parser |
| `MomentModel.lean`, `MomentModelFit.lean`, `MomentModelPenalty.lean` | requirements, fits and penalties against references |
| `WeightedMassSpike.lean` | the weighted-mass statistic and its insertion bound |

`NumericsAxioms.lean` is one of CI's Lean checks (the axioms of the audited declarations).
`NumericsBench`, `NoiseBench`, `ALPBench`, `PSPCBench.py`, `mimalloc_live.py` and
`canonical_reference_bench.rs` are benchmarks outside the moment work.

## Build record

| Record | Contents |
| --- | --- |
| `bound_parity.md` | stage 0: old bounds against the planned ones; the weighted-mass spike |
| `carrier.md` | stage 1: the table carrier |
| `term.md` | stage 2: the statistic term |
| `term_stability.md`, `compiler.md`, `certificates.md`, `family_parity.md` | stage 3: stability, the compiler, certificates, parity with every old family |
| `reader.md` | stage 4: the reader |
| `model.md` | stage 5: the model layer |
| `hosts.md` | stage 6: the hosts, and where each old host test went |
| `delete.md` | stage 7: deletion of the old stack |
| `improvements.md` | the approved improvement and cleanup lists after the rebuild, batch by batch |

## Records of the old stack

Results of experiments on the code before the rebuild (acceptance audit, batch transport,
grouped-product sensitivity, composed covariance and temporal simulations) and the per-suite
maps of the host port were removed with that code; they are in git at commit 7d8756e.
`acceptance_feature.diff` is the adaptive-lasso change used as the acceptance model's new feature.
