# Direct sensitivity of grouped products

> A record of the stack before the rebuild; the code it describes was deleted in stage 7. The
> same insertion analysis lives on in `MomentTermStability`.

This comparison changes the certificate, not the statistic. When both groupings are shared (`all` or a key), each outer group with mass $n$ contributes an entry $G=\sum_j S_j T_j/n$, where $j$ ranges over inner buckets. Inserting $(x,y)$ into one bucket changes that entry by

\[
\frac{xT_j+yS_j+xy-G}{n+1}.
\]

For separate feature bounds $|x|\le A$, $|y|\le B$, the bucket sums obey $|S_j|\le nA$ and $|T_j|\le nB$. Also $|G|\le nAB$ because the inner buckets partition the outer group and $\sum_j n_j^2\le n^2$. The change is at most $(3n+1)AB/(n+1)\le 3AB$. The proof covers empty and new buckets, uses a shared roster to leave other outer groups unchanged, and telescopes over at most $b$ rows per person. One near-tight test inserts a row whose two features have opposite signs to those of 63 existing rows in the same bucket: the observed change is `−8.8125` against a radius of `9`.

`momentPairScalarEnergy?` applies the bound to each eligible product, including when the feature is itself a product of bounded fields. It keeps the existing vector certificate as an alternative and does not change the range certificate used for numerical checks. Other grouping modes and the lag certificate are unchanged. No new tuning or privacy-budget allocation is required.

## Executable calibration

| Workload | Physical width | Squared insertion radius, old → new | Gaussian SD at ρ=1, old → new | SD reduction |
|---|---:|---:|---:|---:|
| Balanced, no lag | 46 | 53,537 → 26,897 | 163.611 → 115.968 | 29.1% |
| Ragged, lag one | 61 | 56,372 → 29,732 | 167.887 → 121.926 | 27.4% |

Each of the two crossed-site predictor–response coordinates falls from radius `120` to `36` (squared radius `14,400` to `1,296`, up to the old norm rounding). The crossed-site predictor–predictor product also falls from `576` to `144` in squared radius; this explains the improvement beyond the two-coordinate projection. The site's response square still costs `11,664`. No pooled or lag-coordinate insertion charge changed. On timed and untimed public fixtures at gains 1, 8 and 10, physical outputs, sparse decoder rows and the distance-zero numerical allowance matched exactly against the previous build.

## Utility at equal privacy loss

Each original setting uses 160 paired trials. These are prediction errors of the returned population fit, including minimum-norm and invalid-mass fallbacks. Each cell reports median / p90 / RMSE.

| Setting and gain | Original certificate | Product certificate |
|---|---:|---:|
| Balanced, gain 1 | 2.209 / 157.194 / 84.764 | 1.380 / 82.504 / 52.992 |
| Ragged, gain 1 | 1.301 / 93.992 / 79.325 | .913 / 10.199 / 37.280 |
| Balanced, gain 10 | .630 / 2.915 / 3.545 | .588 / 2.424 / 3.950 |
| Ragged, gain 10 | .279 / .977 / 6.779 | .263 / .831 / 3.053 |

At gain 1, paired bootstrap 95% intervals (2,000 resamples) for the change in **mean** prediction error were `[-22.94, −11.47]` (balanced) and `[-29.46, −8.14]` (ragged). At gain 10 both intervals included zero. The calibration improvement gives every coordinate less noise for a *fixed* gain, but the estimator's nonlinear failure modes and rare large errors need not improve on every trial. Neither gain returned any covariance estimates in either of the 160-trial settings, before or after. Full fixed rank at gain 1 increased only from 6 to 8 and from 7 to 12 trials; all of those were subsequently screened out by the covariance-design noise check.

At 6,144 people, the gain-1 covariance results were:

| Slope range | Available, old → new | Boundary, old → new | Slope variance RMSE on common successes, old → new |
|---|---:|---:|---:|
| Restricted | 4/24 → 4/24 | 3 → 3 | .524 → .208 (4 trials) |
| Broad | 32/32 → 32/32 | 13 → 10 | .172 → .136 (32 trials) |

All six covariance-component RMSEs fell in both gain-1 comparisons. In the broad-range cell the 95% paired bootstrap interval for the change in mean component squared error was `[-.00588, −.00231]`. The four common successes in the restricted cell are too few for a strong accuracy claim, and availability remained poor. Gain 10 went from 6/24 to 6/24 in the restricted cell and 31/32 to 32/32 in the broad cell. Under the new certificate in the latter cell, gain 10 still had higher covariance RMSE than gain 1 for all six components. The certificate reduces added noise but does not solve weak covariance identification or justify a different default gain. Across all four settings the noiseless prediction and covariance errors matched exactly between builds.

## Reproduction

Build the native library at `c665b8b` and again with the new certificate. Run the same experiment driver with each library (alongside its generated bindings and runtime libraries). NumPy and SciPy are experiment dependencies only.

```sh
export PYTHONPATH=python
export OPENDP_LEAN_LIBRARY=/path/to/build/libopendp.dylib
python experiments/mixed_precision_simulation.py --scenario balanced --trials 160 --seed 59141 --audit --output balanced.npz
python experiments/mixed_precision_simulation.py --scenario ragged --trials 160 --seed 59141 --audit --output ragged.npz
python experiments/mixed_precision_simulation.py --scenario ragged --person-count 6144 --trials 24 --seed 59141 --audit --output restricted.npz
python experiments/mixed_precision_simulation.py --scenario slope --person-count 6144 --trials 32 --seed 59141 --audit --output wide.npz
```

This is a public synthetic experiment at person-level ρ=1. Each old/new pair uses the same data, the same noise direction, and the executable calibration for that build. Seeded ideal normal noise is added directly so the directions can be paired. Output archives contain per-trial prediction errors and per-component covariance errors; unavailable covariance estimates are `NaN`. The `current` key means gain 1 **in that build**. For the paired prediction interval, subtract the old array from the new array, resample the trial-level differences with replacement (NumPy seed 71), and take the 2.5th and 97.5th percentiles of the resampled means. For paired covariance error, restrict both arrays to common successes before computing per-trial mean squared error across components. See the [precision experiment](mixed_precision_simulation.md) for the targets, generator, and diagnostic definitions.
