# Temporal regression at equal whole-person privacy loss

> The script this record runs called the deleted `LinearModel` API and was removed in batch R3
> (it is in git history). The results below are the record of those runs.

Run `PYTHONPATH=python OPENDP_LEAN_LIBRARY="$PWD/build/libopendp.dylib" python experiments/temporal_regression_simulation.py` after the native build. The seeded experiment uses one synthetic training panel per setting, a separate 512-person regular panel for conditional one-step testing, and 80 paired ideal Gaussian perturbations per setting. The native transformation supplies the clean encoded vector, and native measurement checks calibrate each Gaussian. The same random normal for a coordinate is used in the joint and split comparison. Both fit the same ARX(1) and ARX(p) complete-window estimands; the joint budget is ρ=1 and each equal-split budget is ρ=.5. The audit also tests proportional and long-model-priority splits and same-draw public ridge penalties. No response Gram is requested. The simulation checks physical equality of the clean joint vector and concatenated split vectors, and compares the noiseless coefficients with independently aligned least squares.

| Panel (people, cap, slots, p) | Complete targets, ARX(1) / ARX(p) | Width, joint / split components | Map(1), joint / splits | SD, joint / splits |
| --- | ---: | ---: | ---: | ---: |
| Regular (64, 8, 8, 2) | 448 / 384 | 23 / 9 + 14 | 30.741 / 21 / 22.450 | 21.737 / 21 / 22.450 |
| Regular (192, 12, 12, 3) | 2112 / 1728 | 29 / 9 + 20 | 52.048 / 33 / 40.249 | 36.804 / 33 / 40.249 |
| Ragged (192, 8, 16, 2) | 476 / 167 | 23 / 9 + 14 | 30.741 / 21 / 22.450 | 21.737 / 21 / 22.450 |
| Ragged (512, 12, 24, 3) | 2277 / 357 | 29 / 9 + 20 | 52.048 / 33 / 40.249 | 36.804 / 33 / 40.249 |

Each cell below gives **failures out of 80**, followed by median coefficient L2 error and median held-out prediction RMSE **relative to the noiseless fit on the same sample**. Medians are conditional on a returned full-rank fit with usable mass, not common successes or unconditional utility.

| Panel | ARX(1): joint vs split | ARX(p): joint vs split | Noiseless held-out RMSE vs observed response, 1 / p |
| --- | --- | --- | ---: |
| Regular 64 | 21; .844 / .205 vs 20; .830 / .205 | 64; 1.210 / .237 vs 64; 1.229 / .243 | .133 / .115 |
| Regular 192 | 0; .278 / .071 vs 0; .250 / .063 | 39; 1.842 / .340 vs 44; 2.014 / .362 | .131 / .117 |
| Ragged 192 | 13; .661 / .193 vs 13; .639 / .185 | 69; 2.326 / .700 vs 69; 2.450 / .717 | .129 / .115 |
| Ragged 512 | 1; .200 / .058 vs 0; .181 / .052 | 80; — vs 80; — | .125 / .116 |

In the ragged panels, gaps and a duplicated slot leave far fewer complete windows, especially at order three. This loss occurs before adding noise. The noiseless longer-order coefficient errors versus the generating coefficients were .022, .021, .062 and .038 in table order; the corresponding ARX(1) coefficient errors against its truncated generating coefficients were .081, .063, .094 and .066 (these also include omitted-lag effects). DP error can be much larger than either. The shared calibration moves noise from the longer model to ARX(1) relative to equal splitting; it does not improve both fits or repair poor identification. These are descriptive results on the selected panels, not confidence intervals or guarantees.

## Where geometry helps

For these **different-window** workloads, the joint vector is exactly the concatenation of the separate vectors. One person with `cap` consecutive occupied slots and all numeric fields equal to their upper bound simultaneously attains every physical coordinate's absolute bound: 11 and 9 in the order-three setting, for example. Relative to the empty dataset, the resulting L2 norms match the certificates to floating-point allowance (within relative `1e-11`). For this encoding the same witness still saturates the L2 bound after any diagonal reweighting, so reweighting trades precision between coordinates rather than tightening those bounds. Splitting ρ in proportion to the **squared** component bounds reproduced the joint scales and failure counts in all four settings. This does not rule out a different encoding or a non-diagonal strategy.

For an **identical-window** comparison, drop contemporaneous `x` from the longer equation while keeping all its lags. Its workload is a strict subset of the longer model's workload. The common compiler uses 14 rather than 23 total physical coordinates at order two, and 20 rather than 34 at order three. Joint SD is 15.875 or 28.460, versus 20.347 or 37.108 for a proportional split that measures each model separately and uses its own draw (22% or 23% lower joint SD). The useful gain here is eliminating duplicate measurements, not tightening a bound across different windows. Dropping a lag to manufacture shared support would generally change the short model's estimation sample and is not a valid comparison against its natural windows.

One possible certificate improvement for genuinely gapped offsets: with a single lag `h`, slots form residue-class chains. Occupying `n` slots creates at most `n` minus the number of nonempty chains usable predecessor links. For instance, `slots=10`, `h=4`, `cap=5` gives a cap of 3 links, versus the current bound of 4: a chain has at most 3 slots, so 5 occupied slots require two chains. This is an opportunity for gapped offsets, not an explanation for the tight contiguous-window fixtures above.

## Precision allocation versus postprocessing

Allocating 75% or 90% of ρ to the long model reduces its SD on these disjoint physical blocks, but makes the short model noisier. At 90%, the long-model full-rank failure counts move from `64/39/69/80` to `55/31/67/78` out of 80; the short-model counts increase from `21/0/13/1` to `38/8/37/5`. In the sparsest panel the two long-model successes had median actual held-out RMSE **4.287**. Returning full rank is not evidence of good prediction.

We also refit the *same joint draw* with public `alpha = k × joint SD` for `k ∈ {1,4,16}`. Here the moment decoder has unit weights, so each decoded entry has that marginal SD. This is a diagnostic grid, not a proposed default or a general rule for different decoder geometry. It uses the existing PSD-repaired ridge solver: it can predict with a deficient noisy Gram, but does **not** change the recorded rank or waive an invalid mass. All 80 ridge draws per setting had usable mass and returned a prediction. The table reports median longer-model held-out RMSE against **observed responses**, not against the noiseless fit. Joint OLS medians are over full-rank successes only. Zero and persistence (`lag(y,1)`) are public, no-fit baselines.

| Panel | Joint OLS (successes) | Ridge 1 / 4 / 16 SD | Zero / persistence | Paired median RMSE change, ridge 4 SD minus OLS (pairs) |
| --- | ---: | ---: | ---: | ---: |
| Regular 64 | .265 (16) | .244 / .179 / .201 | .225 / .245 | −.080 (16) |
| Regular 192 | .358 (41) | .202 / .156 / .172 | .227 / .251 | −.202 (41) |
| Ragged 192 | .718 (11) | .338 / .213 / .222 | .227 / .251 | −.504 (11) |
| Ragged 512 | — (0) | .383 / .240 / .233 | .230 / .254 | — (0) |

The short-model median held-out RMSE at 4 SD changed from `.242/.148/.239/.137` to `.174/.146/.160/.140`. The same penalty can overshrink a better-identified model. For the sparsest long model, none of the tested penalties beat even the zero predictor at the median. The long-model noisy rank stayed deficient in exactly the `64/39/69/80` draws flagged by joint OLS. Ridge is the more promising intervention for prediction in these settings, but needs stress tests across independent panels, signal strengths and decoder scales before choosing a default. No precision or regularization default was changed.
