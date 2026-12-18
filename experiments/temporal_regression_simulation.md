# Temporal regression at equal whole-person privacy loss

Run `PYTHONPATH=python OPENDP_LEAN_LIBRARY="$PWD/build/libopendp.dylib" python experiments/temporal_regression_simulation.py` after the native build. The seeded experiment uses one synthetic training panel per setting, a separate 512-person regular panel for conditional one-step testing, and 80 paired ideal Gaussian perturbations per setting. The native transformation supplies the clean encoded vector, and native measurement checks calibrate each Gaussian. The same random normal for a coordinate is used in the joint and split comparison. Both fit the same ARX(1) and ARX(p) complete-window estimands; the joint budget is ρ=1 and each split budget is ρ=.5. No response Gram is requested. The simulation checks physical equality of the clean joint vector and concatenated split vectors, and compares the noiseless coefficients with independently aligned least squares.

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

In the ragged panels, gaps and a duplicated slot leave far fewer complete windows, especially at order three. This loss occurs before adding noise. The noiseless longer-order coefficient errors versus the generating coefficients were .022, .021, .062 and .038 in table order; the corresponding ARX(1) coefficient errors against its truncated generating coefficients were .081, .063, .094 and .066 (these also include omitted-lag effects). DP error can be much larger than either. The shared calibration moves noise from the longer model to ARX(1) relative to equal splitting; it does not improve both fits or repair poor identification. These are descriptive results on the selected panels, not confidence intervals, guarantees, or a comparison against an optimized split budget.
