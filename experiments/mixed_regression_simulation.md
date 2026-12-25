# Public experiment: composed covariance fits

> The script this record runs called the deleted `LinearModel` API and was removed in batch R3
> (it is in git history). The results below are the record of those runs.

Run `PYTHONPATH=python OPENDP_LEAN_LIBRARY=build/libopendp.dylib python experiments/mixed_regression_simulation.py` (NumPy and SciPy are experiment dependencies only). The default runs 12 trials per cell (48 total). Public synthetic bounded random signs generate correlated person effects, a site intercept, and residuals; the visits, slope ranges, and residual lag differ between the two scenarios. The actual variances are person intercept .25, slope .16, site .09, and residual .50, with person intercept–slope covariance .08. Lag is zero in the first scenario and .10 in the second. These two scenarios vary several factors together; the comparison does not isolate their individual causal effects.

We use the native person-level privacy check to calibrate each workload, then add seeded ideal Gaussian noise to its physical values. The **split** strategy spends half the same total ρ on the composed fit and half on a separate pooled fit used for prediction. The intercept-only baseline omits the other covariance components, so its intercept and residual comparisons at those same generating parameters are descriptive under misspecification. The no-noise oracle uses the true fixed effects, while the no-noise plug-in uses released-statistic OLS without added noise. The plug-in minus oracle difference isolates the effect of using fitted coefficients on the same samples and constraints. Independent SciPy SLSQP, using a two-dimensional PSD inequality instead of the native cone projection, agreed with the native plug-in objective in all 48 no-noise trials.

The tables below are historical: the intercept-only baseline used the former rounded reader, which did not screen for noise dominance. The current script uses the mixed reader for that baseline too. These tables are not measurements of its current availability or utility.

## Availability and calibration

| Scenario | Physical width (composed / intercept / pooled) | Scales at ρ=1 (composed / intercept / split composed / split pooled) | Covariance available at ρ=1 (composed / intercept / split) | Covariance available at ρ=10⁸ | Boundary at ρ=10⁸ |
|---|---:|---|---|---|---|
| 24 people, 4 visits each, shared site fixed within person, full slope range, no lag | 46 / 17 / 9 | 163.61 / 41.575 / 231.38 / 22.978 | 0 / 2 / 0 of 12 | 12 / 12 / 12 of 12 | 7 / 0 / 7 of 12 |
| 96 people, unequal visits, crossed sites, restricted slope range, lag .10 | 61 / 17 / 9 | 167.89 / 41.575 / 237.43 / 22.978 | 0 / 1 / 0 of 12 | 12 / 12 / 12 of 12 | 7 / 0 / 6 of 12 |

All 48 noisy composed/split covariance failures at ρ=1 were inadequate fixed rank. The intercept-only failures were 18 inadequate fixed designs and 3 invalid count combinations. Returned intercept-only estimates at ρ=1 were based on only two or one trials, respectively: intercept bias/RMSE `.081/.341` and `.153/.153`, residual `−.500/.500` and `−.477/.477`. At ρ=10⁸ the mean numerical condition of the normalized composed component design was about 10.4 and 114.2, respectively. No-noise boundary frequencies were 9/12 and 9/12 for the ρ=1 cell seeds and 7/12 in both ρ=10⁸ cells. The huge ρ is a numerical stress control, not a recommended privacy setting.

## Component bias / RMSE at ρ=10⁸

Each entry uses 12 trials. Dashes indicate parameters absent from that estimator. The additional difference between no-noise and noisy results is mechanism error on the same trials, not a difference in the samples.

| Scenario / estimator | Person intercept | Intercept–slope | Slope | Site | Residual | Lag |
|---|---:|---:|---:|---:|---:|---:|
| 24, oracle | .014/.077 | −.042/.089 | −.011/.194 | −.041/.056 | −.010/.062 | — |
| 24, no-noise plug-in | .013/.072 | −.031/.086 | −.002/.197 | −.059/.069 | −.031/.075 | — |
| 24, composed | .013/.072 | −.031/.086 | −.002/.199 | −.059/.069 | −.031/.075 | — |
| 24, intercept only | .040/.064 | — | — | — | .020/.047 | — |
| 24, split | .013/.072 | −.032/.086 | −.003/.196 | −.058/.069 | −.031/.074 | — |
| 96, oracle | −.043/.138 | −.078/.194 | .806/1.268 | −.009/.034 | .022/.118 | .053/.139 |
| 96, no-noise plug-in | −.050/.135 | −.061/.201 | .761/1.271 | −.021/.044 | .023/.125 | .048/.134 |
| 96, composed | −.050/.135 | −.060/.201 | .897/1.510 | −.021/.044 | .018/.126 | .048/.134 |
| 96, intercept only | .021/.097 | — | — | — | .050/.090 | — |
| 96, split | −.050/.135 | −.064/.201 | .573/.993 | −.021/.044 | .029/.126 | .048/.135 |

For example, at 96 people the no-noise plug-in minus oracle change in slope variance is `−.045/.426` (paired mean/RMS), before introducing DP noise. At the public prediction input `(x,t)=(.5,−.5)`, RMSE at ρ=10⁸ was about `.168` for all three fixed fits in the 24-person case and `.184` in the 96-person case. At ρ=1 it was `72.32 / 19.58 / 1.18` and `20.82 / 1.97 / .71` (composed / intercept / split), including numerically deficient but still returned fixed fits. No separate prediction claim follows from changing covariance postprocessing on the *same* draw, since pooled coefficients are unchanged in that case.

The slope variance remains particularly unstable in the restricted-range scenario even without DP noise. Together with the high boundary rates and failures at ρ=1, these small simulations do not support a general utility claim. Treat the composed covariance interface as experimental.
