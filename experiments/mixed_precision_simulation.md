# Precision allocation for composed covariance fits

> The script this record runs called the deleted `LinearModel` API and was removed in batch R3
> (it is in git history). The results below are the record of those runs.

**Result:** Keep gain 1 as the default. A public pooled gain is useful when population prediction matters, but neither boosting the pooled equations nor normalizing products made covariance estimation reliably usable at the original sample sizes. No numerical check was relaxed. The bound-aware candidate and the split comparison are experiments, not new public estimator modes.

```sh
export PYTHONPATH=python OPENDP_LEAN_LIBRARY=build/libopendp.dylib
for setting in balanced ragged; do
  python experiments/mixed_precision_simulation.py --scenario "$setting" --seed 48719 --trials 160
  python experiments/mixed_precision_simulation.py --scenario "$setting" --seed 59141 --trials 64 --direct --audit
done
for n in 384 1536 6144; do
  python experiments/mixed_precision_simulation.py --scenario ragged --person-count "$n" --seed 88123 --trials 24
done
for setting in slope crossing imbalance tight; do
  python experiments/mixed_precision_simulation.py --scenario "$setting" --seed 48719 --trials 80
done
for rho in .25 4; do
  python experiments/mixed_precision_simulation.py --scenario ragged --rho "$rho" --seed 48719 --trials 80
done
python experiments/mixed_precision_simulation.py --scenario slope --person-count 6144 --seed 62211 --trials 32
python experiments/mixed_precision_simulation.py --scenario ragged --person-count 6144 --rho 4 --seed 62211 --trials 32
```

NumPy and SciPy are experiment dependencies only. The generator, truth, cap of four visits, and whole-person add/remove unit are those from the [original simulation](mixed_regression_simulation.md). Each trial generates independent public data; within a trial, competing encoders share data and, where possible, the same standard Gaussian physical vector. We use the executable calibration and native fit, but add seeded ideal Gaussian noise directly for pairing. The screening runs rescale one computed noiseless vector after checking the scaled native computations against it, and `--direct` runs the candidate encoders on every held-out trial. The split uses two independent draws and half the allowance per draw. The original split only uses its pooled draw for prediction; the **combined** split inverse-variance combines the overlapping P-only coordinates and uses these both for prediction and in the covariance fit. That baseline is not an extra query in the shipped implementation.

## Workload and calibration

The checked physical width is 46 without lag and 61 with lag. In each case nine coordinates support the normal equations: mass, intercept sums, slopes' scatter and their response products. All nine are simple one-coordinate rows, and the P-only check certifies the same physical expressions up to a permutation. Trace entries that reuse a pooled coordinate get its precision as well. Logical aliases never count as new physical coordinates. `--audit` prints indices, insertion-energy blocks, rounding bounds and full sparse support, including the three timed calendar coordinates and their aliases. Numerical allowances for the checked unscaled equality pass are about `8.15e-13` and `3.26e-12` per coordinate; the timed lag and calendar parts have separate allowances. These allowances are negligible compared with the effective SDs here.

| Scenario | Insertion energy P / H | Gaussian SD at ρ=1, gain 1 / gain 10 | Decoded SD on P, gain 1 / gain 10 | P-only SD at half ρ | Exactly analogous split gain (ideal / checked) |
|---|---:|---:|---:|---:|---:|
| 24 balanced, full slope range, no lag | 528 / 53,009 | 163.611 / 230.010 | 163.611 / 23.001 | 22.978 | 10.1191 / 10.1191 |
| 96 ragged, crossing, restricted slope range, lag .1 | 528 / 55,844 | 167.887 / 233.071 | 167.887 / 23.307 | 22.978 | 10.3810 / 10.3810 |

The audited P/H cut does not straddle a joint block in these scalar examples; those energies come from the actual bound blocks, not subtraction. The ideal identity `k² = 1 + f(E_P+E_H)/((1−f)E_P)` predicts the checked comparison to shown precision for `f=.5`. In general the compiler keeps the physical joint partition and recomputes both scalar and joint alternatives on the scaled expressions. A separate pooled fit was also measured at the full allowance; it does not return covariance. Uniform scaling is an ideal variance identity; doubling every coordinate in the untimed executable gave the same decoded SD to binary64 precision. The timed uniform result is an ideal comparison, not a separate calibrated timed encoding.

The largest energies are in the crossed-site response products: two site probe coordinates at `14,400` each (aliases in both triangle halves) and the site's response-square probe at `11,664`. The pooled response square is separate (`1,296`), not in P. For example, the lag scenario's maximum logical T SD is 336 unscaled and 466 at gain 10. The bound-aware candidate divides the gain by the public product magnitude (clipped to `[.05,20]`), with lag and calendar coordinates unchanged. It lowers the encoded SD to 97.819 / 104.814 and improves some D directions, but puts the pooled response-square SD at 880 / 943 and increases the maximum T SD to 1,761 / 1,887. This is a poor general fix for covariance: a lower encoded scale masked much worse probe precision. We did not add another certificate or alter the target to suppress noisy response products.

## Prediction and first failure, at ρ=1

Prediction error is the square root of integrated squared error over independent uniform predictors in their generating ranges. It includes returned minimum-norm/fallback population estimates; full fixed rank and covariance availability are separate. All 160 paired trials per original setting returned predictions. Entries are median / p90 / RMSE.

| Estimator | 24 balanced | 96 ragged |
|---|---:|---:|
| Existing | 2.169 / 135.606 / 82.931 | 1.256 / 109.476 / 179.540 |
| Gain 10 | .585 / 3.261 / 4.666 | .294 / .837 / 1.005 |
| Bound-aware | .874 / 1.761 / 1.443 | .491 / 2.993 / 3.997 |
| Pooled only, full budget | .511 / 3.576 / 6.404 | .238 / .709 / 2.522 |
| Original split | .606 / 3.322 / 9.695 | .279 / .834 / 6.761 |
| Combined split | .586 / 2.152 / 2.670 | .322 / 1.157 / 4.708 |

The gain-10 paired mean prediction-error differences versus existing had percentile bootstrap 95% intervals `[-47.52, −24.32]` and `[-67.11, −18.68]`. The tails are heavy: neither an isolated RMSE nor full rank reliably orders the alternatives. On the two independent 64-trial direct runs, gain-10 medians were `.624` and `.301`, compared with `1.787` and `1.564` at gain 1. The 96-person gain-10 RMSE was `10.65` in that replication despite its small median; this is not a tail guarantee.

At gain 1 the 160-trial first failures (invalid mass / fixed rank with valid mass / D-noise screen) were `41/111/8` and `26/126/8`. At gain 10 they were `0/70/90` and `0/101/59`; at bound-aware they were `0/6/154` and `0/58/102`. Thus measured full fixed rank rose from 8 to 90 and 59, respectively, at gain 10 without producing any covariance estimates. Replacing the physical A,b support with clean statistics put all 160 trials in both cells at the D-noise screen. With true β and clean T but noisy D, the independent decoder-aware screen still withheld every solution. With true β and clean D but noisy T, independent constrained fits returned in 143 and 150 trials, but pooled component RMSE (over fitted components and trials) was approximately 2.05 and 6.49. Remaining cases were independent solver failures, not zero estimates. The held-out noiseless oracle and plug-in slope RMSE at restricted range were 1.44 and 1.24, respectively, before adding any noise (against true slope variance .16). This separates fixed-state failure from the later noise and design-identification problems.

## Sample size, domains and covariance accuracy

The ragged sweep at ρ=1 produced the following covariance counts. All are out of 24 independently generated public datasets in each cell; numbers in parentheses are boundary solutions.

| People | Existing | Gain 10 | Bound-aware | Original split | Combined split |
|---:|---:|---:|---:|---:|---:|
| 384 | 0 | 0 | 0 | 0 | 0 |
| 1,536 | 2 (2) | 4 (4) | 5 (5) | 0 | 3 (3) |
| 6,144 | 4 (4) | 7 (6) | 4 (4) | 5 (4) | 6 (5) |

At 6,144 people, conditional mean D condition numbers (including computed but screened designs) were 41.0 / 32.7 / 61.8 for existing / priority / bound-aware. The noiseless plug-in's mean condition was 109.7, demonstrating that apparently better conditioning after noise does not establish statistical identification. For the four draws that returned both existing and priority solutions, slope-variance RMSE was `.794` versus `.128`; on their respective complete success sets (4 versus 7 draws), it was `.794` versus `.535`. Neither comparison alone establishes a population covariance improvement. Per-component bias / RMSE for all successes in this cell:

| Estimator (successful trials) | Person | Cross | Slope | Site | Residual | Lag |
|---|---:|---:|---:|---:|---:|---:|
| Existing (4) | .095/.116 | −.256/.488 | .326/.794 | −.024/.029 | −.127/.170 | −.118/.143 |
| Gain 10 (7) | −.007/.142 | −.088/.171 | .135/.535 | −.028/.033 | .012/.149 | −.015/.154 |
| Bound-aware (4) | .064/.194 | .126/.951 | 3.881/6.771 | −.054/.062 | −.128/.327 | −.061/.188 |
| Original split (5) | .112/.121 | −.248/.623 | 1.187/2.011 | −.018/.037 | −.189/.218 | −.138/.155 |
| Combined split (6) | .015/.142 | −.093/.176 | .177/.539 | −.025/.031 | −.015/.141 | −.044/.153 |
| Noiseless plug-in (24) | −.015/.030 | .002/.026 | .064/.216 | −.011/.019 | .012/.029 | .006/.038 |
| Noiseless oracle (24) | −.003/.033 | .002/.027 | .071/.219 | .001/.004 | .000/.033 | .006/.039 |

The script also prints common-success RMSEs and paired bootstrap intervals, when defined; denominators of two to four should be treated as descriptive only. At 6,144 people, widening the slope range at the same declared bounds and ρ=1 produced covariance estimates in **32/32** trials for every composed comparator. Existing / gain 10 / bound-aware had 13 / 17 / 29 boundary solutions. Gain 10 improved the prediction median (`.076` to `.053`) but made per-component RMSE worse across all six components, including slope (`.163` to `.216`). On all 32 common successes, the gain-10 increase in mean component squared error had paired 95% interval `[.0022, .0104]`. Raising ρ to 4 while keeping the *restricted* slope range on the same 32-seed run gave only 4 / 4 / 2 usable fits, respectively. This is evidence against a new default, and further separates weak slope information from too little precision in the fixed equations. Across the 80-trial ragged perturbations at 96 people, widening the slope, holding site fixed within each person, balancing visits, or tightening the declared slope bound to the known `.3` all left **zero** noisy covariance results. Under the tighter domain the gain-10 prediction RMSE was `.544`, compared with the broad-domain rho-1 estimate `1.005` (different trial counts; the analysis script supports the same count for a paired sensitivity check). Only the tighter-domain cell changes public domain bounds; all its competitors use those bounds. In the 80-trial rho `.25` and `4` cells for the original ragged design, gain-10 medians were `.496` and `.233`, versus `1.714` and `.671` at gain 1. Neither rho produced usable covariance estimates in this small setting.

## Use the opt-in only when appropriate

```python
model = dp.LinearModel("y ~ x+t+(1+t | id)+(1 | site)", person="id",
                       bounds={"x": 1., "t": 1., "y": 3.},
                       max_units=96, max_rows_per_unit=4,
                       pooled_gain=10., retain_moments=True)
model.fit(rows, privacy_unit=dp.unit_of(contributions=1), privacy_loss=dp.loss_of(rho=1.))
print(model.summary()["fixed_status"])
```

```r
fit <- dp_lm(y ~ x+t+(1+t | id)+(1 | site), rows,
             unit_of(contributions=1), loss_of(rho=1), person="id",
             bounds=c(x=1,t=1,y=3), max_units=96, max_rows_per_unit=4,
             pooled_gain=10, retain_moments=TRUE)
dp_lm_summary(fit)$fixed_status
```

These are syntax examples, not a recommendation to choose gain 10 universally. A retained fit uses its source decoder including the actual allocation even if a target plan was compiled with a different gain. Use `fixed_status` to distinguish deficient rank or the nonpositive intercept-mass fallback from a covariance-only failure. A withheld solution is never represented as zero. The comparison supports an opt-in prediction tradeoff, not a default change or a general covariance-utility claim.
