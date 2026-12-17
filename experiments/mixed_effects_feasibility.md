# Mixed-effects estimation from one person-private release

Base `f79361adef3451d73c136f434c0c1d1fbcb758b0` on `origin/main`.

## Reproduce

Build the native library with `bash scripts/build-native.sh`. The integration build uses NumPy, pandas and scikit-learn. The experiment itself uses Python, NumPy and SciPy. From the repository root on macOS, run the following command. Set the library suffix to `.so` on Linux.

```sh
OPENDP_LEAN_LIBRARY=build/libopendp.dylib PYTHONPATH=python python3 -u experiments/mixed_effects_feasibility.py
```

The default uses seed 251217 for 32 independent synthetic samples per regular configuration and 16 per 16,384-person configuration. It draws two independent ideal physical noise vectors per sample per workload and reuses those standard draws across the two privacy caps. Every fit of one workload at one cap uses the same decoded draw. Monte Carlo half-widths cluster the paired differences by independent sample and use 1.96 times the sample-level standard error. Paired losses use the intersection of available fits, with coverage shown alongside them. The command also runs small checks with seeds 7139 and 442. `--check-only` runs the checks alone. Native sampler checks use fresh native randomness.

## Release and estimators

One outer record is one protected person, with add/remove distance 1 and a public cap on people. The domain permits variable population size. It bounds `|x| ≤ 1`, `|y| ≤ 3`, and allows four or eight rows per person as indicated. Ragged sizes are independently uniform on 1–8. The timed shared-person domain uses an observation slot solely to satisfy the covariance request contract. The private site key permits multiple sites per person. The covariance workload has no temporal terms.

The experiment decodes each component's row-major `Tₐ = WᵀQₐW` followed by row-major `Dₐᵦ = tr(QₐKᵦ)` with `W = [1,x,y]`. `Kᵦ` is unnormalized and `Qₐ` uses the original person or site denominator, or the identity for the residual. A dense row-index oracle checks both arrays, including their orientation. A pooled competitor uses only `N, Σx, Σy, Σx², Σxy` on the same person domain. Each workload gets its own Gaussian calibration with zCDP cap 1/12 or 1/2. Differences involving the pooled or augmented workloads include the effect of recalibration. Comparisons within one workload are postprocessing comparisons.

| Workload, cap 8 | Physical / logical width | `map(0)` at 4,096 | `map(1)` | Physical noise SD at 1/12 / 1/2 |
| --- | ---: | ---: | ---: | ---: |
| Pooled | 5 / 5 | 2.34e-10 | 114.82 | 281.3 / 114.8 |
| Person intercept | 10 / 22 | 4.99e-10 | 173.44 | 424.8 / 173.4 |
| Person intercept and slope | 19 / 52 | 1.58e-9 | 397.51 | 973.7 / 397.5 |
| Person intercept and slope plus site | 29 / 70 | 2.52e-9 | 514.99 | 1,261 / 515.0 |
| Intercept plus normalized correction statistic | 13 / 25 | 5.72e-10 | 174.54 | 427.5 / 174.5 |
| Intercept plus weighted correction statistic | 13 / 25 | 5.76e-10 | 175.64 | 430.2 / 175.6 |

All actual composed measurements passed `measurement.check(1, dp.PrivacyBudget(zCDP=(rho, 0)))`. At cap 4 the first four radii and scales are half the cap-8 values to the shown precision. At 16,384 people and cap 8, their `map(0)` values are four times the 4,096-person values to the shown precision. The command prints each calibrated plan and both maps.

For the moment methods, pooled OLS uses the residual Gram already in the release. With `c = (−β,1)`, the raw fit solves `D θ = (cᵀTₐc)ₐ`. In the intercept model the exact design is `[[N,g],[N,N]]`. This gives the plug-in residual variance `(r_I−r_P)/(N−g)` and person variance `(r_P−gσ²)/N`. The fit requires a positive-definite pooled predictor Gram and positive estimated degrees of freedom. The constrained fit minimizes the squared residuals of the estimating equations with nonnegative variances and, for slope models, a PSD person covariance. The slope cross kernel is `1_same_person (x_i+x_j)`. Its coefficient is the covariance itself. Covariance-weighted constrained least squares uses one weight matrix computed at the released constrained fit.

For genuinely public common size `m`, the balanced Gaussian plug-in profiles over `v_B/v_W ≥ 1` with `R_W=T_I−T_P`, `R_B=T_P` and `g=N/m` from the released row mass. ML profiles the scale over `N` degrees of freedom. REML includes the weighted predictor log determinant and profiles over `N−2`. A public row cap alone does not establish this relation. The within Gram has an exact zero intercept row and column via view aliases. The raw profile flags indefinite predictor blocks and nonpositive endpoint residual sums when the objective can diverge. The repair clips eigenvalues of the within slope/response block and the full between block at `10⁻⁶N`. It preserves the within intercept null direction. Both profiles report a search endpoint at a variance ratio of one million as unavailable. The independent dense Gaussian checks recovered interior ML and REML person variances 1.317 and 1.467, and both recovered zero at the boundary. The profiled objectives agreed within 4e-14 at these optima.

### Fixed-effect correction with unequal person sizes

Expansion of `tr(Qₐ M Kᵦ M)` with `M = I−X(XᵀX)⁻¹Xᵀ` gives the following exact noiseless design for the OLS residual. Write `R = (XᵀX)⁻¹`, `B = XᵀPX` and `A = XᵀKX`.

```text
D* = [ N − 2 tr(RA) + tr(RBRA)    g − tr(RB) ]
     [ N − tr(RA)                 N − 2     ]
```

In balance, `A=mB`. In the two size-(1,1,2,2) counterexample datasets the native release is identical with `G=B=[[6,2],[2,2]]`. Moving the ones in `x` from the two singleton people to the first size-two person changes `A` from `[[10,2],[2,2]]` to `[[10,4],[4,4]]`. The checked correction changes from `[[3,2],[3,4]]` to `[[2.5,2],[2.5,4]]`. The same occurs with responses `(0,0,1/4,1/4,−1/8,−3/8)` and `(1/4,1/4,0,0,−1/8,−3/8)` respectively. Both residual sums are positive and shared across releases in this second pair. Their corrected person variance estimates differ, 0.0729 and 0.0875. This establishes a missing quantity for this correction from these summaries.

Two existing request encodings can add the three upper-triangular entries of `A` to a separately calibrated joint plan. The `("all", "unit")` reduction provides `A/N`. Reconstruction multiplies by the released row mass. For the other encoding, append two bounded person-local fields `m_j/b` and `m_j x_i/b` to each row of person `j`, then request person-divided products with the intercept and `x`. This gives `A/b` exactly on the synthetic encoding. Preprocessing one person changes only that person's record. The native certificate applies even over the larger declared field domain. The estimator uses the outputs of these reductions and the public `b`.

For `‖X_i‖ ≤ L`, one person's `s_js_jᵀ` has Frobenius norm at most `b²L²` with `s_j=Σ_i X_i`. Here `L=√2` and the direct bound is 128 at cap 8, or 16 in `A/b` units. The normalized output is bounded by `bL²` but multiplying it by `N` amplifies its noise. Both encodings were run through the actual augmented release. The exact-`A) result is a separate nonprivate diagnostic injected into the noisy base fit. It estimates the value of knowing this quantity without measuring it.

### Noise diagnosis

At the released constrained estimate, the script propagates perturbations of `r−Dθ` through the full physical adjoint matrix. Its `T` term includes the change in refitted OLS, `dβ=G⁻¹(dT_I)_{X,:}c`. Its design term is `−dD θ`. It retains the two cross-products in the covariance, so repeated coordinates and the shared draw induce the correct correlations. For the weighting experiment it floors covariance eigenvalues at `10⁻⁸` times the larger of 1 and the leading eigenvalue before whitening. Condition numbers use unit-norm design columns and numerical rank uses a relative threshold of 1e-10. The dominant error table uses the weakest left singular direction of that standardized design.

One finite nonzero **native** draw per workload was decoded on a tiny fixture. Native decoded contrasts agreed with adjoint projections and checked `ideal_covariance`. For example the ideal person/residual contrast covariance was 11,868 for the base intercept plan and 95,053 for the site plan at cap 1/2 and a public row cap of eight. On fixed synthetic samples, 512 small **ideal** perturbations verified the local covariance calculation and derivative for each covariance workload. The utility tables use ideal Gaussian noise on the actual encoded coordinates at the certified scales. They include ordinary sampling variation over synthetic draws, separate from those local calibration checks.

The response uses independent bounded sign draws for person effects, site effects and residuals. An interior random slope is `0.25 U + 0.375 V`, correlated with the person intercept `0.5 U`. The weak slope uses `0.03125 U + 0.0625 V`. Weak within-person variation uses `x=0.875 × person sign + 0.125 × row sign`. The response bound holds by construction. The dense likelihood check alone also uses unclipped synthetic Gaussian data. The true conditional mean for marginal prediction on a new person integrates the random effects and uses fixed effects `(0.25, 0.5)` with an equally weighted `x=±1` evaluation distribution. Covariance loss is Frobenius error of the person block and other variance components, which counts cross-covariance twice. Correlation is summarized only for PSD estimates with both person variances above `10⁻⁴`.

## Results

### Random intercept and likelihood checks

At 256 people of size four, fitting the fixed effects moved the nonprivate person variance by −0.00181 ± 0.00068 on paired samples. The exact correction moved it back by +0.00172 ± 0.00004. At 4,096 balanced people the corresponding shifts were −0.000161 ± 0.000056 and +0.000107 ± 0.00000047. At 256 and `ρ=1/2`, adding noise moved the raw balanced person variance by −0.0476 ± 0.0380. Enforcing nonnegativity then moved it by +0.0120 ± 0.0138. At 4,096 that constraint was inactive for both caps on the interior balanced and ragged samples. For the weak balanced person variance of 0.015625, it moved the estimate by +0.00471 ± 0.00266 at `ρ=1/12`, with 17 of 64 fits on the boundary. The weak variance component's RMSE was 0.0212 at that cap and 0.0104 at `ρ=1/2`.

| Balanced, 256 people | Raw REML accepted / 64 | Unbounded | Repaired REML accepted / 64 | Accepted fits needing repair | Repairs reaching ratio cap | Moment CLS accepted / 64 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `ρ=1/12` | 35 | 29 | 47 | 33 | 17 | 58 |
| `ρ=1/2` | 55 | 9 | 59 | 14 | 5 | 64 |

At 4,096 balanced people, all 64 interior REML fits at each cap were available and none needed repair. The paired change in covariance error from CLS to REML was −0.00082 ± 0.00094 at `ρ=1/12` and −0.00031 ± 0.00036 at `ρ=1/2`. At the larger cap the prediction RMSEs for CLS, REML and the minimal pooled release were 0.0151, 0.0165 and 0.0130, respectively. Both ML and REML share the unbounded objective cases in the table.

| Ragged people and cap | Base CLS covariance RMSE | Exact-`A` oracle | Weighted correction | Normalized correction | Median relative error of weighted / normalized `A` |
| --- | ---: | ---: | ---: | ---: | ---: |
| 4,096, `ρ=1/12` | 0.0765 | 0.0766 | 0.0847 | 0.0768 | 0.0523 / 138 |
| 4,096, `ρ=1/2` | 0.0316 | 0.0316 | 0.0340 | 0.0317 | 0.0213 / 56.1 |

At 4,096 ragged people and `ρ=1/2`, the paired change in covariance error from base CLS to weighted correction was +0.00283 ± 0.00626. Within the weighted plan, adding the correction to the same draw changed error by −0.0000020 ± 0.0000168. Even supplying exact `A` on the noisy base draw changed error by just −0.0000016 ± 0.0000199. At 256 ragged people and the same cap, covariance fits were available on 58 of 64 base draws and the base covariance RMSE was 0.290. Supplying exact `A` changed paired error by +0.00069 ± 0.00030. These results put the useful correction well below the error in the existing private moments.

### Random slope and private site effects

At 4,096 people with substantial within-person variation, the slope model's covariance RMSE was 0.0526 at `ρ=1/2` and 0.123 at `ρ=1/12`. The strong-case mean estimated correlation at the higher cap was 0.559 across all 64 draws, against 0.555. On the weak-component data, the slope variance was 0.00488 and its RMSE was 0.0219 even at the higher cap. Constraining the system put 29 of 64 fits on a boundary and shifted the slope variance upward by about 0.010. Keeping the interior covariance and weakening within-person variation instead raised the nonprivate condition number from 5.36 to 124. At `ρ=1/2` the PSD constraint cut covariance RMSE from 15.4 to 0.263, with 50 of 64 fits on a boundary. The weak variation makes the two person variances hard to separate despite rank four.

At 256 people and `ρ=1/2`, the slope and crossed-site designs were full rank noiselessly. The corresponding noisy raw solutions were indefinite on 60 and 61 of 64 draws. PSD constraints made estimates available for all 64 draws in each model, with covariance RMSE still 0.467 and 0.623. At `ρ=1/12` the fits were available on 56 and 48 of 64 draws, with fixed-effect Gram and optimizer failures. PSD feasibility alone carries little information about utility in this regime.

In the exactly confounded site fixture, site equals person structurally. The noiseless site and person columns of `D` coincide and only their sum can be identified. The private view produced full numerical rank on all 64 ideal draws. In the nearly confounded design one out of every 32 people visits another person's site on one of their four observations. This tests a genuine but weak distinction with denominators from the original private site assignments.

At 4,096 people, the median nonprivate condition number was 6.24 with genuine crossing and 267 with near confounding. At `ρ=1/2` the corresponding private medians were 6.25 and 186. The constrained estimator reduced the near-confounded covariance RMSE from 20.9 to 0.224, but put 53 of 64 fits on a boundary. The site variance alone had RMSE 0.151 on a target of 0.141. The weighted solve changed the paired error by −0.00066 ± 0.00061 and did little for this failure.

| Case at `ρ=1/2`, 4,096 people | Nonprivate / private median condition | Weakest contrast | Shared-noise variance shares `T / D / cross` | Raw indefinite / constrained boundary, of 64 |
| --- | ---: | --- | ---: | ---: |
| Intercept, balanced | 3.61 / 3.61 | Mostly residual | 97.7% / 2.20% / 0.06% | 0 / 0 |
| Slope, interior | 5.36 / 5.40 | Residual | 101% / 8.57% / −9.59% | 0 / 0 |
| Slope, weak within-person variation | 124 / 121 | Person intercept versus slope | 97.3% / 11.5% / −8.71% | 53 / 50 |
| Site, crossed | 6.24 / 6.25 | Residual | 99.0% / 9.11% / −8.06% | 0 / 0 |
| Site, nearly confounded | 267 / 186 | Person intercept versus site | 91.3% / 11.0% / −2.28% | 55 / 53 |

The released quadratic forms explain most of the local equation noise. Correlated uncertainty in `D` partially offsets it in the extensions. Using independent logical noise would miss that cancellation. The large error in weak directions also comes from solving an ill-conditioned design. One covariance-weighted fit changes the constrained boundary solution, with the same unconstrained optimum. At the higher cap, the interior slope and crossed-site fits at 4,096 people were already feasible on every draw, leaving both objectives at the raw solution.

### Utility across sample sizes

Each pair below is `ρ=1/12 / ρ=1/2`. CLS is the unweighted constrained fit from the base moment release. The nonprivate column uses one raw fit per independent sample. Balanced scenarios use four rows per person at 256 and 4,096 people, and eight at 16,384. The pooled release competes on the fixed effects and prediction only. Error columns summarize available fits, with covariance availability displayed explicitly. The runnable experiment prints component-wise bias and RMSE, fixed-effect availability, failure reasons, and paired differences for all cases.

| Synthetic design | Nonprivate covariance RMSE | CLS covariance RMSE | CLS covariance fits | CLS prediction RMSE | Pooled prediction RMSE |
| --- | ---: | ---: | ---: | ---: | ---: |
| Intercept 256, size 4 | 0.0212 | 0.403 / 0.263 | 58/64 · 64/64 | 0.426 / 0.144 | 0.256 / 0.105 |
| Intercept 4,096, size 4 | 0.00402 | 0.0483 / 0.0199 | 64/64 · 64/64 | 0.0243 / 0.0151 | 0.0171 / 0.0130 |
| Intercept 4,096, weak | 0.00246 | 0.0380 / 0.0180 | 64/64 · 64/64 | 0.0211 / 0.00970 | 0.0153 / 0.00791 |
| Intercept 256, ragged | 0.0164 | 0.375 / 0.290 | 40/64 · 58/64 | 1.03 / 0.284 | 2.97 / 0.181 |
| Intercept 4,096, ragged | 0.00411 | 0.0765 / 0.0316 | 64/64 · 64/64 | 0.0437 / 0.0206 | 0.0268 / 0.0140 |
| Slope 256, size 4 | 0.0432 | 22.6 / 0.467 | 56/64 · 64/64 | 2.38 / 0.369 | 0.267 / 0.112 |
| Slope 4,096, size 4 | 0.0117 | 0.123 / 0.0526 | 64/64 · 64/64 | 0.0483 / 0.0228 | 0.0202 / 0.0147 |
| Slope 4,096, weak slope variance | 0.00604 | 0.123 / 0.0499 | 64/64 · 64/64 | 0.0497 / 0.0236 | 0.0172 / 0.0119 |
| Slope 4,096, weak within-person variation | 0.0408 | 0.281 / 0.263 | 64/64 · 64/64 | 0.0574 / 0.0274 | 0.0210 / 0.0157 |
| Site 256, crossed | 0.0555 | 42.4 / 0.623 | 48/64 · 64/64 | 3.75 / 0.450 | 0.257 / 0.122 |
| Site 4,096, crossed | 0.0155 | 0.186 / 0.0829 | 64/64 · 64/64 | 0.0705 / 0.0362 | 0.0288 / 0.0248 |
| Site 4,096, nearly confounded | 0.0565 | 0.263 / 0.224 | 64/64 · 64/64 | 0.0719 / 0.0314 | 0.0190 / 0.0145 |
| Intercept 16,384, size 8 | 0.00162 | 0.0117 / 0.00485 | 32/32 · 32/32 | 0.00749 / 0.00394 | 0.00390 / 0.00299 |
| Slope 16,384, size 8 | 0.00477 | 0.0275 / 0.0115 | 32/32 · 32/32 | 0.0156 / 0.00886 | 0.00823 / 0.00708 |
| Site 16,384, crossed | 0.00549 | 0.0455 / 0.0194 | 32/32 · 32/32 | 0.0200 / 0.0141 | 0.0128 / 0.0125 |

At 4,096 people and `ρ=1/2`, the paired increase in mean per-fit prediction RMSE compared with the minimal pooled plan was +0.00558 ± 0.00256 for the ragged intercept, +0.00732 ± 0.00311 for the interior slope and +0.0106 ± 0.00453 for the crossed site. These comparisons include the change in calibration. At 256 ragged people and `ρ=1/12`, pooled OLS also had unstable available fits. The table includes that prediction RMSE and the experiment reports its missing fit.

| 4,096 people at `ρ=1/2` | Fixed-effect bias | Fixed-effect RMSE | Covariance-component bias | Covariance-component RMSE |
| --- | --- | --- | --- | --- |
| Intercept, balanced | −.0013, .0046 | .0117, .0095 | −.0002, −.0013 | .0125, .0155 |
| Intercept, ragged | −.0016, .0004 | .0166, .0121 | −.0004, −.0027 | .0209, .0237 |
| Slope, interior | .0009, −.0044 | .0168, .0154 | −.0026, .0000, .0024, .0000 | .0256, .0091, .0250, .0364 |
| Site, crossed | −.0013, −.0014 | .0288, .0220 | .0025, −.0001, .0038, .0004, −.0142 | .0278, .0104, .0330, .0256, .0644 |
| Site, nearly confounded | −.0005, .0082 | .0208, .0236 | −.0207, −.0002, −.0005, .0214, −.0020 | .152, .0114, .0337, .151, .0522 |

Covariance vectors are ordered person intercept variance, covariance and slope variance when present, site variance when present, then residual variance.

## Verification

The macOS native build passed the Lean core and FFI checks and the Python API and search suites. The experiment passed the focused native and dense-oracle checks and the full default run on Python 3.14.0, NumPy 2.4.2 and SciPy 1.17.1. The focused run took 3.7 seconds and the full study took 528 seconds, about nine minutes excluding the build. The Linux Rust checks, R integration and hosted CI were outside this local run.

## Decision

- **Random intercept.** Implement the two-equation nonnegative moment fit over the current release first. The 4,096-person interior cases support this in balance and with ragged sizes, particularly at `ρ=1/2`. Small samples and weak person variances need explicit boundary or insufficient-information output. Keep REML as a benchmark for a genuinely public balanced design. The next milestone is a postprocessor with tests for unavailable counts and invalid released predictor Grams and a documented small-component regime. Keep the existing statistics. Exact `A` corrects a small noiseless bias and its oracle gives no material utility gain at the tested privacy caps.
- **Random intercept and slope.** The same constrained moment estimator is a candidate when the design provides strong within-person variation and the covariance is interior. The large interior case worked even at `ρ=1/12`. The weak-variance and weak-variation cases can return PSD fits with poorly recovered components. The next milestone is to validate a release-only noise-to-signal check for the weak person-variance directions before offering the estimator as a general fit.
- **Person and site.** The simple PSD fit is useful in the strongly crossed, sufficiently large synthetic design. Defer general support when private site assignments can be nearly or exactly confounded. A noisy full-rank `D` can occur even with exact confounding, and the errors that matter trade person variance against site variance. The next milestone is an abstention check for that specific contrast using the shared trace and quadratic-form noise, tested on both nested and crossed layouts.
