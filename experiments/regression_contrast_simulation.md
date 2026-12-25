# Regression contrast validation

> The script this record runs called the deleted `LinearModel` API and was removed in batch R3
> (it is in git history). The results below are the record of those runs.

Run `python experiments/regression_contrast_simulation.py build/libopendp.dylib`.
The table uses seed 845823 and 500 independent row samples and physical noise
vectors per cell. The 5% Gram and 10% residual-scatter screens were fixed before
this run. The target is a prespecified slope of 0.75; predictors are bounded
uniforms, `z = r*x + (1-r)*u`, and independent homoskedastic errors are clipped at
±3. The fit is rerun on each draw. Scale is the encoded Gaussian SD, not rho.

Bias averages all point estimates; empirical SD and RMS predicted SE compare
only the draws with intervals. Unavailable counts include rank-deficient point
fits (which still have a minimum-norm estimate). Coverage and binomial Monte
Carlo SE are conditional on interval availability. A single returned interval
cannot validate conditional coverage.

| n | r | Scale | Bias | Empirical SD | RMS SE | Intervals / 500 | Coverage | MCSE | Unavailable / 500 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 64 | 0 | 0 | .0044 | .2225 | .2217 | 500 | .946 | .0101 | 0 |
| 64 | 0 | .02 | .0144 | .2201 | .2192 | 500 | .948 | .0099 | 0 |
| 64 | 0 | .5 | .0003 | — | .1946 | 1 | — | — | 0 |
| 64 | 0 | 4 | 2.6599 | — | — | 0 | — | — | 0 |
| 64 | .9 | 0 | −.0703 | 2.1310 | 2.0160 | 500 | .928 | .0116 | 0 |
| 64 | .9 | .02 | −.0836 | — | — | 0 | — | — | 0 |
| 64 | .9 | .5 | .0754 | — | — | 0 | — | — | 203 |
| 64 | .9 | 4 | −.4399 | — | — | 0 | — | — | 272 |
| 256 | 0 | 0 | −.0026 | .1055 | .1082 | 500 | .962 | .0086 | 0 |
| 256 | 0 | .02 | .0074 | .1091 | .1086 | 500 | .946 | .0101 | 0 |
| 256 | 0 | .5 | −.0022 | .1071 | .1086 | 500 | .958 | .0090 | 0 |
| 256 | 0 | 4 | .0095 | — | — | 0 | — | — | 0 |
| 256 | .9 | 0 | .0461 | 1.0123 | .9871 | 500 | .944 | .0103 | 0 |
| 256 | .9 | .02 | .0821 | — | — | 0 | — | — | 0 |
| 256 | .9 | .5 | 1.2692 | — | — | 0 | — | — | 124 |
| 256 | .9 | 4 | −1.1579 | — | — | 0 | — | — | 230 |

In cells with usable sample counts at nonzero scale, returned coverage was
94.6–95.8%, with empirical SD close to the predicted SE. The screen is
conservative for collinear designs even when they are numerically full rank.
These observations do not establish coverage outside the simulated settings.
