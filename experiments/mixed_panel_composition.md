# Site covariance and person panels at equal privacy loss

Run `PYTHONPATH=python OPENDP_LEAN_LIBRARY=$PWD/build/libopendp.dylib python experiments/mixed_panel_composition.py` after building native bindings. The experiment fixes one public synthetic panel (seed 32513, 1,024 people, 2–8 rows each, 16 sites, bounds `|x| ≤ 1`, `|y| ≤ 3`). It uses 48 ideal-Gaussian perturbations of the same noiseless statistics, not 48 native private measurements or fresh panels. All plans use unit gain (no pooled-block rescaling). Compare only with the same one-person add/remove distance and total ρ=1:

- **Fused:** one native covariance-plus-panels transformation; checked passing Gaussian scale.
- **Direct sum:** concatenate the two standalone physical encodings, keeping both copies of pooled moments. The squared radius is bounded by the exact sum of the squared certified component maps, including each numerical allowance. Use the upward-safe common scale meeting this bound at ρ=1.
- **Equal split:** account for the standalone site and panel releases separately, ρ=½ each, using their checked passing scales.

| Workload | Width | Distance-zero bound | Distance-one bound | Gaussian SD |
|---|---:|---:|---:|---:|
| Fused | 13 | 3.01e−10 | 254.621 | 180.044 |
| Site alone | 10 | 2.52e−10 | 242.916 | 242.916 (ρ=½) |
| Panels alone | 9 | 1.18e−10 | 111.140 | 111.140 (ρ=½) |
| Direct sum | 19 | 2.79e−10 | 267.133 | 188.892 |

Across fused, direct-sum, and split releases, decoded within `x²` noise SD was 254.621, 267.133, and 157.175; pooled and between `x²` SD equal their respective panel Gaussian scales. Within subtracts the person product, so its `x²` noise covaries with the pooled `x²` by +32,416, +35,680, and +12,352, and with the between `x²` by the negatives of those values. Only the fused workload shares the pooled draw between the covariance fit and the separately named pooled panel fit.

| Workload | Mixed fixed slope RMSE | Pooled slope RMSE | Within slope RMSE | Between slope RMSE | Site variance RMSE | Residual variance RMSE |
|---|---:|---:|---:|---:|---:|---:|
| Fused | .113 | .113 | .208 | 5.900 | .055 | .079 |
| Direct sum | .150 | .124 | .273 | 1.056 | .068 | .099 |
| Equal split | .201 | .071 | .141 | .324 | .088 | .125 |

All fits returned in all trials. Covariance estimates were interior in 48/48, 47/48, and 47/48 cases respectively; the other fits were on the boundary. Errors are relative to the noiseless fit on the same synthetic panel. The fused draw uses a separate ideal-Gaussian stream; direct sum and split rescale the same standalone streams. A between-slope error of 40.59 dominated the fused RMSE; the median absolute between errors were .452, .304, and .168. These are noisy, seed-specific results, not evidence that a smaller width or common scale protects the between fit against near-singular denominators. No allocation default changes are implied.
