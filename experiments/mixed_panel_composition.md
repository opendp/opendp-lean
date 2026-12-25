# Site covariance and person panels at equal privacy loss

> The script this record runs called the deleted `LinearModel` API and was removed in batch R3
> (it is in git history). The results below are the record of those runs.

Run `PYTHONPATH=python OPENDP_LEAN_LIBRARY=$PWD/build/libopendp.dylib python experiments/mixed_panel_composition.py` after building native bindings. The experiment fixes one public synthetic panel (seed 32513, 1,024 people, 2–8 rows each, 16 sites, bounds `|x| ≤ 1`, `|y| ≤ 3`). By default it uses 48 ideal-Gaussian perturbations of the same noiseless statistics. Use `--native` for a separate sampling cross-check. The tables below use unit gain (no pooled-block rescaling). Compare only with the same one-person add/remove distance and total ρ=1 per trial:

- **Fused:** one native covariance-plus-panels transformation, with a scale checked against its native measurement map.
- **Direct sum:** apply a common-scale Gaussian to the concatenation of the standalone physical encodings, keeping both copies of the pooled moments. Take the Euclidean sum of the exact certified component maps (including numerical allowances) before rounding the common scale upward. The default run simulates this Gaussian.
- **Equal split:** account for the standalone site and panel releases separately, ρ=½ each, using their checked passing scales.

The script checks each native calibrated scale and rejects its preceding binary64 value. It does not invoke those measurements to obtain the scales. It also checks that the standalone and fused clean slopes and covariance estimates agree on this support, to relative tolerance `1e-12`.

| Workload | Width | Distance-zero bound | Distance-one bound | Distance-two bound | Gaussian SD |
|---|---:|---:|---:|---:|---:|
| Fused | 13 | 3.01e−10 | 254.621 | 509.243 | 180.044 |
| Site alone | 10 | 2.52e−10 | 242.916 | 485.831 | 242.916 (ρ=½) |
| Panels alone | 9 | 1.18e−10 | 111.140 | 222.279 | 111.140 (ρ=½) |
| Direct sum | 19 | 2.79e−10 | 267.133 | 534.266 | 188.892 |

The variances and covariances below are in squared moment units for the ideal Gaussian and the exact sparse decoder, before binary64 rounding. The fused mixed residual `x²` and panel pooled `x²` use the same decoder row; the script checks that identity. In both baselines the two coordinates belong to disjoint physical blocks.

| Method | Pooled `x²` variance | Within `x²` variance | Between `x²` variance | Pooled–within covariance | Within–between covariance | Mixed–pooled covariance |
|---|---:|---:|---:|---:|---:|---:|
| Fused | 32,416 | 64,832 | 32,416 | +32,416 | −32,416 | +32,416 |
| Direct sum | 35,680 | 71,360 | 35,680 | +35,680 | −35,680 | 0 |
| Equal split | 12,352 | 24,704 | 12,352 | +12,352 | −12,352 | 0 |

| Workload | Mixed fixed slope RMSE | Pooled slope RMSE | Within slope RMSE | Between slope RMSE | Site variance RMSE | Residual variance RMSE |
|---|---:|---:|---:|---:|---:|---:|
| Fused | .113 | .113 | .208 | 5.900 | .055 | .079 |
| Direct sum | .150 | .124 | .273 | 1.056 | .068 | .099 |
| Equal split | .201 | .071 | .141 | .324 | .088 | .125 |

All fits returned in all trials. Covariance estimates were interior in 48/48, 47/48, and 47/48 cases respectively; the other fits were on the boundary. Errors are relative to the noiseless fit on the same synthetic panel. The fused draw uses a separate ideal-Gaussian stream; direct sum and split rescale the same standalone streams. A between-slope error of 40.59 dominated the fused RMSE; the median absolute between errors were .452, .304, and .168. These are noisy, seed-specific results, not evidence that a smaller width or common scale protects the between fit against near-singular denominators. No allocation default changes are implied.

## Native sampling cross-check

Run the same command with `--native`. The fused arm invokes its native moment measurement on the synthetic people. The equal-split arm invokes the two standalone native measurements at their respective half-budget scales. The direct-sum arm concatenates the two **public, precomputed** standalone encodings and makes one native Gaussian invocation on that vector. The script checks that the rational direct-sum radius squares to at least the sum of the two certified squared maps, calibrates the Gaussian at that radius, and verifies that the immediately preceding binary64 scale fails. Dropping the site key for the panel branch maps each complete person independently, so a person insertion or deletion induces at most one edit in that branch. Squared Euclidean distance on the concatenation adds the squared block distances, yielding the conservative direct-sum radius even though both blocks use the same people. The direct-sum reduction and sampler are not packaged as a single native measurement from person records; this is not an end-to-end direct-sum timing or transport benchmark.

Unlike the ideal run, the native arms use independent, unseeded mechanism draws. The seed controls the synthetic panel only. Repeating on that public panel does not imply that repeated runs on private data would be free.

One macOS run at seed 32513 reproduced the passing scales in the table (including direct sum `188.8915032500786`). Each slope and both variance components were available in all 48 trials per arm; the split had two boundary covariance fits, and the other arms had none. In this run the direct sum had lower mixed-slope RMSE than fusion (`.131` vs `.152`), the opposite ordering from the ideal run. The fused between-slope RMSE was `7.158`, with median absolute error `.338` and a maximum error of `48.55`. These are sampling results, not a test of equivalence between the two noise paths or a stable ranking of the policies.

A separate four-row Lean fixture (`directSumPersonInvocation` in
`tests/moment_pair_compiler.lean`) does run checked direct-sum reduction and
one Gaussian together on packed person records. It checks map, decoder,
and runner integration, not the 1,024-person utility result above.

## Public pooled-gain sweep

```sh
for seed in 32513 32514 32515; do
  PYTHONPATH=python OPENDP_LEAN_LIBRARY="$PWD/build/libopendp.dylib" \
    python experiments/mixed_panel_composition.py --seed "$seed" --draws 80 --gains 0.5 2 4
done
```

Each seed generates a new synthetic panel, then compares policies with 80 paired Gaussian perturbations of that panel. Fused variants reuse the same standard-normal physical coordinates, but each has its own checked passing scale at whole-person add/remove distance one and total ρ=1. Noiseless slopes and variance components agree across fused variants on these fixtures. The table gives the range of the three per-seed RMSEs, not confidence intervals. Pooled and mixed fixed slopes are identical on the fused draw.

| Policy | Physical Gaussian SD | Mixed fixed slope | Within slope | Between slope | Site variance | Residual variance |
|---|---:|---:|---:|---:|---:|---:|
| Fused, gain 0.5 | 178.639 | .267–.358 | .474–.715 | 2.896–7.189 | .067–.101 | .118–.131 |
| Fused, gain 1 | 180.044 | .116–.155 | .238–.277 | 5.393–9.995 | .058–.068 | .084–.088 |
| Fused, gain 2 | 185.559 | .057–.077 | .185–.211 | 1.247–5.462 | .059–.061 | .073–.077 |
| Fused, gain 4 | 206.146 | .031–.042 | .183–.212 | 1.846–6.771 | .064–.065 | .075–.082 |
| Equal split | 242.916 / 111.140 | .144–.184 | .123–.143 | .439–.613 | .074–.097 | .112–.119 |

All slope and covariance estimates were available. Gain 0.5 produced 10 boundary covariance estimates out of 240; the other fused policies produced none. Gains 2 and 4 lowered the fixed and within slope RMSE on all three panels even though physical Gaussian SD increased and width stayed 13. Higher pooled gain did not consistently improve the between slope: gain 2 had worse between RMSE than gain 1 on seed 32513, and its median absolute between error was worse on all three panels. Equal split was better for the within and between slopes on every panel but worse for the mixed fixed slope and both variance components than gains 2 and 4. These are workload-specific tradeoffs, not a case for changing the default. This sweep measures estimator utility only; it does not benchmark transport, reduction, or fitting.
