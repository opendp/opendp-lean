# Experimental bindings compatibility

The Lean bindings follow OpenDP's Python Context API, the R Context API
branch, the multidp and range-aware-search branches, and the estimator
conventions in OpenDP PR #3204 where the native runtime has corresponding
operations. They are not drop-in replacements for the full OpenDP packages.
The native runtime, not a host-language budget calculation, enforces privacy
relations and interactive admission.

| Surface | Supported in these bindings | Current boundary |
|---|---|---|
| Context | Fixed equal or weighted splits; adaptive filter when no split is supplied; an unbounded odometer with infinite epsilon or rho; realized/remaining accounting | Domain inference treats data type and structure as public. R and Python use their native budget descriptors. Direct use of a fixed context's queryable bypasses its host allocation reports. |
| Query | Native chain construction, one calibrated parameter, `resolve`, `param`, `release`, standalone queries, nested contexts; Python `register` for extra constructors | Nested measure conversion is not supported. Deferred nested chains still require a decision boundary in the native relation. The native child cap is reserved in the parent at creation. |
| Search | Public Boolean and relation searches, inferred or explicit bounds, passing-side boundary and range-overflow recovery | Available constructor families are those provided by the Lean backend. In particular, upstream tests that require general `clamp` and `sum` transformations cannot run yet. |
| Privacy | Approximate DP, approximate zCDP, fixed-order RDP budgets, multidp guarantees, privacy filters and realized accounting | Not every OpenDP measure, descriptor, conversion, carrier or cross-measure interactive composition has a native counterpart. An odometer's realized cost is not a fixed guarantee for all adaptive transcripts. |
| Estimators | `StandardScaler`, `PCA`, `Ridge`, `LinearRegression` and bounded linear-model fitting; Python sklearn-style clone and parameter methods | Supported estimators use the native bounded moment domains and require public contribution and clipping bounds. Convenience `fit_transform` and `fit_predict` do not release private rows and raise rather than silently expose them. |
| Dataframes and plans | Native moment-row domains and supported R/Python host inputs | Polars lazy plans, margins and serializers are not supported. |

For a fixed-size vector under symmetric distance, replacement requires two
edits; use `unit_of(changes=1)` rather than one contribution.

Fixed-allocation contexts reject overlapping native submissions before
reserving a second slot. Host postprocessing runs after native admission
completes and may submit another query. Once reserved, a fixed allocation is
not refunded if execution or postprocessing fails. The host report can
therefore overstate native consumption. Filter and odometer reports come from
the native queryable and include admitted requests whose execution fails. An
unbounded odometer has no remaining budget. Use publicly fixed accounting
distances and avoid treating realized accounting parameters as a
transcript-level privacy guarantee.

`Context` and search examples are in `README.md`, Python docstrings,
`r/man/context.Rd`, `tests/python_api.py`, `tests/python_search.py` and
`tests/r_parity.R`.
