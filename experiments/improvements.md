# Improvements after the moment model (approved 2026-12-24)

The user approved items 2, 3, 4, 5, 7, 8, 9, 10 and 11 of the improvement list. Item 1 (private
bound selection) and item 6 (logistic regression) were not approved. Hierarchical `levels` stay as
they are (user decision).

Order: batch (a) items 2 and the packer half of 11; (b) 4, 8, 3; (c) 7; (d) 9, 10; (e) the rest of
11; (f) 5. The full regression runs once per batch.

| Item | What | Done when |
| --- | --- | --- |
| 2 | Clamp each numeric column to its bound when packing (nonnegative columns to [0, b]); NaN and infinities still raise; membership still rejects out-of-range rows | One packer per host clamps; tests that expected rejection at pack time are updated and listed here |
| 11a | One packing path per host | `Model.pack` and the generic `member`/`invoke` encoder share one function |
| 4 | Compile errors name the term and the reason | Each refusal path in the suites gives a message naming the term |
| 8 | Response clip (L2 ball on the responses, offset folded in); covariance between reads; per-group reads of absorbed/between equations; recursive forecasts in `predict` | Each has a check against numpy/base R in both hosts |
| 3 | Accuracy preview without data: the noise SD of every released sum; coefficient SEs at caller-supplied public rows, labelled approximate | Preview equals the variance the reader reports on a release |
| 7 | Moment estimators from opendp-models that need only released sums | Each has a check against numpy; skipped ones are listed with the reason |
| 9 | Classical standard errors combining sampling and noise | Matches numpy OLS SEs as noise goes to 0, and adds the noise covariance |
| 10 | Free-size joint row-norm bound (P5) | 2g and 2h at parity; other family fixtures unchanged |
| 11b | Delete unreached modules; profile slow experiments | Build and suites pass; profile recorded |
| 5 | Usage guide with runnable examples; R help pages for model functions | The guide's examples run as a test |

Design calls:
- No L2 clip on by default: a default radius needs item 1. The clip stays one option away.
- Clamping happens only in packing; membership checks the declared bounds as before.

## Second list (approved 2026-12-24)

After batch (e) the user approved all the refactorings and the brms features below. Not approved:
other families (binomial, Poisson): forcing them through moments is the wrong mechanism.

| Batch | Items |
| --- | --- |
| R1 | One schema of options and output shapes exported by Lean and read by both hosts; split `Dynamic/MomentModel.lean` (spec parse, estimator dispatch with typed results, one JSON encoder) |
| R2 | One Float linear-algebra module; fold the old-file remainders into their users and rename the pair vocabulary |
| R3 | Compiled acceptance checks (regression time); regression script and baselines in the repo; docs consolidated (with batch (f)) |
| F1 | Formula sugar: `(… \|\| g)`, `(1 \| a/b)`, `ar(time, gr, p)`, `poly(x, k)`, `I(x^2)`; effects and tests (contrasts, Wald tests, R²) in both hosts |
| F2 | Gaussian priors on coefficients with a closed-form posterior that includes the noise covariance; splines `bs(x, df)` / `s(x)` as a bounded row-map basis |
| F3 | `me(x, sdx)` measurement-error correction; residual correlation of multivariate responses; `sigma ~ g` group heteroskedasticity |
| (f) | Usage guide and R help pages, after R1 so option names are final |

## Log

### Batch (a): clamp on pack, one packer per host (2026-12-24)

- `odp_lean_space_moment_table_schema` now also returns each field's radius rounded down to a float
  (`momentFloatBelow`) and its nonnegative flag.
- Python: `_pack_table` (in `_backend.py`) replaces `_encode_moment_batch` and the body of
  `Model._pack`. R: `.pack_table` (in `framework.R`) is called by `.encode_moment_batch` and
  `.model_pack`.
- Clamping: a scalar field to [-r, r] ([0, r] when nonnegative); a wider field radially into its
  L2 ball, with a 1e-12 relative margin. NaN and infinities raise. `member` packs without clamping,
  so membership still rejects out-of-range rows. Prediction rows are packed as given.
- Invoke reads its input through `readMember`, so a host clamping error can only cause a refusal.
- Changed test: `python_model_mixed.section_packed_rows` "out-of-bound value refused" became
  clamping checks (clamped sums, NaN and infinity refused, membership unchanged, nonnegative clamp).
  R: new `section_clamp`.
- Result: python model suites 915, python_search, build-r.sh (R model 365) pass.

### Batch (b): error messages, small gaps, preview (2026-12-24)

- Item 4: `odp_lean_model_error` names the first refused statistic and the reason
  (`momentModelDiagnosis`): a lag that reaches its series' time range, a term reading a column the
  table lacks, or a sensitivity bound too large for a double; a joint overflow is reported when
  each statistic passes alone. Factor and clip failures get separate messages. The compiler and
  its proofs are unchanged: the diagnosis recompiles single statistics on the error path.
- Item 8:
  - Response clip (`response_clip`: radius, center, scale per response). One L2 ball over all the
    responses, the offset folded in: z = clip((y − o − c)/s). A row-map field
    (`MomentClipField` with `minus`, `momentClipRow`). States are reported in raw units
    (intercept c + s·a, coefficients s·b); noise covariance, residual moments, mixed covariance
    parameters and their noise variances are scaled to match; predictions add the raw offset.
    Ridge and matrix penalties carry over exactly; l1 weights divide by s
    (`momentResponsePenalty`; elastic net rebalanced so both parts match). Without an intercept the
    center must be 0, as for the design clip. The scaler and PCA have no response, so they refuse it.
  - Reads: `read_release` takes `products` (values and noise covariance matrix) and per-group
    statistics `{"by", "left", "right"}` (Σ_g (Σ left)(Σ right)/n_g, the absorbed block's
    product). Hosts: `Release.read(..., by=, left=, right=)`, `Release.read_joint`;
    R `release_read(..., by, left, right)`, `release_read_joint`.
  - Recursive forecasts: `predict` takes `forecast` (row indices); those rows take their own
    prediction as the first response, repeated until nothing changes. Hosts: `predict(...,
    forecast=)`, `fit_predict(..., forecast=)` (1-based in R).
- Item 3: `odp_lean_model_preview` gives each equation's statistics and their exact noise sd at a
  scale (a zero draw: read variances do not depend on the draw). Hosts: `Model.preview` /
  `model_preview` (scale, or bounds + privacy loss calibrated as fit does; optional public rows
  give approximate coefficient noise sds from a noiseless draw of those rows).
- Fixed on the way: `Fit.inference` passed a temporary's handle to the native call (the value was
  freed first), which returned garbage or crashed with factor models.
- Result: python model suites 942, build-r.sh (R model 374) pass.
- Lean regression: CI's full build (10241 jobs), CI's 15 files in place and the 14 moment
  experiments: every file exits 0 with no errors; experiment outputs equal the stage 7 outputs
  except ReaderPorts and MomentReader timing lines.

### Batch (c): estimators from released moments (2026-12-24)

- `OpenDP/Measurements/MomentEstimators.lean`: plain binary64 postprocessing of one equation's
  reads; no statistic, bound or proof obligation is added. New `estimator` cases (one per
  estimator), all reading the equation's terms:
  - `{"covariance": s}` (empirical at 0, shrunk toward the mean eigenvalue otherwise),
    `{"graphical_lasso": α}` (sklearn's cd mode), `{"factor_analysis": k}` (sklearn's lapack
    iteration on the covariance).
  - Class estimators `{"lda": g}`, `{"qda": g}`, `{"naive_bayes": g}`, `{"centroid": g}` read the
    Gram within each level of factor g through the existing `levels` reads: the listed levels
    are read and the reference level is the pooled Gram less the others, so the release holds one
    Gram per class and no more. Naive Bayes and the centroids read squares only (`diagonal`).
  - Several outputs `{"cca": k}`, `{"pls": k}`, `{"reduced_rank": r}`, `{"multitask": [α, ρ]}`
    read the products of the responses (`response_gram` is set for them).
- Hosts: Python `EquationFit` exposes every output by name; R shapes arrays as vectors or
  matrices (`.model_shape`).
- Checks (tests/python_model_moments.py, exact releases): EmpiricalCovariance, ShrunkCovariance,
  GraphicalLasso (1e-6), FactorAnalysis (up to sign, 1e-6), LinearDiscriminantAnalysis (lsqr),
  QuadraticDiscriminantAnalysis, GaussianNB, NearestCentroid, PLSRegression (scale=False),
  MultiTaskElasticNet and MultiTaskLasso against scikit-learn; reduced rank and CCA against numpy;
  VAR(1) (least squares with two responses and lags, no estimator of its own) against numpy.
  R: covariance, LDA and full-rank PLS against base R.
- Covered without a new case: AR and VAR (lags), IV2SLS (`iv(d, z)`), LaggedIV2SLS
  (`iv(d, lag(z, 1))` with a series), fixed, between, random-intercept and nested
  random-intercept regressors (blocks), PCA and StandardScaler (existing).
- Skipped:
  - KMeans and GaussianMixture: each step needs sums over a partition that depends on the previous
    step's private output, so they are several adaptive releases, not postprocessing of one.
  - HuberRegressor: iteratively reweighted sums, so several adaptive releases (as KMeans).
  - LogisticRegression: item 6, not approved.
  - YuleWalkerVAR: the same VAR model as the least-squares fit, estimated from whole-series
    autocovariances; the least-squares VAR covers the model, so a second estimator of it was not
    added.
- Result: python model suites 993, build-r.sh (R model 378) pass.
- Lean regression: CI's full build (10243 jobs), CI's 15 files and the 14 moment experiments exit
  0 with no errors; outputs equal batch (b)'s except ReaderPorts and MomentReader timing columns.

### Batch (d): standard errors, free-size P5 (2026-12-24)

- Item 9: `standard_errors` (least squares) reads the response Gram and reports, in state order
  (intercepts, then each response's coefficients), `sampling_covariance` = Σ_ab/(n − k) ⊗ (X′X)⁻¹
  (Σ the residual cross products, k the coefficients per response with the intercept) and
  `standard_errors` = √diag(sampling + noise covariance), both in raw units under a design or
  response clip. Equations with blocks, instruments, an offset, a residual lag or a penalty
  report none (the classical formula does not apply). Checks: numpy OLS standard errors on an
  exact release, the two-response Kronecker covariance, sampling + noise = squared standard
  errors with noise, a no-op clip, refusal for the scaler; R against `lm`.
- Item 10: not done. The free-size gain needs a non-diagonal output basis certified only for
  complete Grams of unit-scaled columns with mass and squares (the old `jointRowMoments?`
  matched exactly that shape). That is a special-case encoding, which the standing rule against
  feature-combination constructors forbids; no general certificate was found (bounding
  sup ‖B·Δs‖ over the box for a public B is a quartic problem). The gap is variance only,
  1.18–1.27× on fixtures 2g and 2h; the maps are already equal.
- Lean regression: CI's full build, CI's 15 files and the 14 moment experiments exit 0 with no
  errors; outputs equal batch (c)'s except reader timing columns.

### Batch (e): unreached code, slow experiments (2026-12-24)

- Reachability, by Lean's constant graph (`getUsedConstants`), from the native exports and from
  every name the Lean tests and experiments mention; every candidate also checked by text,
  because partial functions hide their bodies from the graph.
  - Deleted: `Transformations/RowMoments` (no user anywhere; `NativeMoments` now imports
    `BoundedVectorSum` directly) and 32 declarations nothing uses, e.g. the old row-plan
    request keys, `certifyPolynomialCoordinate?`, `makeFieldMoments?`, the LinearFit block
    listers, `makeDesignRows?`, `certifyCalendarLag?` with its four lag energy lemmas in
    `TorchScatter`, `certifyCoupledScalarBlock?`.
  - Kept: `MomentContraction`, `MomentPairJoint`, `MomentTrace` and the old pair compiler are
    unreached from the exports but run in the CI test `moment_pair_compiler`, the MomentCompiler
    oracle and the reader experiments (`delete.md` updated). Theorems that no definition uses
    are kept: they are the verified claims (the four lag lemmas went because they served only
    the deleted `certifyCalendarLag?`). The general framework's unused theory modules
    (adaptive, concurrent, PLD) are outside the moment work and were left alone.
- Profile (one Lean process, nothing else running; times from the regression's log stamps and
  from instrumented copies):
  - MomentAcceptance is the slow experiment: 43 min in the regression, 30 min alone. Its time is
    interpretation of postprocessing, not compilation or proof checking: noise covariance of the
    2SLS fit by central differences (two refits per released column, about 9 min for the first
    scale and 2 min for the second), reading every request against its reference on the rows
    (8 min of minimum-variance reads), the noise variances of the mixed fit (5 min), and the
    request lists and reads at the second scale (about 2 min). The native library compiles the same
    code, so the hosts run these in seconds; only `#eval` pays.
  - MomentTemporal: 7 min in the regression (86 s alone; K2, the lag workload's old-vs-new
    comparison, is 79 s of interpretation). MomentModelBlocks 3 min; the others 2 min or less,
    most of it loading `OpenDP`.
  - The 23 min and 11 min recorded earlier for MomentTemporal and MomentTerm do not hold now;
    MomentAcceptance is the one that is slow. No speedup was made: the cost is the
    interpreter on checks that compare against references, and cutting them would weaken the
    experiment.
- Result: CI's full build (10241 jobs), python model suites 998, build-r.sh (R model 379) pass.
- Lean regression: CI's 15 files and the 14 moment experiments exit 0 with no errors; outputs
  equal batch (d)'s except reader timing columns.

### Batch (e), second part: the old stack deleted (2026-12-24)

On request, everything in the moment modules that no native export reaches is deleted, together
with the tests and experiments that kept it alive.
- Method: Lean's constant graph from every constant outside the moment modules (exports and the
  rest of the framework), with partial functions followed through their `_unsafe_rec`
  implementation. In the moment modules, a theorem stays when its statement mentions only kept
  definitions. Declarations of the new table stack (table, term, compiler, reader, weighted mass,
  windows, row bounds, one-hot, fit diagnostics) stay unless they use deleted old-stack constants.
  Private declarations orphaned by the deletion were removed after the build named them.
- Theorem check: by the reach rule every deleted theorem names at least one deleted definition.
  The deleted theorems whose statements also mention a definition the exports reach were listed
  (177) and about ten were read; in those the subject is a deleted definition (the old
  batch-domain membership `momentFieldsMember`, `MomentBatch.mapFields`, `MomentBatchRowMap.lift`,
  `runRows`, the old fit indexes, the Torch, calendar and scatter blocks). One kind relates live
  code to deleted helpers: lemmas such as `momentPairValue_innerSingleton`, `momentPairValue_sort`
  and `momentPairNormalize_sound` characterized `momentPairValue` (live, under the term stability
  proofs) through the deleted pair normalization and diagonal helpers. They went with those
  helpers; restoring them would restore the helpers too.
- Left in the old files (about 1,500 lines in 17 files): only what kept code uses, e.g.
  `momentPairValue` and the shared Gram lemmas under `MomentTermStability` and `MomentRowBound`,
  the registry's grouping modes in `MomentGroupedProgram`, the `MixedCovariance` and `LinearFit`
  inputs.
- Deleted (about 10,500 lines of `OpenDP/`): the old pair compiler and its request types, the old
  fit plan and row plan, the calendar, Torch, scatter and compact Gram blocks, multiple-factor
  rows, the native float sum and selected moments, and the theorems about them.
  `MultipleFactorRows`, `MomentDatasetProgram` and `MomentPairJoint` became empty and are gone.
- Tests and experiments:
  - `tests/moment_pair_compiler.lean` deleted (and from CI).
  - `tests/mechanisms.lean`: the 20 sections on the native float sum, selected moments, compact
    Gram, angular, scatter, calendar and Torch blocks deleted.
  - `experiments/MomentCompiler.lean`, `MomentTerm.lean`, `ReaderPorts.lean` and
    `TermStability.lean` (old-vs-new comparisons over frozen old requests) deleted; their results
    stay in `compiler.md`, `term.md`, `reader.md`, `certificates.md` and `family_parity.md`.
  - `experiments/MomentReader.lean` builds its requests as terms directly; output unchanged.
  - `experiments/MomentTemporal.lean`: K2 (old mixed layout against the new compile) deleted.
  - `experiments/NumericsAxioms.lean`: the 41 deleted names left the audit list.
  - `experiments/MomentTable.lean`: the axiom line for `ofRows_member_iff` (the bridge from the old
    row domain, deleted) is gone.
- Result: CI's full build (10235 jobs) and its 14 Lean files pass (`mechanisms` and
  `NumericsAxioms` after the cuts above); the 10 remaining moment experiments exit 0 and match
  batch (d)'s output except the removed K2 block, the removed axiom line and reader timing.
  build-native.sh (python model suites 998) and build-r.sh (R model 379) pass.

### Batch R1: one place for options and outputs; the model module split (2026-12-24)

- Options: the native specification reader is the only list of option names. It refuses an unknown
  key by name (`unknown equation option 'weights'`, `unknown clip key 'radios'`, likewise for model
  and factor keys), and reads a bare value where it expects a list (R writes a vector of length one
  as a scalar). Python's `_OPTIONS` and R's `.model_options` are gone, and so are R's per-option
  `as.list` conversions; Python keeps its penalty and series sugar. An unknown option now surfaces
  when the plan compiles (`The model does not compile: unknown equation option ...`), not when
  the `Model` is built.
- Outputs: R shapes every output as a vector or matrix except the structured ones (`name`, `error`,
  `terms`, `states`, `status`, `diagnostics`, `levels`, `covariance`, `coefficients`,
  `intercept`, `rank`); the per-key list is gone. `noise_covariance` and `sampling_covariance`
  are now matrices in R (`fit_contrast` and its test no longer rebuild them).
- `Dynamic/MomentModel.lean` (1,040 lines) is three modules: `MomentModelSpec` (row-map clip,
  JSON readers, estimators, the specification, the plan), `MomentModelOutput` (release helpers,
  JSON encoders, standard errors, and the fit: one function per estimator family returning named
  fields or an error, `momentFitVector`, `momentFitClasses`, `momentFitOutputs`,
  `momentFitLinear`, behind a four-line dispatch in `momentFitEquation`) and `MomentModel` (the
  native exports). Export names and the audited declaration names are unchanged.
- Check of the split: the raw JSON of every native call in the Python suites was logged before and
  after, with the calling test section. With numbers masked, 16 calls differ; all are noisy
  releases (a three-row fit at epsilon 1 that the test allows to fail, which succeeds 22 times in
  40; fits at rho 1e8 and 1e20 whose covariance components, boundary flag or R² depend on the
  draw). Exact releases agree; key sets, nesting and error messages are unchanged. The pass count
  moves by one because one check runs only when the three-row fit succeeds.
- Errors: preview and refit name the reason too. When `model_preview` or `fit_release` returns
  nothing, both hosts ask `model_error` about the specification they sent and raise its message,
  falling back to the generic one.
- New checks: unknown option and clip key refused by name (at compile and on a refit), a bare
  clip center and scale, and in R the adaptive (a bare weight) and elastic net penalties against
  the lasso.
- Result: CI's full build (10239 jobs) and its 14 Lean files pass; the 10 moment experiments match
  the previous batch except reader timing (and the K2 block and axiom line removed in batch (e)).
  build-native.sh (python model suites 1001, 1002 standalone; the count varies by one with a noisy draw) and
  build-r.sh (R model 384) pass.

### Batch R2: one Float linear-algebra module; old-file remainders folded; names (2026-12-25)

- Method: the Lean constant graph gave, for every declaration in the 44 leftover modules, the
  modules that use it. Rule per module: no outside user, delete; one user, fold the whole file
  into it; several users, merge with its cluster. Files were concatenated in import order (a
  script checks for duplicate declaration names), and importers of a removed module now import
  its replacement or, for a deleted module, its own imports.
- Float linear algebra: `Measurements/FloatMatrix.lean` (167 lines) holds the Jacobi eigensolver
  and spectrum of an exact symmetric matrix (`jacobiRotate`, `Eigenpair`, `symmetricSpectrum?`),
  the spectral solve of the linear fits (`spectralSolve?`), `ratToFloat?`, `ratDot`, and the
  binary64 matrix operations (`FloatMatrix`, `matT`, `matMul`, `matVec`, `matAdd`, `matScale`,
  `matSet`, `vecDot`, `vecNorm`, `floatEigen?`, `spectralMap?`, `pinv?`, `invSqrt?`). These came
  from `MomentFit`, `MomentEstimators` and `MixedCovariance`, whose `fit*`, `moment*` and
  `mixed*` prefixes are gone. Two exact duplicates merged: `momentApplyJacobian` (= `matVec`) and
  `mixedDot` (= `vecDot`, same products added in the same order). The coordinate-descent loops
  and the exact solvers stay where they are.
- Deleted, because no code or theorem uses them: `CompactGram`, `MomentCalendar`,
  `MomentContraction`, `MomentPrecision`, `MomentScatter`, `MomentTrace`, `TorchCenter`,
  `TorchMoments`, `TorchScatter`, `RowMomentPlan`. They held only theorems; batch (e)'s rule kept
  a theorem whenever its statement named only live constants. Each of the 16 public ones was read
  in the backup: none depends on deleted code. Five are about live definitions:
  `momentFieldAppend_member` (field domains), `momentNormalizedDot_self_nonneg`,
  `productEnergy_radial_le` (product blocks and `momentNormalizedDot`, now in `MomentRowBound`),
  `momentSelectedField_energy_le` and `momentSelectedField_decode` (field coordinates). The rest
  are plain algebra: `SymmetricClose.mapUnits`, `momentCoupledScalar_energy_le`,
  `momentCoupledScalar_reconstruct`, `momentChannelGram_sum`, `momentProduct_le_member`,
  `momentProduct_abs_le_one`, `momentDifferenceEnergy_eq`, `momentOccupiedSum_abs_le`,
  `momentCenteredUpdate_modes_energy_le`, `momentCenteredUpdate_energy_le`,
  `momentSchur_energy`. They can be restored from git if a future proof needs one. Kept and
  moved: `momentProduct_sum` (to `MomentGrouped`), `momentRoundedVector_error` (to
  `MomentFloat`), `RowFieldRef` (inlined as `LinearFieldRef := Nat × Nat`).
- Folded, in import order:
  - `MomentFloat` ← `NativeMoments`, `MomentMetric`, `MomentTransformation`, `NativeProduct`,
    `MomentTerms`, `MomentDecoder` (dataset domain, rounding constants, decoder);
  - `MomentBatch` ← `SelectedMoments`, `MomentFieldSlices`, `MomentBatch`,
    `MomentBatchReference` (row and field domains, input schema, row maps). It no longer imports
    the grouped and pair stack, which it pulled in only transitively;
  - `MomentTableMap` ← `MomentBatchMap`;
  - `MomentGrouped` ← `MomentGrouping`, `MomentGroupedNative`, `MomentGroupedShared`;
  - `MomentTerm` ← `MomentPairCompiler`;
  - `MomentTermStability` ← `MomentPairGrouped`, `MomentPairPrivacy`, `MomentPairReduction`,
    `MomentPairStability`, `MomentGroupedProgram`'s one lemma moved to `MomentFloat`;
  - `MomentRowBound` ← `MomentAngular`, `MomentQuadratic`, `MomentJoint`, `MomentPairProgram`;
  - `LinearFit` ← `MomentFitPlan`; `DesignRows` ← `FactorRows`;
  - `MomentModelFit` ← the rest of `MomentFit` (statistics, scaler, ridge, PCA) and `IVFit`.
- Names: the pair vocabulary of the old compiler is now the cross statistic (`MomentCrossGroup`,
  `MomentCrossData`, `momentCrossValue`, `momentCrossMass`, `momentCrossProduct`,
  `momentCrossGroupedValue`, `momentCrossGram*`, `MomentCrossObservation`, `momentCrossLift`,
  and `MomentTermData.ofCross`, `MomentTermGroup.ofCross` for the embedding into terms). The
  runtime helpers are named for what they do: `MomentTermAllocation`, `MomentViewPivot`,
  `momentViewScale`, `momentViewWeightScale`, `momentViewCompactWeights`,
  `momentFeatureMagnitude`. The old scaled-monomial structure `MomentTerm` is `MomentMonomial`,
  so `MomentTerm` names only the module of `MomentStatTerm`. `MomentTermAtom.pair` (a pair of
  monomials), `jointPairs` (pairs of indices) and `momentPairwiseFold_congr` keep their names.
  `experiments/MomentAcceptance.lean`'s local `matMul` is `ratMatMul`. No exported symbol
  changed; `NumericsAxioms.lean` and `tests/*.lean` are byte-identical to before the batch.
- Each merged module has a short header naming its parts; the former files' titles are `##`
  sections (comment-only change, rebuilt after the regression).
- Size: 319 → 284 Lean files under `OpenDP/`, 101,962 → 101,234 lines. `MOMENT_MODEL_DESIGN.md`
  still cites the old files (its references were already stale); batch R3 consolidates the docs.
- Result: CI's full build (10169 jobs) and its 14 Lean files pass; the 10 moment experiments match
  R1's output exactly except reader timing. build-native.sh (python model suites 1002) and
  build-r.sh (R model 384) pass.

### Batch R3: compiled acceptance; the regression in the repo; docs (2026-12-25)

- Compiled acceptance: `experiments/MomentAcceptance.lean` is a `lean_exe` (`momentAcceptance`)
  instead of an `#eval`. Its time was interpretation of reads and refits; compiled it runs in
  1 min 48 s (30 to 43 min interpreted), with output identical to the baseline. Building it
  reuses the native closure, so the build adds 18 s. It counts failed checks and exits 1 if any
  fail; CI runs it after compiling the native closure.
- `scripts/regression.sh` replaces the scratch script: CI's proof build and Lean check files (the
  same lists as `ci.yml`, run one at a time), then the ten moment experiments compared with
  `experiments/baselines/` (seeded from R2's output; numbers before ` ms` masked). Logs go to
  `build/regression/`; `--update` replaces the baselines; the exit code is nonzero on any failure
  or difference. After the proof build the whole run takes about 7.5 minutes (about an hour
  before).
- Docs: `MOMENTS.md` describes the stack as built (pipeline with its modules, specification and
  options, formula grammar, host functions, checks) and is linked from `README.md`.
  `MOMENT_MODEL_DESIGN.md` carries a note that its code references predate the rebuild.
  `experiments/README.md` indexes the checks, the stage records and the records of the old stack.
  The five simulation scripts that called the deleted `LinearModel` API are removed; their
  records stay, each with a note. The usage guide and R help pages remain batch (f), after the
  features.
- `TECHNICAL.md`: the model options and estimators are the current lists; the precision section
  describes the joint bound as ported (fixed size; the free-size version is not implemented); a
  stale mention of calendar transformations is gone.
- The acceptance exit code was tested: with one check forced false it printed `1 acceptance
  checks failed` and exited 1.
- Result: `scripts/regression.sh` passes: build (10169 jobs), the 14 CI Lean files, and the ten
  experiments with 0 diff lines. No host code changed, so the Python and R suites were not rerun.

### Batch F1: formula sugar; effects and tests (2026-12-25)

- Formula sugar, in the Lean parser only (tokens `||`, `/`, `^`, `=`; named call arguments):
  - `(1 + x || g)`: one block per term, `(1 | g) + (0 + x | g)`;
  - `(1 | a/b)`: `(1 | a) + (1 | a:b)` (`a/b/c` adds `a:b:c`); in fixed terms `a/b` is
    `a + a:b`, where `a:b` joins every variable of `a` (R's nesting); `(a + b)*c` now expands;
  - `poly(x, k)`: the raw powers x, …, xᵏ. Not R's default orthogonal basis, which is computed
    from the data; fitted values agree, coefficients are `poly(x, k, raw = TRUE)`'s;
  - `I(...)`: products and whole powers of numeric columns (possibly lagged), one term. A sum
    such as `I(x + z)` is refused: it would need a derived field;
  - `ar(time, gr, p)`, positional or named: the existing lag-one residual covariance on the
    series (gr, time). It is reported as a variance component (a covariance in squared response
    units), not as brms's coefficient φ; φ is its ratio to the residual variance. p > 1 is refused with a message (only the lag-one residual exists). `ar()` with
    `residual_lag`, or with lagged terms, is refused as `residual_lag` is.
  - A repeated factor is named as a power: `x^2`, `x^2:z` (was `x:x`).
- Effects and tests, host arithmetic on released covariances, both hosts:
  `contrast(..., covariance = "noise" | "sampling" | "total")`, `wald` (joint linear hypotheses,
  χ² statistic, df from the rank, p-value; Python's tail is the regularized gamma, checked
  against scipy), `effects` (predictions and SEs at public rows; the design is read from
  predictions with unit states, so factors, products, lags and clips are the model's own), and
  `r_squared` (Python property; R reads `diagnostics$r_squared`).
- Checks: each sugared formula against its hand expansion (same map, identical exact fit,
  including `||`, nested and `ar` on the mixed fixture), poly against numpy polyfit and R's raw
  `poly`, `I(x*z)` against OLS; contrast, Wald and effects against numpy/scipy and R's `lm`,
  `vcov`, `predict(se.fit = TRUE)` and `pchisq`; total = sampling + noise with noise.
- Review fixes: `effects` subtracts what `predict` returns for the zero state, so an offset is
  added to the prediction but not to the design (checked with `y ~ x + offset(o)` in both
  hosts); the equivalence checks also require a fitted state, and `(1 + t || id)` is checked to
  have one variance parameter fewer than `(1 + t | id)`; the missing-sampling-covariance message
  names the equations that have none.
- Result: `scripts/regression.sh` passes (0 diff lines; run before the last edit, which changed
  only a doc comment and one error message in the parser); build-native.sh (python model suites
  1042) and build-r.sh (R model 395) pass.

### Batch F2: Gaussian priors; spline bases (2026-12-25)

- Priors. The equation option `prior: {mean, sd, sigma}` is a new `MomentPenalty.prior`:
  - The coefficients get independent normal priors (one mean and sd each, or one for all) and
    the intercept a flat one.
  - The estimate is the conjugate posterior mean, computed as a shifted matrix penalty:
    β − m, with M = diag(σ²/sd²) (`momentPriorFit?`, `FitSummary.shift?`).
  - σ is the one given or, when absent, √(RSS/(n − k)) of the OLS fit on the release.
  - The output `posterior` = {sigma, covariance, sd}. The covariance is
    σ²(X′X + diag(σ²/sd²))⁻¹ plus the release's noise covariance, in the raw units under clips.
  - Under a design clip the mean and sd scale with the clip's scale. Under a response clip the
    mean, sd and σ divide by its scale.
  - A penalty and a prior together are refused by the specification ("give a penalty or a
    prior, not both"): they are two values for one option.
- Splines are row maps (`MomentModelSpec`, "MomentSpline"):
  - `bs(x, df | knots, degree, Boundary.knots)` appends one field per distinct basis. Repeats
    share it across equations; field order is per equation: its new bases, then its design
    clip, then its response clip.
  - The field is the full B-spline basis at the column's value clamped to the boundary. It is
    computed exactly in `Rat` by Cox–de Boor (last span closed; binary64 since batch (f)), then pulled into the unit L2
    ball, so membership is `designRoundRows_member` and no B-spline lemma is needed. Terms read
    functions 2..K (R's `intercept = FALSE`) and are named `bs(x)[j]`.
  - The boundary defaults to the column's public bound. `df` places evenly spaced knots, not
    R's quantiles.
  - The formula tokenizer gained decimals and negative numbers, and `c(...)`, for knots.
  - `s(x, k = 10, sp = λ)` is a P-spline: the cubic basis with k functions, plus λ‖Δ²β‖² with
    the dropped first coefficient fixed at 0. It is a new `MomentEquation.smoothing` matrix
    that every fit path adds to its own quadratic part:
    - ridge and matrix: added;
    - prior: added to the precision, and the shift uses G + S;
    - lasso and elastic net: added to the Gram in `fitElasticNet?`;
    - standardized ridge: converted to raw units α·var_j;
    - IV: through the projected solve (checked against penalized 2SLS);
    - design clip: S⁻¹SS⁻¹.
  - λ is public; nothing selects it from data. A smoothed fit has no sampling covariance.
- Checks:
  - Priors: sd → ∞ equals OLS; N(0, .5²) with σ = 1 equals ridge 4; mean and covariance equal
    the numpy and base-R conjugate with σ given and estimated; with noise the posterior
    covariance exceeds the noise covariance; clips that clip nothing leave the posterior
    unchanged; errors.
  - `bs`: equals OLS on scipy's `BSpline` basis and R's `lm(y ~ splines::bs(...))` (knots;
    degree 2 with the column bound); `df` and degree 1; clamping at and beyond the boundary;
    `bs(x):z` with `bs(x)` (one field); `bs(lag(x, 1))`; a noisy fit; errors.
  - `s`: equals (X′X + λD′D)⁻¹X′y in numpy and R; `sp = 0` equals `bs`; with ridge, prior
    (mean and posterior covariance), lasso at 0, lasso, standardize, and a clip; no sampling
    covariance; errors.
- Review fixes:
  - Refits: the refit guard (the refit's appended fields must be a prefix of the compiled
    ones) already covers spline fields, so a basis that was not compiled is refused and never
    misread. A refit that drops an earlier equation's clip or basis is refused too. That is
    pre-existing and conservative. Checked both ways.
  - A spline field that does not apply now gets its own message, which names the column and
    the boundary (for example, knots outside the column bound, or a bound of 0).
  - `s()` terms are named `s(x)[j]`. A second distinct basis on a column is named `bs(x)#2[j]`,
    where before, duplicate names were silently dropped by the host's dict.
  - New checks: predictions at public rows, including beyond the bound, equal the clamped scipy
    basis times the coefficients; `s()` + `iv()` equals penalized 2SLS on the projected design.
- Result: `scripts/regression.sh` passes except `MomentFormula`, which failed because its
  positional `MomentFormulaSchema` literals predate the new `splines` field. After that fixture
  fix, rerunning it gives output identical to the baseline. After the review fixes,
  build-native.sh gives python model suites 1100 and build-r.sh gives R model 402. The review
  fixes touch only error text, labels and tests, so the regression was not rerun.

### Batch F3: measurement error, sigma ~ g, residual correlation (2026-12-25)

- `me(x, sd)` (sd a column or a number): a new `MomentEquation.errors` list.
  - `MomentEquation.read?`, the single pooled read every least-squares path uses, now returns
    the latent moment. It inverts the Gaussian expansion
    E[x_obs^k r] = Σ_{j even} C(k, j)(j − 1)!! E[x^(k−j) sd^j r] step by step, for every error
    column and lag read at least twice in the monomial.
  - `gram` and the level reads request the correction monomials; plans without `me()` are
    unchanged.
  - A corrected centered design Gram that is not PSD fails the fit.
  - With blocks, levels or the lag-one residual, `me()` is refused, because their per-key
    statistics are not corrected (a correctness limit, stated in the message). Under a design
    clip only products that read x directly are corrected (documented).
- `sigma: "g"`: a new `MomentEquation.sigmaBy` (the factor's non-reference indicators).
  - It reads the Gram within each level (`sigmaGram`, plus the level masses).
  - `fitSigma?` is feasible GLS. It calls the equation's own solve (`fitLinearWith?`, so
    penalties, priors, splines and instruments apply) on level moments weighted by 1/σ_k², sets
    σ_k² = RSS_k/n_k, and rounds the weights to binary64 so the rationals stay small. It stops
    when the variances agree to 1e-13, after at most 100 rounds.
  - `fitLinear?` uses it, so the noise covariance follows by central differences.
  - The output `sigma` maps level names to sds. A nonpositive level mass or RSS fails the fit,
    with sigma null.
  - It needs least squares and one response, and is refused with blocks or the lag-one
    residual.
- Diagnostics `residual_correlation` (rescor): R_ab/√(R_aa R_bb) from the residual cross
  products; null when a diagonal is not positive.
- Checks, numpy and base R:
  - rescor equals `corrcoef` of the OLS residuals;
  - `me(x, sx)` and `me(x, 0.4)` equal the moment-corrected normal equations;
  - `me(x, sx) + I(x^2)` equals a recursive latent-moment reference;
  - `me()` moves the slope toward the truth;
  - an sd beyond the spread fails;
  - `sigma` equals a 200-round FGLS loop (coefficients and per-level sds);
  - heavy noise gives either finite sds or a clean failure;
  - the error messages.
- First result: `scripts/regression.sh` passes (every CI file exits 0, every experiment has 0
  diff lines; this run also covers F2's review fixes). Python model suites 1118, R model 406.
- Review fixes:
  - No classical sampling covariance under `me()` or `sigma`, and no conjugate posterior;
    the host messages list both.
  - Units under `sigma`: penalties see weights normalized to Σ n_k w_k = n. A prior sees
    1/σ_k² with σ = 1: the conjugate posterior mean given the level variances. Checked with
    the response multiplied by 1 and by 10.
  - `sigma` fails when the variances have not settled after 100 rounds; the output reuses the
    one fit.
  - `me()` with `levels` is supported: `levelGram` requests the correction monomials, and
    `levelRead?` reads them in that form. Checked per level against numpy. Only blocks and the
    lag-one residual are still refused, because their per-key statistics include same-row
    products the correction does not cover. The parser's doc names this one limit.
  - rescor is null when, under noise, a correlation falls outside [−1, 1].
  - New checks: `me(lag(x, 1), sx)` on a series; `sigma` with `variances` (finite, symmetric,
    PSD; the sds about double from scale .01 to .02).
- Result after the review fixes: `scripts/regression.sh` passes (25 steps exit 0, 0 diff
  lines). Python model suites 1132, R model 406.

### Batch (f): usage guide and R help pages (2026-12-25)

- `MODEL_GUIDE.md` covers:
  - how one release serves every fit;
  - a first model;
  - contribution bounds and keys (a person-level panel with fixed and random effects);
  - formulas (factors, products, poly, `bs`, `s`);
  - options (penalties, a prior, `me()`, standard errors);
  - after the release (refit, predict, effects, contrast, Wald, preview);
  - the same in R.
  It is linked from README.md.
- The guide's blocks run as tests:
  - `tests/python_model_guide.py` (in PARTS) executes the Python blocks in order in one
    session;
  - `tests/r_guide.R` (in build-r.sh) evaluates the R blocks, then the examples of the model
    help pages through `tools::Rd2ex`.
  - The examples assert their results (noisy ones within loose tolerances, sized so the noise
    is small). Three repeated runs passed.
- `r/man/model.Rd`: one page for `dp_model` and every model function (`model_*`, `release_*`,
  `fit_*`), with arguments, values and runnable examples.
- Found while writing the guide:
  - A prior without its `sigma` now requests the response Gram itself. Before, the fit failed
    unless `response_gram` was given.
  - Performance, pre-existing: `MomentTableDomain.rows` built each row's decoder as a partial
    `m.decode r`. The compiled closure re-ran the row map (every appended field) at every
    coordinate read. It now computes the keyed row once. A six-term clipped fit on 1000 rows
    went from 14.5 s to 0.43 s, and a `bs(x, df = 6)` fit from 6.3 s to 0.26 s. The table
    program also evaluates the rows once per batch rather than once per statistic.
  - The spline basis is now evaluated in binary64 rather than in `Rat`. The bound is still
    proved by the radial pull on the exact values of the binary64 basis.
- Result: `scripts/regression.sh` passes (25 steps exit 0, 0 diff lines), so the faster row
  evaluation leaves every output unchanged. Python model suites 1138, R model 406 plus the R
  guide and help-page examples.

## Consolidation batch (items 1–4 of the second cleanup list)

- **Linear algebra** (`Measurements/LinearAlgebra.lean`, was `FloatMatrix.lean`): one Rat rank cutoff
  `spectralCutoff` (spectral solve, positive solve, condition number), `positiveSolve?`,
  `quadraticSolve?`, the exact PSD check `exactPsd` (was `validQuadraticPenalty`), and one
  `coordinateDescent` with start, per-coefficient l1, l2, sweep count and tolerance as parameters
  (elastic net: 0 start, 100000 sweeps, 1e-15·scale; graphical lasso: warm start, 1000, 1e-12).
  The multi-task group descent, the Float pseudo-inverse cutoff, the mixed-covariance rank cutoff
  and the reader's exact Gauss-Jordan keep their own rules.
- **One statistics type.** `MomentFitStatistics`, `MomentFitModel`, `fitMomentStates` and the
  ridge state are gone. Scaler, PCA and the estimators' `MomentMoments` read
  `momentFeatureSummary?` (a `FitSummary` with count, sums, squares and Gram); standardized ridge
  is `FitSummary.standardRidge?` on the same summary, with the same exact arithmetic.
- **Leftover layout types gone.** `LinearFitLayout` (its domain was always a dummy),
  `LinearFitDesign`, `LinearFitFamily`, `LinearCenteringMass`, `validIVDesigns`, the dead
  `translatedFitFactors`, and the penalty list of `fitSummaries?` (always one) are replaced by
  `LinearFitShape` (terms, responses, intercept, weighted) and `LinearFitShape.fit?`.
  `fitIV?` and `ivProject?` share `ivSystem?`; unpenalized 2SLS is `ivFit?`.
- **Files.** `FitDiagnostics.lean` is merged into `LinearFit.lean`, which now holds every solver on
  a summary (least squares and penalties, standardized ridge, elastic net, instruments, priors,
  diagnostics); `MomentModelFit.lean` holds the reads, the equation layer, scaler, PCA and the
  mixed fit (`MixedFitResult` moved there).
- Fit stack 1849 → 1685 lines. Full regression: 25 steps exit 0, 0 diff lines (bit-identical
  fits). Python model suites 1137 or 1138 (the check "finite intercept and three predictions" in
  `tests/python_model_estimators.py` runs only when a noisy three-row fit succeeds), R model 406
  plus the R guide. The IV role tests (under-identified, duplicate instrument, control as
  instrument) still give no state without `validIVDesigns`.

## Remaining cleanups (2026-12-25)

- `momentNoiseVariances?` is the diagonal of `momentNoiseCovariance?` (one loop, not two).
- `interceptGram` builds the Gram with the intercept's row and column for the residual cross
  products, the IV system and the prior posterior.
- `MomentEquation.readAt?` is the one latent read, optionally within a level key; `read?`,
  `fitSigma?` and `levelRead?` use it.
- **standardize** has one path, and it now applies to every penalty. Before, it changed only a
  ridge: lasso, elastic net, adaptive lasso, a penalty matrix or a prior with `standardize` was
  fitted with no penalty at all. Now the penalty is on the coefficients of the terms scaled by
  their released standard deviations sⱼ, in raw units: ridge α·sⱼ², matrix Mᵢⱼ·sᵢ·sⱼ, l1
  weights αρ·fⱼ·sⱼ with the l2 part α(1−ρ)sⱼ² in the quadratic penalty, prior means and sds
  divided by sⱼ (the posterior too). The separate standardized-ridge solver
  (`FitSummary.standardize?`, `standardRidge?`) is gone; diagnostics are no longer withheld
  under `standardize`. Tests: `python_model_priors.section_standardized_penalties` checks
  each penalty against the same penalty fitted on pre-standardized data, mapped back.
- Not done: one generic lemma for the grouped Grams. `momentGroupedGram` (lists of buckets of
  vectors, L2 energy bounds) and `momentWGram` (weighted rows over Finset rosters, scalar
  absolute bounds) share lemma names, not structure, and `MomentTermStability` proves cross
  bounds on `momentGroupedGram` itself; a shared lemma would be a rewrite, not a deduplication.
- `experiments/`: removed the records of the old stack's experiments and `host_maps/` (in git
  at 7d8756e); references point there. Tests: the repeated `coef` helper moved to
  `tests/python_model.py`.
- The standardize scales are the terms' pooled standard deviations (`pooled` reader), not the
  fixed-effects reads: with an absorbed block those zero the intercept row, which failed the
  fit. `section_standardized_blocks` covers absorbed, between, `sigma ~ g` and a random intercept.
  The old standardized-ridge path also always fitted an intercept, ignored the offset and the
  endogenous IV columns, and refused several responses; the one path handles all of them.
- Full regression: 25 steps exit 0, 0 diff lines. Python model suites 1148/1149 (11 new
  checks), R model 406 plus the R guide.

## Proof cleanup (2026-12-25)

- Generic list sums: 25 lemmas spread over 7 moment files (linearity, absolute bounds,
  Cauchy–Schwarz, regrouping by key, `Fin`-indexed sums) now live in `OpenDP/Math/ListSum.lean`,
  imported through `MomentBlocks`. The duplicate `momentList_sum_map_sub` is gone, and the private
  `jointSum_sub`/`_mul`/`_abs` helpers are one-liners over the shared lemmas and
  `List.sum_map_mul_left`.
- Unreferenced theorems were deleted repeatedly until none were left: about 75 theorems, a few dead
  definitions and one empty section. Among them: the grouped-Gram insertion/energy chain in
  `MomentGrouped`; the native mul/div/sub/add/count float bridges in `MomentFloat`; the sparse and
  alias adjoint identities; the roster grouping lemmas; and the cross-statistic-as-term embedding
  in `MomentTerm`. Kept: `MomentBatch.designAt_factor` and `MomentStatTerm.representative_value`,
  which state correctness of executed functions, and `symmetricClose_of_length`, which
  `experiments/carrier.md` cites.
- Moment proof files 11,566 → 10,355 lines (including `ListSum`), 450 → 373 theorems.
- Full regression: 25 steps exit 0, 0 diff lines.

## One keyed Gram (2026-12-26)

- The unweighted grouped Gram (`MomentGrouped`: `momentGroupedGram`, its own executor and
  stability proof) and the weighted one (`momentWGram`) are now one model: every keyed term on raw
  rows is `momentWStat` over `MomentWRow ⟨g, h?, w, a, b⟩`, with `w = 1` when the mass counts rows
  and the weight field otherwise (taken once out of each monomial by `momentWeightOff`). Row
  moments (an outer singleton) stay plain row sums (`close_le_rowSum`).
- One bound, `MomentStatTerm.close_le_keyed`: factor·reach·W·|l'|·|r'|. The exclusive-outer-group
  refinement `reach = min(T, c·G)` (formerly `close_le_groups`) now applies to weighted terms too;
  `weightFactor`, `weightedRadius?`, `close_le_weighted*` are gone.
- One executor, `momentWRun` (TreeMap buckets on the encoded outer key, then inner key), proven
  equal to `momentWStat`. The old weighted executor scanned every row per group key:
  4000 rows / 2000 groups went 1.14 s → 0.21 s (unweighted 0.12 s); timing is now flat in the
  number of groups.
- `MomentGrouped.lean` → `MomentKeyBuckets.lean` (bucketing and its sum lemma only).
  `MomentCrossObservation`/`momentCrossLift` collapsed to `momentFeatureValue` and its bound.
- The six affected files 6,192 → 4,931 lines; moment Lean plus `ListSum` 9,084 lines,
  317 theorems. No sorry. `#print axioms` on `close_le_keyed`, `close_le_rowSum`, `close_le_base`,
  `momentWRun_eq` and `compileMomentTable?`: propext, Classical.choice, Quot.sound. A dead-code
  sweep after the merge found nothing new to delete.
- `tests/mechanisms.lean`: the grouped-Gram check now asserts `momentWStat` and `momentWRun`
  agree on the person/bucket example.
- Full regression: 25 steps exit 0, 0 diff lines: bit-identical on the existing fixtures. A
  weighted diagonal on exclusive outer groups now gets the tighter `min(T, c·G)` reach, so its
  noise is smaller; a new `tests/mechanisms.lean` check pins its radius (3·W·A·B for 3 exclusive
  groups and T = 10, against 10·W·A·B on shared groups). Python model suites 1148 checks, R model
  406 plus the R guide.

## Organization pass (2026-12-26)

- `MomentDatasetDomain` (a leftover row domain, only unpacked into a table) is gone;
  `MomentTableDomain.ofRows schema row maxRows fixed` builds the table directly, for the native
  surface and the experiments.
- `MomentRowBound`'s general rational math (the angular relaxation's maximum, quadratic minima on
  an interval and on [−1,1]², the joint-pair replacement bound) moved to
  `OpenDP/Math/RationalBounds.lean`, without the `moment` prefix; `MomentRowBound` 1,655 → 1,176
  lines.
- The sparse adjoint moved from `MomentFloat` to its only user, `MixedCovariance`; an unused
  TorchLean import is gone.
- Scaler and PCA live with the other vector estimators in `MomentEstimators`; the `MomentFitState`
  inductive (its `scaler` case was never built) is the plain `MomentPca` structure.
- Module docs describe the code instead of the build history (no "stage n step m", "the old …");
  `MomentBlocks` and `MixedCovariance` have module docs.
- Full regression: 25 steps exit 0, 0 diff lines. Python model suites 1148 checks, R model 406
  plus the R guide. No unused theorems.
