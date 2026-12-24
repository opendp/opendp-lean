# Stage 7: delete (plan and record)

## Before deleting

1. Snapshot the uncommitted tree outside the repo (tracked diff, untracked list, tarball). Do not use
   `git checkout .`, `git stash` or `git clean`.
2. Freeze any oracle output of old modules that an experiment still compares against as literals.
3. For each target, grep its importers. Keep what non-fit consumers need and record it below.

## Native exports

Fitting exports that the new model replaces (`compile_model`, `model_error`, `make_model_measurement`,
`fit_release`, `read_release`, `predict`):

| Export | Module | Fate |
| --- | --- | --- |
| fit_plan_info, bind_fit_layout, bind_mapped_fit_layout, make_fit_layout, apply_linear_fit, apply_moment_fit, fit_released_moments, fit_moment_summary, fit_residual_crossproducts, linear_fit_diagnostics, linear_fit_contrast, linear_offset_moments, make_design_rows, decode_fit_moment_release, make_fit_moment_release, project_retained_fit, refit_retained_fit, fit_projection_target, fit_consumer_tags | `Dynamic/RowFit.lean` | delete |
| realized_loss_fits | `Dynamic/Reporting.lean` | keep: it checks a realized privacy loss against a budget (`_backend.py`, `framework.R`); not fitting. Listed under RowFit by mistake in the first draft |
| make_checked_fit | `Dynamic/FitRelease.lean` | delete |
| make_mixed_fit_layout, mixed_panel_projection, make_temporal_fit_layout, make_temporal_moment_views, grouped_panel_moments | `Dynamic/PersonFit.lean`, `Dynamic/PersonMoments.lean` | delete |
| make_moments, make_calendar_pack, compile_shared_pair_views, compile_reduction_views | `Dynamic/PersonMoments.lean` | keep: `transformations.make_moments`, calendar views and `_backend.py` use them. `PersonMoments` becomes a root of `OpenDP.lean` (today it is reached only through `PersonFit`) |
| moment_views, compile_row_moment_views, decode_sparse_moment_view, moment_request_widths | `Dynamic/RowMoments.lean` | keep: `_backend.py` (make_moments path) uses all but the last |
| domain_moment_fields | `Dynamic/RowFit.lean` | keep: `_backend.py` builds the row domain with it. Moves to `Dynamic/RowMoments.lean` |
| decode_row_moment_request, fit_consumer_tags, fit_projection_target, grouped_panel_moments, grouped_within_noise_ratio, grouped_projection_target, make_grouped_linear_layout | RowFit, FitRelease, PersonFit | delete (fit plumbing) |
| make_estimator_clip, make_estimator_inference | `Dynamic/RowFit.lean` | delete. Replaced by `make_model_inference` (`Dynamic/MomentModel.lean`): the table's row view, the model's row map, and the prediction as a last field clipped to a public bound. `Context.sklearn(..., method="predict")` runs on it |
| moment table domain, bounds values, `make_moment_table_rows` | `Dynamic/MomentTable.lean` | keep. The row view `toRows` stays: rowwise prediction (the sklearn transformation mixin) and `make_moments` on table data read the table as rows through it. The compiler still never routes through it. Departure from the design's Carrier row, which deletes it |

## Lean modules

Old fit modules that the new stack does not import: `Dynamic/FitRelease`, `Dynamic/PersonFit`,
`Measurements/TemporalFitLayout`. `Dynamic/RecursiveMixed*` and `Dynamic/PackedMixed` are mixture
accounting, not fitting: keep. `Transformations/MomentBatchTemporal` and `Transformations/MomentLagJoint`
are imported by `PersonMoments` (kept), so they stay.

The new stack's closure still runs through:
- `Dynamic/RowFit`: `makeFitMeasurement?` and its privacy theorem;
- `Measurements/MixedFitLayout`: `MixedFitResult`;
- `Measurements/LinearFit`: the solvers and `DesignClip`;
- `Measurements/DesignRows`: the clipped design row.

Before `RowFit` can go, move these survivors to a small module (`Dynamic/FitMeasurement.lean`, beside the noise module it needs; the layout diagnostics and `MixedFitResult` go to `Measurements/FitDiagnostics.lean`).

## Hosts

- `python/opendp/fitting.py` (3,034 lines): delete. `context.py`'s `sklearn` must move to the wrappers in `model.py`.
- `r/R/fitting.R`: delete its fit surface (dp_lm, plans, views). Keep `moments_domain`,
  `.moment_table_space`, `.moment_batch_value` and the bounds and invariant word encoders, which the
  table and `model.R` use.
- Old host suites: delete their fitting sections once `tests/python_model.py` and `tests/r_model.R` cover them
  (see `experiments/hosts.md`).

## Oracle users among the Lean suites

These files call delete targets as oracles (scan of identifiers defined in the target modules):

| File | Old identifiers used | Fate |
| --- | --- | --- |
| `experiments/BoundParity.lean` (stage 0) | `ffiMakeFitLayout`, `FitPlanLayout`, `fitPlanRows?` | freeze old outputs as literals |
| `experiments/LagWindowMass.lean` (stage 0 spike) | `MixedFitWorkload`, `PersonFitEqualityWorkload` | freeze |
| `experiments/MomentTable.lean` (stage 1) | `ffiMakeFitLayout` | freeze |
| `experiments/MomentCompiler.lean` (stage 3) | old plans and maps | freeze |
| `experiments/MomentTemporal.lean` | `ffiMakeMixedFitLayout` | freeze |
| `experiments/ReaderPorts.lean` (stage 4) | old selections | freeze |
| `experiments/TermStability.lean` | `bindFitSingletonProducts?` | freeze |
| `experiments/MomentModel.lean`, `MomentModelFit.lean`, `MomentModelBlocks.lean` (stage 5) | old layouts, `MixedFitResult` | freeze; `MixedFitResult` survives |
| `experiments/NumericsAxioms.lean` | axioms of old definitions | list the surviving and new definitions instead |
| `tests/moment_pair_compiler.lean` | old fit layouts beside the pair compiler | keep the compiler sections; delete the sections on deleted layouts |
| `experiments/MomentTerm.lean` (stage 2) | `PersonSampleSpec.bindFields?` (fixture window builder, not an oracle) | inline as a local `windowFields?` |
| `tests/mechanisms.lean` | `makeEstimatorClip?` | delete the check (see the table below) |

## Host deletions (done)

- `python/opendp/fitting.py` deleted (3,034 lines). `prelude.py` and `extras/sklearn/*` point at `opendp.model`.
  The fitting and rowwise protocols (`MeasurementMixin`, `TransformationMixin`) live in `opendp/_estimator.py`;
  `Model` and the wrappers implement them.
- `Context.sklearn` is kept and now runs on the new model: a `Context` built on `model.space` (rows packed by
  `model.pack`, bounds by `model.privacy_unit`) fits a `Model` (releasing a `Fit`) or a wrapper (releasing a fitted
  clone). `method="predict"` appends the fitted state's verified rowwise prediction (`make_model_inference`: the
  table's row view, the model's row map, and the prediction as a last field clipped to a public bound). Host
  changes: `make_space` accepts a native space; `Space.domain` of a moment batch or table is the space itself;
  `unit_of(bounds=...)`; `Context` keeps a native space as its query domain.
- `r/R/fitting.R`: 1,866 → 245 lines (kept: encoders, `moments_domain`, `grouped_moments_domain`, factor codes,
  `unit_of`, `loss_of`, `dp_moment_workload`). `r/NAMESPACE` and `r/man/linear-models.Rd` updated.
- `_backend.py`: `compile_moment_views` window requests (which called `make_temporal_moment_views`) refuse and
  point to `dp.Model`.

Removed tests, each covered where shown (maps in `experiments/hosts.md` and `experiments/host_maps/`):

| Removed | Covered by |
| --- | --- |
| `python_api.py` `test_native_fitting`, `test_fitting_from_checked_views`, `test_linear_models` | `python_model.py` sections estimators, shared, linear_models |
| `check_bound_fit_overflow`, `check_formula_fit_availability`, `check_penalty_path_availability` | `python_model_estimators.py` |
| `check_mixed_panel_union`, `check_mixed_covariance` | `python_model_mixed.py`; its context fit in `python_model_context.py` (`section_mixed_in_context`) |
| `check_grouped_formula_fits`, `check_formula_residual_crossproducts`, `check_grouped_factor_set`, `check_joint_formula_fits`, `check_joint_compact_vector_sensitivity`, `check_instrumental_variables`, `check_configured_equations`, `check_equation_weight_union`, `check_offset_column_layout`, `check_regression_views`, `check_multiple_factor_interaction`, `check_factor_submodel_projection` | `python_model_formula.py` |
| `test_formula_design_rows`, `test_formula_factor_rows` | `python_model_rows.py`; their context fit and protected rowwise prediction in `python_model_context.py` |
| `test_estimator_api` | `python_model_estimators.py`; context accounting, clones and failure in `python_model_context.py`. Its calendar-pack fit is not ported: fitting reads the moment table, not the calendar carrier |
| `tests/temporal_regression.py` (whole file) | `python_model_temporal.py` |
| `tests/mechanisms.lean` centered estimator clip validator (`makeEstimatorClip?`) | design clips: `designRoundRows_member` in `Dynamic/MomentModel.lean`, the clip literals and `fit_contrast` in `tests/r_model.R` (`section_clip_contrast`) |
| `tests/moment_pair_compiler.lean` old-layout sections (`modelSpecRoles`, `rowParity`, `unitParity` rest, release selection and others) | each tested only deleted layouts or both sides old; the surviving assertions are kept, and the person packing check runs through `packedUnits?` on surviving code |
| `experiments/BoundParity.lean`, `experiments/LagWindowMass.lean` (retired) | measured only old families against each other; the results stay in `bound_parity.md` |
| `r_api.R` 226–567, 697–1044, 1047–1207; `r_parity.R` 7–118, 331–911 | `tests/r_model.R` |

Kept and adapted in `python_api.py`: `check_packed_moment_batch` (row vs batch `make_moments`, membership through
`domain_moment_batch`), `check_joint_second_moments` (decoder checked against a plain Gaussian draw).

## Result of the first pass (fit layer)

This pass deleted the fit layer. The Carrier, Requests and Compiler rows of the design's deletion table
are still pending: the old domain keys, the request types and their compilers back `make_moments` and
the calendar views (second pass, below).

Deleted (13 modules): `Dynamic/{RowFit, FitRelease, PersonFit}`, `Measurements/{FitProjection, JointFit,
GroupedLinearFit, MixedFitLayout, TemporalFitLayout, PersonFitSample, EstimatorRows, LinearContrast,
LinearModelSpec}`, `Transformations/MomentWorkload`; retired `experiments/BoundParity.lean` and
`experiments/LagWindowMass.lean`.

Added: `Dynamic/FitMeasurement` (`makeFitMeasurement?`, `fitGaussian?` and the privacy theorem),
`Measurements/FitDiagnostics` (layout diagnostics, `MixedFitResult`). `domain_moment_fields` moved to
`Dynamic/RowMoments`. `OpenDP.lean` imports `PersonMoments` directly.

Frozen oracles: `MomentTable`, `MomentCompiler`, `MomentTemporal`, `ReaderPorts`, `TermStability`,
`MomentModel`, `MomentModelFit`, `MomentModelBlocks` hold the old outputs as literals (exact `Rat` or
`Float.ofBits`). Each prints what its pre-deletion log printed, apart from timing columns and one table header.
A metaprogram over each file's constants finds no use of the deleted modules.

Checks after deletion (2026-12-23):
- `lake build OpenDP` succeeds; the new declarations use only `propext`, `Classical.choice`, `Quot.sound`.
- `scripts/build-native.sh` exits 0 (`tests/core.lean`, `ffi.py`, `python_api.py`, `python_model.py` with
  910 checks, `python_search.py`).
- `scripts/build-r.sh` exits 0 (`r_api.R`, `r_parity.R`, `r_model.R` with 358 checks).
- All 33 Lean tests and experiments pass. Their logs differ from the pre-deletion run only in line numbers,
  timings and one header.

## Second pass: old carriers, requests and compilers

Scope comes from the design's deletion table (Carrier, Requests, Compiler rows). A survivor walk
(`Survivors2.lean`) found that at the registry layer the six old domain keys are used only by
`Dynamic/PersonMoments`, `Dynamic/RowMoments`, the key plumbing (`Registry`, `Interchange`,
`Definitions.RowExecution`), `toRows`, and the new rowwise prediction. Moments are released through
`Model` and `Release.read`, so the old moment release API is deleted, not ported.

Plan:
1. Rowwise prediction on the table: a table-to-table map that appends fields and keeps keys. It
   preserves `MomentBoundsClose` exactly, because bounds read only keys. `make_model_inference` then
   returns a table, and `toRows` goes.
2. Freeze any experiment or test that runs the old moment path as an oracle.
3. Delete `Dynamic/PersonMoments`, `Dynamic/RowMoments`, their exports (make_moments, moment_views,
   compile_row_moment_views, compile_shared_pair_views, compile_reduction_views, make_calendar_pack,
   decode_sparse_moment_view, moment_request_widths), the six domain keys and the old carriers, and
   `RowExecution`. `domain_moment_fields` moves next to the table.
4. Delete modules that nothing kept imports any more, and the named request types and compilers
   where no kept code reaches them. Record each survivor and its consumer.
5. Hosts: delete `make_moments`, `then_moments`, `make_field_moments`, `make_polynomial_moments`,
   `compile_moment_views` and the calendar functions in Python and R, and their tests.

### Second pass: what changed

Lean:
- New `Transformations/MomentTableMap.lean`: `MomentTableDomain.mapRows` (a rowwise map that appends
  fields and keeps keys and invariants; its map is the identity on bounds) and
  `MomentBoundsClose.map`. `make_model_inference` returns a table.
- `toRows`, `toRows_rowBound`, `rowChange` and `make_moment_table_rows` are gone.
- `domain_moment_table` takes the fields directly (widths, radii, nonnegative flags, row cap, fixed,
  roles, invariants). It replaces `domain_moments` + `domain_moment_table` over a row domain, so
  `domain_moment_fields` was not moved but dropped.
- New readers `value_as_moment_batch` and `value_as_moment_bounds`, so hosts can decode a table
  output and the bounds a map returns.
- Registry: the carriers momentRows, momentCalendar, momentGroupedCalendar and momentSharedGroups are
  gone, and so are the domain keys momentRows, momentCalendar, momentGroupedCalendar, momentGrouped,
  momentShared and momentBatch. The carrier `momentBatch` stays: it is the table's data.
- `Definitions.RowExecution` and the Packed fields `momentViews`, `rowMomentTerms` and
  `rowExecution` are gone.
- `Interchange`: everything from `ffiDomainMoments` on is gone.

Hosts:
- Python: the moment API block (`make_moments` through `then_calendar_pack`) is gone, along with
  `MomentDatasetDomain`, `MomentCalendarDomain`, `MomentGroupedDomain`, `moments_domain`,
  `grouped_moments_domain`, `moment_calendar_domain` and factor records.
  - `Model(..., space=...)` fits on an existing table space, for example a rowwise prediction's
    output.
  - A table without key columns packs directly; a table with keys packs through its model.
- R: `moments_domain`, `grouped_moments_domain`, `dp_moment_workload`, the request encoders, row and
  shared-group interchange and the factor-domain plumbing are gone. `.moment_table_space` takes
  fields. `.decode` reads tables and bounds.
- Tests:
  - `tests/python_api.py` lost every old moment-API test.
  - The rowwise checks in `tests/python_model_context.py` and `tests/r_model.R` now check that the
    bounds pass through. Instead of a `make_moments` count, the context test fits a model on the
    predicted table.
- Docs: in `TECHNICAL.md`, the grouped/calendar, checked-workload and lag-one sections describe the
  deleted API. They are replaced by a short "Moment tables" section. `r/man/linear-models.Rd` keeps
  only `unit_of` and `loss_of`.

Lean suites (frozen before deletion):
- `experiments/MomentTerm.lean` and `experiments/MomentCompiler.lean` now carry local or frozen
  oracles; their runs are identical to before.
- `tests/moment_pair_compiler.lean`: these sections tested only deleted code (the packed person
  path, row-moment packing, calendar programs and window readers) and were removed: packedUnits?,
  capOnePairCost, repeatedPriorityAlias, laggedSiteWindows, packedTupleParity,
  packedLagTupleParity, packedGroupingNeighbors, crossParity, nativeCalendarLagParity,
  windowFactorReaderParity and nativeCalendarCenteredParity.
- `experiments/MomentTable.lean` now checks membership through the new `domain_moment_table` and
  maps through `mapRows`, instead of the `toRows` bridge.
- Retired host experiments, which compared against the deleted path: `experiments/moment_table.py`,
  `experiments/moment_table.R` and `experiments/moment_batch_transport.py`. Their recorded results
  stay in `carrier.md` and `moment_batch_transport.md`, each with a note.

Modules deleted (13 in this pass):
- `Dynamic/PersonMoments` and `Dynamic/RowMoments`, the old moment release API.
- `Transformations/MomentBatchTemporal`, `MomentCalendarViews`, `MomentLagCalendarViews`,
  `MomentLagJoint` and `MomentTemporal`. Nothing kept imported them once the two above were gone.
- The person/unit path behind offsets: `Transformations/MomentBatchPair`, `MomentBatchKeys`,
  `MomentBatchFactors`, `MomentLagPair`, `MomentPersonCalendar` and `MomentUnitProgram`.
  - Every one of them was 0% reachable from the 128 exports.
  - `MomentOneHot` imported `MomentBatchFactors` only for its own imports; it now imports
    `MultipleFactorRows`, `FactorRows`, `MomentBatchReference` and `MomentDatasetProgram` directly.

Constants deleted inside surviving modules. These are the design's Requests and Compiler rows,
plus everything that used them:
- `MomentPairCompiler`: `MomentLagAtom`, `MomentLagRequest`, `MomentCovarianceRequest`,
  `momentLagSymmetricTerm`, `momentPairT`, `momentPairSymmetricT`, `momentPairD` and
  `momentPairRegressionRequests`.
- `RowMomentPlan`: `RowMomentRequest` with `compile?`, `key` and `jointUnit`; `planRowMoments?`;
  `planRowFields?`; and the private helpers only they used (row block lowering).
- `LinearFit`: `FitLayout.requests`, `fitPolynomialRequest`. `FactorRows`: `factorFitRequests`.
  `MultipleFactorRows`: `FitFactorSet.fitRequests?`.
- Offsets: the `offsets` and `segmented` fields of `MomentBatch`, `momentOffsetsValid`, the offsets
  argument of `MomentBatch.decode?` and of `odp_lean_value_moment_batch` (and the host encoders),
  the `.units` variant of `MomentBatchDomain`, `MomentBatch.units`/`unitCount`/`unitStart`/`unitSize`
  and `MomentBatchDomain.liftUnitsWith`. Table membership lost its `offsets = none` conjunct.

How the scope was checked:
- A dependency walk from all 214 `OpenDP.Dynamic.ffi*` definitions, which include all 128 exports,
  found none of the design-deleted request types or compilers reachable.
- A reverse walk, private names included, gave the list above.
- `experiments/NumericsAxioms.lean` no longer audits the 17 deleted unit-path names.

Survivors, with their reason:
- `MomentLagDivisor`, `MomentPairSupport` and `MomentPairComponent` (in `MomentPairCompiler`) are
  small enums with no kept consumer. The frozen oracles name them, and keeping them keeps
  oracle output identical; they can go with the oracles.
- The lag-bound mathematics over `MomentLagRow` (`momentLagFrobenius`, `momentLagAverage_insert`,
  and others) went with `MomentLagPair`. The bound itself survives as restated for window terms in
  `MomentWindowSample`, which the compiler uses. This is the design's Bounds row.
- These modules are unreachable from any export but stay:
  - `MomentCalendar` (0/192 reached): its certified calendar and unit blocks and their builders
    (`makeCertifiedFieldBlocks?` and the like) are imported by `TorchScatter`, and they are the
    harness the surviving certificate tests run on. Only `certifyCalendarSlotMajor?` was dead, and
    it is deleted.
  - `MomentScatter`, `TorchMoments`, `TorchScatter` (1/90) and `certifyCoupledScalarBlock?`: the
    design leaves the `MomentPrecision`/`TorchScatter` coupling outside its scope.
  - `Transformations/RowMoments`: generic norm lemmas on weighted cross products (the design's
    Bounds row mathematics).
  - `MomentContraction` (sparse encoding contraction), `MomentPairJoint` (pair basis Grams) and
    `MomentTrace` (field energy and prefix bounds): unreached, and not named in the design's
    Deleted column. A follow-up can take them.
  - most of `MomentFitPlan` (11/233) and `MomentDatasetProgram` (0/30): not named in the Deleted
    column. The design lists only `MomentDatasetProgram.append` as a survivor; the rest of both is
    unreached and can go in a follow-up.
- Deleted after the first write-up: `MomentGroupedCalendar` (with its imports in `Registry` and
  `Transformations`, and the grouped calendar `#eval` in `tests/mechanisms.lean`),
  `certifyCalendarSlotMajor?`, and the leading `false` flag of `odp_lean_space_moment_table_schema`
  (it now returns `(fields, (roles, factor fields))`; both host decoders were updated).
- "All but one packing path in each host": each host packs rows in one place per carrier.
  - `Model.pack` / `.model_pack` handle tables with keys and factors.
  - `_encode_moment_batch` / `.encode_moment_batch` handle a keyless table given to the generic
    `invoke` and `member`, such as a rowwise prediction's output. They raise for a table with key
    columns.
  - This is a departure: two entry points that build the same batch value.

Suites changed in this step (frozen before the constants went):
- `experiments/MomentCompiler.lean` and `experiments/MomentTerm.lean` carry a local oracle copy of the
  lag atom (`RefLagAtom`, `refLagSymmetricTerm`, `refLagRequestValue`) and of the lag helpers it uses.
- `experiments/MomentCompiler.lean`, `experiments/MomentReader.lean` and
  `tests/moment_pair_compiler.lean` use a local `equalityRegressionRequests?`, the equality branch
  of the deleted builder.
- `tests/moment_pair_compiler.lean` drops the lag-layout section. It tested only
  `compileMomentLagViews?`/`certifyMomentLagView?`; its equality half duplicated the section above
  it. Two guards on offsets validation are also dropped. Coverage gap: the equality decode is still
  tested on the empty, full and three deletion fixtures, but the different-site duplicate fixture
  lived only in the dropped section.
- `experiments/MomentTable.lean` drops "no person structure: offsets are never members". A batch can
  no longer carry offsets.
- Every `MomentBatch.decode?` call in the suites lost its trailing `none`.
- `tests/python_model_context.py`: the fit on the predicted table now must equal least squares of
  the public predictions on x1 (rho 1e30, 1e-6). Before, the check could not fail.

### Second pass: verification (final tree)

- `lake build OpenDP` passes, and so does CI's full build command (`lake build OpenDP
  +OpenDP.ExecutionDefinitions … +OpenDP.Dynamic.NativeSession`). Neither has `sorry`, and
  `experiments/NumericsAxioms.lean` passes.
- `scripts/build-native.sh` exits 0: ffi, python_api, python_search and the python model suites
  (910 checks). `scripts/build-r.sh` exits 0: r_api, r_parity and the R model suite (358 checks).
- CI's Lean test list, run in place one file at a time, all exit 0 with no errors. This includes
  `tests/packed_interaction.lean`. Its `#guard_msgs` names its own module, so a copied file
  (`_stdin`) fails the same way before and after; that failure is how it was run, not the change.
- After the calendar and schema-flag deletions, everything was rerun: CI's full build (10241 jobs),
  `build-native.sh` (910), `build-r.sh` (358), and CI's 15-file Lean list in place, all exit 0
  with no errors. The 14 moment experiments give the same diffs as below.
- All 33 Lean tests and experiments were diffed against baselines from the snapshot or HEAD:
  - identical: 25 files;
  - only the exit-line label: `MomentTerm` and `MomentCompiler`;
  - timing only: `MomentReader` and `ReaderPorts`;
  - only the scratch path in warnings and messages: `mechanisms` and `packed_interaction`;
  - `MomentTable`: the bridge column, the offsets check and the `toRows` axiom lines are gone,
    replaced by `mapRows`/`MomentBoundsClose.map`/`ffiDomainMomentTable`. Membership and maps are
    unchanged.
