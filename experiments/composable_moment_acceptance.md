# Composable moments rev. 2: acceptance audit

> A record of the stack before the rebuild; the tests and exports it cites were deleted in stage 7.
> The current acceptance model is `MomentAcceptance.lean`.

Scope: the macOS worktree on `moments-fit-consolidation` (base `d750c83` plus local changes). This is an evidence inventory, not a completion claim. The tests below exercise the checked native boundary as well as the reference evaluators.

| Design requirement | Evidence |
|---|---|
| A. Interchange and protected-unit traversal | `fixtureRetainedReads` in `tests/moment_pair_compiler.lean`, `check_packed_moment_batch` in `tests/python_api.py`, and the mixed/panel block in `tests/r_parity.R` run the same four numeric rows and two exact discrete columns in both orders. Each carrier goes through registered membership, the certified transform, one zero-scale measurement, and two solver-free retained reads (full and intercept-only for ordinary rows; within and between for grouped rows). Python and R check draw identity; Lean exercises the registered runner directly, while the hosts exercise the generated ABI. `indexedMemberCheck`, `rowParity`, `unitParity`, `packedTupleParity`, `packedLagTupleParity`, and `windowFactorReaderParity` cover parity and edge cases separately. `MomentBatchReference.lean` and `MomentBatchPair.lean` prove the membership/evaluator bridge; the indexed temporal path carries its evaluator equality in `IndexedPersonMoments.sound`. |
| B. Checked release and solver-free projection | `ffiMakeCheckedFit` and `ffiMakeFitMomentRelease` share root binding and use the same Gaussian composition boundary. Their privacy theorems tie the public map and certificate to that composition. `ffiProjectRetainedFit` dispatches to visible schema/decoder selection, not a target workload compiler or a solver. `retainedStrictFailure`, `sparseOverflowIsolation`, `rowReleaseSlotChecks`, `packedMixedTupleParity`, and `fourFamilyReleaseSelection` cover cancellation, local overflow, gains, coverage versus visibility, and reusable roots. Python also exercises an unavailable vector fit beside a surviving fit and distinct draw identities. |
| C. Weighted-term coverage | `modelSpecRoles`, `centeringMassChecks`, and `fitRowBlockIsolation` in Lean; reverse regression, equation-specific weight and unweighted opt-out, reordered factors, incompatible clipping, and vector/formula unions in the Python/R integrations. `tests/temporal_regression.py` exercises nonpositive released weight mass without disabling an independent equation. |
| D. Full versus partial person-panel overlap | `unitParity` checks the contiguous/interleaved numeric oracle. Python and R check both the `(1 + x | id)` full-coverage case and `(1 | site)` partial overlap; the site-only release does not enable within-person refitting. `laggedSiteMoments` distinguishes raw rows from aligned windows, including duplicate times and independent raw panels. |
| Whole-person utility | [Mixed panel composition](mixed_panel_composition.md) compares fused, non-sharing direct sum, and equal split on one 1,024-person panel. It gives native component maps, gains, checked scales and preceding-scale rejection, decoder variance/covariance, and fit availability at total ρ=1. The default run simulates ideal Gaussian perturbations. `--native` runs the fused and split measurements end to end on the public panel and checks a native direct-sum Gaussian at the outward joint radius. The direct-sum Gaussian consumes precomputed public moments, not person records. |
| Verification | `lake build OpenDP nativeLinkInfo`; `lake env lean tests/moment_pair_compiler.lean`; `lake env lean experiments/NumericsAxioms.lean`; `lake env lean tests/execution_boundary.lean`; native and R build/integration scripts, `tests/ffi_shapes.py`, and `cargo check --no-default-features --manifest-path rust/Cargo.toml`. The sorted native export manifest matched the pre-refactor manifest. These runs were macOS only. |

`packedGroupingNeighbors` checks that inserting a person first shifts the
wire offsets without changing any surviving logical unit, including the exact
keys and numeric bits. It also gives a direct oracle for child `7` under two
parents: the decoded statistic is `12.5` when keyed by `(parent, child)` and
`12.25` when keyed by `child` alone. Timed and untimed planning reject absent
key slots even though the corresponding domains admit a zero-key batch.
Python checks the same insertion through the data-frame assembler and packed
transformation; R exercises equal-width schema mismatches and malformed byte
lengths, including a length whose native byte count would overflow.

The four-row release fixture is a functional check, not a privacy or
performance experiment. Scale zero lets the test compare exact decoded
statistics. Swapping rows 2 and 3 preserves ordinary products but changes the
person assignment under `[0,2,4]` offsets: the within `x²,xy` entries change
from `(2.5,12.5)` to `(6.5,26.5)`, and the between entries change from
`(18.5,60.5)` to `(14.5,46.5)`.

## Remaining execution and composition limits

- The compact multi-map row path now binds marker lanes with `fitRowBlocksInput?` and feeds the existing moment programs through `MomentBatchRowMap.lift`; it no longer creates a shared logical row list. `MomentBatchRowMap.run_eq` establishes indexed evaluator equality, and `appendWith_row` relates a reader extension to the logical row append on the checked domain. `fitRowBlockIsolation` and `packedFactorParity` compare physical bits, decoder rows, and maps at distances zero, one, and two. Clipping still constructs transient row-local operands and caches the derived clipped field. This does not establish a no-allocation or no-list-reconstruction claim for all workloads.
- Physical block append is not fusion. Across distinct maps or sample partitions it does not deduplicate monomials: the same term can denote a different row set or use a different normalization. Even a public equality between particular blocks' statistics on one fixture does not prove an identity for all inputs. Within a shared pair basis, exact rational elimination proposes aliases, and the compiler checks them before using them. The standalone comparison intentionally pays for two copies of the pooled Gram.
- Temporal selection first matches the entire sample (including every required offset). `FitTermIndex.translate?` then certifies each translated lookup against the source's ordered terms. `TranslatedFitTermRead.read_statistic` proves equality of the weighted product sums on the same sample given matching operands; it does not equate different windows or infer public mass. The reordered weighted temporal fixtures check coefficient order and draw identity through a restricted view.
- Temporal lowering accepts its checked person samples and supported equations, not arbitrary mapped row/vector joints. Residual lag-one remains supported on raw calendar records, but is rejected for windowed covariance rather than being silently reinterpreted. The explicit packed `design_rows` transformation now emits the final logical-row dataset directly (`MomentBatchDomain.designRowsWith`), without materializing separate datasets for raw, marker, or expanded rows. `ffiBindMappedFitLayout` checks the design's origin, coverage, and composition descriptors. If both inputs carry matching `RowExecution` witnesses, it runs the supplied physical program directly on indexed operands. `MomentBatchRowMap.lift_eval` and `.lift_map` relate that route to ordinary composition; no workload is replanned. Decoder metadata alone is not such a witness. Other transformations retain checked chaining and consume the final logical rows. The `packedFactorParity` fixture compares both routes, including a custom cubic, and checks the fallback when the reducer only carries term metadata.
- The [transport experiment](moment_batch_transport.md) separates packing, decoding, membership, checked reduction, and fitting, and includes sparse-calendar and high-cardinality keys. It reports process high-water RSS and sampled live heap where measured, not an isolated native allocation peak or the peak overlap of temporary bytes and decoded columns. No repeatable reduction speedup was established. Native allocation-peak profiling was deliberately not run.

### Exact dependencies in the grouped acceptance workloads

`mixedBasisStructure` counts rank by dense rational elimination on the public
normalized pair-atom coefficients, independently of the planner's pivot
search. In the untimed person-intercept/slope and site-intercept fixtures,
the rank equals the certified physical width, both with and without panel
consumers. The checked decoder spans the logical requests, so no linear
redundancy remains **under those symbolic identities** in these fixtures.
For `(1 + x | id)`, adding the panel consumers preserves the physical bits,
decoder, and maps at distances 0, 1, and 2. For `(1 | site)`, it adds three
normalized person products (physical width `10 → 13`); site-only still
cannot supply the within view.

This is not a claim of minimality on every public domain. For example, with
at most one row per person, the pooled and person-normalized `x²` sums
coincide: the outer mass is one and only the diagonal row pair contributes
(`pairValue_oneRowPerUnit`). `capOnePairCost` shows that the current pair
compiler retains both coordinates and has a larger distance-one bound than
the pooled-only workload. The same two requests give `21` and `18.5` when
people can carry two rows, so folding them unconditionally would be wrong.
The compiler's atom identities do not use cap-dependent substitutions;
recognizing this special case would require a domain-aware rewrite before
physical allocation, followed by recalibration and decoder parity checks.
`repeatedPriorityAlias` separately checks unchanged priority at gain two:
repeating the prioritized request and reordering the read list keeps the
physical bits, width and maps at distances 0, 1 and 2. Both logical aliases
read the same physical coordinate at inverse gain `1/2`.

### Temporal and mixed composition audit

| Public request | Compilation and retained-read contract |
|---|---|
| Named temporal equations on the same complete-window sample | The host submits one partition for that support. `TemporalWindowRequest.bindFit?` checks the equation layouts and fields for both `compileTemporalProgram?` and `logicalTemporalParts?`; the latter never constructs a transformation. `temporalEqualityWorkload?` binds the partition's pooled products before lowering. Reordering or repeating an equation in the tested workload leaves the physical output and Python map unchanged (R checks the fixed-scale privacy curve). |
| Temporal equations on distinct complete-window samples, or with an explicit raw OLS equation | Each sample binds independently and `IndexedPersonMoments.append` combines the physical blocks before calibration. That is one release, not multiple draws or term deduplication across samples. `fourFamilyReleaseSelection` now isolates the support check by keeping every term and field axis unchanged while adding an otherwise unused required offset: neither direction covers the other. |
| Windowed mixed covariance plus same-window panel effects | `MixedFitWorkload.compileWindow?` uses the equality planner on aligned rows with current keys. Compatible panel products can share that checked workload. Raw residual lag-one is a different request: `compileWindow?` rejects lag requests and both hosts reject residual lag-one with lagged fixed predictors. |
| Windowed mixed covariance plus explicit raw `panel_formula` | `appendMixedRawPanel?` checks and appends two certified blocks on the same protected carrier, rebasing the panel decoder once. The independent raw panel retains duplicate-time rows. The Python fixture compares the combined map against the outward root of the two standalone squared maps, and both hosts check that substituting a zero panel block matches independent raw-panel reconstruction without changing the mixed fit. Python also checks the converse invalid-mass failure and that the original draw remains reusable. |

Arbitrary mapped row/vector consumers inside a temporal partition, cross-sample
aliasing, and windowed residual lag-one are not implied by a common release.
No extra temporal/mixed lowering or solver policy is needed for the supported
cases above. The separate equal-loss utility comparison now checks both ideal
and native sampling; it does not time direct-sum transport or reduction.

## Native boundary inventory

- **Plan from public inputs:** row layouts in `OpenDP/Dynamic/RowFit.lean`; grouped, mixed, and temporal layouts in `OpenDP/Dynamic/PersonFit.lean`; explicit row/person moment requests in `RowMoments.lean` and `PersonMoments.lean`. Planning supplies no private data.
- **Read private input:** registered transformation invocation evaluates the checked workload; measurement invocation evaluates that workload and applies the one calibrated Gaussian. The fit constructors in `OpenDP/Dynamic/FitRelease.lean` choose result interpretation, not independent measurements for the consumers.
- **Read released input:** retained projection/refit, imported-draw decoding, and diagnostics work on a supplied release and checked public metadata. A root layout does not grant a refit access to hidden slots. Prediction takes its own supplied records; it does not reopen the fitting input.

The extracted modules own 45 `odp_lean_*` exports. Grouped by operation
(the names below omit the prefix):

| Module | Public descriptors and constructors | Supplied release or prediction input |
|---|---|---|
| `RowMoments.lean` (6) | `moment_request_widths`, `compile_row_moment_views`, `make_row_moment_views`, `make_sparse_row_moment_views`, `moment_views` | `decode_sparse_moment_view` |
| `PersonMoments.lean` (6) | `compile_shared_pair_views`, `make_moments`, `compile_reduction_views`, `make_calendar_moment_views`, `make_calendar_pack`, `make_calendar_pack_occupied` | — |
| `RowFit.lean` (21) | `domain_moment_fields`, `make_estimator_clip`, `fit_consumer_tags`, `fit_plan_info`, `fit_projection_target`, `make_row_monomials`, `bind_fit_layout`, `make_design_rows`, `bind_mapped_fit_layout`, `make_fit_layout` | `fit_released_moments`, `decode_row_monomials`, `grouped_panel_moments`, `fit_moment_summary`, `fit_residual_crossproducts`, `linear_fit_contrast`, `linear_offset_moments`, `linear_fit_diagnostics`; `apply_moment_fit`, `apply_linear_fit`, `make_estimator_inference` (prediction) |
| `PersonFit.lean` (5) | `make_temporal_fit_layout`, `make_temporal_moment_views`, `grouped_projection_target`, `make_grouped_linear_layout`, `make_mixed_fit_layout` | — |
| `FitRelease.lean` (7) | `make_checked_fit`, `make_fit_moment_release` | `project_retained_fit`, `grouped_within_noise_ratio`, `mixed_panel_projection`, `refit_retained_fit`, `decode_fit_moment_release` |

The fit constructors return handles; they do not read records. On invocation
both use `makeFitMeasurement?`, which chains the checked transformation to
one Gaussian through `fitGaussian?` and then postprocesses the result. Their
`_privacy` theorems identify that composition and prove equality of its map
and certificate with the returned measurement. The generic registered
`dyn_invoke` and `measure_invoke` are outside the five-module count. So are
`moment_batch` (decodes supplied records), `domain_moment_batch` (public
carrier binding), and the generic membership/map exports. Membership can
inspect supplied records; a privacy map takes only a distance.

Constructors that accept caller-supplied released values do not certify that
those values came from a private measurement. Prediction is likewise not a
private release of prediction records merely because the fit was private.

## Acceptance disposition

- **Functional and proof evidence:** the supported Stage A–D paths have
  checked Lean boundaries and macOS host fixtures. The rank checks, solver
  and selector tests, and utility trials are executable evidence; they do not
  replace evaluator, domain, stability or privacy proofs.
- **Supported policy limits:** distinct samples and row maps are not
  interchangeable. Windowed residual lag-one and arbitrary temporal
  row/vector joints are not supported. The cap-one identity above is not
  exploited by the current symbolic basis.
- **Direct-sum boundary check:** `directSumPersonInvocation` in
  `tests/moment_pair_compiler.lean` appends the independently certified site
  and panel programs on one packed person carrier. It checks the rebased
  decoder, physical width `10 + 9`, and the exact maps at distances 0, 1 and 2.
  It then invokes the registered measurement runner on person records: once
  at scale zero for bit parity and the within oracle, and once at the checked
  scale for whole-person zCDP `ρ=1`. The preceding binary64 scale fails.
  Both decoder blocks read the single returned vector. No public constructor
  or ABI was added for this test.
- **Remaining measurement limits:** Stage A/B native per-phase allocation
  totals and transient peaks, including overlap inside construction, were
  not measured. The 1,024-person utility comparison still supplies
  precomputed moments to its direct-sum Gaussian. The four-row boundary
  check is not an end-to-end throughput or utility measurement.
