# Unified moment modeling: design

> This is the design the moment stack was built from. Its file and line references describe the
> code before the rebuild; for the code as built see `MOMENTS.md`.

Dec 22, 2026 · @Michael Shoemate

## Purpose, scope and constraints

The goal is one modeling system in which a single linear model can combine any of these features, estimated from one differentially private Gaussian release of moments: fixed effects, public factors, lags and temporal windows, instrumental variables, weights, grouping, within and between estimators, random intercepts and slopes, crossed and nested keys, ridge, lasso and elastic net penalties, and hierarchical statistics with consistency postprocessing.

The design replaces the four fit families in the repository with one carrier, one statistic term, one compiler, one release reader and one model layer. Earlier attempts failed because each feature belonged to a family, and a model could use only one family.

**Repository.** `/Users/shoebox/OpenDP/opendp-lean-2`, branch `moments-fit-consolidation`, commit `f1f568d` (also `origin/main` of `opendp/opendp-lean`). All file and line references in this document are to that commit.

**Constraints, all decided:**

- No backwards compatibility. Wire formats, exports, Python and R APIs may all change. Only the final state matters.
- One input carrier: a table of numeric fields and key columns. Contribution bounds belong to the input distance, as (grouping, L0, L∞) pairs as in OpenDP Polars, and are never checked against data. Row data is the bound `per_group` 1 on the empty grouping.
- Least architectural complexity that still gives the highest utility. Where the two conflict, utility for plain regression must not regress.
- Estimation uses moments only. Likelihood-based mixed models (REML) and non-Gaussian families are out of scope. Mixed effects means method-of-moments variance components.

**Evidence status.** The current-state claims come from reading the source and from three read-only surveys of it. Stages 0–2, steps 1–2 of stage 3 (per-term bounds, compiler pipeline) and, from step 3, P1 for row moments, row maps, the one-hot rewrite (P3), compact scaling (P4), fixed-size replacement (P2) and the fixed-size joint bound (P5), and from step 4 the factor slice with row- and joint-family parity, keyed weighted mass and window terms (lag and grouped-window parity, one mixed release), keyed person, grouped and mixed parity, temporal parity, and the time-range and maximum-group-length invariants, are built and checked, as is stage 4 (the reader: exact reads with a checked span solve, minimum-variance reads over the identities among columns, joint reads and projection, releases of blocks on one row map), and stage 5 (the model: requirement functions, the formula parser, the staged solvers including variance components, the lag-one residual, lasso and elastic net), stage 6 (one model class in Python and R, the wrappers, a `Context` over the table space and a verified rowwise prediction) and stage 7 (the fit families, layouts, fit exports and fit host code, then the old carriers, offsets and the person/unit path, the old request types and compilers and the old moment release API, are deleted, with oracles frozen first; survivors and departures are recorded in `delete.md`). Their records are in `experiments/` (`bound_parity.md`, `carrier.md`, `term.md`, `term_stability.md`, `compiler.md`, `certificates.md`, `family_parity.md`, `reader.md`, `model.md`, `hosts.md`, `delete.md`). Claims marked *inferred* were not verified by reading the code that decides them.

## Current state: why the frontend is fragmented

The fragmentation is in the middle of the stack. The mathematics and the lowest layer are already close to uniform.

**One model selects exactly one family.** `LinearModel._fit_plan` (`python/opendp/fitting.py:2451-2483`) chooses temporal, named-row, mixed, grouped or ordinary row plans, in that order. R mirrors this in `.lm_plan` (`r/R/fitting.R:738-852`).

| Family | Layout type | Compiler entry | Lowers to |
| --- | --- | --- | --- |
| Row and joint | `FitPlanLayout`, `JointFitLayout` | `ffiMakeFitLayout` (`OpenDP/Dynamic/RowFit.lean:819`) | `RowMomentRequest` → `CertifiedMomentBlock`; not the pair compiler |
| Grouped linear | `GroupedLinearLayout` | `ffiMakeGroupedLinearLayout` (`PersonFit.lean:453`) | Pair compiler |
| Mixed, raw | `MixedFitLayout` | `ffiMakeMixedFitLayout` (`PersonFit.lean:678`) → `compileRaw?` | Pair compiler, plus `MomentLagAtom` and calendar blocks when a time axis is present |
| Mixed, windowed | `MixedFitLayout` | same → `compileMixedWindow?` (`PersonFit.lean:621`) | Pair compiler on aligned windows |
| Temporal | `TemporalFitLayout` | `ffiMakeTemporalFitLayout` (`PersonFit.lean:312`) | Pair compiler, one call per sample |

**Features belong to families.** About 40 of the 183 `ValueError`s in `fitting.py` are cross-feature restrictions, and `LinearModel` takes 24 keyword arguments. Examples:

- IV requires unweighted, unpenalized ordinary rows without clipping (`fitting.py:508`).
- `pooled_gain` exists only on mixed fits (`fitting.py:2463`).
- Panel fits require unpenalized OLS (`fitting.py:1585`).
- Mixed covariance requires one unweighted OLS response (`fitting.py:1886`).
- Design clipping is row-only: grouped requires `clip.isNone` (`GroupedLinearFit.lean:100`), temporal rejects it (`PersonFit.lean:24`).
- Weights are rejected for IV, within and between panels, mixed covariance and contrasts (`LinearFit.lean:34-35`, `MixedFitLayout.lean:121`, `RowFit.lean:1226`).

**Release reading is split the same way.**

- `BoundFitRoot` has three constructors (`OpenDP/Dynamic/FitRelease.lean:244`).
- Wire kind numbers switch the readers: 0–4 in `ffiRefitRetainedFit` (`:207`), 0, 2, 3 in `ffiProjectRetainedFit` (`:66`), 0–3 in `ffiMakeCheckedFit` (`:253`).
- Projection to a submodel matches released coordinates exactly. There is no check that a statistic lies in the span of released coordinates; `certifyMomentLinearView?` (`MomentBlocks.lean:160`) verifies weights it is given and never solves for them.
- Duplicate statistics are not combined. `FitTermIndex.build` (`MomentFitPlan.lean:121-123`) and `MixedSlotIndex.positions` (`MixedFitLayout.lean:84`) keep the first copy.
- Only the mixed solver reads exact rationals from the physical draw. Every other solver reads a cache rounded once to binary64 (`fitAfterNoise`, `RowFit.lean:1122-1132`).

**There are six input carriers.** `momentRows`, `momentCalendar`, `momentGroupedCalendar`, `momentGrouped`, `momentShared` and `momentBatch` in row and unit variants (`OpenDP/Dynamic/Registry.lean:186-192`). Row consumers bind through `momentRowSpace?` (`RowMoments.lean:253`) and person consumers through `momentUnitSpace?` (`PersonMoments.lean:187`). No transformation flattens people to rows or lifts rows to people. Python has five packing paths and R has three.

**Model logic lives in the hosts.** Python and R each carry a formula parser (`fitting.py:1020-1151`, `fitting.R:128-245`), the family dispatch, the restriction checks and planning logic such as partitioning temporal equations by sample. About 60% of `fitting.py` (3,034 lines) is model logic, duplicated in `fitting.R` (1,821 lines). All numerical solvers are already in Lean.

**Missing entirely.** Lasso, elastic net, hierarchical reconciliation, a general span check, and noise covariance supplied to solvers. Sparse-adjoint helpers exist (`momentSparseAdjointEnergy`, `MomentDecoder.lean:101`) but only three consumers use them.

## End-state architecture overview

The system has five layers and one narrow waist: every feature of every equation is reduced to the same statistic term before anything is compiled.

The layers, in order of the data path:

1. **Model layer.** Formula and schema become equations. Each feature adds terms. Solvers are stages that map one Gram system to another.
   - passes down: requested terms
2. **One statistic term** (the waist). Outer and inner group, two monomials with lags, coefficient. New attributes: sample, field offsets, mass.
   - passes down: the union over all equations
3. **One compiler.** Rewrite by domain identities, eliminate to a shared basis, assign gains. Keep the smallest radius among interchangeable bound certificates.
   - passes down: certified program, decoder, privacy map
4. **One Gaussian measurement on the table.** The only step that reads private records. One carrier: a table with a bounds distance; row data is one changed row.
   - passes down: the physical draw
5. **One release and one reader.** Exact reads of any combination of terms in the released span. Redundant coordinates are combined at minimum variance.
   - passes back up to layer 1: values and covariance

Read it top to bottom, then follow the loop: the reader returns values and covariance to the model layer’s solver stages, which produce the fitted states. Nothing below the term layer knows which feature asked for a term, and nothing above it knows how a term is measured.

The sections that follow specify each layer from the bottom of the data path upward: carrier, term, compiler, release and reader, then the model layer and the host surface.

## One carrier

The only moment input is a table: `MomentTableDomain` with the distance `MomentBoundsDistance` (`OpenDP/Transformations/MomentTable.lean`). Its runtime value is today's `MomentBatch` (`MomentBatch.lean:50`) without offsets, packed by the existing unsegmented batch encoder. The domain does not separate people: it has no offsets and no ids.

**Definition.**

- A dataset is a numeric tensor (rows × fields) and a set of key columns. Each key column has a role: equality key, ordered index (time) or factor level. This is `MomentInputSchema` (`MomentBatch.lean:20`), unchanged.
- The domain holds the field bounds, a public row cap, and public invariants per grouping (a tuple of key lanes, possibly empty): a key range on index lanes, a table of group lengths, and a maximum group length. A fixed row count is the length invariant on the empty grouping.
- Closeness compares keyed rows as multisets. Two tables are close under a bound set if their symmetric difference satisfies every bound in it.

**Contribution bounds live in the distance.** As in OpenDP Polars, `d_in` is a set of pairs, one per grouping:

| Bound | Limits, over the rows that differ |
| --- | --- |
| L0 (`num_groups`) | Groups of the grouping that the changed rows touch |
| L∞ (`per_group`) | Changed rows in any one group, insertions plus deletions |

There is no L1. The total row change is L∞ on the empty grouping, or L0·L∞ on any grouping. Other bounds follow: `per_group` on a grouping bounds every finer grouping, L0 on a grouping bounds every coarser grouping, and the total bounds both (`momentPerGroup_le`, `momentGroups_le`). A bound set must imply a total row change; one that does not is rejected when it is read, so every privacy map is finite.

**Bounds are not checked.** The data is never checked against the bounds. A protected unit is an ordinary key column with an L0/L∞ pair: `{by: (id,), num_groups: 1, per_group: k, exclusive: true}` is one person with at most `k` rows. Statistics within one person use the same column as a grouping key.

**Exclusive groupings.** L0 and L∞ say how an individual's rows are spread over groups. They do not say whether other individuals have rows in the same groups. A site is shared; a person id is not. A bound may therefore declare its grouping `exclusive`: each group holds one individual's rows only. In closeness, no changed row shares a group of an exclusive grouping with an unchanged row (`momentBoundsExclusive`). Exclusivity passes to every finer grouping (`momentExclusive_holds`), and a bound set with the flag is the smaller distance (`momentBoundsCover`). Two datasets in which one person keeps some rows and changes others are still comparable: all of that person's rows count as changed, so `per_group` must cover the rows removed plus the rows added.

**Row data** is the bound set `{by: (), per_group: k}`: `k` changed rows, where a replacement is 2. A fixed row count is a public length invariant, so row data needs no separate domain.

**Per-key bounds are a direct utility lever.** Today the pair bound uses an insertion factor of 1 for a key that is constant within a protected unit and 3 for a key shared across units (`momentPairInsertionFactor`, `OpenDP/Transformations/MomentPairStability.lean:76`). In the new distance the first case is an exclusive grouping: the factor is 1 when the term's outer or inner group is exclusive (`momentExclusive`), or is a singleton, and 3 otherwise. `num_groups` 1 alone does not give factor 1, because the one group touched may hold other individuals' rows. The 3 is two cross terms between new and existing rows plus the change in the existing rows' term when the divisor grows; all three vanish when the group was empty. The compiler takes each term's factor from `d_in`. Certificates that use L0 and L∞ beyond today's two cases are new theorems.

**Deleted.** The domain keys `momentRows`, `momentCalendar`, `momentGroupedCalendar`, `momentGrouped`, `momentShared` and `momentBatch` in both its row and unit variants; offsets in `MomentBatch`; `make_calendar_pack`; `momentRowSpace?`; all but one packing path in each host.

## One statistic term

Every statistic any estimator reads is a rational combination of one term type. The starting point is `MomentPairTerm` (`OpenDP/Transformations/MomentPairCompiler.lean:266`): an outer group, an inner group, a left and a right monomial, and a coefficient. Its value is the sum, over pairs of rows in the same outer and inner group, of the product of the two monomials, divided by the outer group’s mass (`momentPairValue`, `:45`).

Groups are `all`, `key k`, `privacyUnit` or `singleton` (`:15`). `privacyUnit` is dropped: a protected unit's id is an ordinary key column, so `key k` covers it. The rest already expresses pooled products, per-key and per-person normalized sums, within and between sums, and cells of two crossed keys.

**Three attributes are added to the term.** Each is handled outside the term today, which is why families cannot share a basis.

| Attribute | Values | Replaces |
| --- | --- | --- |
| Sample | Raw rows, or complete windows: the key columns that name a series, a time column, and a lag set | `PersonFitEqualitySupport`, passed once per planner call (`PersonFit.lean:149`); `PersonFitSample` (`PersonFitSample.lean:13`) |
| Field offset | A lag on each monomial factor, read backward from the window's current row, valid inside the term’s window | `MomentWindowField.offset` (`MomentTemporal.lean:191`), applied by a separate alignment map |
| Mass | The sample it is counted over and an optional weight field; the mass group is the outer group | Row counts only (`momentPairMass`, `:34`); the divisors of `MomentLagAtom` (`:466`) |

**Window convention (stage 2).** With no person structure, a window sample names its series by key columns, and groups are lists of key columns, as in the bounds distance. A window is anchored at its current row at time `t`: that row is the only one of its series at `t`, and for each lag `h` exactly one row of the series is at `t − h`. Groups and weights are read from the current row. This is `MomentWindow.alignGrouped`'s convention. A lag statistic within one site uses the series (person, site). That differs from today's lag code in one case: when a person has two rows at the same time in different sites, today's code drops the window and the term keeps each site's window. The term is `MomentStatTerm` in `OpenDP/Transformations/MomentTerm.lean`, because `MomentTerm` is already taken by `MomentTerms.lean`.

**What the mass extension buys.**

- Weighted grouped and mixed models. Today a weight can only be a monomial factor, so weight-normalized group means are not expressible and the mixed kernels are hard-coded unweighted (`MixedFitLayout.lean:132-133`).
- Lag-one residual covariance without a separate lag IR. `MomentLagAtom` divides by source-row counts, while a windowed term divides by complete-window counts; these are different statistics today. A windowed term whose mass is counted over raw rows expresses the existing one. **Decided:** keep the existing estimand and express it this way.
- Lags of any order, since `MomentLagAtom` supports lag one only.

**One row map.** Deferred to stage 3: the stage 2 reference value reads coordinates after the row map. Clipping, factor expansion and derived design fields are one `MomentBatchRowMap` (`MomentBatchReference.lean:254`) applied to each row, as `runUnitProgram?` attaches it within units today (`MomentBatchPair.lean:86`). A term names the row map it reads through. The second attachment route (`MomentBatchRowMap.lift`) is deleted with the row family.

**Deleted as request types.** `RowMomentRequest`, `MomentLagAtom`, `MomentLagRequest`, `MomentCovarianceRequest` and calendar unit blocks. Their sensitivity bounds are kept as certificates in the compiler, described next.

## One compiler with bound certificates

One function takes the union of every term a model requests and returns one certified transformation, one decoder and one squared radius. It generalizes the existing path `compileEqualityMomentsProfileWithEval?` → `compileMomentPairViews?` → `compileMomentReductionWithEval?` (`OpenDP/Dynamic/PersonMoments.lean:144`, `MomentPairCompiler.lean:443`, `MomentPairProgram.lean:486`).

**Stages.**

1. **Normalize.** Reduce terms to atoms (`MomentPairAtom`, `MomentPairCompiler.lean:181`), now carrying sample, offsets and mass.
2. **Rewrite.** Apply identities that depend on the public domain before choosing a basis. The first rule: a `singleton`-normalized product equals the pooled product, because every singleton group has one row (`pairValue_oneRowPerUnit`, `tests/moment_pair_compiler.lean:734`). Today the compiler keeps both coordinates and pays a larger bound (`capOnePairCost`, `:753-776`).
3. **Eliminate.** Choose a physical basis by exact rational elimination across all terms, and certify each requested term as a combination of basis coordinates (`CertifiedMomentPairView`, `:293`). Terms on different samples enter the same elimination; only genuine identities merge them.
4. **Allocate.** Assign a positive public gain to every physical coordinate, scale the coordinate, and inverse-scale the decoder rows. This is `MomentPairAllocation` (`:423`), extended to all coordinates. Today only mixed fits can use it, and lag and calendar coordinates are never scaled.
5. **Bound.** Certify the squared L2 radius of the scaled basis between any two tables close under the bounds in `d_in`, then emit the program.

**Bounds are interchangeable certificates.** A certificate takes a set of scaled basis coordinates and returns a proven squared radius. The compiler evaluates every applicable certificate and keeps the smallest. Adding a certificate never changes a request type.

| Certificate | Source today | Applies when |
| --- | --- | --- |
| Per-term scalar | `momentPairScalarEnergy?` (`MomentPairProgram.lean:169`) | Always |
| Joint basis | `momentPairJointEnergy?` (`:286`) | Coordinates share a product basis |
| Joint row norm for a full Gram | `jointRowMoments?` (`RowMomentPlan.lean:726`) and the compact Gram encodings | A complete Gram block, scaled by the derived total row change |
| Fixed-size replacement | `CertifiedMomentBlock.replacement_energy_le` (`MomentBlocks.lean:505`) | A fixed row count (a length invariant on the empty grouping) |
| Lag contraction | `momentLagJointEnergy?` (`MomentLagJoint.lean:175`) | Terms with nonzero offsets, if it beats the pair bounds |

The last three exist only on paths this design deletes. They must be restated over the unified term before those paths go; the bound parity experiment below decides how much of that is required.

**One glue.** Independent groups of coordinates combine by adding squared radii, as `MomentDatasetProgram.append` does (`MomentDatasetProgram.lean:78`). `appendMomentWorkload?` (`MomentWorkload.lean:89`) and `MomentWorkloadBlock` are deleted.

**Allocation policy.** Gains are public and cost no privacy, and the recorded panel experiment (`experiments/mixed_panel_composition.md`, removed with the old stack; in git at commit 7d8756e) shows a severalfold spread in slope error across gain choices. The compiler takes an explicit gain vector, and the model layer supplies a default from each estimator’s declared priorities. An optimizer over gains is a later addition behind the same interface.

## One release and one reader

A release is one record: the physical draw, the decoder (`MomentReleaseLayout`, `OpenDP/Transformations/MomentDecoder.lean`), the symbolic expression of every physical coordinate, the gains and the Gaussian scale. Lean does not store the scale today; hosts pass it on each call (`FitRelease.lean:104`, `:144`).

**The reader has one operation.** Given a rational combination of terms, return its value and its noise variance, or report that it is unavailable. Joint reads return a covariance matrix. Every estimator, projection, refit and diagnostic goes through it.

**Three mechanisms sit behind that operation.**

- **Span solve.** Express the requested combination over the released coordinates by exact rational elimination on their symbolic expressions, then verify the result with the existing checker (`certifyMomentSymbolicView?`, `MomentPairCompiler.lean:300`). The solve is untrusted; only the check is. This replaces `FitTermIndex.translate?`, `GroupedLinearLayout.select?`, `MixedFitLayout.select?`, `panelView?` and `temporalPartSelection?`.
- **Minimum-variance read.** When several combinations of released coordinates give the same statistic, use the one with the least noise variance, computed from the decoder adjoint (`momentSparseAdjoint`, `MomentDecoder.lean:90`). This is generalized least squares over the known identities, and it is the hierarchical consistency postprocessing: totals and their parts are read through one reconciled estimate.
- **Visibility.** A projected release exposes only the coordinates its view selects. The reader solves over visible coordinates only, as `MomentReleaseSelection` enforces today (`MomentDecoder.lean:145`).

**Exact reads everywhere. Decided.** The reader decodes the draw to exact rationals, as the mixed solver does today (`momentDecodeSparse?`), and solvers round only their outputs. The once-rounded binary64 cache and `fitRetainedReleaseValue`’s cache slot are deleted. Performance on large Grams is unmeasured and must be checked.

**Failure stays local.** A read fails only if a coordinate it uses is not finite. Today `MomentReleaseLayout.physical?` (`MomentDecoder.lean:140`) decodes the whole draw, so one overflow fails every reader.

**Deleted.** `BoundFitRoot`, `PhysicalFitConsumers`, `RoundedFitConsumers`, `RoundedFitReader`, `FitSummaryReader`, the wire kind numbers, and the per-family FFI readers in `FitRelease.lean`.

## Model layer and staged solvers

The model layer lives in Lean and has no dispatch. A model is data; each feature is a field of that data; each feature contributes terms and, where needed, one solver stage.

**Model.** A list of named equations sharing one schema. Each equation has:

- **Sample:** raw rows, or complete windows over the lags the equation uses.
- **Design:** responses and fixed terms, each a product of field references with optional lags; factors expand through the row map; an optional clip.
- **Roles:** offset, weight, and endogenous fields with their excluded instruments.
- **Blocks:** zero or more grouping blocks, each a list of terms and a key tuple. Several blocks give crossed effects; a tuple key gives nesting. A block is either *absorbed* (within estimator) or *random* (variance component).
- **Levels:** optional grouping levels at which the equation’s statistics are also released, for hierarchical estimates.
- **Estimator options:** penalty (none, ridge, matrix, lasso, elastic net), residual covariance structure, and priorities for gain allocation.

This extends `LinearModelSpec` (`OpenDP/Measurements/LinearModelSpec.lean`), which already holds the design, factors and roles for IV and offset.

**Requirements.** Each feature maps an equation to terms. The union over features and equations is what the compiler receives.

| Feature | Terms it adds |
| --- | --- |
| Least squares, any penalty, multiple responses | Pooled Gram of responses and fixed terms, sums and mass when there is an intercept |
| Weight | The same terms with the weight as a monomial factor, and weighted mass |
| Factor | Indicator fields in the row map; no new term shape |
| Instruments | The Gram extended with the instruments |
| Lags | The same terms on the window sample with offsets |
| Absorbed block | Per-key normalized products of the design, with the block’s key as outer group |
| Random block | Per-key products of the block’s terms with the design and with each other block |
| Residual lag covariance | Windowed products of adjacent residual factors, mass over raw rows |
| Levels | The equation’s Gram with each level’s key as outer group |

**Solve is a pipeline of stages.** Each stage maps a Gram system (Gram matrix, cross-products, mass, with covariance) to another Gram system. An equation’s features select stages; stages compose in a fixed order, so combinations need no dedicated solver.

1. **Read:** obtain the reconciled Gram system from the reader.
2. **Center:** remove the intercept using the released mass (`linearCenteredGram`, `LinearFit.lean:59`).
3. **Absorb:** subtract between-group products for absorbed blocks.
4. **Project instruments:** replace the endogenous columns by their projection on the instruments (`fitIV?`, `IVFit.lean:37`).
5. **Estimate variance components** for random blocks and reweight (`fitMixedCovariance?`, `MixedCovariance.lean:99`).
6. **Penalized solve:** ridge or matrix penalty by the existing eigensolve (`fitLinearSolve?`, `MomentFit.lean:170`); lasso and elastic net by coordinate descent on the Gram, which needs no new statistics.
7. **Report:** coefficients, diagnostics and noise-aware variances from the reader’s covariance.

Scaler and PCA are estimators over the same Gram system and use stages 1 and 2 only.

**What a new feature costs.** A function from an equation to terms, at most one stage, and one soundness theorem for that function. It must not require a change to the compiler, the reader or any other feature.

**Statistical caveat.** The statistics for any combination are available by construction. Whether the staged estimator is a sensible one for a given combination (for example instruments with random slopes) is a statistical question each stage’s documentation must answer; the architecture does not settle it.

## Host surface

Hosts send a formula, a schema and options, and receive states. Formula parsing and planning move into Lean. **Decided.** This removes the duplicated parsers and planning in Python and R, at the cost of putting a parser in the core build.

**Formula grammar.** One grammar, parsed once in Lean, covering what the two host parsers accept today plus the additions:

```
y ~ x + factor(site) + lag(x, 1)            fixed terms, factors, lags
  + iv(d, z1 + z2)                           endogenous d, excluded instruments
  + offset(o)                                offset
  + (1 + x | id) + (1 | site) + (1 | a:b)    random blocks; crossed; nested key
  + absorb(id)                               within estimator
```

Equation-level options: `weight`, `penalty`, `sample`, `levels`, `residual_covariance`, `priority`. A model is a mapping of names to equations.

**Python shape.** One class replaces `LinearModel`’s 24 keyword arguments and the five plan classes:

```
model = Model({"wage": "y ~ x + lag(x, 1) + iv(d, z) + (1 | site)"},
              schema=schema, weight="w", penalty=lasso(0.1))
fit = model.fit(data, privacy_unit=..., privacy_loss=...)
fit["wage"].coefficients
fit.refit({"wage": "y ~ x + (1 | site)"})     # same draw, no privacy cost
```

`StandardScaler`, `Ridge`, `PCA` and `LinearRegression` remain as thin sklearn-style wrappers that build a model. R exposes the same calls.

**Native exports.** The fitting ABI shrinks from 45 exports across five modules to roughly these:

| Export | Purpose |
| --- | --- |
| Domain, bounds and table constructors | Declare the table domain and its bounds, and pack records |
| `compile_model` | Formula, schema, options → checked plan (transformation, decoder, privacy map) |
| `make_model_measurement` | Plan and scale → one Gaussian measurement returning a release |
| `fit_release` | Release and model → states; also serves refit and projection |
| `read_release` | Release and term combination → value and covariance |
| `predict` | State and public rows → predictions |

Hosts keep only data-frame packing, sklearn mixins, label display and privacy calibration. Temporal prediction with public history, which is pure host code today (`fitting.py:1970-2037`), moves to Lean with `predict`.

## Verification obligations

The design reduces proof obligations from one set per family to one set per layer. Each row is a theorem to state and prove, or an existing one to keep.

| Layer | Obligation | Status |
| --- | --- | --- |
| Term | The extended term has a reference value on logical records, generalizing `MomentPairRequest.value` | Extend |
| Carrier | Table membership and evaluation agree with the logical keyed rows; derived bounds are sound (`MomentTable.lean`) | New in stage 1 |
| Rewrite | Each domain-aware rewrite preserves the term’s value on every member of the domain | New, one per rule |
| Elimination | Every requested term equals its certified combination of basis coordinates (`CertifiedMomentPairView.sound`, `MomentPairCompiler.lean:293`) | Keep |
| Allocation | Scaling a coordinate and inverse-scaling its decoder rows preserves decoded values | Keep, extend to all coordinates |
| Bound | Each certificate’s radius bounds the change between any two tables close under the bounds in `d_in` | Keep pair bounds; restate row, replacement and lag bounds over the unified term; new certificates for L0 and L∞ bounds |
| Privacy | The measurement’s map and certificate are those of one Gaussian on the compiled program (`makeFitMeasurement_privacy`, `RowFit.lean:1169`) | Keep |
| Reader | A successful read returns exactly the requested combination of the noiseless statistics plus the stated linear function of the noise | New |
| Reader variance | The reported variance equals the scale squared times the adjoint energy of the combination used | New |
| Feature | Each feature’s requirement function yields terms whose values are that feature’s sufficient statistics | New, one per feature |

The reader theorem is the semantic guarantee the earlier review asked for: successful selection reconstructs precisely the requested statistics. One theorem covers every consumer, including `MixedFitLayout.select?`’s replacement.

Solver numerics (eigensolves, coordinate descent) are postprocessing and carry no privacy obligation. Their correctness is tested, not proven.

The library under `OpenDP/` contains no `sorry` and declares no axioms at this commit, modules set `warningAsError`, and CI checks transitive axioms against `propext`, `Classical.choice` and `Quot.sound`. New code keeps all three properties.

## Risk gate: bound parity experiment

The first task is an experiment, not construction: show whether the pair compiler’s bounds match the row family’s at one changed row. If they do not, deleting the row family makes plain regression noisier, which defeats the purpose of the redesign.

**Why this is uncertain.** At one changed row, the per-term pair bound for a pooled second moment is about the squared field bound, the same as the row path’s per-term bound. That equivalence is *inferred* from the definitions (`momentPairScalarEnergy?`, `MomentPairProgram.lean:169-190`; `SelectedMoments.lean:249-300`). No test compares the two numerically. The row path also has structured encodings the pair path lacks: the joint row-norm bound for a full Gram, the compact Gram with scaled off-diagonals, angular joint blocks, and the fixed-size replacement bound.

**Workloads to compare.** For each, build the plan through the row family and through the pair compiler at one row per protected unit, and record the privacy map at distances 1 and 2 and the physical width.

1. Scaler: sums and diagonal squares.
2. Full Gram of features and one response, with and without an intercept.
3. The same Gram with a clipped design.
4. The same Gram with a factor of several levels.
5. A weighted Gram.
6. An IV reduced design.
7. Each of the above with a fixed dataset size.

**Decision rule.**

- Person path within rounding of the row path on a workload: no certificate to port for it.
- Person path looser: the row path’s certificate for that workload must be restated over the unified term before the row family is deleted. Record the ratio; it sets the priority.

**Second check, same experiment.** Confirm that a windowed term with mass counted over raw rows reproduces the existing lag-one statistic on the existing fixtures. This validates the mass extension before `MomentLagAtom` is removed.

The experiment touches no production code. It belongs in `experiments/` with a recorded result, like the old panel composition record.

## Build order and acceptance criteria

The new stack is built beside the old one in new modules, checked against the old fixtures as oracles, and the old stack is then deleted in one step. No stage adapts old code in place.

| Stage | Work | Done when |
| --- | --- | --- |
| 0. Parity | The bound parity experiment and the weighted-mass proof spike | The result is recorded and the list of certificates to port is fixed |
| 1. Carrier | Table domain with invariants per grouping; a bounds distance of (grouping, L0, L∞) pairs; one packing path per host | Row fixtures pack with no offsets; membership and evaluation agree with the old row path; at `{(): per_group k}` the map equals the old map at `k`; derived bounds are sound on keyed fixtures |
| 2. Term | Extended term with sample, offsets and mass; reference value; normalization | Existing pair, window and lag-one fixtures are expressible and their reference values agree |
| 3. Compiler | Rewrite, cross-sample elimination, gains on all coordinates, certificates | For every existing family fixture, the new plan’s decoded statistics match at scale zero and its privacy map is no larger at distances 0, 1, 2 |
| 4. Reader | Release record, exact reads, span solve with check, minimum-variance read, local failure | Every existing projection and refit fixture is answered by the one read operation; a duplicated statistic has lower reported variance than either copy |
| 5. Model | Model data, formula parser, requirement functions, staged solvers, lasso and elastic net | Every existing estimator fixture reproduces its state within documented rounding differences |
| 6. Hosts | One model class in Python and R; thin wrappers; generated bindings | Host test suites pass against the new exports only |
| 7. Delete | Remove the old families, carriers, exports and host code | `lake build OpenDP`, native build, and all suites pass with the old modules gone |

**Acceptance test for the whole design.** One model that no family can express today fits from one release:

```
y ~ x + factor(region) + lag(x, 1) + iv(d, z) + (1 + x | id) + (1 | site)
```

with a weight, a lasso penalty and statistics released at the `region` level. Then add one new feature (for example an offset variant or a new penalty) and show that the change touches only its requirement function, at most one stage, and one theorem.

**Stage 3 note.** Scale-zero parity is exact for statistics. Plans need not match coordinate for coordinate: the new compiler may choose a different basis. Compare decoded statistics and privacy maps, not physical layouts.

**Stage 5 note.** Moving from rounded-cache reads to exact reads changes low-order bits of fitted states. Fixtures should compare within a stated tolerance, and that tolerance should be recorded.

## What is deleted and what survives

The moment and fit layers are about 19,800 lines of Lean today (`OpenDP/Transformations/Moment*.lean`, `OpenDP/Measurements/*Fit*.lean`, and the five `OpenDP/Dynamic` fit modules). Most of the middle is replaced; the proofs underneath are reused.

| Area | Survives | Deleted |
| --- | --- | --- |
| Carrier | `MomentBatch` (without offsets), `MomentInputSchema`; new `MomentTableDomain` and `MomentBoundsDistance` | All six old domain keys, including both `momentBatch` variants; the row bridge `MomentTableDomain.toRows`; calendar pack, `momentRowSpace?`, the legacy host encoders |
| Requests | `MomentPairTerm` and atoms, extended | `RowMomentRequest`, `MomentLagAtom`, `MomentLagRequest`, `MomentCovarianceRequest`, calendar unit blocks |
| Compiler | Symbolic elimination, `CertifiedMomentPairLayout`, the adjoint theorem, `MomentPairAllocation`, pair stability theorems, `MomentDatasetProgram.append` | `planRowMoments?` and row block lowering, `compileMomentLagViews?`, `compilePersonMomentProgram?`’s three-way split, `appendMomentWorkload?`, `MomentWorkloadBlock`, `appendMixedRawPanel?` |
| Bounds | Pair scalar and joint energy; the mathematics of the row joint, replacement and lag bounds | Their current statements over row blocks and lag atoms, once restated |
| Layouts | `LinearFitDesign`, `LinearModelSpec`, factor expansion | `FitPlanLayout`, `JointFitLayout`, `GroupedLinearLayout`, `MixedFitLayout`, `TemporalFitLayout`, tags 12 and 14 |
| Release | `MomentReleaseLayout`, sparse adjoint, `MomentReleaseSelection`, `makeFitMeasurement?` and its privacy theorem | `BoundFitRoot`, consumer inductives, kind numbers, rounded cache, per-family `select?` and projection functions |
| Solvers | `fitLinearSolve?`, `fitQuadraticSolve?`, `fitIV?`, `fitMixedCovariance?`, scaler, PCA, diagnostics and contrast numerics | Their per-family wrappers and readers |
| Hosts | Data-frame packing, sklearn mixins, calibration, reporting | Both formula parsers, family dispatch, plan classes, restriction checks, host-side temporal prediction |

`MomentPrecision.lean` (coupled within and between scalar) is used by no fit family; its only caller is calendar centered scatter (`TorchScatter.lean:1754`). Whether it stays is outside this design.

## Decisions made and open questions

**Decided.**

| Decision | Choice |
| --- | --- |
| Backwards compatibility | None. Clean end state only |
| Input carrier | One: a table of numeric fields and key columns, with no person structure |
| Read convention | Exact rational reads from the draw everywhere; the rounded cache is dropped |
| Lag-one residual covariance | Keep the existing estimand, expressed through the mass extension; remove `MomentLagAtom` |
| Formula parser and planning | In Lean; hosts become thin |
| Composition mechanism | Shared terms through one compiler. Summing separately compiled plans is not the primary mechanism |
| Contribution bounds | In the input distance: a set of (grouping, L0, L∞) pairs, as in OpenDP Polars; no L1; never checked against data. Public invariants (key ranges, group lengths, maximum group length) stay in the domain |
| Weighted mass | Extend the normalized-pair stability proofs, as a proof spike; releasing weighted sums and mass as coordinates is the fallback |

**Open.**

- **Bound parity.** Unknown until stage 0. It decides how many certificates must be restated.
- **Exact-read performance.** Unmeasured for large Grams. If it is too slow, the fallback is exact decoding of only the coordinates a read uses, which the local-failure rule already requires.
- **Weighted mass in the bound.** A mass that is a sum of a private weight field makes normalized terms ratios of two private quantities. The plan is to extend the normalized-pair stability proofs to weighted mass, as a proof spike run like stage 0. With nonnegative weights bounded by a public maximum, inserting a row moves a weighted mean by at most w·B/(M+w) ≤ B, the same shape as the count case (*inferred*). The proof must handle groups with zero mass, by the convention 0/0 = 0, and the weight’s own bound. If the spike fails, per-key weighted terms fall back to releasing weighted sums and mass as their own coordinates and dividing after noise. That fallback widens the release with the number of keys and is noisy for small groups. Pooled terms, whose outer group is `all`, can use either route at the cost of one coordinate.
- **Key-level one-row rewrite.** A `k`-normalized product equals the pooled product when every group of key `k` has one row. A length table cannot say that without listing, and so publishing, every key. A per-group row cap that lists no keys, like `max_length` on a Polars margin, would express it. The carrier now has `maxLength` (stage 3 step 4), checked by membership; the compiler reads it as a per-group bound (twice it for a pair of tables, once for the magnitude allowance). The one-row rewrite itself is not built.
- **Default gain policy.** The interface is fixed; the default priorities per estimator are not. Start from today’s mixed default, which prioritizes the fixed-effect summary (`PersonFit.lean:687-696`).
- **Estimator semantics for unusual combinations.** Each stage needs a stated estimand when combined with the others, in particular instruments with random blocks and penalties with variance components.
- **Fate of non-fit moment consumers.** `make_moments`, calendar views and Torch scatter also use the deleted carriers. They need to move to the table or be removed; this design covers only fitting.

## Handoff notes

**Where to work.** `/Users/shoebox/OpenDP/opendp-lean-2`. A different checkout, `/Users/shoebox/OpenDP/opendp-lean`, is on an unrelated branch with uncommitted work and must not be touched.

**Ignore the draft branch.** `draft/general-fit-composition` in `opendp-lean-2` holds one uncompiled sketch of a direct sum of compiled plans (`OpenDP/Dynamic/FitSum.lean`). This design supersedes it; do not build on it.

**Commands** (from `TECHNICAL.md`, Build and verification):

```
lake build OpenDP
bash scripts/build-native.sh
lake env lean tests/moment_pair_compiler.lean
```

Python tests run with `PYTHONPATH=python`; the main suites are `tests/python_api.py`, `tests/temporal_regression.py`, `tests/r_parity.R` and `tests/r_api.R`. Toolchain is Lean `v4.36.0` with Mathlib pinned in `lakefile.lean`. A cold build is long; the disk had about 10 GB free when this was written, so avoid extra worktrees with their own package directories.

**Read first.**

1. `OpenDP/Transformations/MomentPairCompiler.lean` and `MomentPairProgram.lean`: the term, elimination, allocation and pair bounds this design generalizes.
2. `OpenDP/Transformations/MomentPairStability.lean`: the insertion bounds and the structural-versus-shared key factor.
3. `OpenDP/Dynamic/PersonFit.lean`: how grouped, mixed and temporal families reach the pair compiler today.
4. `OpenDP/Transformations/RowMomentPlan.lean` and `MomentBlocks.lean`: the row bounds that must not be lost.
5. `experiments/composable_moment_acceptance.md` (removed; in git at commit 7d8756e): the previous audit, including the cap-one identity and the native export inventory.

**Start with stage 0.** Do not begin construction until the parity result is recorded. It is cheap, it touches no production code, and it determines the size of stage 3.

**Conventions observed in the repository.** Modules begin with `module` and use `@[expose] public section`; `set_option warningAsError true` is set per file; partial functions are named with a trailing `?` and return `Option`; FFI exports are `@[export odp_lean_*]` definitions whose signatures use only the ABI types listed in `ffi/Describe.lean`; bindings for C, Python, R and Rust are generated from those exports.

**What not to do.** Do not add a constructor, tag or kind number for a combination of features. If a combination seems to need one, the missing piece is a term attribute, a rewrite rule, a certificate or a solver stage.
