module

public import OpenDP.Dynamic.MomentModelSpec

@[expose] public section

set_option warningAsError true

namespace OpenDP.Dynamic

open Lean

/-! # States of a model from its release

The JSON of a fit: each equation's state or error, by estimator. -/

/-! ## Releases and states -/

/-- The release of a draw of the plan at a scale. -/
def momentModelRelease? (space : PackedSpace) (spec draw : Value) (scale : UInt64) :
    Option (MomentTableDomain × MomentModelSpec × MomentRelease) := do
  let d ← momentModelTable? space
  let s ← momentSpecOf? d spec
  let p ← momentModelProgram? d s
  let data ← draw.as .f64Array
  if data.size != p.layout.physical.size then none else
  let q ← decodeFloat (Float.ofBits scale)
  if q < 0 then none else
  return (d,s,MomentRelease.ofProgram p data q)

/-- Statistics the table's public invariants determine: the row count of a
    table of fixed size. -/
def momentPublicFacts (d : MomentTableDomain) : List (MomentStatRequest × Rat) :=
  match d.rowCount with
  | some n => [([{sample := .rows, outer := .singleton, inner := .all, left := [], right := []}], (n : Rat))]
  | none => []

/-- A finite float as its exact decimal value: its rational value has a
power-of-two denominator `2^k`, written as `num·5^k` over `10^k`, so a host
parses back the same double. Nonfinite values are null. -/
def momentJsonFloat (x : Float) : Json :=
  match decodeFloat x with
  | some q =>
    let k := Nat.log2 q.den
    .num ⟨q.num * 5 ^ k, k⟩
  | none => .null

def momentJsonFloats (xs : Array Float) : Json := .arr (xs.map momentJsonFloat)

def momentJsonRatF (q : Rat) : Json := momentJsonFloat (momentDecodeRat q)

def momentStateJson (s : LinearFitState) : Json :=
  .mkObj [("rank",toJson s.rank),("intercept",momentJsonFloats s.intercept),
    ("coefficients",.arr (s.coefficients.map momentJsonFloats))]

def momentDiagnosticsJson (g : LinearFitDiagnostics) : Json :=
  .mkObj [("condition",(g.condition.map momentJsonFloat).getD .null),
    ("residual",(g.residual.map fun m => Json.arr (m.map fun r => .arr (r.map momentJsonRatF))).getD .null),
    ("r_squared",(g.rSquared.map fun xs => Json.arr (xs.map fun x => (x.map momentJsonRatF).getD .null)).getD .null),
    -- the residual correlation of the responses (rescor); null when a released
    -- residual sum of squares is not positive
    ("residual_correlation",(g.residual.bind fun m =>
      if (List.range m.size).any (fun i => (m[i]!)[i]! ≤ 0) then none else
      -- (under noise the released cross products need not be PSD)
      let r := m.mapIdx fun i row => row.mapIdx fun j x =>
        momentDecodeRat x / ((momentDecodeRat (m[i]!)[i]!) * momentDecodeRat ((m[j]!)[j]!)).sqrt
      if r.any (·.any fun v => !(v.abs ≤ 1)) then none else
      some (Json.arr (r.map fun row => .arr (row.map momentJsonFloat)))).getD .null)]

def momentCoefficientNames (σ : MomentFormulaSchema) (q : MomentEquationSpec) : List String :=
  let e := q.equation
  (if q.labels.isEmpty then e.terms.map (momentTermNameOf σ) else q.labels) ++
    e.endogenous.map fun c => momentTermNameOf σ [c]

/-- The classical sampling covariance of a least-squares state, in
    `momentStateVector` order: Σ_ab/(n − k) times (X′X)⁻¹, with Σ the residual
    cross products of the responses (the diagnostics' residual), n the mass
    and k the coefficients per response (the intercept included). For an
    equation without blocks, instruments, offset or penalty, with the
    response Gram, and without measurement error or `sigma`; `none` otherwise or when n ≤ k. -/
def momentSamplingCovariance? (e : MomentEquation) (Q : MomentReads) (st : LinearFitState) :
    Option (Array (Array Float)) := do
  if !e.blocks.isEmpty || !e.endogenous.isEmpty || e.offset.isSome || e.residualLag.isSome then none
  -- a corrected Gram (me()) or a weighted fit (sigma) is not the classical OLS
  if e.penalty != .none || !e.smoothing.isEmpty || !e.errors.isEmpty || !e.sigmaBy.isEmpty then none
  let g ← e.linearDiagnostics? Q st
  let R ← g.residual
  let n ← e.read? Q []
  let xs := e.features.toArray
  let k : Nat := xs.size
  if n ≤ k then none
  let rd : MomentModelTerm → MomentModelTerm → Option Rat := fun a b => e.read? Q (a ++ b)
  let XtX ← xs.mapM fun a => xs.mapM fun b => momentRd rd a b
  let P ← pinv? (XtX.map (·.map momentDecodeRat))
  let r := R.size
  let p := e.terms.length
  -- feature i of response a in the state vector: the intercept at a, term j at r + a·p + j
  let pos (a i : Nat) : Nat := if e.intercept then (if i == 0 then a else r + a * p + i - 1) else r + a * p + i
  let m := r + r * p
  let mut out := (Array.range m).map fun _ => Array.replicate m (0 : Float)
  for a in [0:r] do
    for b in [0:r] do
      let s := momentDecodeRat ((R[a]!)[b]! / (n - (k : Rat)))
      for i in [0:k] do
        for j in [0:k] do
          out := out.modify (pos a i) fun row => row.set! (pos b j) (s * (P[i]!)[j]!)
  return out

/-- A fit's outputs: named JSON fields, or why the equation has no state. -/
abbrev MomentFitFields := Except String (List (String × Json))

def momentJsonMatrix (m : FloatMatrix) : Json := .arr (m.map momentJsonFloats)

/-- The pooled mass, means and covariance of an equation's terms. -/
def momentEquationMoments? (e : MomentEquation) (Q : MomentReads) : Option MomentMoments :=
  momentMomentsOf? (fun a b => e.read? Q (a ++ b)) e.terms e.diagonal

def momentNeed {α : Type} (x : Option α) (m : String) : Except String α :=
  match x with
  | some a => .ok a
  | none => .error m

/-- The scaler, PCA, covariance, graphical lasso and factor analysis: functions
    of the terms' mass, means and covariance. -/
def momentFitVector (Q : MomentReads) (q : MomentEquationSpec) : MomentFitFields := do
  let e := q.equation
  let location := fun (m : MomentMoments) => ("location",momentJsonFloats m.mean)
  match q.estimator with
  | .scaler =>
    let s ← momentNeed (e.fitScaler? Q) "a statistic of the scaler is not in the release"
    return [("mean",momentJsonFloats s.mean),("variance",momentJsonFloats s.variance),
      ("scale",momentJsonFloats s.scale)]
  | .pca k => match e.fitPca? Q k with
    | some (.pca mean components variances) => return [("mean",momentJsonFloats mean),
        ("components",momentJsonMatrix components),("variances",momentJsonFloats variances)]
    | _ => throw "PCA failed or a statistic is not in the release"
  | .covariance shrinkage =>
    let msg := "a statistic of the covariance is not in the release"
    let m ← momentNeed (momentEquationMoments? e Q) msg
    let (c,prec) ← momentNeed (momentShrunkCovariance? m (momentDecodeRat shrinkage)) msg
    return [location m,("covariance",momentJsonMatrix c),("precision",momentJsonMatrix prec)]
  | .graphicalLasso alpha =>
    let msg := "the graphical lasso failed or a statistic is not in the release"
    let m ← momentNeed (momentEquationMoments? e Q) msg
    let (c,prec) ← momentNeed (momentGraphicalLasso? m.covariance (momentDecodeRat alpha)) msg
    return [location m,("covariance",momentJsonMatrix c),("precision",momentJsonMatrix prec)]
  | .factorAnalysis k =>
    let msg := "factor analysis failed or a statistic is not in the release"
    let m ← momentNeed (momentEquationMoments? e Q) msg
    let (W,psi) ← momentNeed (momentFactorAnalysis? m k) msg
    return [("mean",momentJsonFloats m.mean),("components",momentJsonMatrix W),
      ("noise_variance",momentJsonFloats psi)]
  | _ => throw "not a vector estimator"

/-- LDA, QDA, naive Bayes and nearest centroids: the terms' moments within
    each level of the estimator's factor, in level order (each listed level's
    reads, and the reference level's by difference, `levelRead?`). -/
def momentFitClasses (σ : MomentFormulaSchema) (Q : MomentReads) (q : MomentEquationSpec) : MomentFitFields := do
  let e := q.equation
  let classes : Option (List String × Array MomentMoments) := do
    let g ← q.estimator.factor?
    let cs ← e.levels.getLast?
    let all ← σ.full.lookup g
    let ms ← all.toArray.mapM fun c =>
      momentMomentsOf? (e.levelRead? Q cs (if cs.contains c then some c else none)) e.terms e.diagonal
    return (all.map fun c => (σ.labels.lookup c).getD s!"#{c}",ms)
  let empty := "a class has no rows in the release, or a statistic is not in the release"
  let (ls,cs) ← momentNeed classes empty
  let common := [("classes",toJson ls),("priors",momentJsonFloats (momentPriors cs)),
    ("means",momentJsonMatrix (cs.map (·.mean)))]
  match q.estimator with
  | .lda _ =>
    let (Sw,coef,intercept) ← momentNeed (momentLda? cs) empty
    return common ++ [("covariance",momentJsonMatrix Sw),("coefficients",momentJsonMatrix coef),
      ("intercept",momentJsonFloats intercept)]
  | .qda _ =>
    let v ← momentNeed (momentQdaCovariances? cs)
      "a class has fewer than two rows in the release, or a statistic is not in the release"
    return common ++ [("covariances",.arr (v.map momentJsonMatrix))]
  | .naiveBayes _ =>
    let m ← momentNeed (momentEquationMoments? e Q) empty
    return common ++ [("variances",momentJsonMatrix (momentNaiveBayes cs m 1e-9))]
  | .centroid _ => return common
  | _ => throw "not a class estimator"

/-- CCA, PLS, reduced rank and the multi-task elastic net: the blocks of the
    terms and the responses. -/
def momentFitOutputs (σ : MomentFormulaSchema) (Q : MomentReads) (q : MomentEquationSpec) : MomentFitFields := do
  let e := q.equation
  let ys : List MomentModelTerm := e.responses.map fun y => [⟨y,0⟩]
  let responses := ("responses",Json.arr (ys.toArray.map fun y => toJson (momentTermNameOf σ y)))
  let blocks := momentBlocksOf? (fun a b => e.read? Q (a ++ b)) e.terms ys
  let failed := "the fit failed or a statistic is not in the release"
  let linear (r : Option (FloatMatrix × Array Float)) : MomentFitFields := do
    let (coef,intercept) ← momentNeed r failed
    return [responses,("coefficients",momentJsonMatrix coef),("intercept",momentJsonFloats intercept)]
  match q.estimator with
  | .cca k =>
    let (xw,yw,corr) ← momentNeed (do momentCca? (← blocks) k) "CCA failed or a statistic is not in the release"
    return [responses,("x_weights",momentJsonMatrix xw),("y_weights",momentJsonMatrix yw),
      ("correlations",momentJsonFloats corr)]
  | .pls k => linear (do momentPls? (← blocks) k)
  | .reducedRank r => linear (do momentReducedRank? (← blocks) r)
  | .multiTask a r => linear (do momentMultiTask? (← blocks) (momentDecodeRat a) (momentDecodeRat r))
  | _ => throw "not an estimator of several outputs"

/-- A clipped equation's state in the raw terms' and raw responses' units. -/
def MomentEquationSpec.unclip (q : MomentEquationSpec) (st : LinearFitState) : LinearFitState :=
  let st := match q.clip with
    | some (c,_) => momentClipState c st
    | none => st
  match q.responseClip with
  | some (c,_,_) => momentResponseState c st
  | none => st

/-- A covariance of a state vector in the raw units (`unclip` is linear). -/
def MomentEquationSpec.unclipCov (q : MomentEquationSpec) (st : LinearFitState)
    (cov : Array (Array Float)) : Array (Array Float) :=
  let r := st.intercept.size
  let k := (st.coefficients[0]?.map (·.size)).getD 0
  let cov := match q.clip with
    | some (c,_) =>
      let J := momentClipJacobian c r k
      let JC := J.map fun row => (Array.range cov.size).map fun l =>
        (row.zip cov).foldl (fun t (a,crow) => t + a * crow[l]!) 0
      JC.map fun row => J.map fun jrow => (row.zip jrow).foldl (fun t (a,b) => t + a * b) 0
    | none => cov
  match q.responseClip with
  | some (c,_,_) =>
    let g := momentResponseScales c r k
    cov.mapIdx fun a row => row.mapIdx fun b x => g[a]! * g[b]! * x
  | none => cov

/-- Least squares, with blocks, instruments, penalties, levels and a mixed fit
    as the equation says. -/
def momentFitLinear (Q : MomentReads) (q : MomentEquationSpec) : MomentFitFields := do
  let e := q.equation
  let failed := "a statistic of the model is not in the release, or the fit failed"
  -- second moments of the responses scale by s_i·s_j under a response clip
  let rs (i : Nat) : Rat := (q.responseClip.bind (·.1.scale[i]?)).getD 1
  let unclipDiagnostics (g : LinearFitDiagnostics) : LinearFitDiagnostics :=
    { g with residual := g.residual.map fun m => m.mapIdx fun i row => row.mapIdx fun j x => rs i * rs j * x }
  let rs0 : Float := momentDecodeRat (rs 0)
  let levels := Json.arr ((e.fitLevels? Q).toArray.map fun keys =>
    Json.arr (keys.toArray.map fun s => match s with
      | some [st] => momentStateJson (q.unclip st)
      | _ => .null))
  if e.blocks.any (·.kind == .random) || e.residualLag.isSome then
    let m ← momentNeed (e.fitMixed? Q) failed
    let cov := match m.covariance with
      | some c => Json.mkObj [("rank",toJson c.rank),
          ("parameters",(c.parameters.map fun th => momentJsonFloats (th.map (rs0 * rs0 * ·))).getD .null),
          ("boundary",toJson c.boundary),("noise_ratio",(c.noiseRatio.map momentJsonFloat).getD .null),
          ("condition",(c.condition.map momentJsonFloat).getD .null)]
      | none => .null
    -- noise variances: the state's coordinates scale by g², the covariance
    -- parameters (second moments of the response) by s⁴
    let vars := if q.variances then (e.mixedVariances? Q).map (fun v =>
        let st : LinearFitState := m.fixed
        let n := st.intercept.size + st.coefficients.foldl (fun t a => t + a.size) 0
        let g := match q.responseClip with
          | some (c,_,_) => momentResponseScales c st.intercept.size
              ((st.coefficients[0]?.map (fun a : Array Float => a.size)).getD 0)
          | none => Array.replicate n 1
        momentJsonFloats (v.mapIdx fun i x => if i < n then g[i]! * g[i]! * x else rs0 * rs0 * rs0 * rs0 * x)) |>.getD .null
      else .null
    return [("state",momentStateJson (q.unclip m.fixed)),("status",toJson m.status),("covariance",cov),
      ("diagnostics",momentDiagnosticsJson (unclipDiagnostics m.diagnostics)),("variances",vars),("levels",levels)]
  else
    let sigmaFit := if q.sigmaLevels.isEmpty then none else e.fitSigma? Q
    let states ← momentNeed (if q.sigmaLevels.isEmpty then e.fitLinear? Q else sigmaFit.map fun (st,_) => [st]) failed
    let raw := if q.variances then e.coefficientCovariance? Q else none
    let cov := raw.bind fun c => states.head?.map fun st => q.unclipCov st c
    let vars := cov.map (fun c => momentJsonFloats (c.mapIdx fun i r => r[i]!)) |>.getD .null
    let noise := cov.map momentJsonMatrix |>.getD .null
    -- classical standard errors: sampling plus noise, in raw units
    let sampling : Option (Array (Array Float)) := do
      if !q.standardErrors then none
      let [st] := states | none
      momentSamplingCovariance? e Q st
    let total := do
      let st ← states.head?
      let s ← sampling
      let c ← raw
      some (q.unclipCov st (matAdd s c), q.unclipCov st s)
    let errors := total.map (fun (t,_) => momentJsonFloats (t.mapIdx fun i r => (max r[i]! 0).sqrt)) |>.getD .null
    let samplingJson := total.map (fun (_,s) => momentJsonMatrix s) |>.getD .null
    let diagnostics := match states with
      | [st] => (e.linearDiagnostics? Q st).map (momentDiagnosticsJson ∘ unclipDiagnostics) |>.getD .null
      | _ => .null
    -- under a prior: the conjugate posterior covariance plus the release's noise
    let posterior : Json := match e.penalty, e.priorPosterior? Q, states with
      | .prior .., some (s2,P), [st] =>
        match raw.orElse fun _ => e.coefficientCovariance? Q with
        | some noise =>
          let total := q.unclipCov st (matAdd P noise)
          Json.mkObj [("sigma",momentJsonFloat (rs0 * (momentDecodeRat s2).sqrt)),
            ("covariance",momentJsonMatrix total),
            ("sd",momentJsonFloats (total.mapIdx fun i r => (max r[i]! 0).sqrt))]
        | none => .null
      | _, _, _ => .null
    -- sigma ~ g: the residual sd of each level, in the response's units
    let sigma : Json := if q.sigmaLevels.isEmpty then .null else
      match sigmaFit with
      | some (_,s2) => Json.mkObj ((q.sigmaLevels.zip s2).map fun (n,v) => (n,momentJsonFloat (rs0 * (momentDecodeRat v).sqrt)))
      | none => .null
    return [("sigma",sigma),("states",.arr (states.toArray.map (momentStateJson ∘ q.unclip))),("variances",vars),
      ("noise_covariance",noise),("levels",levels),("diagnostics",diagnostics),
      ("standard_errors",errors),("sampling_covariance",samplingJson),("posterior",posterior)]

/-- One equation's JSON: its name and coefficient names with the estimator's
    outputs, or its name and an error. -/
def momentFitEquation (σ : MomentFormulaSchema) (Q : MomentReads) (q : MomentEquationSpec) : Json :=
  let fields : MomentFitFields := match q.estimator with
    | .linear => momentFitLinear Q q
    | .scaler | .pca _ | .covariance _ | .graphicalLasso _ | .factorAnalysis _ => momentFitVector Q q
    | .lda _ | .qda _ | .naiveBayes _ | .centroid _ => momentFitClasses σ Q q
    | .cca _ | .pls _ | .reducedRank _ | .multiTask _ _ => momentFitOutputs σ Q q
  match fields with
  | .ok fs => .mkObj ([("name",toJson q.name),
      ("terms",Json.arr ((momentCoefficientNames σ q).toArray.map toJson))] ++ fs)
  | .error m => .mkObj [("name",toJson q.name),("error",toJson m)]

end OpenDP.Dynamic
