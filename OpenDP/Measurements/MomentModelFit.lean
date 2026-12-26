module

public import OpenDP.Transformations.MomentFloat
public import OpenDP.Measurements.LinearFit
public import OpenDP.Measurements.MixedCovariance
public import OpenDP.Measurements.MomentModel
public import OpenDP.Transformations.MomentReader
public import Std.Data.HashMap

@[expose] public section

/-!
# Fitting moment models

MOMENT_MODEL_DESIGN.md, "Solve is a pipeline of stages", stage 5 step 2:
read, center, absorb, project instruments, estimate variance components,
penalized solve, report.

Every statistic is read by term from the release (`MomentRelease.read?`):
there is no index layout. An equation's reads become a `FitSummary`, and
the solvers of `LinearFit` fit it; the scaler and PCA read the features'
summary.
-/

namespace OpenDP

set_option warningAsError true

/-! ## Penalties -/

/-- The coordinate-descent penalties: the overall α, the l1 ratio and
    optional factors per coefficient. -/
def MomentPenalty.sparse? : MomentPenalty → Option (Rat × Rat × Option (List Rat))
  | .lasso a => some (a,1,Option.none)
  | .elasticNet a r => some (a,r,Option.none)
  | .adaptive a fs => some (a,1,some fs)
  | _ => Option.none

/-! ## Reads -/

/-- What the fits read: per request, its value and its weights on the
    release's columns, and each column's noise scale. `table` holds the
    reads made ahead (normally the model's requests); `fallback` answers the
    rest. -/
structure MomentReads where
  table : Std.HashMap MomentStatRequest (Rat × List (Nat × Rat)) := {}
  fallback : MomentStatRequest → Option (Rat × List (Nat × Rat))
  scales : Array Rat

def MomentReads.read? (Q : MomentReads) (r : MomentStatRequest) : Option (Rat × List (Nat × Rat)) :=
  match Q.table.get? r with
  | some x => some x
  | none => Q.fallback r

/-- The reads of a release, the given requests read ahead. -/
def MomentRelease.reads (R : MomentRelease) (S : MomentSearch) (ahead : List MomentStatRequest := []) :
    MomentReads :=
  let one (r : MomentStatRequest) := (R.read? S r).map fun x => (x.value,x.weights)
  { table := ahead.foldl (fun t r => match one r with | some x => t.insert r x | none => t) {}
    fallback := one, scales := R.columns.map (·.scale) }

/-- The same reads with public statistics answered exactly, with no noise
    (such as the row count of a table of fixed size). -/
def MomentReads.withPublic (Q : MomentReads) (facts : List (MomentStatRequest × Rat)) : MomentReads :=
  { Q with table := facts.foldl (fun t (r,v) => t.insert r (v,[])) Q.table
           fallback := fun r => match facts.lookup r with
             | some v => some (v,[])
             | none => Q.fallback r }

/-- The same reads with column `i`'s value moved by `δ i`. -/
def MomentReads.shift (Q : MomentReads) (δ : Nat → Rat) : MomentReads :=
  let move (x : Rat × List (Nat × Rat)) := (x.1 + (x.2.map fun (i,w) => w * δ i).sum,x.2)
  { table := Q.table.map fun _ x => move x, fallback := fun r => (Q.fallback r).map move
    scales := Q.scales }

/-- The noise covariance of the outputs of `fit`, to first order: per column
    used by the reads made ahead, the central difference of the fit over one
    noise standard deviation of that column; the sum of their outer products. A contrast `c`
    of the outputs has noise variance `cᵀ Σ c`. -/
def momentNoiseCovariance? (Q : MomentReads) (fit : MomentReads → Option (Array Float)) :
    Option (Array (Array Float)) := do
  let base ← fit Q
  let cols := (Q.table.toList.flatMap fun (_,_,ws) => ws.map (·.1)).dedup
  let parts ← cols.mapM fun i => do
    let s := Q.scales[i]?.getD 0
    if s == 0 then return Array.replicate base.size (0 : Float) else
    let up ← fit (Q.shift fun j => if j == i then s else 0)
    let down ← fit (Q.shift fun j => if j == i then -s else 0)
    return up.zipWith (fun u d => (u - d)/2) down
  return (Array.range base.size).map fun k => (Array.range base.size).map fun l =>
    parts.foldl (fun t d => t + d[k]! * d[l]!) 0

/-- The features' summary: count, sums and squares, and unless `diagonal`
    their Gram, every entry read by `rd`. -/
def momentFeatureSummary? (rd : MomentModelTerm → MomentModelTerm → Option Rat) (xs : List MomentModelTerm)
    (diagonal : Bool := false) : Option FitSummary := do
  let xs := xs.toArray
  let gram ← if diagonal then some none else some (some (← xs.mapM fun a => xs.mapM fun b => rd a b))
  return { mass := ← rd [] [], featureSums := ← xs.mapM (rd []), featureSquares := ← xs.mapM fun a => rd a a
           featureGram := gram }

/-- The states of the vector estimators. -/
inductive MomentFitState
  | scaler (state : MomentScalerState)
  | pca (mean : Array Float) (components : Array (Array Float)) (variances : Array Float)

/-- The top `k` principal components of the features: the mean, the
    directions and their variances, over the mass floored at one. -/
def FitSummary.pca? (s : FitSummary) (k : Nat) : Option MomentFitState := do
  let m := max 1 (← s.mass)
  let sums ← s.featureSums
  let q ← s.featureGram
  let scatter := linearCenteredGram (q.mapIdx fun i row => row.mapIdx fun j qij => (qij+(q[j]!)[i]!)/2) sums m
  let spectrum ← symmetricSpectrum? scatter
  let chosen := spectrum.extract 0 k
  let mean ← (sums.map (· / m)).mapM ratToFloat?
  let variances ← chosen.mapM (fun pair => ratToFloat? (max 0 pair.value / max 1 (m-1)))
  return .pca mean (chosen.map Eigenpair.direction) variances

/-- The result of a random-effects fit. -/
structure MixedFitResult where
  fixed : LinearFitState
  status : Nat
  covariance : Option MixedCovarianceResult
  invalidMass : Bool
  fixedRank : Bool
  diagnostics : LinearFitDiagnostics

/-- **Report: noise-aware variances.** The noise variance of each output of
    `fit`, to first order: per column used by the reads made ahead, the
    central difference of the fit over one noise standard deviation of that
    column, squared and summed (the diagonal of `momentNoiseCovariance?`).
    Exact for outputs linear in the statistics. Noise of columns read only
    through `fallback` is not counted. -/
def momentNoiseVariances? (Q : MomentReads) (fit : MomentReads → Option (Array Float)) : Option (Array Float) :=
  (momentNoiseCovariance? Q fit).map fun c => c.mapIdx fun k row => row[k]!

namespace MomentEquation

variable (e : MomentEquation)

/-- Read one pooled moment of the equation (weight included), of the latent
    columns when some are measured with error; with `level`, within that
    key (its indicator first, as `levelGram` and `sigmaGram` request it). -/
def readAt? (Q : MomentReads) (level : Option Nat) (m : MomentModelTerm) : Option Rat :=
  let key : MomentModelTerm := level.toList.map (⟨·,0⟩)
  momentLatent? e.errors (fun m => (Q.read? [e.pooled (key ++ m)]).map (·.1)) (m.length + 1) m

def read? (Q : MomentReads) (m : MomentModelTerm) : Option Rat := e.readAt? Q none m

/-- The summary of a design with these features and outcomes, every entry
    read by `rd` (normally `e.read? Q`). Mass and sums only with an intercept; products of
    two outcomes only when `outcomeGram`. `rd a b` is the product of two
    endpoints. -/
def summary? (rd : MomentModelTerm → MomentModelTerm → Option Rat) (features outcomes : List MomentModelTerm)
    (outcomeGram : Bool) : Option FitSummary := do
  let xs := features.toArray
  let ys := outcomes.toArray
  let gram ← xs.mapM fun a => xs.mapM fun b => rd a b
  let cross ← ys.mapM fun y => xs.mapM fun a => rd a y
  let centered : Option (Rat × Array Rat × Array Rat) ← if e.intercept then
      some (some (← rd [] [], ← xs.mapM (rd []), ← ys.mapM (rd []))) else some none
  let outer ← if outcomeGram then some (some (← ys.mapM fun y => ys.mapM fun z => rd y z)) else some none
  return { mass := centered.map (·.1), featureSums := centered.map (·.2.1)
           responseSums := centered.map (·.2.2), featureGram := some gram
           featureResponse := some cross, responseGram := outer }

/-- The shape of a design with these coefficient terms. -/
def shape (terms : List MomentModelTerm) : LinearFitShape :=
  ⟨terms.length,e.responses.length,e.intercept,e.weight.isSome⟩

/-- With `standardize`, the penalty is on the standardized coefficients
    sⱼβⱼ, in raw units: per coefficient sⱼ² (the term's variance from the
    release, 1 where it is 0 and for endogenous columns) and sⱼ (its binary64
    square root). None without `standardize`. -/
def standardScales? (rd : MomentModelTerm → MomentModelTerm → Option Rat) :
    Option (Option (Array Rat × Array Rat)) := do
  if !e.standardize then return none
  let n ← rd [] []
  if n ≤ 0 then none
  let v ← e.terms.toArray.mapM fun a => do
    let μ := (← rd [] a) / n
    let v := max 0 ((← rd a a) / n - μ^2)
    return if v == 0 then 1 else v
  let v := v ++ Array.replicate e.endogenous.length 1
  return some (v,← v.mapM fun q => do decodeFloat (← ratToFloat? q).sqrt)

/-- A prior on the standardized coefficients sⱼβⱼ is a prior on βⱼ with its
    means and sds divided by sⱼ. -/
def standardPrior? (rd : MomentModelTerm → MomentModelTerm → Option Rat) (mean sd : List Rat) :
    Option (List Rat × List Rat) := do
  let some (_,sc) ← e.standardScales? rd | return (mean,sd)
  let (m,d) ← momentPriorArrays? mean sd sc.size
  return ((m.mapIdx fun i x => x / sc[i]!).toList,(d.mapIdx fun i x => x / sc[i]!).toList)

/-- **Least squares, penalties, weight, offset, instruments.** One state per
    response; none when a statistic it needs cannot be read or the solve
    fails. Stages in order: the response less the offset; with instruments,
    their projection (`ivFit?` when there is no penalty); then the
    penalized solve on the resulting system. `pooled` reads the pooled
    moments the `standardize` scales come from (default `rd`). -/
def fitLinearWith? (rd : MomentModelTerm → MomentModelTerm → Option Rat)
    (mass : Option (Option Rat) := none) (exactMass : Bool := false)
    (pooled : Option (MomentModelTerm → MomentModelTerm → Option Rat) := none) : Option (List LinearFitState) := do
  let single (c : Nat) : MomentModelTerm := [⟨c,0⟩]
  let s ← if e.endogenous.isEmpty then do
      let s ← e.summary? rd e.terms e.outcomes e.responseGram
      if e.offset.isSome then s.subtractOffset? else some s
    else do
      let [y] := e.responses | none
      -- the response less the offset, read linearly
      let rdy (a b : MomentModelTerm) : Option Rat :=
        let off (m : MomentModelTerm) : Option Rat := match e.offset with
          | some o => do return (← rd m (single y)) - (← rd m (single o))
          | none => rd m (single y)
        if b == single y then off a else if a == single y then off b else rd a b
      let one (f : MomentFactor) : MomentModelTerm := [f]
      let reduced ← e.summary? rdy (e.terms ++ e.instruments.map one) (e.endogenous.map one ++ [single y]) false
      if e.penalty == .none && e.smoothing.isEmpty then
        return [← ivFit? reduced e.intercept e.terms.length e.endogenous.length]
      ivProject? reduced e.intercept e.terms.length e.endogenous.length
  -- No rows (or a nonpositive weighted mass) leave nothing to fit.
  if let some m := s.mass then if m ≤ 0 then none
  -- Corrected for measurement error, the design's (centered) Gram is a latent
  -- moment matrix: it must be PSD, or the error's sd exceeds the data's spread.
  if !e.errors.isEmpty then
    let G ← s.featureGram
    let C := match s.mass, s.featureSums with
      | some n, some u => G.mapIdx fun i row => row.mapIdx fun j g => g - u[i]! * u[j]! / n
      | _, _ => G
    if !exactPsd C.size C then none
  let coefTerms := e.terms ++ e.endogenous.map (fun f => [f])
  let k := coefTerms.length
  let (variance,scale) ← match ← e.standardScales? (pooled.getD rd) with
    | some (v,c) => pure (some v,some c)
    | none => pure (none,none)
  let s2 (i : Nat) : Rat := (variance.bind (·[i]?)).getD 1
  let sc (i : Nat) : Rat := (scale.bind (·[i]?)).getD 1
  let diag (d : Nat → Rat) : Array (Array Rat) :=
    (Array.range k).map fun i => (Array.range k).map fun j => if i == j then d i else 0
  let smoothing (i j : Nat) : Rat := ((e.smoothing[i]?).bind (·[j]?)).getD 0
  let quadWith (d : Nat → Rat) : Option (Array (Array Rat)) :=
    if e.smoothing.isEmpty && variance.isNone then none else
    some ((diag d).mapIdx fun i row => row.mapIdx fun j q => q + smoothing i j)
  let quad := if e.smoothing.isEmpty then none else quadWith fun _ => 0
  if let some (alpha,ratio,factors) := e.penalty.sparse? then
    let m ← mass.getD (rd [] [])
    if variance.isNone then
      return [← fitElasticNet? s e.intercept m alpha ratio factors quad]
    -- l1 weights αρ·fⱼ·sⱼ; the l2 part α(1−ρ)sⱼ² joins the quadratic penalty
    let fs := (factors.getD (List.replicate k 1)).toArray.mapIdx fun i f => f * sc i
    return [← fitElasticNet? s e.intercept m (alpha*ratio) 1 (some fs.toList)
      (quadWith fun i => m * alpha * (1-ratio) * s2 i)]
  let l := e.shape coefTerms
  if let .prior mean sd sigma := e.penalty then
    let [_] := e.responses | none
    let (mean,sd) ← e.standardPrior? (pooled.getD rd) mean sd
    return [(← momentPriorFit? l s mean sd sigma exactMass quad).1]
  let penalty : MomentPenalty := match e.penalty, variance with
    | .ridge a, some _ => .matrix ((diag fun i => a * s2 i).toList.map Array.toList)
    | .matrix m, some _ => .matrix ((m.zipIdx).map fun (row,i) => (row.zipIdx).map fun (q,j) => q * sc i * sc j)
    | p, _ => p
  let add (M : Array (Array Rat)) : Array (Array Rat) := match quad with
    | some S => M.mapIdx fun i row => row.mapIdx fun j v => v + ((S[i]?).bind (·[j]?)).getD 0
    | none => M
  let ident (a : Rat) := (Array.range k).map fun i => (Array.range k).map fun j => if i == j then a else 0
  let (ridge,matrix) := match penalty, quad with
    | .ridge a, none => (a,none)
    | .ridge a, some _ => (0,some (add (ident a)))
    | .matrix m, _ => (0,some (add (m.toArray.map List.toArray)))
    | _, some S => (0,some S)
    | _, none => (0,none)
  -- A penalty matrix is one PSD row and column per coefficient.
  if let some M := matrix then if !exactPsd coefTerms.length M then none
  return [← l.fit? s ridge matrix exactMass]

/-- **Absorb.** The product of two endpoints after removing each absorbed
    block's per-key means: the pooled product less the per-key normalized
    products. With one block this is the within estimator's Gram; the
    intercept's row and column are zero. With k blocks each block's between
    part is removed and the grand mean, which every block removes, is added
    back k − 1 times: the within Gram when the blocks' projections are
    orthogonal after the grand mean (balanced crossed blocks). -/
def within? (Q : MomentReads) (a b : MomentModelTerm) : Option Rat := do
  let pooled ← e.read? Q (a ++ b)
  let absorbed := e.blocks.filter (·.kind == .absorbed)
  let between ← absorbed.mapM fun k => (Q.read? (e.absorbed k.keys a b)).map (·.1)
  let grand ← if absorbed.length > 1 then (Q.read? (e.absorbed [] a b)).map (·.1) else some 0
  return pooled - between.sum + (absorbed.length - 1 : Rat) * grand

/-- **Between.** The per-key normalized products of a between block: the
    Gram of the group means, each group weighted by its mass. Its intercept
    entries are the pooled mass and sums. With several between blocks the
    first is used. -/
def between? (Q : MomentReads) (keys : List Nat) (a b : MomentModelTerm) : Option Rat :=
  (Q.read? (e.absorbed keys a b)).map (·.1)

/-- The fixed effects' product of two endpoints: between, absorbed or pooled. -/
def fixed? (Q : MomentReads) : MomentModelTerm → MomentModelTerm → Option Rat :=
  match e.blocks.find? (·.kind == .between) with
  | some b => e.between? Q b.keys
  | none => e.within? Q

/-- The equation the penalized solve sees: without an intercept when a
    block absorbs it. -/
def solved : MomentEquation :=
  if e.blocks.any (·.kind == .absorbed) then {e with intercept := false} else e

/-- **sigma ~ g.** One residual variance per level of the factor and the
    feasible GLS coefficients: from equal weights, solve the equation's fit
    (its penalties included) on the level moments weighted by 1/σ_k², then
    set σ_k² = RSS_k / n_k (the maximum-likelihood variance of level k);
    repeat until the variances settle. The weights are rounded to binary64,
    so the moments stay small. Penalties see the weights normalized to
    Σ n_k w_k = n, so the weighted residual sum is in the response's squared
    units (equal variances give the unweighted fit); a prior sees the weights
    1/σ_k² with σ = 1, the conjugate posterior given the level variances.
    None with several responses, when a level's released mass or residual
    sum is not positive, or when the variances do not settle in 100 rounds. -/
def fitSigma? (Q : MomentReads) : Option (LinearFitState × List Rat) := do
  let prior := match e.penalty with | .prior .. => true | _ => false
  let f := match e.solved.penalty with
    | .prior m sd _ => { e.solved with penalty := .prior m sd (some 1) }
    | _ => e.solved
  let [y] := f.responses | none
  let at_ (c : Nat) := e.readAt? Q (some c)
  let level (k : Option Nat) (a b : MomentModelTerm) : Option Rat :=
    match k with
    | some c => at_ c (a ++ b)
    | none => do return (← e.read? Q (a ++ b)) - (← e.sigmaBy.mapM fun c => at_ c (a ++ b)).sum
  let keys : List (Option Nat) := e.sigmaBy.map some ++ [none]
  let coefEnds : List MomentModelTerm := (if f.intercept then [[]] else []) ++ f.terms ++ f.endogenous.map ([·])
  let yEnds : List (MomentModelTerm × Rat) := [([⟨y,0⟩],1)] ++ f.offset.toList.map fun o => ([⟨o,0⟩],-1)
  let rss (k : Option Nat) (st : LinearFitState) : Option Rat := do
    let a ← decodeFloat (st.intercept[0]?.getD 0)
    let bs ← ((st.coefficients[0]?).getD #[]).toList.mapM decodeFloat
    let θ := (if f.intercept then [a] else []) ++ bs
    let v : List (MomentModelTerm × Rat) := yEnds ++ (coefEnds.zip θ).map fun (m,t) => (m,-t)
    let mut s : Rat := 0
    for (u,cu) in v do
      for (w,cw) in v do
        s := s + cu * cw * (← level k u w)
    return s
  let n ← e.read? Q []
  let masses ← keys.mapM fun k => level k [] []
  let mut w : List Rat := keys.map fun _ => 1
  let mut prev : Option (List Rat) := none
  for _ in [0:100] do
    let ws := w
    let rd (a b : MomentModelTerm) : Option Rat := do
      return ((← keys.mapM fun k => level k a b).zip ws).foldl (fun t (x,c) => t + c * x) 0
    let [st] ← f.fitLinearWith? rd (some (rd [] [])) (pooled := some fun a b => e.read? Q (a ++ b)) | none
    let s2 ← keys.mapM fun k => do
      let n ← level k [] []
      let r ← rss k st
      if n ≤ 0 || r ≤ 0 then none
      decodeFloat (momentDecodeRat (r / n))
    if let some p := prev then
      if (p.zip s2).all fun (a,b) => |a - b| ≤ b / 10 ^ 13 then return (st,s2)
    prev := some s2
    let inv := s2.map (1 / ·)
    let total := ((masses.zip inv).map fun (m,v) => m * v).sum
    w := if prior || total ≤ 0 then inv else
      inv.map fun v => (decodeFloat (momentDecodeRat (v * n / total))).getD v
  none

def fitLinear? (Q : MomentReads) : Option (List LinearFitState) :=
  if e.sigmaBy.isEmpty then e.solved.fitLinearWith? (e.fixed? Q) (some (e.read? Q [])) (pooled := some fun a b => e.read? Q (a ++ b))
  else (e.fitSigma? Q).map fun (st,_) => [st]

/-- Diagnostics of a least-squares state without instruments or offset: the
    condition number, and the residual cross products and R² when the
    release has the response Gram (`responseGram`). -/
def linearDiagnostics? (Q : MomentReads) (state : LinearFitState) : Option LinearFitDiagnostics := do
  let f := e.solved
  if !f.endogenous.isEmpty || f.offset.isSome then none
  let s ← f.summary? (e.fixed? Q) f.terms f.outcomes f.responseGram
  return (f.shape f.terms).diagnostics s state (exactMass := true)

/-- The summary of the terms, for the vector estimators (only the squares
    when `diagonal`). -/
def features? (Q : MomentReads) : Option FitSummary :=
  momentFeatureSummary? (fun a b => e.read? Q (a ++ b)) e.terms e.diagonal

def fitScaler? (Q : MomentReads) : Option MomentScalerState := do
  (← e.features? Q).scaler?

def fitPca? (Q : MomentReads) (k : Nat) : Option MomentFitState := do
  (← e.features? Q).pca? k

/-! ## Variance components -/

/-- The residual's coefficients on the endpoints, by position: −a on the
    intercept, −b on each term and endogenous column, 0 on the instruments,
    1 on the response and −1 on the offset. -/
def residualCoefficients? (fit : LinearFitState) : Option (Array Rat) := do
  let a ← decodeFloat ((fit.intercept[0]?).getD 0)
  let b ← (← fit.coefficients[0]?).mapM decodeFloat
  let k := e.terms.length
  let terms := b.extract 0 k
  let endogenous := if e.endogenous.isEmpty then #[] else b.extract k b.size
  return (if e.intercept then #[-a] else #[]) ++ terms.map Neg.neg ++
    (e.instruments.map fun _ => (0 : Rat)).toArray ++ endogenous.map Neg.neg ++ #[1] ++
    (if e.offset.isSome then #[-1] else #[])

/-- **Random blocks and the lag-one residual.** `rd` reads the fixed effects'
    products (as `fitLinear?` does: pooled, absorbed or between), `t c i j`
    component `c`'s product with endpoints `i ≤ j`, `d a b` the product of
    components `a` and `b`; `noise` gives each D entry's read weights in
    row-major order, already multiplied by their columns' noise scales.

    The fixed effects are fitted exactly as by `fitLinear?` (offset,
    instruments, penalty and absorbed blocks included). The variance stages
    are those of the stage 3 mixed layout fit, unchanged: the residual quadratic
    form of each component, then `fitMixedCovariance?`. One random intercept
    without a lag uses the exact two-column solve, on any grouping key. -/
def fitMixedWith? (rd : MomentModelTerm → MomentModelTerm → Option Rat)
    (t : Nat → Nat → Nat → Option Rat) (d : Nat → Nat → Option Rat)
    (noise : Option (Array (List (Nat × Rat)))) (mass : Option (Option Rat) := none)
    (pooled : Option (MomentModelTerm → MomentModelTerm → Option Rat) := none) : Option MixedFitResult := do
  let [_] := e.responses | none
  let cs := e.components.toArray
  let q := cs.size
  let n := e.endpoints.length
  let comps := Array.range q
  let tv ← comps.mapM fun a => (Array.range n).mapM fun i => (Array.range n).mapM fun j => t a (min i j) (max i j)
  let dm ← comps.mapM fun a => comps.mapM fun b => d a b
  let f := e.solved
  let [fit] ← f.fitLinearWith? rd mass (exactMass := true) (pooled := pooled) | none
  let coefTerms := f.terms ++ f.endogenous.map (fun c => [c])
  let summary ← f.summary? rd coefTerms f.outcomes true
  let summary ← if f.offset.isSome then summary.subtractOffset? else some summary
  let l := f.shape coefTerms
  let c ← e.residualCoefficients? fit
  if c.size != n then none else
  let r := comps.map fun a => (List.range n).foldl (fun s i => (List.range n).foldl (fun s j =>
    if j < i then s else
    let term := c[i]! * ((tv[a]!)[i]!)[j]! * c[j]!
    s + if i != j then 2*term else term) s) 0
  let random := e.blocks.filter (·.kind == .random)
  let sizes := random.map (·.terms.length)
  let lag := e.residualLag.isSome
  let invalidMass := summary.hasNonpositiveMass
  let sparse := e.penalty.sparse?.isSome
  let fixedRank := !sparse && fit.rank != coefTerms.length
  let report := if (sizes.isEmpty && !lag) || fixedRank || invalidMass then none else
    fitMixedCovariance? sizes lag dm r (noise := noise.map ((1 : Rat),·))
  let interceptOnly := !lag && random.map (·.terms) == [[[]]]
  let counts := PersonInterceptCounts.bind? (dm[0]!)[0]! ((dm[0]!)[1]?.getD 0)
  let report := report.map fun a =>
    if !interceptOnly then a else
    match counts with
    | none => { a with parameters := none }
    | some counts =>
      if a.rank == q && !a.noiseRatio.any (· ≥ 1) then
        let fit := counts.solve r[0]! r[1]!
        { a with parameters := fit.round?.map fun (u,v) => #[u,v], boundary := fit.boundary }
      else a
  let status := if invalidMass then 7 else if fixedRank then 0 else
    if interceptOnly && counts.isNone then 6 else
    if let some a := report then if a.rank != q then 1 else
      if a.noiseRatio.any (· ≥ 1) then 5 else
      if a.parameters.isNone then 2 else if a.boundary then 3 else 4 else 2
  return ⟨fit,status,report,invalidMass,fixedRank,l.diagnostics summary fit (exactMass := true)⟩

/-- Read a request; the empty request is 0 with no weights. -/
def readTerms? (Q : MomentReads) (r : MomentStatRequest) : Option (Rat × List (Nat × Rat)) :=
  if r.isEmpty then some (0,[]) else Q.read? r

def fitMixed? (Q : MomentReads) : Option MixedFitResult := do
  let cs := e.components.toArray
  let E := e.endpoints.toArray
  let ds ← cs.mapM fun a => cs.mapM fun b => readTerms? Q (e.dRequest a b)
  let rows := ds.flatten.map fun (_,ws) => ws.map fun (i,w) => (i,w * (Q.scales[i]?.getD 0))
  e.fitMixedWith? (e.fixed? Q) (fun a i j => do (← readTerms? Q (e.tRequest (← cs[a]?) (← E[i]?) (← E[j]?))).1)
    (fun a b => do (← (← ds[a]?)[b]?).1) (some rows) (some (e.read? Q [])) (some fun a b => e.read? Q (a ++ b))

/-! ## Levels -/

/-- The product of two endpoints within a level key: the key's indicator
    read, or for the reference key (`none`) the pooled read less every listed
    key's (`level_reference`). -/
def levelRead? (Q : MomentReads) (cs : List Nat) (key : Option Nat)
    (a b : MomentModelTerm) : Option Rat := do
  let f := e.atLevel cs
  let within (c : Nat) := f.readAt? Q (some c)
  match key with
  | some c => within c (a ++ b)
  | none => do
    let pooled ← f.read? Q (a ++ b)
    let parts ← cs.mapM fun c => within c (a ++ b)
    return pooled - parts.sum

/-- **Hierarchical estimates.** Per level, the fit of the level equation
    (`atLevel`) within each listed key, then within the reference key. -/
def fitLevels? (Q : MomentReads) : List (List (Option (List LinearFitState))) :=
  e.levels.map fun cs => (cs.map some ++ [none]).map fun k =>
    (e.atLevel cs).fitLinearWith? (e.levelRead? Q cs k) (some (e.levelRead? Q cs k [] []))

/-! ## Noise-aware variances -/

/-- A state's intercept then coefficients, response by response. -/
def momentStateVector (s : LinearFitState) : Array Float :=
  s.intercept ++ s.coefficients.flatten

/-- The noise variance of the fixed-effect state (`fitLinear?`), in the
    order of `momentStateVector`. -/
def coefficientVariances? (Q : MomentReads) : Option (Array Float) :=
  momentNoiseVariances? Q fun Q => (e.fitLinear? Q).map fun ss => (ss.map momentStateVector).toArray.flatten

/-- The noise covariance of a least-squares state, in `momentStateVector` order. -/
def coefficientCovariance? (Q : MomentReads) : Option (Array (Array Float)) :=
  momentNoiseCovariance? Q fun Q => (e.fitLinear? Q).map fun ss => (ss.map momentStateVector).toArray.flatten

/-- Under a prior, the residual variance it used and the conjugate posterior
    covariance σ²(X̃′X̃ + diag(0, M + S))⁻¹ of the state (intercept first), with S
    the smoothing penalty and
    X̃ the design with the intercept column. The noise of the release is not
    in it: `coefficientCovariance?` adds it. None with instruments. -/
def priorPosterior? (Q : MomentReads) : Option (Rat × Array (Array Float)) := do
  let .prior mean sd sigma := e.penalty | none
  let f := e.solved
  if !f.endogenous.isEmpty || f.responses.length != 1 || !f.errors.isEmpty || !f.sigmaBy.isEmpty then none
  let s ← f.summary? (e.fixed? Q) f.terms f.outcomes f.responseGram
  let s ← if f.offset.isSome then s.subtractOffset? else some s
  let l := f.shape f.terms
  let k := f.terms.length
  let S (i j : Nat) : Rat := ((f.smoothing[i]?).bind (·[j]?)).getD 0
  let quad := if f.smoothing.isEmpty then none else
    some ((Array.range k).map fun i => (Array.range k).map fun j => S i j)
  let (mean,sd) ← f.standardPrior? (fun a b => e.read? Q (a ++ b)) mean sd
  let (_,s2) ← momentPriorFit? l s mean sd sigma false quad
  let (_,sds) ← momentPriorArrays? mean sd k
  let G0 ← s.featureGram
  let G := G0.mapIdx fun i row => row.mapIdx fun j g => g + S i j
  let G := (Array.range k).map fun i => (G[i]!).mapIdx fun j g => if i == j then g + s2 / sds[i]! ^ 2 else g
  let A := if f.intercept then interceptGram (s.mass.getD 0) (s.featureSums.getD (Array.replicate k 0)) G else G
  let P ← pinv? (A.map (·.map momentDecodeRat))
  let v := momentDecodeRat s2
  return (s2,P.map (·.map (v * ·)))

/-- The noise variance of a random-effects fit: the fixed-effect state, then
    the covariance parameters. -/
def mixedVariances? (Q : MomentReads) : Option (Array Float) :=
  momentNoiseVariances? Q fun Q => do
    let m ← e.fitMixed? Q
    let θ ← (m.covariance.bind (·.parameters))
    return momentStateVector m.fixed ++ θ

end MomentEquation

end OpenDP
