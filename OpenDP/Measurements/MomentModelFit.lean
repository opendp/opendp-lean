module

public import OpenDP.Measurements.MomentModel
public import OpenDP.Measurements.MomentFit
public import OpenDP.Measurements.IVFit
public import OpenDP.Measurements.FitDiagnostics
public import OpenDP.Transformations.MomentReader

@[expose] public section

/-!
# Fitting equations from a release

MOMENT_MODEL_DESIGN.md, "Solve is a pipeline of stages", stage 5 step 2:
read, center, absorb, project instruments, estimate variance components,
penalized solve, report.

Every statistic is read by term from the release (`MomentRelease.read?`):
there is no index layout. The solvers are the surviving ones, unchanged:
`LinearFitLayout.fitSummaries?` (centering and the eigensolve with a ridge
or matrix penalty), `fitIV?`, `fitScaler?` and `fitPca?`. They receive a
design of the right shape; its field references carry no meaning here.
-/

namespace OpenDP

set_option warningAsError true

/-! ## Lasso and elastic net -/

def momentSoftThreshold (z t : Float) : Float :=
  if z > t then z - t else if z < -t then z + t else 0

/-- Search (untrusted): cyclic coordinate descent for
    `½ bᵀGb − cᵀb + l1‖b‖₁ + (l2/2)‖b‖²`. -/
def momentElasticNetSearch (G : Array (Array Float)) (c : Array Float) (l1 : Array Float) (l2 : Float)
    (iterations : Nat := 100000) : Array Float := Id.run do
  let p := c.size
  let mut b := Array.replicate p (0 : Float)
  let scale := c.foldl (fun s x => max s x.abs) 1
  for _ in [:iterations] do
    let mut change : Float := 0
    for j in [:p] do
      let row := G[j]!
      let old := b[j]!
      let rest := (List.range p).foldl (fun s k => if k == j then s else s + row[k]! * b[k]!) 0
      let new := if row[j]! + l2 > 0 then momentSoftThreshold (c[j]! - rest) l1[j]! / (row[j]! + l2) else 0
      b := b.set! j new
      change := max change ((new - old).abs)
    if change ≤ 1e-15 * scale then return b
  return b

/-- Check (trusted): the largest violation of the optimality conditions
    `0 ∈ Gb − c + l2·b + l1·∂‖b‖₁`. -/
def momentElasticNetViolation (G : Array (Array Float)) (c b : Array Float) (l1 : Array Float) (l2 : Float) : Float :=
  (List.range c.size).foldl (fun worst j =>
    let g := (List.range c.size).foldl (fun s k => s + (G[j]!)[k]! * b[k]!) 0 - c[j]! + l2 * b[j]!
    let t := l1[j]!
    let v := if b[j]! > 0 then (g + t).abs else if b[j]! < 0 then (g - t).abs else max 0 (g.abs - t)
    max worst v) 0

/-- **Lasso and elastic net** on a summary, with the objective
    `(1/2m)·RSS + α·ρ‖b‖₁ + (α(1−ρ)/2)‖b‖²` (m the released mass; the
    intercept unpenalized; with `factors`, coefficient j's l1 weight is
    α·ρ·factorⱼ). Coordinate descent finds the coefficients; a
    state is returned only when the released centered Gram plus the ridge
    part is positive semidefinite (checked exactly), so the objective is
    convex, and the coefficients satisfy the optimality conditions on it
    within `1e-9` relative to its scale. `rank` is the size of the active
    set. -/
def fitElasticNet? (s : FitSummary) (intercept : Bool) (mass : Rat) (alpha l1Ratio : Rat)
    (factors : Option (List Rat) := none) : Option LinearFitState := do
  if mass ≤ 0 || alpha < 0 || l1Ratio < 0 || 1 < l1Ratio then none else
  let gram ← s.featureGram
  let cross ← s.featureResponse
  let p := gram.size
  let sums := s.featureSums.getD (Array.replicate p 0)
  let center (a b : Rat) := if intercept then a*b/mass else 0
  let Gq := (Array.range p).map fun j => (Array.range p).map fun k =>
    ((gram[j]!)[k]! - center sums[j]! sums[k]!)/mass
  -- the conditions certify a minimum only for a convex objective
  if !validQuadraticPenalty p (Gq.mapIdx fun j row => row.mapIdx fun k q =>
      if j == k then q + alpha*(1-l1Ratio) else q) then none else
  let G := Gq.map (·.map momentDecodeRat)
  let ysums := s.responseSums.getD (Array.replicate cross.size 0)
  let fs := factors.getD (List.replicate p 1)
  if fs.length != p || fs.any (· < 0) then none else
  let l1 := fs.toArray.map fun f => momentDecodeRat (alpha*l1Ratio*f)
  let l2 := momentDecodeRat (alpha*(1-l1Ratio))
  let solved ← (Array.range cross.size).mapM fun r => do
    let c := (Array.range p).map fun j => momentDecodeRat (((cross[r]!)[j]! - center sums[j]! ysums[r]!)/mass)
    let b := momentElasticNetSearch G c l1 l2
    let scale := c.foldl (fun s x => max s x.abs) 1
    if !(momentElasticNetViolation G c b l1 l2 ≤ 1e-9 * scale) then none else
    let a := if intercept then
        momentDecodeRat (ysums[r]!/mass) - (List.range p).foldl (fun t j => t + momentDecodeRat (sums[j]!/mass) * b[j]!) 0
      else 0
    return (a,b)
  let active := (solved.map fun (_,b) => (b.filter (· != 0)).size).foldl max 0
  return ⟨active,solved.map (·.1),solved.map (·.2)⟩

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

/-- **Report: noise-aware variances.** The noise variance of each output of
    `fit`, to first order: per column used by the reads made ahead, the
    central difference of the fit over one noise standard deviation of that
    column, squared and summed. Exact for outputs linear in the statistics.
    Noise of columns read only through `fallback` is not counted. -/
def momentNoiseVariances? (Q : MomentReads) (fit : MomentReads → Option (Array Float)) : Option (Array Float) := do
  let base ← fit Q
  let cols := (Q.table.toList.flatMap fun (_,_,ws) => ws.map (·.1)).dedup
  let parts ← cols.mapM fun i => do
    let s := Q.scales[i]?.getD 0
    if s == 0 then return Array.replicate base.size (0 : Float) else
    let up ← fit (Q.shift fun j => if j == i then s else 0)
    let down ← fit (Q.shift fun j => if j == i then -s else 0)
    return up.zipWith (fun u d => (u - d)/2) down
  return (Array.range base.size).map fun k => parts.foldl (fun t d => t + d[k]!^2) 0

/-- The noise covariance of the outputs of `fit`, to first order: the sum over
    columns of the outer products of the central differences (as
    `momentNoiseVariances?`, whose values are its diagonal). A contrast `c`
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

namespace MomentEquation

variable (e : MomentEquation)

/-- Read one pooled moment of the equation (weight included). -/
def read? (Q : MomentReads) (m : MomentModelTerm) : Option Rat :=
  (Q.read? [e.pooled m]).map (·.1)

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

def ref (c : Nat) : LinearFieldRef := (c,0)

def linearTerm (m : MomentModelTerm) : LinearTerm := m.map fun f => (f.field,f.offset)

/-- A design of the shape the summary solvers index by. -/
def shell (terms : List MomentModelTerm) (responses : List Nat) : LinearFitDesign :=
  ⟨responses.map ref,terms.map linearTerm,e.intercept,e.weight.map ref,e.responseGram⟩

def noDomain : MomentDatasetDomain MomentFieldDomain := momentDatasetDomain ⟨#[]⟩ 0 false

/-- **Project instruments.** The structural system of an IV design: the
    Gram of the controls and the endogenous columns projected on the
    instruments' span, and their products with the response. `s` is the
    reduced summary (features: controls then instruments; outcomes: the
    endogenous columns then the response). -/
def ivProject? (s : FitSummary) (intercept : Bool) (controls endogenous : Nat) : Option FitSummary := do
  let gram ← s.featureGram
  let cross ← s.featureResponse
  let (a,cross) ← if intercept then do
    let mass ← s.mass
    let sums ← s.featureSums
    let totals ← s.responseSums
    pure (#[#[mass] ++ sums] ++ gram.mapIdx (fun i row => #[sums[i]!] ++ row),
      totals.zipWith (fun t row => #[t] ++ row) cross)
  else some (gram,cross)
  let q ← cross[endogenous]?
  let count := controls + intercept.toNat
  let columns := (List.range count).toArray.map fun i => a.map (·[i]!)
  let b := columns ++ cross.extract 0 endogenous
  let solved ← fitPositiveSolve? a (b.push q)
  let u := solved.extract 0 b.size
  let v ← solved[b.size]?
  let product := b.map fun left => u.map (fitDot left)
  let product : Array (Array Rat) := product.mapIdx fun i row => row.mapIdx fun j value => (value + (product[j]!)[i]!)/2
  let rhs := b.map (fitDot · v)
  let yy := s.responseGram.bind fun g => (g[endogenous]?).bind (·[endogenous]?)
  if intercept then
    return { mass := (product[0]!)[0]!, featureSums := (product[0]!).extract 1 b.size
             featureGram := (product.extract 1 b.size).map (·.extract 1 b.size)
             responseSums := #[rhs[0]!], featureResponse := #[rhs.extract 1 b.size]
             responseGram := yy.map fun x => #[#[x]] }
  else
    return { featureGram := product, featureResponse := #[rhs], responseGram := yy.map fun x => #[#[x]] }

/-- **Least squares, penalties, weight, offset, instruments.** One state per
    response; none when a statistic it needs cannot be read or the solve
    fails. Stages in order: the response less the offset; with instruments,
    their projection (`fitIV?` itself when there is no penalty); then the
    penalized solve on the resulting system. -/
def fitLinearWith? (rd : MomentModelTerm → MomentModelTerm → Option Rat)
    (mass : Option (Option Rat) := none) (exactMass : Bool := false) : Option (List LinearFitState) := do
  let single (c : Nat) : MomentModelTerm := [⟨c,0⟩]
  if e.standardize then
    let [y] := e.responses | none
    let xs := e.terms.toArray
    let s : MomentFitStatistics := ⟨← rd [] [],← xs.mapM (rd []),← xs.mapM fun a => rd a a,
      some (← xs.mapM fun a => xs.mapM fun b => rd a b),some (← rd [] (single y),← xs.mapM fun a => rd a (single y))⟩
    let alpha := match e.penalty with | .ridge a => a | _ => 0
    let [.ridge a b] ← fitMomentStates? s [.ridge alpha true] | none
    return [⟨xs.size,#[a],#[b]⟩]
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
      if e.penalty == .none then
        let rl : LinearFitLayout := ⟨noDomain,
          ⟨e.endogenous.map (fun f => (f.field,f.offset)) ++ [ref y],(e.terms ++ e.instruments.map one).map linearTerm,
            e.intercept,none,false⟩⟩
        let sl : LinearFitLayout := ⟨noDomain,⟨[ref y],(e.terms ++ e.endogenous.map one).map linearTerm,e.intercept,none,false⟩⟩
        return [← fitIV? rl sl reduced]
      ivProject? reduced e.intercept e.terms.length e.endogenous.length
  -- No rows (or a nonpositive weighted mass) leave nothing to fit.
  if let some m := s.mass then if m ≤ 0 then none
  let coefTerms := e.terms ++ e.endogenous.map (fun f => [f])
  if let some (alpha,ratio,factors) := e.penalty.sparse? then
    return [← fitElasticNet? s e.intercept (← mass.getD (rd [] [])) alpha ratio factors]
  let l : LinearFitLayout := ⟨noDomain,e.shell coefTerms e.responses⟩
  let (penalties,matrix) := match e.penalty with
    | .ridge a => ([a],none)
    | .matrix m => ([0],some (m.toArray.map List.toArray))
    | _ => ([0],none)
  -- A penalty matrix is one PSD row and column per coefficient.
  if let some M := matrix then if !validQuadraticPenalty coefTerms.length M then none
  let states ← l.fitSummaries? s penalties none none exactMass matrix
  match states with
  | [state] => return [← state]
  | _ => none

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

def fitLinear? (Q : MomentReads) : Option (List LinearFitState) :=
  e.solved.fitLinearWith? (e.fixed? Q) (some (e.read? Q []))

/-- Diagnostics of a least-squares state without instruments or offset: the
    condition number, and the residual cross products and R² when the
    release has the response Gram (`responseGram`). -/
def linearDiagnostics? (Q : MomentReads) (state : LinearFitState) : Option LinearFitDiagnostics := do
  let f := e.solved
  if !f.endogenous.isEmpty || f.offset.isSome || f.standardize then none
  let s ← f.summary? (e.fixed? Q) f.terms f.outcomes f.responseGram
  let l : LinearFitLayout := ⟨noDomain,f.shell f.terms f.responses⟩
  return l.diagnostics s state (exactMass := true)

/-- The statistics of the vector estimators: count, sums, squares and,
    unless `diagonal`, the full Gram of the terms. -/
def statistics? (rd : MomentModelTerm → MomentModelTerm → Option Rat) : Option MomentFitStatistics := do
  let xs := e.terms.toArray
  let gram ← if e.diagonal then some none else some (some (← xs.mapM fun a => xs.mapM fun b => rd a b))
  return ⟨← rd [] [],← xs.mapM (rd []),← xs.mapM fun a => rd a a,gram,none⟩

def fitScaler? (Q : MomentReads) : Option MomentScalerState := do
  OpenDP.fitScaler? (← e.statistics? fun a b => e.read? Q (a ++ b))

def fitPca? (Q : MomentReads) (k : Nat) : Option MomentFitState := do
  let s ← e.statistics? fun a b => e.read? Q (a ++ b)
  OpenDP.fitPca? s k (← fitSpectrum? s)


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
    (noise : Option (Array (List (Nat × Rat)))) (mass : Option (Option Rat) := none) : Option MixedFitResult := do
  let [_] := e.responses | none
  let cs := e.components.toArray
  let q := cs.size
  let n := e.endpoints.length
  let comps := Array.range q
  let tv ← comps.mapM fun a => (Array.range n).mapM fun i => (Array.range n).mapM fun j => t a (min i j) (max i j)
  let dm ← comps.mapM fun a => comps.mapM fun b => d a b
  let f := e.solved
  let [fit] ← f.fitLinearWith? rd mass (exactMass := true) | none
  let coefTerms := f.terms ++ f.endogenous.map (fun c => [c])
  let summary ← f.summary? rd coefTerms f.outcomes true
  let summary ← if f.offset.isSome then summary.subtractOffset? else some summary
  let l : LinearFitLayout := ⟨noDomain,f.shell coefTerms f.responses⟩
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
    (fun a b => do (← (← ds[a]?)[b]?).1) (some rows) (some (e.read? Q []))

/-! ## Levels -/

/-- The product of two endpoints within a level key: the key's indicator
    read, or for the reference key (`none`) the pooled read less every listed
    key's (`level_reference`). -/
def levelRead? (Q : MomentReads) (cs : List Nat) (key : Option Nat)
    (a b : MomentModelTerm) : Option Rat := do
  let f := e.atLevel cs
  match key with
  | some c => f.read? Q (⟨c,0⟩ :: (a ++ b))
  | none => do
    let pooled ← f.read? Q (a ++ b)
    let parts ← cs.mapM fun c => f.read? Q (⟨c,0⟩ :: (a ++ b))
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

/-- The noise variance of a random-effects fit: the fixed-effect state, then
    the covariance parameters. -/
def mixedVariances? (Q : MomentReads) : Option (Array Float) :=
  momentNoiseVariances? Q fun Q => do
    let m ← e.fitMixed? Q
    let θ ← (m.covariance.bind (·.parameters))
    return momentStateVector m.fixed ++ θ

end MomentEquation

end OpenDP
