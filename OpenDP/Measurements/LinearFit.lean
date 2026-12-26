module

public import OpenDP.Measurements.LinearAlgebra
public import OpenDP.Transformations.MomentBatch

@[expose] public section

/-!
# Linear fits from summaries

A fit summary holds the sums of products a linear fit reads: the mass, the
feature and response sums, and the feature, cross and response Grams. The
solvers here take a summary and its shape (how many terms and responses,
whether there is an intercept and a weight):

* least squares, ridge and a quadratic penalty matrix (`LinearFitShape.fit?`),
* the features' scaler,
* lasso and elastic net, checked by their optimality conditions,
* instrumental variables, by projecting on the instruments,
* a Gaussian prior, as a shifted penalty matrix,
* diagnostics: residual cross products, condition number and R².
-/

namespace OpenDP

set_option warningAsError true

/-! ## Summaries -/

/-- A column and its lag. -/
abbrev LinearFieldRef := Nat × Nat

structure FitSummary where
  mass : Option Rat := none
  featureSums : Option (Array Rat) := none
  featureSquares : Option (Array Rat) := none
  featureGram : Option (Array (Array Rat)) := none
  responseSums : Option (Array Rat) := none
  featureResponse : Option (Array (Array Rat)) := none
  responseGram : Option (Array (Array Rat)) := none

/-- Status is about the observed mass, not a possibly floored denominator.
    An unrequested mass (e.g. a no-intercept formula) is not a failure. -/
def FitSummary.hasNonpositiveMass (s : FitSummary) : Bool := s.mass.any (· ≤ 0)

/-- The Gram with the intercept's row and column first: the mass, then the sums. -/
def interceptGram (mass : Rat) (sums : Array Rat) (gram : Array (Array Rat)) : Array (Array Rat) :=
  #[#[mass] ++ sums] ++ gram.mapIdx (fun i row => #[sums[i]!] ++ row)

def linearCenteredGram (gram : Array (Array Rat)) (sums : Array Rat) (mass : Rat) : Array (Array Rat) :=
  gram.mapIdx fun i row => row.mapIdx fun j q => q-sums[i]!*sums[j]!/mass

/-- Apply the response contrast [1,-1] to all selected response blocks. -/
def FitSummary.subtractOffset? (s : FitSummary) : Option FitSummary := do
  let difference (a : Array Rat) : Option (Array Rat) := do return #[ (← a[0]?) - (← a[1]?) ]
  let sums ← s.responseSums.mapM difference
  let cross ← s.featureResponse.mapM fun a => do
    return #[(← a[0]?).zipWith (· - ·) (← a[1]?)]
  let gram ← s.responseGram.mapM fun a => do
    let y ← a[0]?
    let o ← a[1]?
    return #[#[ (← y[0]?) - 2*(← y[1]?) + (← o[1]?) ]]
  return { s with responseSums := sums, featureResponse := cross, responseGram := gram }

/-- The response less `X·m` for coefficients `m` (the prior mean as an
    offset): the cross products and response sums of the shifted response.
    Its response Gram is dropped. -/
def FitSummary.shift? (s : FitSummary) (m : Array Rat) : Option FitSummary := do
  let G ← s.featureGram
  let c ← s.featureResponse
  let gm := G.map fun row => ratDot row m
  let sm := s.featureSums.map fun xs => ratDot xs m
  return { s with featureResponse := some (c.map fun row => row.zipWith (· - ·) gm),
                  responseSums := match s.responseSums, sm with
                    | some t, some v => some (t.map (· - v))
                    | t, _ => t
                  responseGram := none }

/-! ## Design clips -/

structure DesignClip where
  radius : Rat
  center : Array Rat
  scale : Array Rat
  deriving DecidableEq

def DesignClip.validWidth (c : DesignClip) (p : Nat) : Bool :=
  0 < c.radius && c.radius ≤ momentMaxFinite && 0 < p &&
    c.center.size == p && c.scale.size == p && c.scale.all (0 < ·)

def DesignClip.field (c : DesignClip) (p : Nat) : L2FloatRowDomain :=
  ⟨p,c.radius,false⟩

def DesignClip.rescale (c : DesignClip) (summary : FitSummary) : FitSummary :=
  let linear (xs : Array Rat) := xs.zipWith (· * ·) c.scale
  { summary with
    featureSums := summary.featureSums.map linear
    featureGram := summary.featureGram.map (fun g => g.mapIdx fun i row =>
      (linear row).map (· * c.scale[i]!))
    featureResponse := summary.featureResponse.map (·.map linear) }

/-! ## Shapes and states -/

/-- What a solver needs to know of a design besides its summary. -/
structure LinearFitShape where
  terms : Nat
  responses : Nat
  intercept : Bool
  weighted : Bool

/-- The mass an intercept is centered by. A private weight sum must be
    positive and is never replaced or floored; a grouped fit (`exactCount`)
    keeps a positive sub-unit count; an ordinary count floors at one. -/
def LinearFitShape.centeringMass? (s : LinearFitShape) (exactCount : Bool) (mass : Option Rat) :
    Option Rat := do
  let n ← mass
  if s.weighted then (if 0 < n then some n else none)
  else if exactCount then some (if 0 < n then n else 1)
  else some (max 1 n)

structure LinearFitState where
  rank : Nat
  intercept : Array Float
  coefficients : Array (Array Float)

/-- The exact solve: the rank, then per response its intercept and slopes. -/
def LinearFitShape.solve? (l : LinearFitShape) (summary : FitSummary) (penalty : Rat)
    (matrix : Option (Array (Array Rat))) (exactMass : Bool) :
    Option (Nat × Array Rat × Array (Array Rat)) := do
  let p := l.terms
  let r := l.responses
  let gram ← summary.featureGram
  let cross ← summary.featureResponse
  let (mass,sums,totals) ← if l.intercept then do
    some (← l.centeringMass? exactMass summary.mass, ← summary.featureSums, ← summary.responseSums)
  else some (1, Array.replicate p 0, Array.replicate r 0)
  let scatter := linearCenteredGram gram sums mass
  let rhs := cross.mapIdx fun j row =>
    row.mapIdx fun i b => b-sums[i]!*totals[j]!/mass
  let spectrum ← symmetricSpectrum? scatter
  let (rank,slopes) ← matrix.elim (spectralSolve? spectrum penalty rhs) (fun m => quadraticSolve? spectrum m rhs)
  return (rank,totals.zipWith (fun t b => (t-ratDot sums b)/mass) slopes,slopes)

/-- Least squares, ridge (`penalty`) or a quadratic penalty `matrix`:
    centering and one eigensolve of the scatter. -/
def LinearFitShape.fit? (l : LinearFitShape) (summary : FitSummary) (penalty : Rat := 0)
    (matrix : Option (Array (Array Rat)) := none) (exactMass : Bool := false) : Option LinearFitState := do
  let (rank,intercept,slopes) ← l.solve? summary penalty matrix exactMass
  return ⟨rank,← intercept.mapM ratToFloat?,← slopes.mapM (·.mapM ratToFloat?)⟩

/-! ## Scaler -/

/-- The scaler of the features: means, variances and scales (the standard
    deviation, or 1 where it is 0), over the mass floored at one. -/
structure MomentScalerState where
  mean : Array Float
  variance : Array Float
  scale : Array Float

def FitSummary.scaler? (s : FitSummary) : Option MomentScalerState := do
  let m := max 1 (← s.mass)
  let sums ← s.featureSums
  let squares ← s.featureSquares
  let mu := sums.map (· / m)
  let mean ← mu.mapM ratToFloat?
  let variance ← (squares.zipWith (fun q μ => max 0 (q/m-μ^2)) mu).mapM ratToFloat?
  let scale := variance.map fun v => if v == 0 then 1 else v.sqrt
  if scale.all (fun x => x.isFinite && x > 0) then some ⟨mean,variance,scale⟩ else none

/-! ## Lasso and elastic net -/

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
    (factors : Option (List Rat) := none) (quad : Option (Array (Array Rat)) := none) :
    Option LinearFitState := do
  if mass ≤ 0 || alpha < 0 || l1Ratio < 0 || 1 < l1Ratio then none else
  let gram ← s.featureGram
  let cross ← s.featureResponse
  let p := gram.size
  let sums := s.featureSums.getD (Array.replicate p 0)
  let center (a b : Rat) := if intercept then a*b/mass else 0
  -- an extra quadratic penalty β′Sβ joins the Gram (the objective is per row)
  let extra (j k : Nat) : Rat := (quad.bind fun S => (S[j]?).bind (·[k]?)).getD 0
  let Gq := (Array.range p).map fun j => (Array.range p).map fun k =>
    ((gram[j]!)[k]! - center sums[j]! sums[k]! + extra j k)/mass
  -- the conditions certify a minimum only for a convex objective
  if !exactPsd p (Gq.mapIdx fun j row => row.mapIdx fun k q =>
      if j == k then q + alpha*(1-l1Ratio) else q) then none else
  let G := Gq.map (·.map momentDecodeRat)
  let ysums := s.responseSums.getD (Array.replicate cross.size 0)
  let fs := factors.getD (List.replicate p 1)
  if fs.length != p || fs.any (· < 0) then none else
  let l1 := fs.toArray.map fun f => momentDecodeRat (alpha*l1Ratio*f)
  let l2 := momentDecodeRat (alpha*(1-l1Ratio))
  let solved ← (Array.range cross.size).mapM fun r => do
    let c := (Array.range p).map fun j => momentDecodeRat (((cross[r]!)[j]! - center sums[j]! ysums[r]!)/mass)
    let scale := c.foldl (fun s x => max s x.abs) 1
    let b := coordinateDescent G c l1 l2 (Array.replicate p 0) 100000 (1e-15 * scale)
    if !(momentElasticNetViolation G c b l1 l2 ≤ 1e-9 * scale) then none else
    let a := if intercept then
        momentDecodeRat (ysums[r]!/mass) - (List.range p).foldl (fun t j => t + momentDecodeRat (sums[j]!/mass) * b[j]!) 0
      else 0
    return (a,b)
  let active := (solved.map fun (_,b) => (b.filter (· != 0)).size).foldl max 0
  return ⟨active,solved.map (·.1),solved.map (·.2)⟩

/-! ## Instrumental variables -/

/-- The structural system of an IV design, with the intercept's row and
    column first when there is one: the Gram of the controls and the
    endogenous columns projected on the instruments' span, their products
    with the response, and the response's square. `s` is the reduced summary
    (features: controls then instruments; outcomes: the endogenous columns
    then the response). -/
def ivSystem? (s : FitSummary) (intercept : Bool) (controls endogenous : Nat) :
    Option (Array (Array Rat) × Array Rat × Option Rat) := do
  let gram ← s.featureGram
  let cross ← s.featureResponse
  let (a,cross) ← if intercept then do
    let mass ← s.mass
    let sums ← s.featureSums
    let totals ← s.responseSums
    pure (interceptGram mass sums gram,totals.zipWith (fun t row => #[t] ++ row) cross)
  else some (gram,cross)
  let q ← cross[endogenous]?
  let count := controls + intercept.toNat
  let columns := (List.range count).toArray.map fun i => a.map (·[i]!)
  let b := columns ++ cross.extract 0 endogenous
  let solved ← positiveSolve? a (b.push q)
  let u := solved.extract 0 b.size
  let v ← solved[b.size]?
  let product := b.map fun left => u.map (ratDot left)
  let product : Array (Array Rat) := product.mapIdx fun i row => row.mapIdx fun j value => (value + (product[j]!)[i]!)/2
  let yy := s.responseGram.bind fun g => (g[endogenous]?).bind (·[endogenous]?)
  return (product,b.map (ratDot · v),yy)

/-- **Project instruments.** The structural system as a summary, for the
    penalized solves. -/
def ivProject? (s : FitSummary) (intercept : Bool) (controls endogenous : Nat) : Option FitSummary := do
  let (product,rhs,yy) ← ivSystem? s intercept controls endogenous
  let k := rhs.size
  if intercept then
    return { mass := (product[0]!)[0]!, featureSums := (product[0]!).extract 1 k
             featureGram := (product.extract 1 k).map (·.extract 1 k)
             responseSums := #[rhs[0]!], featureResponse := #[rhs.extract 1 k]
             responseGram := yy.map fun x => #[#[x]] }
  else
    return { featureGram := product, featureResponse := #[rhs], responseGram := yy.map fun x => #[#[x]] }

/-- **2SLS** without a penalty: the structural system solved exactly once,
    failing unless it is positive definite. -/
def ivFit? (s : FitSummary) (intercept : Bool) (controls endogenous : Nat) : Option LinearFitState := do
  let (product,rhs,_) ← ivSystem? s intercept controls endogenous
  let beta ← (← positiveSolve? product #[rhs])[0]?
  let a ← if intercept then ratToFloat? (← beta[0]?) else some 0
  let slopes := if intercept then beta.extract 1 beta.size else beta
  return ⟨controls + endogenous,#[a],#[← slopes.mapM ratToFloat?]⟩

/-! ## Diagnostics -/

/-- Actual residual cross-products using the released Gram, including for
    ridge, where the normal equations do not cancel the quadratic term. -/
def LinearFitShape.residualCross? (l : LinearFitShape) (s : FitSummary)
    (fit : LinearFitState) (clip : Option DesignClip := none) : Option (Array (Array Rat)) := do
  let p := l.terms
  let r := l.responses
  let xx ← s.featureGram
  let yx ← s.featureResponse
  let yy ← s.responseGram
  let a ← fit.intercept.mapM decodeFloat
  let b ← fit.coefficients.mapM (·.mapM decodeFloat)
  if a.size != r || b.size != r || b.any (·.size != p) then none else
  let (xx,yx,b) ← if l.intercept then do
    let n ← s.mass
    let x ← s.featureSums
    let y ← s.responseSums
    let b := b.mapIdx fun j row =>
      let intercept := a[j]! + (clip.map (fun c => ratDot c.center row)).getD 0
      #[intercept] ++ (clip.elim row (fun c => row.zipWith (· * ·) c.scale))
    let xx := interceptGram n x xx
    let yx := yx.mapIdx fun j row => #[y[j]!] ++ row
    pure (xx,yx,b)
  else
    pure (xx,yx,b.map fun row => clip.elim row (fun c => row.zipWith (· * ·) c.scale))
  let fitted := b.map fun row => xx.map (ratDot row)
  return yy.mapIdx fun i row => row.mapIdx fun j q =>
    q - ratDot b[i]! yx[j]! - ratDot b[j]! yx[i]! + ratDot b[j]! fitted[i]!

/-- Slope-design condition number on its positive, estimable subspace.
    For a design with an intercept, use the centered slope Gram. -/
def LinearFitShape.condition? (l : LinearFitShape) (s : FitSummary)
    (clip : Option DesignClip) (grouped : Bool) : Option Float := do
  let s := clip.elim s (·.rescale s)
  let gram ← s.featureGram
  let scatter ← if l.intercept then do
    let mass ← l.centeringMass? grouped s.mass
    pure (linearCenteredGram gram (← s.featureSums) mass)
  else some gram
  let spectrum ← symmetricSpectrum? scatter
  let cutoff := spectralCutoff spectrum
  let positive := spectrum.filter (fun pair => pair.value > cutoff)
  let q ← ratToFloat? ((← positive[0]?).value / (← positive.back?).value)
  return q.sqrt

def LinearFitShape.rSquared? (l : LinearFitShape) (s : FitSummary) (residual : Array (Array Rat)) :
    Option (Array (Option Rat)) := do
  let gram ← s.responseGram
  let total := gram.mapIdx fun i row => row[i]!
  let total ← if l.intercept then do
    let n ← s.mass
    let y ← s.responseSums
    if n ≤ 0 then none else some (total.zipWith (fun c t => c - t^2/n) y)
  else some total
  return total.mapIdx fun j t => do
    let rss ← (← residual[j]?)[j]?
    if t ≤ 0 || rss < 0 then none else some (1-rss/t)

structure LinearFitDiagnostics where
  condition : Option Float
  residual : Option (Array (Array Rat))
  rSquared : Option (Array (Option Rat))
  centered : Bool

/-- Diagnostics for the fitted coefficients and their checked structural moments. -/
def LinearFitShape.diagnostics (l : LinearFitShape) (s : FitSummary) (fit : LinearFitState)
    (clip : Option DesignClip := none) (exactMass : Bool := false) : LinearFitDiagnostics :=
  let residual := l.residualCross? s fit clip
  ⟨l.condition? s clip exactMass,residual,residual.bind (l.rSquared? s),l.intercept⟩

/-! ## Priors -/

/-- A prior's means and standard deviations for `k` coefficients: one each,
    or one for all; standard deviations positive. -/
def momentPriorArrays? (mean sd : List Rat) (k : Nat) : Option (Array Rat × Array Rat) := do
  let spread (xs : List Rat) : Option (Array Rat) :=
    if xs.length == k then some xs.toArray
    else if xs.length == 1 then some (Array.replicate k xs[0]!) else none
  let m ← spread mean
  let s ← spread sd
  if s.any (· ≤ 0) then none
  return (m,s)

/-- The residual variance a prior uses when it names no `sigma`: the
    least-squares residual sum of squares over n − k (k with the intercept),
    from the release's response Gram. -/
def momentPriorVariance? (l : LinearFitShape) (s : FitSummary) (exactMass : Bool) : Option Rat := do
  let ols ← l.fit? s (exactMass := exactMass)
  let g := l.diagnostics s ols (exactMass := exactMass)
  let rss ← (← g.residual)[0]? >>= (·[0]?)
  let n ← s.mass
  let df := n - ((l.terms + if l.intercept then 1 else 0 : Nat) : Rat)
  if df ≤ 0 then none
  return rss / df

/-- The posterior mean under a Gaussian prior N(m, diag(sd²)) on the
    coefficients with a flat intercept and residual variance σ²: the
    generalized ridge solve with M = σ²·diag(1/sd²) on the response less X·m,
    plus m. -/
def momentPriorFit? (l : LinearFitShape) (s : FitSummary) (mean sd : List Rat) (sigma : Option Rat)
    (exactMass : Bool) (quad : Option (Array (Array Rat)) := none) : Option (LinearFitState × Rat) := do
  let k := l.terms
  let (m,sds) ← momentPriorArrays? mean sd k
  let s2 ← match sigma with
    | some σ => some (σ * σ)
    | none => momentPriorVariance? l s exactMass
  -- with an extra penalty β′Sβ, the shift to β − m moves it too: shift on G + S
  let extra (i j : Nat) : Rat := (quad.bind fun S => (S[i]?).bind (·[j]?)).getD 0
  let shifted ← match quad, s.featureGram with
    | some _, some G =>
      let G' := G.mapIdx fun i row => row.mapIdx fun j g => g + extra i j
      (({ s with featureGram := some G' } : FitSummary).shift? m).map ({ · with featureGram := some G })
    | _, _ => s.shift? m
  let M := (Array.range k).map fun i => (Array.range k).map fun j =>
    (if i == j then s2 / (sds[i]! ^ 2) else 0) + extra i j
  let st ← l.fit? shifted 0 (some M) exactMass
  let coefficients := st.coefficients.map fun row => row.zipWith (fun b mi => b + momentDecodeRat mi) m
  return ({ st with coefficients },s2)

end OpenDP
