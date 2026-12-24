module

public import OpenDP.Measurements.LinearFit
public import OpenDP.Measurements.MixedCovariance

@[expose] public section

/-! # Fit diagnostics and the mixed fit result

Residual cross-products, condition number and R² of a linear fit from its
released summary, and the result record of a mixed fit. -/

namespace OpenDP

set_option warningAsError true

/-- Actual residual cross-products using the released Gram, including for
    ridge, where the normal equations do not cancel the quadratic term. -/
def LinearFitLayout.residualCross? (l : LinearFitLayout) (s : FitSummary)
    (fit : LinearFitState) (clip : Option DesignClip := none) : Option (Array (Array Rat)) := do
  let p := l.design.terms.length
  let r := l.design.responses.length
  let xx ← s.featureGram
  let yx ← s.featureResponse
  let yy ← s.responseGram
  let a ← fit.intercept.mapM decodeFloat
  let b ← fit.coefficients.mapM (·.mapM decodeFloat)
  if a.size != r || b.size != r || b.any (·.size != p) then none else
  let (xx,yx,b) ← if l.design.intercept then do
    let n ← s.mass
    let x ← s.featureSums
    let y ← s.responseSums
    let b := b.mapIdx fun j row =>
      let intercept := a[j]! + (clip.map (fun c => fitDot c.center row)).getD 0
      #[intercept] ++ (clip.elim row (fun c => row.zipWith (· * ·) c.scale))
    let xx := #[#[n] ++ x] ++ xx.mapIdx (fun i row => #[x[i]!] ++ row)
    let yx := yx.mapIdx fun j row => #[y[j]!] ++ row
    pure (xx,yx,b)
  else
    pure (xx,yx,b.map fun row => clip.elim row (fun c => row.zipWith (· * ·) c.scale))
  let fitted := b.map fun row => xx.map (fitDot row)
  return yy.mapIdx fun i row => row.mapIdx fun j q =>
    q - fitDot b[i]! yx[j]! - fitDot b[j]! yx[i]! + fitDot b[j]! fitted[i]!

/-- Slope-design condition number on its positive, estimable subspace.
    For a design with an intercept, use the centered slope Gram. -/
def LinearFitLayout.condition? (l : LinearFitLayout) (s : FitSummary)
    (clip : Option DesignClip) (grouped : Bool) : Option Float := do
  let s := clip.elim s (·.rescale s)
  let gram ← s.featureGram
  let scatter ← if l.design.intercept then do
    let mass ← (l.design.centeringMass grouped).denominator? s.mass
    pure (linearCenteredGram gram (← s.featureSums) mass)
  else some gram
  let spectrum ← fitSymmetricSpectrum? scatter
  let magnitude := spectrum.foldl (fun m pair => max m |pair.value|) (0 : Rat)
  let cutoff : Rat := magnitude * (max 1 spectrum.size : Nat) / 2^46
  let positive := spectrum.filter (fun pair => pair.value > cutoff)
  let q ← fitRound? ((← positive[0]?).value / (← positive.back?).value)
  return q.sqrt

def LinearFitLayout.rSquared? (l : LinearFitLayout) (s : FitSummary) (residual : Array (Array Rat)) :
    Option (Array (Option Rat)) := do
  let gram ← s.responseGram
  let total := gram.mapIdx fun i row => row[i]!
  let total ← if l.design.intercept then do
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
def LinearFitLayout.diagnostics (d : LinearFitLayout) (s : FitSummary) (fit : LinearFitState)
    (clip : Option DesignClip := none) (exactMass : Bool := false) : LinearFitDiagnostics :=
  let residual := d.residualCross? s fit clip
  ⟨d.condition? s clip exactMass,residual,residual.bind (d.rSquared? s),d.design.intercept⟩

structure MixedFitResult where
  fixed : LinearFitState
  status : Nat
  covariance : Option MixedCovarianceResult
  invalidMass : Bool
  fixedRank : Bool
  diagnostics : LinearFitDiagnostics

end OpenDP
