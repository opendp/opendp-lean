module

public import OpenDP.Measurements.LinearFit

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- Validate the public roles before design normalization can merge aliases. -/
def validIVDesigns (reduced structural : LinearFitDesign) : Bool := Id.run do
  let some response := reduced.responses.getLast? | return false
  let endogenous := reduced.responses.dropLast
  let controls := structural.terms.take (structural.terms.length - endogenous.length)
  let instruments := reduced.terms.drop controls.length
  let roles := reduced.responses ++ instruments.flatten
  return !endogenous.isEmpty && structural.responses == [response] &&
    structural.terms == controls ++ endogenous.map (fun ref => [ref]) &&
    reduced.eligible .instrumental && structural.eligible .instrumental &&
    reduced.intercept == structural.intercept && reduced.terms.take controls.length == controls &&
    endogenous.length ≤ instruments.length && instruments.all (fun term => term.length == 1) &&
    roles.eraseDups == roles && controls.flatten.all (fun ref => !roles.contains ref)

/-- Require every eigenvalue to exceed the existing relative rank cutoff.
    This rejects indefinite and numerically singular systems. -/
def fitPositiveSolve? (matrix rhs : Array (Array Rat)) : Option (Array (Array Rat)) := do
  let spectrum ← fitSymmetricSpectrum? matrix
  let magnitude := spectrum.foldl (fun m pair => max m |pair.value|) 0
  let cutoff := magnitude * (max 1 spectrum.size : Nat) / 2^46
  if spectrum.isEmpty || spectrum.any (fun pair => pair.value ≤ cutoff) then none else
  let (rank,solution) ← fitLinearSolve? spectrum 0 rhs
  if rank != matrix.size then none else some solution

/-- Fit 2SLS using the instrument Gram and the reduced-form cross-products.
    The endogenous responses precede the structural response. -/
def fitIV? (reduced structural : LinearFitLayout) (summary : FitSummary) : Option LinearFitState := do
  if reduced.domain != structural.domain || !validIVDesigns reduced.design structural.design then none else
  let gram ← summary.featureGram
  let cross ← summary.featureResponse
  let (a,cross) ← if reduced.design.intercept then do
    let mass ← summary.mass
    let sums ← summary.featureSums
    let totals ← summary.responseSums
    pure (#[#[mass] ++ sums] ++ gram.mapIdx (fun i row => #[sums[i]!] ++ row),
      totals.zipWith (fun t row => #[t] ++ row) cross)
  else some (gram,cross)
  let n := reduced.design.responses.length - 1
  let q ← cross[n]?
  let count := structural.design.terms.length - n + reduced.design.intercept.toNat
  let columns := (List.range count).toArray.map fun i => a.map (·[i]!)
  let b := columns ++ cross.extract 0 n
  let solved ← fitPositiveSolve? a (b.push q)
  let u := solved.extract 0 b.size
  let v ← solved[b.size]?
  let product := b.map fun left => u.map (fitDot left)
  let product := product.mapIdx fun i row => row.mapIdx fun j value =>
    (value + (product[j]!)[i]!)/2
  let rhs := b.map (fun column => fitDot column v)
  let beta ← (← fitPositiveSolve? product #[rhs])[0]?
  let intercept ← if structural.design.intercept then fitRound? (← beta[0]?) else some 0
  let slopes := if structural.design.intercept then beta.extract 1 beta.size else beta
  return ⟨structural.design.terms.length, #[intercept], #[← slopes.mapM fitRound?]⟩

end OpenDP
