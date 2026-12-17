module

public import OpenDP.Measurements.LinearFit

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- Validate the public roles before design normalization can merge aliases. -/
def validIVDesigns (reduced structural : LinearFitDesign) : Bool := Id.run do
  let [endogenous,response] := reduced.responses | return false
  let some endogTerm := structural.terms.getLast? | return false
  let controls := structural.terms.dropLast
  let instruments := reduced.terms.drop controls.length
  let roles := [endogenous,response] ++ instruments.flatten
  return structural.responses == [response] && endogTerm == [endogenous] &&
    reduced.weight.isNone && structural.weight.isNone &&
    reduced.intercept == structural.intercept && reduced.terms.take controls.length == controls &&
    !instruments.isEmpty && instruments.all (fun term => term.length == 1) &&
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

/-- Fit 2SLS using the instrument Gram and both reduced-form cross-products.
    The first response is endogenous and the second is the structural response. -/
def fitIV? (reduced structural : LinearFitLayout) (summary : FitSummary) : Option LinearFitState := do
  let [endogenous,response] := reduced.design.responses | none
  let structuralTerms := structural.design.terms
  let endogTerm ← structuralTerms.getLast?
  let controls := structuralTerms.dropLast
  let instruments := reduced.design.terms.drop controls.length
  if reduced.domain != structural.domain || reduced.design.weight.isSome ||
      structural.design.weight.isSome || structural.design.responses != [response] ||
      endogTerm != [endogenous] || reduced.design.intercept != structural.design.intercept ||
      reduced.design.terms.take controls.length != controls || instruments.isEmpty ||
      instruments.eraseDups != instruments || instruments.any (fun term => term.length != 1) then none else
  let gram ← summary.featureGram
  let cross ← summary.featureResponse
  let hd ← cross[0]?
  let q ← cross[1]?
  let (a,h,q) ← if reduced.design.intercept then do
    let mass ← summary.mass
    let sums ← summary.featureSums
    let totals ← summary.responseSums
    let sd ← totals[0]?
    let sy ← totals[1]?
    pure (#[#[mass] ++ sums] ++ gram.mapIdx (fun i row => #[sums[i]!] ++ row),
      #[sd] ++ hd, #[sy] ++ q)
  else some (gram,hd,q)
  let count := controls.length + reduced.design.intercept.toNat
  let columns := (List.range count).toArray.map fun i => a.map (·[i]!)
  let b := columns.push h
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
