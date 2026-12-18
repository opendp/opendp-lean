module

public import OpenDP.Measurements.LinearFit

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- Scatter-add through the selected sparse decoder, including aliases. -/
def fitPhysicalGradient (rows : Array (List (Nat × Rat))) (gradient : Array Rat) :
    List (Nat × Rat) :=
  let weights : Std.HashMap Nat Rat := (rows.zip gradient).foldl (fun m (row,g) =>
    row.foldl (fun m (i,q) => m.insert i (m[i]?.getD 0 + q*g)) m) {}
  (weights.toList.filter (fun (_,q) => q != 0)).mergeSort (fun a b => a.1 ≤ b.1)

def fitGradientVariance (rows : List (Nat × Rat)) : Rat :=
  rows.foldl (fun s (_,q) => s+q*q) 0

/-- Diagonal equilibration keeps perturbation screens independent of axis units. -/
def fitEquilibrate? (matrix : Array (Array Rat)) :
    Option (Array Rat × Array Rat × Array MomentFitEigenpair) := do
  let diag := matrix.mapIdx (fun i row => row[i]!)
  if diag.any (· ≤ 0) then none else
  let units ← diag.mapM fun q => do decodeFloat (← fitRound? q).sqrt
  if units.any (· ≤ 0) then none else
  let balanced := matrix.mapIdx (fun i row => row.mapIdx (fun j q => q / (units[i]! * units[j]!)))
  return (diag,units,← fitSymmetricSpectrum? balanced)

structure LinearContrast where
  estimate : Rat
  gradient : List (Nat × Rat) := []
  noiseVariance : Option Rat := none
  samplingVariance : Option Rat := none
  df : Option Rat := none
  gramNoiseRatio : Option Float := none
  residualNoiseRatio : Option Float := none
  reason : Option Nat := none

/-- Inference for an unchanged full-rank solve on ordinary unweighted rows.
    Gram noise uses the RMS Frobenius norm after diagonal equilibration. -/
def LinearFitLayout.contrast? (l : LinearFitLayout) (s : FitSummary) (fit : LinearFitState)
    (response : Nat) (a : Array Rat) (rows : Array (List (Nat × Rat))) (scale : Option Rat) :
    Option LinearContrast := do
  let d := l.design
  let gram ← s.featureGram
  let cross ← (← s.featureResponse)[response]?
  let y ← d.responses[response]?
  let slopes ← (← fit.coefficients[response]?).mapM decodeFloat
  let n := s.mass <|> l.publicMass.map Nat.cast
  let (matrix,b,beta) ← if d.intercept then do
    let mass ← n
    let sx ← s.featureSums
    let sy ← (← s.responseSums)[response]?
    let intercept ← decodeFloat (← fit.intercept[response]?)
    some (#[#[mass] ++ sx] ++ gram.mapIdx (fun i row => #[sx[i]!] ++ row), #[sy] ++ cross, #[intercept] ++ slopes)
  else some (gram,cross,slopes)
  let p := matrix.size
  if a.size != p || rows.size != l.summaryLayout.width then none else
  let out : LinearContrast := { estimate := fitDot a beta }
  if fit.rank != d.terms.length || (d.intercept && n.any (· < 1)) then
    return { out with reason := some 0 }
  let some (diag,units,spectrum) := fitEquilibrate? matrix | return { out with reason := some 0 }
  let (rank,vs) ← fitLinearSolve? spectrum 0 #[a.zipWith (· / ·) units]
  if rank != p then return { out with reason := some 0 }
  let v := vs[0]!.zipWith (· / ·) units
  let idx x := (d.terms.idxOf x) + d.intercept.toNat
  let terms := l.summaryLayout.entries
  let gramCell : FitSummaryEntry → Option (Nat × Nat)
    | .mass => some (0,0)
    | .featureSum x => some (0,idx x)
    | .featureProduct x z => some (idx x,idx z)
    | _ => none
  let rhsCell : FitSummaryEntry → Option Nat
    | .responseSum z => if z == y then some 0 else none
    | .featureResponse x z => if z == y then some (idx x) else none
    | _ => none
  let gradient := terms.map fun e => match gramCell e with
    | some (i,j) => - (v[i]! * beta[j]! + if i == j then 0 else v[j]! * beta[i]!)
    | none => ((rhsCell e).map (v[·]!)).getD 0
  let physical := fitPhysicalGradient rows gradient
  let gramVar := (terms.zip rows).foldl (fun acc (e,row) => match gramCell e with
    | some (i,j) => acc + (if i == j then 1 else 2) * fitGradientVariance row / (diag[i]! * diag[j]!)
    | none => acc) 0
  let gramRatio ← scale.mapM fun sigma => do
    let variance ← fitRound? (sigma*sigma*gramVar / ((← spectrum.back?).value)^2)
    return variance.sqrt
  let noise := scale.map (fun sigma => sigma*sigma*fitGradientVariance physical)
  let out := { out with gradient := physical, noiseVariance := noise, gramNoiseRatio := gramRatio }
  if gramRatio.any (· > 0.05) then return { out with noiseVariance := none, reason := some 1 }
  let some df := n.map (· - (p : Rat)) | return { out with reason := some 2 }
  let out := { out with df := some df }
  if df ≤ 0 then return { out with reason := some 3 }
  let some c := s.responseGram.bind (fun g => g[response]?.bind (·[response]?)) |
    return { out with reason := some 4 }
  let residual := c - 2*fitDot beta b + fitDot beta (matrix.map (fitDot beta))
  if residual ≤ 0 then return { out with reason := some 5 }
  let scatterGradient : Array Rat := terms.map fun e => match gramCell e with
    | some (i,j) => (if i == j then 1 else 2)*beta[i]!*beta[j]!
    | none => match e with
      | .responseProduct j k => if j == y && k == y then 1 else 0
      | _ => ((rhsCell e).map (fun i => (-2 : Rat) * beta[i]!)).getD 0
  let scatterRatio ← scale.mapM fun sigma => do
    let variance ← fitRound? (sigma*sigma*fitGradientVariance (fitPhysicalGradient rows scatterGradient) / residual^2)
    return variance.sqrt
  let out := { out with residualNoiseRatio := scatterRatio }
  if scatterRatio.any (· > 0.1) then return { out with reason := some 6 }
  let reason := if scale.isNone then some 7 else none
  return { out with samplingVariance := some (residual/df * fitDot a v), reason := reason }

end OpenDP
