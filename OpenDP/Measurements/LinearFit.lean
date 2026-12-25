module

public import OpenDP.Measurements.FloatMatrix
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import OpenDP.Transformations.MomentBatch
public import Std.Data.HashMap

@[expose] public section

/-!
# Linear fits

Field references and fit summaries, then the linear fit design, layout and state.
-/

/-! ## Field references and summaries -/

namespace OpenDP

set_option warningAsError true

abbrev LinearFieldRef := Nat × Nat
abbrev LinearTerm := List LinearFieldRef

structure FitSummary where
  mass : Option Rat := none
  featureSums : Option (Array Rat) := none
  featureSquares : Option (Array Rat) := none
  featureGram : Option (Array (Array Rat)) := none
  responseSums : Option (Array Rat) := none
  featureResponse : Option (Array (Array Rat)) := none
  responseGram : Option (Array (Array Rat)) := none

section

variable {terms : List LinearTerm} {width : Nat} {target : FitSummaryLayout}

private theorem translatedFitFactors {translate : LinearFieldRef → Option LinearFieldRef}
    (targetRow sourceRow : LinearFieldRef → Rat)
    (agree : ∀ x y, translate x = some y → targetRow x = sourceRow y)
    {term mapped : LinearTerm} (h : term.mapM translate = some mapped) :
    term.map targetRow = mapped.map sourceRow := by
  induction term generalizing mapped with
  | nil => simpa using congrArg (Option.map (List.map sourceRow)) h
  | cons x xs ih =>
    cases hx : translate x with
    | none => simp [List.mapM_cons,hx] at h
    | some y =>
      cases hxs : xs.mapM translate with
      | none => simp [List.mapM_cons,hx,hxs] at h
      | some ys =>
        simp [List.mapM_cons,hx,hxs] at h
        subst mapped
        simp [agree x y hx,ih hxs]

end

end OpenDP

/-! ## Designs, layouts and states -/

namespace OpenDP

set_option warningAsError true

structure LinearFitDesign where
  responses : List LinearFieldRef
  terms : List LinearTerm
  intercept : Bool
  weight : Option LinearFieldRef
  responseGram : Bool
  deriving DecidableEq

/-- Formula eligibility only. Sample, penalty, and solver requirements are
    checked independently by the relevant planners and readers. -/
inductive LinearFitFamily where
  | leastSquares
  | offset
  | instrumental
  | panel
  | covariance

def LinearFitDesign.eligible (s : LinearFitDesign) : LinearFitFamily → Bool
  | .leastSquares => true
  | .offset => s.responses.length == 1
  | .instrumental => s.weight.isNone
  | .panel | .covariance => s.weight.isNone && s.responses.length == 1

/-- Preserve the distinct intercept policies. Grouped fits retain positive
    sub-unit counts, while ordinary unweighted fits floor at one. A private
    weight sum may not be replaced by a count or floored to make a fit succeed. -/
inductive LinearCenteringMass where
  | rowCount
  | groupedCount
  | weightSum

def LinearFitDesign.centeringMass (s : LinearFitDesign) (exactCount : Bool) : LinearCenteringMass :=
  if s.weight.isSome then .weightSum else if exactCount then .groupedCount else .rowCount

def LinearCenteringMass.denominator? (policy : LinearCenteringMass) (mass : Option Rat) : Option Rat := do
  let n ← mass
  match policy with
  | .weightSum => if 0 < n then some n else none
  | .groupedCount => some (if 0 < n then n else 1)
  | .rowCount => some (max 1 n)

/-- Status is about the observed mass, not a possibly floored denominator.
    An unrequested mass (e.g. a no-intercept formula) is not a failure. -/
def FitSummary.hasNonpositiveMass (s : FitSummary) : Bool := s.mass.any (· ≤ 0)

def linearCenteredGram (gram : Array (Array Rat)) (sums : Array Rat) (mass : Rat) : Array (Array Rat) :=
  gram.mapIdx fun i row => row.mapIdx fun j q => q-sums[i]!*sums[j]!/mass

structure LinearFitLayout where
  domain : MomentDatasetDomain MomentFieldDomain
  design : LinearFitDesign
  deriving DecidableEq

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

structure LinearFitState where
  rank : Nat
  intercept : Array Float
  coefficients : Array (Array Float)

/-- Check the public matrix exactly over decoded binary64 rationals. A zero
    pivot in a PSD Schur complement must have a zero remaining row. -/
def validQuadraticPenalty (p : Nat) (penalty : Array (Array Rat)) : Bool := Id.run do
  if penalty.size != p || penalty.any (·.size != p) then return false
  let mut a := penalty
  for i in [:p] do
    for j in [i+1:p] do
      if (penalty[i]!)[j]! != (penalty[j]!)[i]! then return false
    let pivot := (a[i]!)[i]!
    if pivot < 0 then return false
    if pivot == 0 then
      if (a[i]!.extract (i+1) p).any (· != 0) then return false
    else
      for j in [i+1:p] do
        a := a.modify j fun row => row.mapIdx fun k q =>
          if i < k then q - row[i]! * (a[i]!)[k]! / pivot else q
  return true

def fitQuadraticSolve? (spectrum : Array Eigenpair) (penalty rhs : Array (Array Rat)) :
    Option (Nat × Array (Array Rat)) := do
  let alpha := penalty[0]?.bind (·[0]?) |>.getD 0
  if (penalty.mapIdx fun i row => row.mapIdx fun j q => q == (if i == j then alpha else 0)).all (·.all id) then
    return ← spectralSolve? spectrum alpha rhs
  let (rank,_) ← spectralSolve? spectrum 0 #[]
  let basis ← spectrum.mapM fun pair => do
    return (max 0 pair.value, ← pair.direction.mapM decodeFloat)
  let system := penalty.mapIdx fun i row => row.mapIdx fun j q =>
    basis.foldl (fun a (value,v) => a + value*v[i]!*v[j]!) q
  let (_,slopes) ← spectralSolve? (← symmetricSpectrum? system) 0 rhs
  return (rank,slopes)

/-- Decode the common statistics once and diagonalize the scatter once for
    every response and requested penalty. -/
def LinearFitLayout.fitSummaries? (l : LinearFitLayout) (summary : FitSummary)
    (penalties : List Rat) (rawSpectrum : Option (Array Eigenpair) := none)
    (center : Option (Array Rat) := none) (exactMass : Bool := false)
    (matrix : Option (Array (Array Rat)) := none) : Option (List (Option LinearFitState)) := do
  let s := l.design
  let p := s.terms.length
  let r := s.responses.length
  let gram ← summary.featureGram
  let cross ← summary.featureResponse
  let (mass,sums,totals) ← if s.intercept then do
    some (← (s.centeringMass exactMass).denominator? summary.mass, ← summary.featureSums, ← summary.responseSums)
  else some (1, Array.replicate p 0, Array.replicate r 0)
  let scatter := linearCenteredGram gram sums mass
  let rhs := cross.mapIdx fun j row =>
    row.mapIdx fun i b => b-sums[i]!*totals[j]!/mass
  let spectrum ← rawSpectrum <|> symmetricSpectrum? scatter
  return penalties.map fun penalty => do
    let (rank,slopes) ← matrix.elim (spectralSolve? spectrum penalty rhs) (fun m => fitQuadraticSolve? spectrum m rhs)
    let intercept ← (totals.zipWith (fun t b =>
      (t-ratDot sums b)/mass - (center.map (ratDot · b)).getD 0) slopes).mapM ratToFloat?
    let coefficients ← slopes.mapM (·.mapM ratToFloat?)
    return ⟨rank,intercept,coefficients⟩

end OpenDP
