module

public import OpenDP.Measurements.MomentFitPlan

@[expose] public section

namespace OpenDP

set_option warningAsError true

structure LinearFitDesign where
  responses : List LinearFieldRef
  terms : List LinearTerm
  intercept : Bool
  weight : Option LinearFieldRef
  responseGram : Bool
  deriving DecidableEq

def LinearFitDesign.normalize (design : LinearFitDesign) : LinearFitDesign :=
  { design with terms := (design.terms.map normalizeLinearTerm).eraseDups }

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

def LinearFitLayout.fields (l : LinearFitLayout) : MomentFieldDomain := l.domain.vector.elementDomain

def LinearFitLayout.valid (l : LinearFitLayout) : Bool :=
  let s := l.design
  let predictors := s.terms.flatten
  let roles := s.responses ++ s.weight.toList
  (l.domain.vector.size.isNone || l.domain.vector.size == some l.domain.maxRows) &&
    !s.responses.isEmpty && roles.eraseDups == roles && (s.intercept || !s.terms.isEmpty) &&
    s.terms.all (!·.isEmpty) && (roles ++ predictors).all (fun ref => (ref.index? l.fields).isSome) &&
    predictors.all (fun ref => !roles.contains ref) &&
    s.weight.all (fun (i,_) => l.fields.fields[i]?.any (fun f => f.width == 1 && f.nonnegative))

def LinearFitLayout.publicMass (l : LinearFitLayout) : Option Nat :=
  if l.design.weight.isNone then l.domain.vector.size else none

def LinearFitLayout.summaryLayout (l : LinearFitLayout) : FitSummaryLayout :=
  let d := l.design
  ⟨d.terms, d.responses, d.weight, l.publicMass,
    (if d.intercept then [.mass,.featureSums,.responseSums] else []) ++
      [.featureGram,.featureResponse] ++ (if d.responseGram then [.responseGram] else [])⟩

/-- Recognize all components of a field in their declared order. -/
def LinearFitLayout.compactField (l : LinearFitLayout) (terms : List LinearTerm) : Option Nat := do
  let [(x,0)] :: _ := terms | none
  let field ← l.fields.fields[x]?
  if terms != (List.range field.width).map (fun j => [(x,j)]) then none else some x

/-- The complete feature vector can retain the compact Gram evaluator
    and its joint product certificate. Other terms use checked monomials. -/
def LinearFitLayout.compactFields (l : LinearFitLayout) : Option (List Nat) := do
  return l.design.weight.toList.map Prod.fst ++ [← l.compactField l.design.terms]

def LinearFitLayout.structuredBlocks (l : LinearFitLayout) : Option (List RowFieldBlock) := do
  let gram ← l.compactFields
  let x ← gram.getLast?
  let ys ← l.design.responses.mapM fun (i,_) => do
    let field ← l.fields.fields[i]?
    if field.width == 1 then some i else none
  let weights := l.design.weight.toList.map Prod.fst
  let product (fields : List Nat) : RowFieldBlock := ⟨1,fields,.product⟩
  let count := if l.publicMass.isSome then [] else [product weights]
  let sums := if l.design.intercept then
    count ++ [product gram] ++ ys.map (fun y => product (weights ++ [y])) else []
  return sums ++ [⟨1,gram,.compact rowGramOffScale⟩] ++ ys.map (fun y => product (weights ++ [x,y]))

def LinearFitLayout.featureBlocks (l : LinearFitLayout) : List RowFieldBlock :=
  l.structuredBlocks.getD (l.compactFields.toList.map (fun fields => ⟨1,fields,.compact rowGramOffScale⟩))

def LinearFitLayout.responseBlocks (l : LinearFitLayout) : List RowFieldBlock :=
  if l.design.responseGram then
    (l.compactField (l.design.responses.map (fun y => [y]))).toList.map fun y =>
      ⟨1,l.design.weight.toList.map Prod.fst ++ [y],.compact rowGramOffScale⟩
  else []

structure DesignClip where
  radius : Rat
  center : Array Rat
  scale : Array Rat
  deriving DecidableEq

def DesignClip.validWidth (c : DesignClip) (p : Nat) : Bool :=
  0 < c.radius && c.radius ≤ momentMaxFinite && 0 < p &&
    c.center.size == p && c.scale.size == p && c.scale.all (0 < ·)

def DesignClip.valid (c : DesignClip) (design : LinearFitDesign) : Bool :=
  c.validWidth design.terms.length && (design.intercept || c.center.all (· == 0))

def DesignClip.field (c : DesignClip) (p : Nat) : L2FloatRowDomain :=
  ⟨p,c.radius,false⟩

def LinearFitLayout.mapped (l : LinearFitLayout) (c : DesignClip) : LinearFitLayout :=
  let p := l.design.terms.length
  let i := l.fields.fields.size
  let fields : MomentFieldDomain := ⟨l.fields.fields.push (c.field p)⟩
  ⟨momentDatasetDomain fields l.domain.maxRows l.domain.vector.size.isSome,
    { l.design with terms := (List.range p).map (fun j => [(i,j)]) }⟩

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

def fitQuadraticSolve? (spectrum : Array MomentFitEigenpair) (penalty rhs : Array (Array Rat)) :
    Option (Nat × Array (Array Rat)) := do
  let alpha := penalty[0]?.bind (·[0]?) |>.getD 0
  if (penalty.mapIdx fun i row => row.mapIdx fun j q => q == (if i == j then alpha else 0)).all (·.all id) then
    return ← fitLinearSolve? spectrum alpha rhs
  let (rank,_) ← fitLinearSolve? spectrum 0 #[]
  let basis ← spectrum.mapM fun pair => do
    return (max 0 pair.value, ← pair.direction.mapM decodeFloat)
  let system := penalty.mapIdx fun i row => row.mapIdx fun j q =>
    basis.foldl (fun a (value,v) => a + value*v[i]!*v[j]!) q
  let (_,slopes) ← fitLinearSolve? (← fitSymmetricSpectrum? system) 0 rhs
  return (rank,slopes)

/-- Decode the common statistics once and diagonalize the scatter once for
    every response and requested penalty. -/
def LinearFitLayout.fitSummaries? (l : LinearFitLayout) (summary : FitSummary)
    (penalties : List Rat) (rawSpectrum : Option (Array MomentFitEigenpair) := none)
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
  let spectrum ← rawSpectrum <|> fitSymmetricSpectrum? scatter
  return penalties.map fun penalty => do
    let (rank,slopes) ← matrix.elim (fitLinearSolve? spectrum penalty rhs) (fun m => fitQuadraticSolve? spectrum m rhs)
    let intercept ← (totals.zipWith (fun t b =>
      (t-fitDot sums b)/mass - (center.map (fitDot · b)).getD 0) slopes).mapM fitRound?
    let coefficients ← slopes.mapM (·.mapM fitRound?)
    return ⟨rank,intercept,coefficients⟩

def LinearFitLayout.fitSummary? (l : LinearFitLayout) (summary : FitSummary)
    (penalties : List Rat) (rawSpectrum : Option (Array MomentFitEigenpair) := none)
    (center : Option (Array Rat) := none) (exactMass : Bool := false) :
    Option (List LinearFitState) := do
  (← l.fitSummaries? summary penalties rawSpectrum center exactMass).mapM id

def LinearFitLayout.fit? (l : LinearFitLayout) (data : FloatArray) (penalties : List Rat) :
    Option (List LinearFitState) := do
  l.fitSummary? (← l.summaryLayout.decode? data) penalties

def LinearFitState.predict? (state : LinearFitState) (terms : List LinearTerm)
    (row : Array FloatArray) : Option (Array Float) := do
  let x ← terms.toArray.mapM fun term => do
    let factors ← term.mapM fun (i,j) => do decodeFloat (← (← row[i]?)[j]?)
    return factors.prod
  let a ← state.intercept.mapM decodeFloat
  let coeff ← state.coefficients.mapM fun b => b.mapM decodeFloat
  if a.size != coeff.size || coeff.any (·.size != x.size) then none else
  (a.zipWith (fun t b => t+fitDot b x) coeff).mapM fitRound?

inductive FitLayout
  | vector (layout : MomentFitLayout)
  | linear (layout : LinearFitLayout)
  deriving DecidableEq

def FitLayout.domain : FitLayout → MomentDatasetDomain MomentFieldDomain
  | .vector l => l.domain
  | .linear l => l.domain

def FitLayout.summaryLayout : FitLayout → FitSummaryLayout
  | .vector l => l.summaryLayout
  | .linear l => l.summaryLayout

def fitPolynomialRequest (terms : List LinearTerm) : RowMomentRequest :=
  .polynomials (terms.map fun t => [⟨1,t⟩])

def FitLayout.requests : FitLayout → List RowMomentRequest
  | .vector l => l.blocks.map fun b => .fields [b]
  | .linear l =>
    let base := { l with design := { l.design with responseGram := false } }
    let features := l.featureBlocks
    let featureRequests := if features.isEmpty then [] else [.fields features]
    let fallback := if l.structuredBlocks.isSome then [] else [fitPolynomialRequest base.summaryLayout.monomials]
    let responses := l.responseBlocks
    let responseRequests := if !l.design.responseGram then [] else
      if !responses.isEmpty then [.fields responses] else
        let summary := { l.summaryLayout with blocks := [.responseGram] }
        summary.monomials.map fun t => fitPolynomialRequest [t]
    featureRequests ++ fallback ++ responseRequests

end OpenDP
