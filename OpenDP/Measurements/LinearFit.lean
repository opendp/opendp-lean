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

def LinearFitLayout.structuredBlocks (l : LinearFitLayout) (off : Float) :
    Option (List (Nat × List Nat × Float)) := do
  let gram ← l.compactFields
  let x ← gram.getLast?
  let ys ← l.design.responses.mapM fun (i,_) => do
    let field ← l.fields.fields[i]?
    if field.width == 1 then some i else none
  let weights := l.design.weight.toList.map Prod.fst
  let count := if l.publicMass.isSome then [] else [(0,weights,0)]
  let sums := if l.design.intercept then
    count ++ [(0,gram,0)] ++ ys.map (fun y => (0,weights ++ [y],0)) else []
  return sums ++ [(1,gram,off)] ++ ys.map (fun y => (0,weights ++ [x,y],0))

def LinearFitLayout.featureBlocks (l : LinearFitLayout) (off : Float) :
    List (Nat × List Nat × Float) :=
  (l.structuredBlocks off).getD (l.compactFields.toList.map (fun fields => (1,fields,off)))

def LinearFitLayout.responseBlocks (l : LinearFitLayout) (off : Float) :
    List (Nat × List Nat × Float) :=
  if l.design.responseGram then
    (l.compactField (l.design.responses.map (fun y => [y]))).toList.map fun y =>
      (1,l.design.weight.toList.map Prod.fst ++ [y],off)
  else []

structure LinearFitState where
  rank : Nat
  intercept : Array Float
  coefficients : Array (Array Float)

/-- Decode the common statistics once and diagonalize the scatter once for
    every response and requested penalty. -/
def LinearFitLayout.fitSummary? (l : LinearFitLayout) (summary : FitSummary)
    (penalties : List Rat) : Option (List LinearFitState) := do
  let s := l.design
  let p := s.terms.length
  let r := s.responses.length
  let gram ← summary.featureGram
  let cross ← summary.featureResponse
  let (mass,sums,totals) ← if s.intercept then do
    let n ← summary.mass
    if s.weight.isSome && n ≤ 0 then none else
    some (if s.weight.isSome then n else max 1 n, ← summary.featureSums, ← summary.responseSums)
  else some (1, Array.replicate p 0, Array.replicate r 0)
  let scatter := gram.mapIdx fun i row =>
    row.mapIdx fun j q => q-sums[i]!*sums[j]!/mass
  let rhs := cross.mapIdx fun j row =>
    row.mapIdx fun i b => b-sums[i]!*totals[j]!/mass
  let spectrum ← fitSymmetricSpectrum? scatter
  penalties.mapM fun penalty => do
    let (rank,slopes) ← fitLinearSolve? spectrum penalty rhs
    let intercept ← (totals.zipWith (fun t b => (t-fitDot sums b)/mass) slopes).mapM fitRound?
    let coefficients ← slopes.mapM (·.mapM fitRound?)
    return ⟨rank,intercept,coefficients⟩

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

end OpenDP
