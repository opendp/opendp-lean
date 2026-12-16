module

public import OpenDP.Measurements.MomentFitPlan

@[expose] public section

namespace OpenDP

set_option warningAsError true

abbrev LinearFieldRef := Nat × Nat
abbrev LinearTerm := List LinearFieldRef

def normalizeLinearTerm (term : LinearTerm) : LinearTerm :=
  term.mergeSort fun (a,i) (b,j) => a < b || (a == b && i ≤ j)

structure LinearFitDesign where
  responses : List LinearFieldRef
  terms : List LinearTerm
  intercept : Bool
  weight : Option LinearFieldRef
  deriving DecidableEq

def LinearFitDesign.normalize (design : LinearFitDesign) : LinearFitDesign :=
  { design with terms := (design.terms.map normalizeLinearTerm).eraseDups }

structure LinearFitLayout where
  domain : MomentDatasetDomain MomentFieldDomain
  design : LinearFitDesign
  deriving DecidableEq

def LinearFieldRef.index? (ref : LinearFieldRef) (d : MomentFieldDomain) :
    Option (MomentFieldIndex d) :=
  if h : ref.1 < d.fields.size then
    if hw : ref.2 < (d.fields[ref.1]'h).width then some ⟨⟨ref.1,h⟩,⟨ref.2,hw⟩⟩ else none
  else none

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

/-- Statistics in tagged release order. One weight multiplies each monomial. -/
def LinearFitLayout.monomials (l : LinearFitLayout) : List LinearTerm :=
  let s := l.design
  let xs := s.terms.toArray
  let interceptTerms := if s.intercept then
    (if l.publicMass.isSome then [] else [[]]) ++ s.terms ++ s.responses.map (fun y => [y])
    else []
  let gram := (fitUpperPairs xs.size).map fun (i,j) => xs[i]! ++ xs[j]!
  let cross := s.responses.flatMap (fun y => s.terms.map fun x => x ++ [y])
  (interceptTerms ++ gram ++ cross).map (fun term => normalizeLinearTerm (s.weight.toList ++ term))

/-- The complete feature vector can retain the compact Gram evaluator
    and its joint product certificate. Other terms use checked monomials. -/
def LinearFitLayout.compactFields (l : LinearFitLayout) : Option (List Nat) := do
  let [(x,0)] :: _ := l.design.terms | none
  let field ← l.fields.fields[x]?
  let expected := (List.range field.width).map (fun j => [(x,j)])
  if l.design.terms != expected then none else
  return (l.design.weight.toList.map Prod.fst) ++ [x]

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

def LinearFitLayout.blocks (l : LinearFitLayout) (off : Float) : List (Nat × List Nat × Float) :=
  (l.structuredBlocks off).getD (l.compactFields.toList.map (fun fields => (1,fields,off)))

def LinearFitLayout.physicalTerms (l : LinearFitLayout) (extra : List LinearTerm) :
    List LinearTerm :=
  let terms := l.monomials
  let p := l.design.terms.length
  let front := if l.design.intercept then
    l.publicMass.isNone.toNat + p + l.design.responses.length else 0
  let (linear,covered) := if (l.structuredBlocks 1).isSome then ([],terms)
    else if l.compactFields.isSome then
    let n := (fitUpperPairs p).length
    (terms.take front ++ terms.drop (front+n), (terms.drop front).take n)
    else (terms,[])
  (linear ++ (extra.map normalizeLinearTerm).filter (fun term => !covered.contains term)).eraseDups

def linearCoordinate? (d : MomentFieldDomain) (term : LinearTerm) :
    Option (MomentCoordinate (MomentFieldIndex d)) := do
  return .term ⟨1, ← term.mapM (·.index? d)⟩

structure LinearFitState where
  rank : Nat
  intercept : Array Float
  coefficients : Array (Array Float)

/-- Decode the common statistics once and diagonalize the scatter once for
    every response and requested penalty. -/
def LinearFitLayout.fit? (l : LinearFitLayout) (data : FloatArray) (penalties : List Rat) :
    Option (List LinearFitState) := do
  let z ← data.data.mapM decodeFloat
  let s := l.design
  let p := s.terms.length
  let r := s.responses.length
  let pairs := (fitUpperPairs p).toArray
  let mut mass := (1 : Rat)
  let mut sums := Array.replicate p (0 : Rat)
  let mut totals := Array.replicate r (0 : Rat)
  let mut offset := 0
  if s.intercept then
    let n ← l.publicMass.elim z[0]? (fun n => some (n : Rat))
    if s.weight.isSome && n ≤ 0 then none else pure ()
    mass := if s.weight.isSome then n else max 1 n
    let first := l.publicMass.isNone.toNat
    sums := z.extract first (first+p)
    totals := z.extract (first+p) (first+p+r)
    offset := first+p+r
  let crossStart := offset + pairs.size
  if z.size != crossStart+p*r then none else
  let mut scatter := Array.replicate p (Array.replicate p (0 : Rat))
  for ((i,j),q) in pairs.zip (z.extract offset crossStart) do
    let c := q-sums[i]!*sums[j]!/mass
    scatter := fitMatrixSet (fitMatrixSet scatter i j c) j i c
  let rhs := (List.range r).toArray.map fun j =>
    (z.extract (crossStart+j*p) (crossStart+(j+1)*p)).mapIdx fun i b =>
      b-sums[i]!*totals[j]!/mass
  let spectrum ← fitSymmetricSpectrum? scatter
  penalties.mapM fun penalty => do
    let (rank,slopes) ← fitLinearSolve? spectrum penalty rhs
    let intercept ← (totals.zipWith (fun t b => (t-fitDot sums b)/mass) slopes).mapM fitRound?
    let coefficients ← slopes.mapM (·.mapM fitRound?)
    return ⟨rank,intercept,coefficients⟩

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
