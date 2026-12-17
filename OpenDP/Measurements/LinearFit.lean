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

def DesignClip.valid (c : DesignClip) (design : LinearFitDesign) : Bool :=
  let p := design.terms.length
  0 < c.radius && c.radius ≤ momentMaxFinite && 0 < p &&
    c.center.size == p && c.scale.size == p && c.scale.all (0 < ·) &&
    (design.intercept || c.center.all (· == 0))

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

structure LinearFitState where
  rank : Nat
  intercept : Array Float
  coefficients : Array (Array Float)

/-- Decode the common statistics once and diagonalize the scatter once for
    every response and requested penalty. -/
def LinearFitLayout.fitSummary? (l : LinearFitLayout) (summary : FitSummary)
    (penalties : List Rat) (rawSpectrum : Option (Array MomentFitEigenpair) := none)
    (center : Option (Array Rat) := none) :
    Option (List LinearFitState) := do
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
  let spectrum ← rawSpectrum <|> fitSymmetricSpectrum? scatter
  penalties.mapM fun penalty => do
    let (rank,slopes) ← fitLinearSolve? spectrum penalty rhs
    let intercept ← (totals.zipWith (fun t b =>
      (t-fitDot sums b)/mass - (center.map (fitDot · b)).getD 0) slopes).mapM fitRound?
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

inductive FitLayout
  | vector (layout : MomentFitLayout)
  | linear (layout : LinearFitLayout)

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

structure FitConsumers where
  vector : Option (MomentFitLayout × List MomentFitModel)
  linear : List (LinearFitLayout × Rat)

def FitLayout.covers (source target : FitLayout) : Bool :=
  source.domain == target.domain && source.summaryLayout.covers target.summaryLayout

def FitConsumers.coveredBy (c : FitConsumers) (source : FitLayout) : Bool :=
  c.vector.all (fun (l,_) => source.covers (.vector l)) &&
    c.linear.all (fun (l,_) => source.covers (.linear l))

/-- Retain the formula encoding for equivalent mixed layouts. In a compatible
    mixed list the formula layouts can differ only in the intercept blocks,
    so all covering formula candidates describe the same ordered summary. -/
def FitConsumers.coveringLayout? (c : FitConsumers) : Option FitLayout :=
  let formulas := c.linear.map (fun pair => FitLayout.linear pair.1)
  let vector := c.vector.toList.map (fun pair => FitLayout.vector pair.1)
  (formulas ++ vector).find? c.coveredBy

def FitConsumers.fit? (c : FitConsumers) (s : FitSummary) (clip : Option DesignClip := none) :
    Option (List MomentFitState × List LinearFitState) := do
  if clip.isSome && c.vector.isSome then none else
  let s := clip.elim s (·.rescale s)
  let vector : Option (List MomentFitState × Option (Array MomentFitEigenpair)) ←
    c.vector.mapM fun (l,models) => do
      let stats ← s.vectorStatistics? l.fitResponse
      let raw ← if models.any MomentFitModel.needsRawSpectrum then (fitSpectrum? stats).map some
        else some none
      return (← fitMomentStates? stats models raw, raw)
  let mut linear : Array (Option LinearFitState) := Array.replicate c.linear.length none
  -- Coverage fixes the feature, response and weight identities. Only the
  -- intercept option can change the scatter within the formula requests.
  for intercept in [false,true] do
    let requests := c.linear.zipIdx |>.filter (fun ((l,_),_) => l.design.intercept == intercept)
    if let ((layout,_),_) :: _ := requests then
      let raw := if intercept then vector.bind Prod.snd else none
      let states ← layout.fitSummary? s (requests.map fun ((_,q),_) => q) raw (clip.map (·.center))
      for (((_,_),i),state) in requests.zip states do
        linear := linear.set! i (some state)
  return ((vector.map Prod.fst).getD [], ← linear.toList.mapM id)

end OpenDP
