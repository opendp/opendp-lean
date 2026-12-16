module

public import OpenDP.Measurements.MomentFit
public import OpenDP.Transformations.CompactGram
public import Std.Data.HashMap

@[expose] public section

namespace OpenDP

set_option warningAsError true

abbrev LinearFieldRef := Nat × Nat
abbrev LinearTerm := List LinearFieldRef

def normalizeLinearTerm (term : LinearTerm) : LinearTerm :=
  term.mergeSort fun (a,i) (b,j) => a < b || (a == b && i ≤ j)

def LinearFieldRef.index? (ref : LinearFieldRef) (d : MomentFieldDomain) :
    Option (MomentFieldIndex d) :=
  if h : ref.1 < d.fields.size then
    if hw : ref.2 < (d.fields[ref.1]'h).width then some ⟨⟨ref.1,h⟩,⟨ref.2,hw⟩⟩ else none
  else none

def linearCoordinate? (d : MomentFieldDomain) (term : LinearTerm) :
    Option (MomentCoordinate (MomentFieldIndex d)) := do
  return .term ⟨1, ← term.mapM (·.index? d)⟩

def fitUpperPairs (p : Nat) : List (Nat × Nat) :=
  triangularTerms (fun i => (i,i)) Prod.mk (List.range p)

inductive FitSummaryBlock
  | mass | featureSums | featureSquares | featureGram
  | responseSums | featureResponse | responseGram
  deriving DecidableEq

/-- The selected blocks of [1,X,Y]ᵀW[1,X,Y], in tagged release order.
    The same block may have different physical coordinates and scales. -/
structure FitSummaryLayout where
  features : List LinearTerm
  responses : List LinearFieldRef
  weight : Option LinearFieldRef
  publicMass : Option Nat
  blocks : List FitSummaryBlock

structure FitSummary where
  mass : Option Rat := none
  featureSums : Option (Array Rat) := none
  featureSquares : Option (Array Rat) := none
  featureGram : Option (Array (Array Rat)) := none
  responseSums : Option (Array Rat) := none
  featureResponse : Option (Array (Array Rat)) := none
  responseGram : Option (Array (Array Rat)) := none

def FitSummaryLayout.covers (source target : FitSummaryLayout) : Bool :=
  source.features == target.features && source.weight == target.weight &&
    (target.responses.isEmpty || source.responses == target.responses) &&
    (target.publicMass.isNone || source.publicMass == target.publicMass) &&
    target.blocks.all (fun b =>
      source.blocks.contains b || (b == .featureSquares && source.blocks.contains .featureGram))

def FitSummaryLayout.termsFor (l : FitSummaryLayout) (block : FitSummaryBlock) : List LinearTerm :=
  let xs := l.features.toArray
  let ys := l.responses.toArray
  match block with
  | .mass => if l.publicMass.isSome then [] else [[]]
  | .featureSums => l.features
  | .featureSquares => l.features.map (fun t => t ++ t)
  | .featureGram => (fitUpperPairs xs.size).map fun (i,j) => xs[i]! ++ xs[j]!
  | .responseSums => l.responses.map (fun y => [y])
  | .featureResponse => l.responses.flatMap fun y => l.features.map fun x => x ++ [y]
  | .responseGram => (fitUpperPairs ys.size).map fun (i,j) => [ys[i]!,ys[j]!]

def FitSummaryLayout.monomials (l : FitSummaryLayout) : List LinearTerm :=
  (l.blocks.flatMap l.termsFor).map fun t => normalizeLinearTerm (l.weight.toList ++ t)

def FitSummaryLayout.blockWidth (l : FitSummaryLayout) (block : FitSummaryBlock) : Nat :=
  let p := l.features.length
  let r := l.responses.length
  match block with
  | .mass => l.publicMass.isNone.toNat
  | .featureSums | .featureSquares => p
  | .featureGram => p*(p+1)/2
  | .responseSums => r
  | .featureResponse => p*r
  | .responseGram => r*(r+1)/2

def FitSummaryLayout.width (l : FitSummaryLayout) : Nat :=
  (l.blocks.map l.blockWidth).sum

def fitSymmetricBlock (p : Nat) (values : Array Rat) : Array (Array Rat) := Id.run do
  let mut matrix := Array.replicate p (Array.replicate p 0)
  for ((i,j),v) in (fitUpperPairs p).toArray.zip values do
    matrix := fitMatrixSet (fitMatrixSet matrix i j v) j i v
  return matrix

/-- Reconstruct selected blocks before applying any solver safeguards. -/
def FitSummaryLayout.decode? (l : FitSummaryLayout) (data : FloatArray) : Option FitSummary := do
  if data.size != l.width then none else
  let z ← data.data.mapM decodeFloat
  let p := l.features.length
  let r := l.responses.length
  let mut offset := 0
  let mut summary : FitSummary := {}
  for block in l.blocks do
    let stop := offset + l.blockWidth block
    let q := z.extract offset stop
    summary ← match block with
      | .mass => do
        let n ← l.publicMass.elim q[0]? (fun n => some (n : Rat))
        pure { summary with mass := some n }
      | .featureSums => pure { summary with featureSums := some q }
      | .featureSquares => pure { summary with featureSquares := some q }
      | .featureGram =>
        let g := fitSymmetricBlock p q
        pure { summary with featureGram := some g, featureSquares := some (g.mapIdx fun i row => row[i]!) }
      | .responseSums => pure { summary with responseSums := some q }
      | .featureResponse =>
        let cross := (List.range r).toArray.map fun j => q.extract (j*p) ((j+1)*p)
        pure { summary with featureResponse := some cross }
      | .responseGram => pure { summary with responseGram := some (fitSymmetricBlock r q) }
    offset := stop
  return summary

/-- The vector fit's public roles and observation support. Solver options do
    not affect the encoding. -/
structure MomentFitLayout where
  domain : MomentDatasetDomain MomentFieldDomain
  feature : Nat
  response : Option Nat
  fullGram : Bool
  fitResponse : Bool
  responseGram : Bool
  deriving DecidableEq

def MomentFitLayout.fields (l : MomentFitLayout) : MomentFieldDomain :=
  l.domain.vector.elementDomain

def MomentFitLayout.width (l : MomentFitLayout) : Nat :=
  (l.fields.fields[l.feature]?.map (·.width)).getD 0

def MomentFitLayout.valid (l : MomentFitLayout) : Bool :=
  l.width > 0 && (l.domain.vector.size.isNone || l.domain.vector.size == some l.domain.maxRows) &&
    l.response.all (fun y => y != l.feature && l.fields.fields[y]?.any (·.width == 1)) &&
    (l.response.isSome == (l.fitResponse || l.responseGram)) && (!l.fitResponse || l.fullGram)

def MomentFitLayout.supports (l : MomentFitLayout) (models : List MomentFitModel) : Bool :=
  l.valid && !models.isEmpty && models.all (·.valid l.width) &&
    (l.fullGram || !models.any MomentFitModel.needsGram) &&
    (l.fitResponse || !models.any MomentFitModel.needsResponse)

def MomentFitLayout.summaryLayout (l : MomentFitLayout) : FitSummaryLayout :=
  ⟨(List.range l.width).map (fun j => [(l.feature,j)]),
    l.response.toList.map (fun y => (y,0)), none, l.domain.vector.size,
    [.mass, .featureSums, if l.fullGram then .featureGram else .featureSquares] ++
      (if l.fitResponse then [.responseSums,.featureResponse] else []) ++
      (if l.responseGram then [.responseGram] else [])⟩

def FitSummary.vectorStatistics? (s : FitSummary) (withResponse : Bool) : Option MomentFitStatistics := do
  let response ← if withResponse then do
    let totals ← s.responseSums
    let cross ← s.featureResponse
    some (some (← totals[0]?, ← cross[0]?))
  else some none
  return ⟨← s.mass, ← s.featureSums, ← s.featureSquares, s.featureGram, response⟩

def MomentFitLayout.decode? (l : MomentFitLayout) (data : FloatArray) : Option MomentFitStatistics := do
  if !l.valid then none else
  (← l.summaryLayout.decode? data).vectorStatistics? l.fitResponse

/-- Only the physical compact Gram uses an off-diagonal scale. -/
def MomentFitLayout.blocks (l : MomentFitLayout) (off : Float) : List (Nat × List Nat × Float) :=
  let y := l.response.getD 0
  l.summaryLayout.blocks.flatMap fun
    | .mass => if l.domain.vector.size.isSome then [] else [(0,[],0)]
    | .featureSums => [(0,[l.feature],0)]
    | .featureSquares => [(4,[l.feature],0)]
    | .featureGram => [(1,[l.feature],off)]
    | .responseSums => [(0,[y],0)]
    | .featureResponse => [(0,[l.feature,y],0)]
    | .responseGram => [(1,[y],off)]

def fitGramOffScale : Float := Float.ofBits 0x3ff6a09e667f3bcc

def fitMonomialKey {d : MomentFieldDomain} (xs : Multiset (MomentFieldIndex d)) : List Nat :=
  (xs.map (fun i => Nat.pair i.1.val i.2.val)).sort

/-- Locate candidates by their factors, then use the same exact alias
    checker as ordinary views. Each fitting statistic must be recoverable
    from a single physical coordinate with a nonzero rational ratio. -/
def checkFitMomentAliases? {d : MomentFieldDomain}
    (physical : Array (MomentCoordinate (MomentFieldIndex d)))
    (logical : List (MomentCoordinate (MomentFieldIndex d))) : Option (List (List (Nat × Rat))) := do
  let mut byFactors : Std.HashMap (List Nat) (Nat × Rat) := {}
  for i in [:physical.size] do
    let term ← physical[i]?
    if let [(q,xs)] := term.aliasTerms 1 then
      let key := fitMonomialKey xs
      -- Equal magnitudes retain the earlier physical coordinate.
      if q != 0 && (byFactors[key]?.all fun (_,previous) => |q| > |previous|) then
        byFactors := byFactors.insert key (i,q)
  logical.mapM fun term => do
    let [(q,xs)] := term.aliasTerms 1 | none
    let (i,s) ← byFactors[fitMonomialKey xs]?
    let view ← certifyMomentAlias? physical term i (q/s)
    return [(view.index.val,view.ratio)]

end OpenDP
