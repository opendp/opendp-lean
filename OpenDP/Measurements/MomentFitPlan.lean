module

public import OpenDP.Measurements.MomentFit
public import OpenDP.Transformations.CompactGram
public import Std.Data.HashMap

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- Public roles and observation support together identify the logical
    fitting statistics. Solver options do not affect the encoding. -/
structure MomentFitLayout where
  domain : MomentDatasetDomain MomentFieldDomain
  feature : Nat
  response : Option Nat
  fullGram : Bool
  deriving DecidableEq

def MomentFitLayout.fields (l : MomentFitLayout) : MomentFieldDomain :=
  l.domain.vector.elementDomain

def MomentFitLayout.width (l : MomentFitLayout) : Nat :=
  (l.fields.fields[l.feature]?.map (·.width)).getD 0

def MomentFitLayout.valid (l : MomentFitLayout) : Bool :=
  l.width > 0 && (l.domain.vector.size.isNone || l.domain.vector.size == some l.domain.maxRows) &&
    l.response.all (fun y => y != l.feature && l.fields.fields[y]?.any (·.width == 1)) &&
    (l.response.isNone || l.fullGram)

def MomentFitLayout.supports (l : MomentFitLayout) (models : List MomentFitModel) : Bool :=
  l.valid && !models.isEmpty && models.all (·.valid l.width) &&
    (l.fullGram || !models.any MomentFitModel.needsGram) &&
    (l.response.isSome || !models.any MomentFitModel.needsResponse)

def fitUpperPairs (p : Nat) : List (Nat × Nat) :=
  triangularTerms (fun i => (i,i)) Prod.mk (List.range p)

def MomentFitLayout.decode? (l : MomentFitLayout) (data : FloatArray) :
    Option MomentFitStatistics := do
  if !l.valid then none else
  let z ← data.data.mapM decodeFloat
  let p := l.width
  let fixed := l.domain.vector.size
  let offset := if fixed.isSome then 0 else 1
  let count ← fixed.elim z[0]? (fun n => some (n : Rat))
  let sums := z.extract offset (offset+p)
  let pairs := if l.fullGram then fitUpperPairs p else (List.range p).map (fun i => (i,i))
  let qStart := offset+p
  let endGram := qStart+pairs.length
  if z.size != endGram+(if l.response.isSome then 1+p else 0) then none else
  let q := z.extract qStart endGram
  let (diag,gram) := if l.fullGram then Id.run do
    let mut matrix := Array.replicate p (Array.replicate p (0 : Rat))
    for ((i,j),v) in pairs.toArray.zip q do
      matrix := fitMatrixSet (fitMatrixSet matrix i j v) j i v
    return (matrix.mapIdx (fun i row => row[i]!),some matrix)
  else (q,none)
  let response ← if l.response.isSome then
    some (some (← z[endGram]?, z.extract (endGram+1) z.size))
  else some none
  return ⟨count,sums,diag,gram,response⟩

/-- Requests in the tagged statistics order, expressed as ordinary field
    blocks. Only the physical compact Gram uses an off-diagonal scale. -/
def MomentFitLayout.blocks (l : MomentFitLayout) (off : Float) : List (Nat × List Nat × Float) :=
  (if l.domain.vector.size.isSome then [] else [(0,[],0)]) ++
  [(0,[l.feature],0), (if l.fullGram then (1,[l.feature],off) else (4,[l.feature],0))] ++
  l.response.elim [] (fun y => [(0,[y],0),(0,[l.feature,y],0)])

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
