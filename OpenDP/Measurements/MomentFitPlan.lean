module

public import OpenDP.Measurements.MomentFit
public import OpenDP.Transformations.CompactGram
public import OpenDP.Transformations.MomentQuadratic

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

structure CertifiedMomentFitPlan (l : MomentFitLayout) where
  transformation : VerifiedTransformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
    FloatArrayDomain (L2Distance Rat)
  rows : List (List (Nat × Rat))

/-- Use the ordinary product layout and joint certificates for all models.
    Check logical unit scales and positions against the actual encoding. -/
def compileMomentFitPlan? (l : MomentFitLayout) : Option (CertifiedMomentFitPlan l) := do
  if !l.valid then none else
  let d := l.fields
  let field? (i : Nat) : Option (Fin d.fields.size) :=
    if h : i < d.fields.size then some ⟨i,h⟩ else none
  let x ← field? l.feature
  let y ← l.response.mapM field?
  let fixed := l.domain.vector.size.isSome
  let pre : List (MomentProductBlock d) := (if fixed then [] else [⟨1,[]⟩]) ++ [⟨1,[x]⟩]
  let post : List (MomentProductBlock d) := y.elim [] (fun j => [⟨1,[j]⟩,⟨1,[x,j]⟩])
  let diagonal := momentDiagonalGramEncoding d x 1
  -- The same binary64 off-diagonal scale used by shared compact Grams.
  let off := Float.ofBits 0x3ff6a09e667f3bcc
  let gram ← if l.fullGram then makeCompactGramEncoding? d x 1 off else some diagonal
  let blocks := certifyJointAngularMomentProducts d
    (pre.map MomentProductBlock.angular ++ [gram.angular] ++ post.map MomentProductBlock.angular)
  let physical := (blocks.flatMap CertifiedMomentBlock.terms).toArray
  let unscaled := if l.fullGram then compactGramTerms d x 1 1 [] else diagonal.terms
  let logical := pre.flatMap MomentProductBlock.terms ++ unscaled ++ post.flatMap MomentProductBlock.terms
  if physical.size != logical.length then none else
  let rows ← logical.zipIdx.mapM fun (term,i) => do
    let .term actual ← physical[i]? | none
    let q ← decodeFloat actual.scale
    if q = 0 then none else
    let view ← certifyMomentAlias? physical (.term term) i q⁻¹
    return [(view.index.val,view.ratio)]
  let tx ← makeCertifiedFieldBlocks? d l.domain.maxRows blocks fixed
  return ⟨tx,rows⟩

end OpenDP
