module

public import OpenDP.Measurements.MomentFit
public import OpenDP.Transformations.RowMomentPlan

@[expose] public section

namespace OpenDP

set_option warningAsError true

abbrev LinearFieldRef := RowFieldRef
abbrev LinearTerm := List LinearFieldRef

def normalizeLinearTerm (term : LinearTerm) : LinearTerm :=
  term.mergeSort fun (a,i) (b,j) => a < b || (a == b && i ≤ j)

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

/-- Keep the column identities and their roles even when distinct entries
    share a polynomial (for example, a squared predictor and a predictor sum). -/
inductive FitSummaryEntry
  | mass
  | featureSum (x : LinearTerm)
  | featureProduct (x y : LinearTerm)
  | responseSum (y : LinearFieldRef)
  | featureResponse (x : LinearTerm) (y : LinearFieldRef)
  | responseProduct (y z : LinearFieldRef)
  deriving DecidableEq, BEq, Hashable

def FitSummaryEntry.term : FitSummaryEntry → LinearTerm
  | .mass => []
  | .featureSum x => x
  | .featureProduct x y => x ++ y
  | .responseSum y => [y]
  | .featureResponse x y => x ++ [y]
  | .responseProduct y z => [y,z]

def FitSummaryLayout.entriesFor (l : FitSummaryLayout) (block : FitSummaryBlock) :
    List FitSummaryEntry :=
  letI : Ord LinearFieldRef := lexOrd
  let xs := l.features.toArray
  let ys := l.responses.toArray
  match block with
  | .mass => if l.publicMass.isSome then [] else [.mass]
  | .featureSums => l.features.map .featureSum
  | .featureSquares => l.features.map (fun x => .featureProduct x x)
  | .featureGram => (fitUpperPairs xs.size).map fun (i,j) =>
    let x := xs[i]!
    let y := xs[j]!
    if compare x y == .gt then .featureProduct y x else .featureProduct x y
  | .responseSums => l.responses.map .responseSum
  | .featureResponse => l.responses.flatMap fun y => l.features.map fun x => .featureResponse x y
  | .responseGram => (fitUpperPairs ys.size).map fun (i,j) =>
    let y := ys[i]!
    let z := ys[j]!
    if compare y z == .gt then .responseProduct z y else .responseProduct y z

def FitSummaryLayout.entries (l : FitSummaryLayout) : Array FitSummaryEntry :=
  (l.blocks.flatMap l.entriesFor).toArray

def FitSummaryLayout.monomials (l : FitSummaryLayout) : List LinearTerm :=
  l.entries.toList.map fun e => normalizeLinearTerm (l.weight.toList ++ e.term)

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

/-- Flat read indices, with their role-aware entries checked in target order.
    A public mass uses the tag, so it has no read index. -/
structure FitSummarySelection (source target : FitSummaryLayout) where
  indices : List (Fin source.width)
  reads : indices.map (fun i => source.entries[i.val]?) = target.entries.toList.map some
  source_width_eq : source.entries.size = source.width
  width_eq : indices.length = target.width
  weight_eq : source.weight = target.weight
  publicMass_eq : source.publicMass = target.publicMass

def FitSummaryLayout.selection? (source target : FitSummaryLayout) :
    Option (FitSummarySelection source target) := do
  if !target.features.all source.features.contains || !target.responses.all source.responses.contains ||
      target.features.eraseDups != target.features || target.responses.eraseDups != target.responses ||
      !target.blocks.all (fun b => source.blocks.contains b ||
        (b == .featureSquares && source.blocks.contains .featureGram)) then none else
  if hw : source.weight = target.weight then
    if hm : source.publicMass = target.publicMass then
      let entries := source.entries
      let desired := target.entries.toList
      let width := source.width
      let index := (entries.toList.zipIdx).foldl
        (fun (m : Std.HashMap FitSummaryEntry Nat) (entry,i) => m.insert entry i) {}
      let indices ← desired.mapM fun e => do
        let i ← index[e]?
        if h : i < width then some (⟨i,h⟩ : Fin source.width) else none
      if hr : indices.map (fun i => entries[i.val]?) = desired.map some then
        if hn : entries.size = width ∧ indices.length = target.width then
          some ⟨indices,hr,hn.1,hn.2,hw,hm⟩ else none
      else none
    else none
  else none

def FitSummaryLayout.covers (source target : FitSummaryLayout) : Bool :=
  (source.selection? target).isSome

def FitSummarySelection.read {source target : FitSummaryLayout} (p : FitSummarySelection source target)
    (data : Array α) (h : data.size = source.width) : Array α :=
  (p.indices.map fun i => data[i.val]'(Nat.lt_of_lt_of_eq i.isLt h.symm)).toArray

theorem FitSummarySelection.read_size {source target : FitSummaryLayout}
    (p : FitSummarySelection source target) (data : Array α) (h : data.size = source.width) :
    (p.read data h).size = target.width := by
  simpa [read] using p.width_eq

/-- The read operation preserves the source entry at each checked index. -/
theorem FitSummarySelection.read_entry {source target : FitSummaryLayout}
    (p : FitSummarySelection source target) (data : Array α) (h : data.size = source.width)
    (j : Nat) (hj : j < p.indices.length) :
    (p.read data h)[j]'(by simpa [read] using hj) =
      data[p.indices[j].val]'(Nat.lt_of_lt_of_eq p.indices[j].isLt h.symm) := by
  simp [read]

def FitSummarySelection.read? {source target : FitSummaryLayout}
    (p : FitSummarySelection source target) (data : Array α) : Option (Array α) :=
  if h : data.size = source.width then some (p.read data h) else none

def FitSummaryEntry.statistic (entry : FitSummaryEntry) (weight : Option LinearFieldRef)
    (rows : List (LinearFieldRef → Rat)) : Rat :=
  (rows.map fun row => ((weight.toList ++ entry.term).map row).prod).sum

/-- Each selected entry denotes the corresponding weighted row statistic
    in target order. A symmetric block uses one key per unordered pair. -/
theorem FitSummarySelection.statistic_reads {source target : FitSummaryLayout}
    (p : FitSummarySelection source target) (rows : List (LinearFieldRef → Rat)) :
    p.indices.map (fun i => source.entries[i.val]?.map (·.statistic source.weight rows)) =
      target.entries.toList.map (fun e => some (e.statistic target.weight rows)) := by
  rw [p.weight_eq]
  simpa [List.map_map, Function.comp_def] using
    congrArg (List.map (Option.map (·.statistic target.weight rows))) p.reads

theorem FitSummarySelection.read_statistics {source target : FitSummaryLayout}
    (p : FitSummarySelection source target) (rows : List (LinearFieldRef → Rat)) :
    p.read (source.entries.map (·.statistic source.weight rows)) (by simpa using p.source_width_eq) =
      target.entries.map (·.statistic target.weight rows) := by
  have entry (i : Fin source.width) : i.val < source.entries.size := p.source_width_eq.symm ▸ i.isLt
  have lookup (i : Fin source.width) : source.entries[i.val]? = some (source.entries[i.val]'(entry i)) :=
    getElem?_pos _ _ _
  apply Array.toList_inj.mp
  simpa [read, List.map_map, Function.comp_def, lookup] using
    congrArg (List.map (·.getD (0 : Rat))) (p.statistic_reads rows)

def fitSymmetricBlock (p : Nat) (values : Array Rat) : Array (Array Rat) := Id.run do
  let mut matrix := Array.replicate p (Array.replicate p 0)
  for ((i,j),v) in (fitUpperPairs p).toArray.zip values do
    matrix := fitMatrixSet (fitMatrixSet matrix i j v) j i v
  return matrix

/-- Reconstruct selected blocks before applying any solver safeguards. -/
def FitSummaryLayout.decodeStatistics? (l : FitSummaryLayout) (data : FloatArray) : Option (Array Rat) :=
  if data.size != l.width then none else
  data.data.mapM decodeFloat

def FitSummaryLayout.decodeBlocks? (l : FitSummaryLayout) (z : Array Rat) : Option FitSummary := do
  if z.size != l.width then none else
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

def FitSummaryLayout.decode? (l : FitSummaryLayout) (data : FloatArray) : Option FitSummary := do
  l.decodeBlocks? (← l.decodeStatistics? data)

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
def MomentFitLayout.blocks (l : MomentFitLayout) : List RowFieldBlock :=
  let y := l.response.getD 0
  l.summaryLayout.blocks.flatMap fun
    | .mass => if l.domain.vector.size.isSome then [] else [⟨1,[],.product⟩]
    | .featureSums => [⟨1,[l.feature],.product⟩]
    | .featureSquares => [⟨1,[l.feature],.diagonal⟩]
    | .featureGram => [⟨1,[l.feature],.compact rowGramOffScale⟩]
    | .responseSums => [⟨1,[y],.product⟩]
    | .featureResponse => [⟨1,[l.feature,y],.product⟩]
    | .responseGram => [⟨1,[y],.compact rowGramOffScale⟩]

/-- Rebind by logical monomial identity through the workload's checked
    basis. Ordinary workloads use the original single-coordinate aliases. -/
def checkFitMomentRows? {d : MomentFieldDomain}
    (physical : Array (MomentCoordinate (MomentFieldIndex d)))
    (basis : Std.HashMap (List Nat) (List (Nat × Rat)))
    (logical : List (MomentCoordinate (MomentFieldIndex d))) : Option (List (List (Nat × Rat))) := do
  let index := if basis.isEmpty then rowMonomialIndex physical else {}
  logical.mapM fun term => do
    if basis.isEmpty then
      let (i,q) ← index.propose? term
      let view ← certifyMomentAlias? physical term i q
      return [(view.index.val,view.ratio)]
    else
      let (key,scale) ← rowMonomial? term
      let weights ← basis[key]?
      match weights with
      | [(i,q)] =>
        let view ← certifyMomentAlias? physical term i (scale*q)
        return [(view.index.val,view.ratio)]
      | _ =>
        let view ← certifyMomentLinearView? physical term (weights.map fun (i,q) => (i,scale*q))
        return view.weights.map (fun (j,q) => (j.val,q))

end OpenDP
