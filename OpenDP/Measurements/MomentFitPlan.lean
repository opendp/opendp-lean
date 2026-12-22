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

/-- Roles specify the block order, not the identity of a statistic. -/
inductive FitSummaryEntry
  | mass
  | featureSum (x : LinearTerm)
  | featureProduct (x y : LinearTerm)
  | responseSum (y : LinearFieldRef)
  | featureResponse (x : LinearTerm) (y : LinearFieldRef)
  | responseProduct (y z : LinearFieldRef)
  deriving BEq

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

/-- A read from a single summary or a joint union. Public mass comes from
    the common checked domain and occupies no coordinate here. -/
structure FitSummarySelection (terms : List LinearTerm) (width : Nat) (target : FitSummaryLayout) where
  indices : List (Fin width)
  reads : indices.map (fun i => terms[i.val]?) = target.monomials.map some
  source_width_eq : terms.length = width
  width_eq : indices.length = target.width

/-- Compile a source's ordered term index once. Aliases keep the first
    coordinate; readers still certify the actual ordered terms they select. -/
structure FitTermIndex (terms : List LinearTerm) where
  ordered : Array LinearTerm
  ordered_eq : ordered = terms.toArray
  positions : Std.HashMap LinearTerm Nat

def FitTermIndex.build (terms : List LinearTerm) : FitTermIndex terms :=
  ⟨terms.toArray,rfl,terms.zipIdx.foldl
    (fun (m : Std.HashMap LinearTerm Nat) (term,i) => if m.contains term then m else m.insert term i) {}⟩

/-- Locate a term in the source order, verifying the candidate coordinate. -/
def FitTermIndex.find? {terms : List LinearTerm} (index : FitTermIndex terms)
    (term : LinearTerm) : Option {i : Nat // terms[i]? = some term} := do
  let i ← index.positions[term]?
  if h : index.ordered[i]? = some term then
    some ⟨i,by simpa [index.ordered_eq] using h⟩
  else none

def FitTermIndex.check? {terms : List LinearTerm} (index : FitTermIndex terms)
    (width : Nat) (target : FitSummaryLayout) : Option (FitSummarySelection terms width target) := do
  let desired := target.monomials
  let indices ← desired.mapM fun term => do
    let i ← index.positions[term]?
    if h : i < width then some (⟨i,h⟩ : Fin width) else none
  if hr : indices.map (fun i => index.ordered[i.val]?) = desired.map some then
    if hn : index.ordered.size = width ∧ indices.length = target.width then
      some ⟨indices,by simpa [index.ordered_eq] using hr,by simpa [index.ordered_eq] using hn.1,hn.2⟩
    else none
  else none

def FitSummaryLayout.selection? (source target : FitSummaryLayout) :=
  (FitTermIndex.build source.monomials).check? source.width target

def fitReadSlots {width : Nat} (indices : List (Fin width))
    (data : Array α) (h : data.size = width) : Array α :=
  (indices.map fun i => data[i.val]'(Nat.lt_of_lt_of_eq i.isLt h.symm)).toArray

section

variable {terms : List LinearTerm} {width : Nat} {target : FitSummaryLayout}

def FitSummarySelection.read (p : FitSummarySelection terms width target)
    (data : Array α) (h : data.size = width) : Array α :=
  fitReadSlots p.indices data h

theorem FitSummarySelection.read_size (p : FitSummarySelection terms width target)
    (data : Array α) (h : data.size = width) : (p.read data h).size = target.width := by
  simpa [read,fitReadSlots] using p.width_eq

theorem FitSummarySelection.read_entry (p : FitSummarySelection terms width target)
    (data : Array α) (h : data.size = width) (j : Nat) (hj : j < p.indices.length) :
    (p.read data h)[j]'(by simpa [read,fitReadSlots] using hj) =
      data[p.indices[j].val]'(Nat.lt_of_lt_of_eq p.indices[j].isLt h.symm) := by
  simp [read,fitReadSlots]

def FitSummarySelection.read? (p : FitSummarySelection terms width target) (data : Array α) : Option (Array α) :=
  if h : data.size = width then some (p.read data h) else none

def LinearTerm.statistic (term : LinearTerm) (rows : List (LinearFieldRef → Rat)) : Rat :=
  (rows.map fun row => (term.map row).prod).sum

theorem normalizeLinearTerm_statistic (term : LinearTerm) (rows : List (LinearFieldRef → Rat)) :
    (normalizeLinearTerm term).statistic rows = term.statistic rows := by
  unfold LinearTerm.statistic
  congr 1
  apply List.map_congr_left
  intro row _
  exact ((List.mergeSort_perm term _).map row).prod_eq

/-- A source coordinate certified against a target term translated into
    the source field basis. The target term retains factor multiplicity. -/
structure TranslatedFitTermRead (source : List LinearTerm)
    (translate : LinearFieldRef → Option LinearFieldRef) (term : LinearTerm) where
  mapped : LinearTerm
  translation : term.mapM translate = some mapped
  slot : {i : Nat // source[i]? = some (normalizeLinearTerm mapped)}

def FitTermIndex.translate? {source : List LinearTerm} (index : FitTermIndex source)
    (translate : LinearFieldRef → Option LinearFieldRef) (term : LinearTerm) :
    Option (TranslatedFitTermRead source translate term) :=
  match h : term.mapM translate with
  | none => none
  | some mapped => (index.find? (normalizeLinearTerm mapped)).map (⟨mapped,h,·⟩)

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

/-- Read the target statistic on the same sample with matching operands.
    Normalization does not change the product, including repeated weights. -/
theorem TranslatedFitTermRead.read_statistic {source translate term}
    (r : TranslatedFitTermRead source translate term)
    (rows : List ((LinearFieldRef → Rat) × (LinearFieldRef → Rat)))
    (agree : ∀ row ∈ rows, ∀ x y, translate x = some y → row.1 x = row.2 y) :
    (source.map (·.statistic (rows.map Prod.snd)))[r.slot.val]? =
      some (term.statistic (rows.map Prod.fst)) := by
  simp only [List.getElem?_map,r.slot.property,Option.map_some,normalizeLinearTerm_statistic]
  congr 1
  unfold LinearTerm.statistic
  simp only [List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro row hm
  rw [translatedFitFactors _ _ (agree row hm) r.translation]

/-- Weighted products are preserved in target block order. -/
theorem FitSummarySelection.read_statistics (p : FitSummarySelection terms width target)
    (rows : List (LinearFieldRef → Rat)) :
    p.read (terms.map (·.statistic rows)).toArray (by simpa using p.source_width_eq) =
      target.entries.map (fun e => LinearTerm.statistic (target.weight.toList ++ e.term) rows) := by
  have lookup (i : Fin width) : terms[i.val]? = some (terms[i.val]'(p.source_width_eq.symm ▸ i.isLt)) :=
    getElem?_pos _ _ _
  apply Array.toList_inj.mp
  simpa [read, fitReadSlots, FitSummaryLayout.monomials, List.map_map, Function.comp_def, lookup,
    normalizeLinearTerm_statistic] using
    congrArg (List.map (fun t => (t.map (·.statistic rows)).getD 0)) p.reads

end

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
