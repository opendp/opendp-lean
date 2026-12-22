module

public import OpenDP.Measurements.FactorRows
public import OpenDP.Core.Transformation

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- Require lower-order terms so independent treatment contrasts determine
    an unambiguous hierarchical model basis. -/
def factorsHierarchical (factors : List FitFactor) (design : LinearFitDesign) : Bool :=
  factors.all fun f => design.terms.all fun term =>
    if !term.any (fun ref => ref.1 == f.column) then true else
    let lower := term.filter (fun ref => ref.1 != f.column)
    if lower.isEmpty then design.intercept else
      design.terms.any (fun other => normalizeLinearTerm other == normalizeLinearTerm lower)

/-- Expand independent public categorical fields in their declared order.
    Each expansion sees the preceding indicator fields, so interactions
    keep their products and treatment coding is determined by the terms
    already present in the design. -/
def expandFactors? (factors : List FitFactor)
    (domain : MomentDatasetDomain MomentFieldDomain) (design : LinearFitDesign) :
    Option LinearFitLayout := do
  let columns := factors.map (·.column)
  if factors.isEmpty || columns.eraseDups != columns ||
      (factors.length > 1 && (!design.intercept || !factorsHierarchical factors design)) ||
      !factors.all (fun f => f.validSlot domain.vector.elementDomain) then none else
  let mut layout : LinearFitLayout := ⟨domain,design⟩
  for factor in factors do
    layout ← factor.expand? layout.domain layout.design
  return layout

/-- Compose the existing certified one-hot row maps. Each map preserves
    symmetric distance, including on fixed-size datasets. -/
def makeFactorRows? (factors : List FitFactor)
    (domain : MomentDatasetDomain MomentFieldDomain) :
    Option (Transformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
      (MomentDatasetDomain MomentFieldDomain) SymmetricDistance) := do
  let f :: rest := factors | none
  let columns := factors.map (·.column)
  if columns.eraseDups != columns ||
      !factors.all (fun factor => factor.validSlot domain.vector.elementDomain) then none else
  let mut transform ← f.makeRows? domain
  for factor in rest do
    let next ← factor.makeRows? transform.outputDomain
    transform ← chain transform next
  return transform

/-- The order is part of the design identity: it determines the appended
    indicator field for each public categorical vocabulary. -/
structure FitFactorSet where
  factors : List FitFactor
  deriving DecidableEq

def FitFactorSet.fields (fs : FitFactorSet) (d : MomentFieldDomain) : MomentFieldDomain :=
  fs.factors.foldl (fun fields factor => factor.fields fields) d

def FitFactorSet.append (fs : FitFactorSet) (row : Array FloatArray) : Array FloatArray :=
  fs.factors.foldl (fun fields factor => factor.append fields) row

theorem FitFactorSet.append_member (fs : FitFactorSet) (d : MomentFieldDomain) (row : Array FloatArray)
    (hx : Domain.member d row) (hf : ∀ f ∈ fs.factors, f.other < f.width) :
    Domain.member (fs.fields d) (fs.append row) := by
  obtain ⟨fs⟩ := fs
  simp only [fields,append]
  induction fs generalizing d row with
  | nil => exact hx
  | cons f rest ih =>
    simp only [List.foldl_cons]
    exact ih _ _ (momentAppendField_member _ _ _ _ hx (f.row_member row (hf f (by simp))))
      (fun g hg => hf g (List.mem_cons_of_mem _ hg))

def FitFactorSet.validSlot (fs : FitFactorSet) (d : MomentFieldDomain) : Bool :=
  let columns := fs.factors.map (·.column)
  !columns.isEmpty && columns.eraseDups == columns && fs.factors.all (·.validSlot d)

def FitFactorSet.domain (fs : FitFactorSet) (d : MomentDatasetDomain MomentFieldDomain) :
    MomentDatasetDomain MomentFieldDomain :=
  momentDatasetDomain (fs.fields d.vector.elementDomain) d.maxRows d.vector.size.isSome

def FitFactorSet.expand? (fs : FitFactorSet) := expandFactors? fs.factors

def FitFactorSet.makeRows? (fs : FitFactorSet) := makeFactorRows? fs.factors

/-- Appended indicator lanes, in the same order as the certified row map. -/
def factorAxes (start : Nat) : List FitFactor → List (Nat × Nat)
  | [] => []
  | f :: rest => (start,f.width) :: factorAxes (start+1) rest

theorem factorAppend_prefix (fs : List FitFactor) (row : Array FloatArray) (i : Nat)
    (h : i < row.size) : momentField (fs.foldl (fun x f => f.append x) row) i = momentField row i := by
  induction fs generalizing row with
  | nil => rfl
  | cons f rest ih =>
    rw [List.foldl_cons,ih (f.append row) (by simpa [FitFactor.append] using Nat.lt_succ_of_lt h)]
    simp [FitFactor.append,momentField,Array.getElem?_push,h,Nat.ne_of_lt h]

/-- Each indicator is still one-hot after appending all later factors. -/
theorem factorAppend_oneHot (fs : List FitFactor) (d : MomentFieldDomain) (row : Array FloatArray)
    (hr : Domain.member d row) (valid : ∀ f ∈ fs, f.other < f.width) {axis : Nat × Nat}
    (ha : axis ∈ factorAxes d.fields.size fs) :
    ∃ k < axis.2, ∀ j, factorRead (fs.foldl (fun x f => f.append x) row) (axis.1,j) =
      if j = k then 1 else 0 := by
  induction fs generalizing d row with
  | nil => simp [factorAxes] at ha
  | cons f rest ih =>
    have hf := valid f (by simp)
    rcases List.mem_cons.mp ha with he | ht
    · subst axis
      let k := f.level (momentRowCoordinate (momentField row f.column) 0)
      refine ⟨k, f.level_lt _ hf, fun j => ?_⟩
      have hi : d.fields.size < (f.append row).size := by
        simp [FitFactor.append, ← hr.1]
      simp only [List.foldl_cons, factorRead, factorAppend_prefix rest (f.append row) _ hi]
      exact f.append_oneHot d row hr hf j
    · have hm : Domain.member (f.fields d) (f.append row) :=
        momentAppendField_member _ _ _ _ hr (f.row_member row hf)
      exact ih (f.fields d) (f.append row) hm (fun g hg => valid g (List.mem_cons_of_mem _ hg))
        (by simpa [FitFactor.fields] using ht)

/-- Reduce each declared factor once; only fields in `partition` are expanded
    when the statistic does not specify a level. -/
def factorSetPrimitives (partition : List Nat) : List (Nat × Nat) → LinearTerm → List LinearTerm
  | [], t => [t]
  | (field,width) :: axes, t =>
    (factorPrimitiveRefs field width t (partition.contains field)).flatMap (factorSetPrimitives partition axes)

theorem factorSetPrimitives_exact (partition : List Nat) (axes : List (Nat × Nat))
    (read : LinearFieldRef → Rat) (hot : ∀ (a : Nat × Nat), a ∈ axes →
      ∃ k < a.2, ∀ j, read (a.1,j) = if j = k then 1 else 0) (t : LinearTerm) :
    readLinearTerm read t = ((factorSetPrimitives partition axes t).map (readLinearTerm read)).sum := by
  induction axes generalizing t with
  | nil => simp [factorSetPrimitives]
  | cons a axes ih =>
    obtain ⟨k,hk,he⟩ := hot a (by simp)
    rw [factorPrimitiveRefs_oneHot a.1 a.2 t (partition.contains a.1) read k hk he]
    simp only [factorSetPrimitives]
    generalize factorPrimitiveRefs a.1 a.2 t (partition.contains a.1) = ts
    induction ts with
    | nil => simp
    | cons u rest hrest =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
      rw [← hrest,ih (fun a ha => hot a (List.mem_cons_of_mem _ ha)) u]

/-- Index the observed gate supports by their numeric monomial. Only covers
    already requested for that monomial are candidates for a partition. -/
structure FactorSetPlan where
  axes : List (Nat × Nat)
  ordered : List LinearTerm
  supports : Std.HashMap LinearTerm (List (List Nat))

def FactorSetPlan.split (axes : List (Nat × Nat)) (term : LinearTerm) : LinearTerm × List Nat :=
  let fields := axes.map Prod.fst
  (term.filter (fun r => !fields.contains r.1), fields.filter (fun i => term.any (fun r => r.1 == i)))

def factorSupportSubset (a b : List Nat) : Bool := a.all b.contains

def FactorSetPlan.build (axes : List (Nat × Nat)) (terms : List LinearTerm) : FactorSetPlan := Id.run do
  let mut supports : Std.HashMap LinearTerm (List (List Nat)) := {}
  let mut ordered := #[]
  for t in terms do
    if (factorSetPrimitives [] axes t).isEmpty then continue
    let (numeric,gate) := FactorSetPlan.split axes t
    if let some masks := supports[numeric]? then
      if !masks.any (factorSupportSubset gate) then
        supports := supports.insert numeric (gate :: masks.filter (fun m => !factorSupportSubset m gate))
    else
      ordered := ordered.push numeric
      supports := supports.insert numeric [gate]
  letI : Ord LinearFieldRef := lexOrd
  return ⟨axes,ordered.toList.mergeSort (fun a b => (compare a b).isLE),supports⟩

def FactorSetPlan.width (plan : FactorSetPlan) (mask : List Nat) : Nat :=
  ((plan.axes.filter (fun p => mask.contains p.1)).map Prod.snd).prod

def FactorSetPlan.partition (plan : FactorSetPlan) (term : LinearTerm) : List Nat :=
  let (numeric,gate) := FactorSetPlan.split plan.axes term
  (plan.supports[numeric]?.getD []).foldl (fun best mask =>
    if factorSupportSubset gate mask && best.all (fun b =>
      plan.width mask < plan.width b || (plan.width mask == plan.width b && (compare mask b).isLT))
    then some mask else best) (none : Option (List Nat)) |>.getD []

/-- Compile a tensor of indicators only for a maximal observed support. An
    unrelated response square (or other pooled-only term) remains one slot.
    Leave non-scalar numeric fields to the polynomial planner. -/
def FitFactorSet.fitRequests? (fs : FitFactorSet) (d : MomentFieldDomain) (start : Nat)
    (terms : List LinearTerm) : Option (List RowMomentRequest) := do
  let plan := FactorSetPlan.build (factorAxes start fs.factors) terms
  let mut blocks := #[]
  let mut width := 0
  let limit := 4 * terms.length
  for t in plan.ordered do
    if !t.all (fun (i,j) => j == 0 && d.fields[i]?.any (·.width == 1)) then none else
    for mask in (plan.supports[t]?.getD []).mergeSort (fun a b => (compare a b).isLE) do
      width := width + plan.width mask
      -- Do not materialize a large tensor for a sparse explicitly supplied design.
      if width > limit then none else
      blocks := blocks.push (⟨1,mask ++ t.map Prod.fst,.product⟩ : RowFieldBlock)
  return [.fields blocks.toList]

structure CertifiedFactorSetView (fs : FitFactorSet) (d : MomentFieldDomain)
    (physical : Array (MomentCoordinate (MomentFieldIndex (fs.fields d)))) (term : LinearTerm) where
  weights : List (Fin physical.size × Rat)
  sound : ∀ row, Domain.member d row →
    readLinearTerm (factorRead (fs.append row)) term =
      (weights.map (fun w => w.2 * physical[w.1.val].exact
        (fun i => (decodeFloat (momentFieldCoordinate (fs.fields d) (fs.append row) i)).getD 0))).sum

def certifyFactorSetView? (fs : FitFactorSet) (d : MomentFieldDomain)
    (valid : ∀ f ∈ fs.factors, f.other < f.width)
    (physical : Array (MomentCoordinate (MomentFieldIndex (fs.fields d))))
    (index : RowMonomialIndex) (partition : List Nat) (term : LinearTerm) :
    Option (CertifiedFactorSetView fs d physical term) := do
  let axes := factorAxes d.fields.size fs.factors
  let refs := factorSetPrimitives partition axes term
  match hp : refs.mapM (factorMoment? (fs.fields d)) with
  | none => none
  | some primitive => do
    let weights ← primitive.mapM (fun t => index.propose? (.term t))
    let checked ← certifyMomentLinearView? physical (.sum primitive) weights
    return ⟨checked.weights,fun row hr => by
      have hot := fun a ha => factorAppend_oneHot fs.factors d row hr valid (axis := a) ha
      have hs := factorSetPrimitives_exact partition axes (factorRead (fs.append row)) hot term
      exact hs.trans ((factorMoments_exact hp _).trans (checked.sound _))⟩

def factorSetViewRows? (fs : FitFactorSet) (d : MomentFieldDomain)
    (valid : ∀ f ∈ fs.factors, f.other < f.width)
    (physical : Array (MomentCoordinate (MomentFieldIndex (fs.fields d))))
    (terms : List LinearTerm) : Option (List (List (Nat × Rat))) := do
  let index := rowMonomialIndex physical
  let plan := FactorSetPlan.build (factorAxes d.fields.size fs.factors) terms
  terms.mapM fun t => do
    let direct := do
      let term ← factorMoment? (fs.fields d) t
      let (i,q) ← index.propose? (.term term)
      let v ← certifyMomentAlias? physical (.term term) i q
      return [(v.index.val,v.ratio)]
    direct <|> (do
      let view ← certifyFactorSetView? fs d valid physical index (plan.partition t) t
      return view.weights.map fun (i,q) => (i.val,q))

end OpenDP
