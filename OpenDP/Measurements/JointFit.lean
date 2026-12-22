module

public import OpenDP.Measurements.FitProjection

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- Joint layouts keep consumer requirements in the common mapped basis. -/
structure JointFitLayout where
  layouts : List LinearFitLayout
  mapping : Option FitRowMap := none
  vector : Option MomentFitLayout := none
  deriving DecidableEq

def FitConsumers.jointLayout? (consumers : FitConsumers) : Option JointFitLayout := do
  let first ← consumers.linear.head?
  let tags := consumers.linear.map LinearFitConsumer.tag ++ consumers.linear.flatMap LinearFitConsumer.auxiliary
  let input := first.tag.inputDomain
  if tags.any (fun tag => tag.inputDomain != input || tag.clip != first.clip) then none else
  let factors := tags.flatMap (fun tag => tag.factor.elim [] (·.factors))
  let factors := (factors.mergeSort (fun a b => a.column ≤ b.column)).eraseDups
  if (factors.map (·.column)).eraseDups.length != factors.length then none else
  let factor := if factors.isEmpty then none else some (⟨factors⟩ : FitFactorSet)
  let vector := consumers.vector.map Prod.fst
  if vector.any (fun v => v.domain != input || first.clip.isSome || factor.isSome) then none else
  let map : FitRowMap := ⟨input,first.tag.rowMap.clip,factor⟩
  if !map.valid then none else
  let layouts ← tags.mapM fun tag => do
    let .linear layout := tag.source | none
    let summary ← map.translateSummary? tag
    let design := { layout.design with terms := summary.features, responses := summary.responses, weight := summary.weight }
    let mapped : LinearFitLayout := ⟨map.outputDomain,design⟩
    if mapped.valid then some mapped else none
  return ⟨layouts, if map.mapped then some map else none, vector⟩

def JointFitLayout.domain? (joint : JointFitLayout) : Option (MomentDatasetDomain MomentFieldDomain) :=
  joint.layouts.head?.map (·.domain)

def JointFitLayout.valid (joint : JointFitLayout) : Bool :=
  match joint.layouts with
  | [] => false
  | first :: rest =>
    first.valid && joint.vector.all (fun v => joint.mapping.isNone && v.valid && v.domain == first.domain) &&
    joint.mapping.all (fun m => m.mapped && m.valid && m.outputDomain == first.domain &&
      joint.layouts.all (fun l =>
        let roles := l.design.responses ++ l.design.weight.toList
        roles.all (fun r => (r.index? m.inputDomain.vector.elementDomain).isSome) &&
          (roles ++ l.design.terms.flatten).all m.allows)) &&
      rest.all fun layout => layout.valid && layout.domain == first.domain

def JointFitLayout.inputDomain? (joint : JointFitLayout) : Option (MomentDatasetDomain MomentFieldDomain) := do
  let domain ← joint.domain?
  return joint.mapping.elim domain (·.inputDomain)

def JointFitLayout.monomials (joint : JointFitLayout) : List LinearTerm :=
  letI : Ord LinearFieldRef := lexOrd
  let terms := joint.layouts.flatMap (fun l => l.summaryLayout.monomials) ++
    joint.vector.toList.flatMap (·.summaryLayout.monomials)
  (terms.mergeSort (fun a b => compare a b != .gt)).eraseDups

def JointFitLayout.requests (joint : JointFitLayout) : List RowMomentRequest :=
  if let some vector := joint.vector then
    (FitLayout.vector vector).requests ++ joint.layouts.flatMap (fun l => (FitLayout.linear l).requests)
  else
    let fallback := fun () =>
      let blocks := joint.layouts.flatMap (fun l => l.featureBlocks ++ l.responseBlocks)
      (blocks.map fun block => RowMomentRequest.fields [block]) ++ [fitPolynomialRequest joint.monomials]
    match joint.mapping,joint.layouts with
    | some mapping@⟨_,none,some fs⟩, first :: _ =>
      let start := mapping.inputDomain.vector.elementDomain.fields.size
      if fs.factors.length == 1 then joint.layouts.flatMap (fun l => factorFitRequests l start) else
      (fs.fitRequests? first.fields start joint.monomials).getD (fallback ())
    | _,_ => fallback ()

def JointFitLayout.translated? (joint : JointFitLayout) (target : FitPlanLayout) : Option FitSummaryLayout := do
  let d ← joint.domain?
  let source := joint.mapping.getD ⟨d,none,none⟩
  source.translateSummary? target

structure JointFitBinding (joint : JointFitLayout) where
  width : Nat
  index : FitTermIndex joint.monomials
  select : FitPlanLayout → Option (Σ summary : FitSummaryLayout,
    FitSummarySelection joint.monomials width summary)

def JointFitLayout.bindSelection? (joint : JointFitLayout) : Option (JointFitBinding joint) := do
  if !joint.valid then none else
  let terms := joint.monomials
  let width := terms.length
  let index := FitTermIndex.build terms
  let domain ← joint.inputDomain?
  return ⟨width, index, fun target => do
    let summary ← joint.translated? target
    if summary.width != target.moments.summaryLayout.width ||
        !summary.publicMass.all (fun n => domain.vector.size == some n) then none else
    return ⟨summary, ← index.check? width summary⟩⟩

def JointFitLayout.selection? (joint : JointFitLayout) (target : FitPlanLayout) : Option (List Nat) := do
  let binding ← joint.bindSelection?
  return (← binding.select target).2.indices.map Fin.val

def JointFitBinding.summaryReader {joint : JointFitLayout} (binding : JointFitBinding joint) : FitSummaryReader :=
  ⟨binding.width, fun target => (binding.select target).map (·.2.indices)⟩

def JointFitLayout.summaryReader? (joint : JointFitLayout) : Option FitSummaryReader :=
  joint.bindSelection?.map (·.summaryReader)

def JointFitLayout.covers (joint : JointFitLayout) (c : FitConsumers) : Bool :=
  joint.summaryReader?.any c.coveredByReader

def JointFitLayout.selector? (joint : JointFitLayout) (data : Array (Option Rat)) :
    Option (FitPlanLayout → Option FitSummary) := do
  (← joint.summaryReader?).selector? data

/-- One checked row design and the summaries that share it. -/
inductive FitRowBlock where
  | single (layout : FitPlanLayout)
  | joint (layout : JointFitLayout)

def FitRowBlock.inputDomain? : FitRowBlock → Option (MomentDatasetDomain MomentFieldDomain)
  | .single l => some l.inputDomain
  | .joint l => l.inputDomain?

/-- The physical row compiler receives one checked basis and its ordered
    requests, independently of whether a single or joint schema supplied them. -/
structure FitRowWorkload where
  domain : MomentDatasetDomain MomentFieldDomain
  mapping : Option FitRowMap
  requests : List RowMomentRequest

def FitRowWorkload.inputDomain (w : FitRowWorkload) : MomentDatasetDomain MomentFieldDomain :=
  w.mapping.elim w.domain (·.inputDomain)

def FitRowWorkload.withExtras (w : FitRowWorkload) (terms : List LinearTerm) : FitRowWorkload :=
  if terms.isEmpty then w else {w with requests := w.requests ++ [fitPolynomialRequest terms]}

def FitRowBlock.workload? : FitRowBlock → Option FitRowWorkload
  | .single l => some ⟨l.moments.domain, if l.mapped then some l.rowMap else none, l.requests⟩
  | .joint l => do return ⟨← l.domain?, l.mapping, l.requests⟩

def FitRowBlock.factors : FitRowBlock → List FitFactor
  | .single l => l.factor.elim [] (·.factors)
  | .joint l => (l.mapping.bind (·.factor)).elim [] (·.factors)

def FitRowBlock.reader? : FitRowBlock → Option FitSummaryReader
  | .single l => some l.summaryReader
  | .joint l => l.summaryReader?

def FitConsumers.rowBlock? (c : FitConsumers) : Option FitRowBlock :=
  if let some l := c.coveringLayout? then some (.single l)
  else do
    let l ← c.jointLayout?
    if l.valid then some (.joint l) else none

/-- Build first-fit compatible blocks in canonical formula order. Block
    order is physical; consumer order remains in the specification. -/
def FitConsumers.rowBlocks? (c : FitConsumers) : Option (List FitRowBlock) := do
  let seed := { c with linear := [] }
  let mut blocks := if c.vector.isSome then [seed] else []
  for request in c.linear.mergeSort (fun a b => (compareFormulaLayouts a.tag b.tag).isLE) do
    let add (b : FitConsumers) := { b with linear := b.linear ++ [request] }
    if let some i := blocks.findIdx? (fun b => (add b).rowBlock?.isSome) then
      blocks := blocks.modify i add
    else
      blocks := blocks ++ [add { seed with vector := none }]
  blocks.mapM FitConsumers.rowBlock?

def fitRowBlocksReader? (blocks : List FitRowBlock) : Option FitSummaryReader := do
  let head :: rest ← blocks.mapM FitRowBlock.reader? | none
  return rest.foldl FitSummaryReader.append head

end OpenDP
