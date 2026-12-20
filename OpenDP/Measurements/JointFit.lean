module

public import OpenDP.Measurements.FitProjection

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- Joint layouts keep consumer requirements in the common mapped basis. -/
structure JointFitLayout where
  layouts : List LinearFitLayout
  mapping : Option FitPlanLayout := none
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
  let domain := factor.elim input (·.domain input)
  -- The tag reader expects a valid linear layout. Use a deterministic
  -- response to encode the map, without adding its statistics to the union.
  let responses := tags.flatMap (·.source.summaryLayout.responses)
  let y ← (responses.mergeSort (fun a b => (@compare _ lexOrd a b).isLE)).head?
  let terms := if first.clip.isSome then first.layout.design.terms else []
  let anchor : FitPlanLayout := ⟨.linear ⟨domain,⟨[y],terms,true,none,false⟩⟩,first.clip,factor⟩
  let layouts ← tags.mapM fun tag => do
    let .linear layout := tag.source | none
    let summary ← anchor.translateSummary? tag
    let design := { layout.design with terms := summary.features, responses := summary.responses, weight := summary.weight }
    let mapped : LinearFitLayout := ⟨anchor.moments.domain,design⟩
    if mapped.valid then some mapped else none
  return ⟨layouts, if anchor.mapped then some anchor else none, vector⟩

def JointFitLayout.domain? (joint : JointFitLayout) : Option (MomentDatasetDomain MomentFieldDomain) :=
  joint.layouts.head?.map (·.domain)

def JointFitLayout.valid (joint : JointFitLayout) : Bool :=
  match joint.layouts with
  | [] => false
  | first :: rest =>
    first.valid && joint.vector.all (fun v => joint.mapping.isNone && v.valid && v.domain == first.domain) &&
    joint.mapping.all (fun m => m.mapped && m.moments.domain == first.domain &&
      joint.layouts.all (fun l => (l.design.responses ++ l.design.weight.toList ++ l.design.terms.flatten).all
        (fun ref => m.factor.all (fun fs => fs.factors.all (fun f => ref.1 != f.column))))) &&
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
  else match joint.mapping with
  | some mapping@⟨_,none,some ⟨[_]⟩⟩ =>
    joint.layouts.flatMap (fun l => factorFitRequests l mapping.inputDomain.vector.elementDomain.fields.size)
  | _ =>
    let blocks := joint.layouts.flatMap (fun l => l.featureBlocks ++ l.responseBlocks)
    (blocks.map fun block => RowMomentRequest.fields [block]) ++ [fitPolynomialRequest joint.monomials]

def JointFitLayout.translated? (joint : JointFitLayout) (target : FitPlanLayout) : Option FitSummaryLayout := do
  if joint.mapping.isSome && (match target.source with | .vector _ => true | _ => false) then none else
  let first ← joint.layouts.head?
  let source := joint.mapping.getD ⟨.linear first,none,none⟩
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
  ⟨binding.width, fun target => do
    let ⟨_,read⟩ ← binding.select target
    return fun data => do
      let selected ← read.read? data
      target.moments.summaryLayout.decodeBlocks? (← selected.mapM id)⟩

def JointFitLayout.summaryReader? (joint : JointFitLayout) : Option FitSummaryReader :=
  joint.bindSelection?.map (·.summaryReader)

def JointFitLayout.covers (joint : JointFitLayout) (c : FitConsumers) : Bool :=
  joint.summaryReader?.any c.coveredByReader

def JointFitLayout.selector? (joint : JointFitLayout) (data : Array (Option Rat)) :
    Option (FitPlanLayout → Option FitSummary) := do
  (← joint.summaryReader?).selector? data

end OpenDP
