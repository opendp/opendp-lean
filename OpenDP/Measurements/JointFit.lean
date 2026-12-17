module

public import OpenDP.Measurements.FitProjection

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- Joint layouts keep role-aware requirements in the common mapped basis. -/
structure JointFitLayout where
  layouts : List LinearFitLayout
  mapping : Option FitPlanLayout := none

def FitConsumers.jointLayout? (consumers : FitConsumers) : Option JointFitLayout := do
  if consumers.vector.isSome then none else
  let first ← consumers.linear.head?
  let tags := consumers.linear.map LinearFitConsumer.tag ++ consumers.linear.flatMap LinearFitConsumer.auxiliary
  let input := first.tag.inputDomain
  if tags.any (fun tag => tag.inputDomain != input || tag.clip != first.clip) then none else
  let factors := tags.flatMap (fun tag => tag.factor.elim [] (·.factors))
  let factors := (factors.mergeSort (fun a b => a.column ≤ b.column)).eraseDups
  if (factors.map (·.column)).eraseDups.length != factors.length then none else
  let factor := if factors.isEmpty then none else some (⟨factors⟩ : FitFactorSet)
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
  return ⟨layouts, if anchor.mapped then some anchor else none⟩

def JointFitLayout.valid (joint : JointFitLayout) : Bool :=
  match joint.layouts with
  | [] => false
  | first :: rest =>
    first.valid && joint.mapping.all (fun m => m.mapped && m.moments.domain == first.domain &&
      joint.layouts.all (fun l => (l.design.responses ++ l.design.weight.toList ++ l.design.terms.flatten).all
        (fun ref => m.factor.all (fun fs => fs.factors.all (fun f => ref.1 != f.column))))) &&
      rest.all fun layout => layout.valid && layout.domain == first.domain &&
        layout.design.weight == first.design.weight

def JointFitLayout.inputDomain? (joint : JointFitLayout) : Option (MomentDatasetDomain MomentFieldDomain) := do
  let first ← joint.layouts.head?
  return joint.mapping.elim first.domain (·.inputDomain)

def JointFitLayout.monomials (joint : JointFitLayout) : List LinearTerm :=
  letI : Ord LinearFieldRef := lexOrd
  let terms := joint.layouts.flatMap (fun l => l.summaryLayout.monomials)
  (terms.mergeSort (fun a b => compare a b != .gt)).eraseDups

def JointFitLayout.requests (joint : JointFitLayout) : List RowMomentRequest :=
  match joint.mapping with
  | some mapping@⟨_,none,some ⟨[_]⟩⟩ =>
    joint.layouts.flatMap (fun l => factorFitRequests l mapping.inputDomain.vector.elementDomain.fields.size)
  | _ =>
    let blocks := joint.layouts.flatMap fun l => l.featureBlocks ++ l.responseBlocks
    (blocks.map fun block => RowMomentRequest.fields [block]) ++ [fitPolynomialRequest joint.monomials]

def jointSelection? (first : LinearFitLayout) (entries : List FitSummaryEntry)
    (terms : List LinearTerm) (target : FitSummaryLayout) : Option (List Nat) := do
  if target.weight != first.design.weight || !target.entries.toList.all entries.contains then none else
  target.monomials.mapM fun term => terms.findIdx? (· == term)

def JointFitLayout.translated? (joint : JointFitLayout) (target : FitPlanLayout) : Option FitSummaryLayout := do
  let .linear _ := target.source | none
  let first ← joint.layouts.head?
  let source := joint.mapping.getD ⟨.linear first,none,none⟩
  source.translateSummary? target

def JointFitLayout.selection? (joint : JointFitLayout) (target : FitPlanLayout) : Option (List Nat) := do
  let first ← joint.layouts.head?
  if !joint.valid then none else
  let summary ← joint.translated? target
  if summary.width != target.moments.summaryLayout.width then none else
  jointSelection? first (joint.layouts.flatMap (·.summaryLayout.entries.toList)) joint.monomials summary

def JointFitLayout.selector? (joint : JointFitLayout) (data : Array Rat) :
    Option (FitPlanLayout → Option FitSummary) := do
  let first ← joint.layouts.head?
  let terms := joint.monomials
  if !joint.valid || data.size != terms.length then none else
  let entries := joint.layouts.flatMap (·.summaryLayout.entries.toList)
  return fun target => do
    let summary ← joint.translated? target
    if summary.width != target.moments.summaryLayout.width then none else
    let indices ← jointSelection? first entries terms summary
    let selected ← indices.toArray.mapM (data[·]?)
    target.moments.summaryLayout.decodeBlocks? selected

end OpenDP
