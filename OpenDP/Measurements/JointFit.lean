module

public import OpenDP.Measurements.FitProjection

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- A joint release keeps each requested role-aware layout while sharing
    equal physical monomials between equations. -/
structure JointFitLayout where
  layouts : List LinearFitLayout

def FitConsumers.jointLayout? (consumers : FitConsumers) : Option JointFitLayout := do
  if consumers.vector.isSome || consumers.linear.any (fun c => c.clip.isSome || c.factor.isSome) then none else
  let extras := consumers.linear.flatMap fun c => c.auxiliary.filterMap fun tag =>
    match tag.source with
    | .linear layout => some layout
    | _ => none
  let joint := JointFitLayout.mk (consumers.linear.map (·.layout) ++ extras)
  if joint.layouts.isEmpty then none else some joint

def JointFitLayout.valid (joint : JointFitLayout) : Bool :=
  match joint.layouts with
  | [] => false
  | first :: rest =>
    first.valid && rest.all fun layout =>
      layout.valid && layout.domain == first.domain &&
        layout.design.weight == first.design.weight

def JointFitLayout.monomials (joint : JointFitLayout) : List LinearTerm :=
  letI : Ord LinearFieldRef := lexOrd
  let terms := joint.layouts.flatMap (fun l => l.summaryLayout.monomials)
  (terms.mergeSort (fun a b => compare a b != .gt)).eraseDups

/-- Retain compact field certificates, and request scalar views only for
    coordinates that those blocks do not already provide. The row planner
    checks and deduplicates all aliases against the physical coordinates. -/
def JointFitLayout.requests (joint : JointFitLayout) : List RowMomentRequest :=
  let blocks := joint.layouts.flatMap fun l => l.featureBlocks ++ l.responseBlocks
  (blocks.map fun block => RowMomentRequest.fields [block]) ++
    [fitPolynomialRequest joint.monomials]

/-- Select only entries that were requested with the same statistical role.
    Physical aliases are shared after this check. -/
def jointSelection? (first : LinearFitLayout) (entries : List FitSummaryEntry)
    (terms : List LinearTerm) (target : LinearFitLayout) :
    Option (List Nat) := do
  if !target.valid || target.domain != first.domain ||
      target.design.weight != first.design.weight then none else
  let desired := target.summaryLayout.entries.toList
  if !desired.all entries.contains then none else
  target.summaryLayout.monomials.mapM fun term => terms.findIdx? (· == term)

def JointFitLayout.selection? (joint : JointFitLayout) (target : LinearFitLayout) :
    Option (List Nat) := do
  let first ← joint.layouts.head?
  if !joint.valid then none else
  jointSelection? first (joint.layouts.flatMap (·.summaryLayout.entries.toList)) joint.monomials target

/-- Prepare the joint coordinate order and roles once for all consumers. -/
def JointFitLayout.selector? (joint : JointFitLayout) (data : Array Rat) :
    Option (LinearFitLayout → Option FitSummary) := do
  let first ← joint.layouts.head?
  let terms := joint.monomials
  if !joint.valid || data.size != terms.length then none else
  let entries := joint.layouts.flatMap (·.summaryLayout.entries.toList)
  return fun target => do
    let indices ← jointSelection? first entries terms target
    let selected ← indices.toArray.mapM (data[·]?)
    target.summaryLayout.decodeBlocks? selected

def JointFitLayout.selectSummary? (joint : JointFitLayout) (target : LinearFitLayout)
    (data : Array Rat) : Option FitSummary := do
  if data.size != joint.monomials.length then none else
  let indices ← joint.selection? target
  let selected ← indices.toArray.mapM (data[·]?)
  target.summaryLayout.decodeBlocks? selected

end OpenDP
