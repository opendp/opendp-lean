module

public import OpenDP.Measurements.MultipleFactorRows
public import OpenDP.Measurements.IVFit

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- Public formula after syntax parsing, before expansion or normalization.
    Retain term order and multiplicity until the role checks have run. -/
structure LinearModelSpec where
  design : LinearFitDesign
  factors : Option FitFactorSet
  deriving DecidableEq

inductive LinearModelRoles where
  | response
  | offset (field : LinearFieldRef)
  | instrumental (endogenous instruments : List LinearFieldRef) (reducedResponseGram : Bool)

def LinearModelSpec.numericRoles (spec : LinearModelSpec) (refs : List LinearFieldRef) : Bool :=
  spec.factors.all (fun fs => fs.factors.all (fun f => refs.all (fun ref => ref.1 != f.column)))

abbrev CheckedLinearLayout := { layout : LinearFitLayout // layout.valid = true }

/-- The same canonical `LinearTerm`s and categorical expansion serve row,
    grouped, mixed fixed-effect, and window-local formulae. -/
def LinearModelSpec.bindDesign? (spec : LinearModelSpec) (domain : MomentDatasetDomain MomentFieldDomain) :
    Option CheckedLinearLayout := do
  if !spec.numericRoles (spec.design.responses ++ spec.design.weight.toList) then none else
  let design := spec.design.normalize
  let layout ← match spec.factors with
    | some fs => fs.expand? domain design
    | none => some ⟨domain,design⟩
  if valid : layout.valid = true then some ⟨layout,valid⟩ else none

inductive BoundLinearModel where
  | leastSquares (layout : CheckedLinearLayout) (offset : Bool)
  | instrumental (reduced structural : CheckedLinearLayout)

/-- Role checks are on the raw formula. In particular, a duplicate or a
    categorical instrument cannot disappear into normalized control terms. -/
def LinearModelSpec.bind? (spec : LinearModelSpec) (domain : MomentDatasetDomain MomentFieldDomain)
    (roles : LinearModelRoles) : Option BoundLinearModel := do
  let raw := spec.design
  match roles with
  | .response => return .leastSquares (← spec.bindDesign? domain) false
  | .offset field =>
    if !raw.eligible .offset then none else
    let auxiliary := {spec with design := {raw with responses := raw.responses ++ [field]}}
    return .leastSquares (← auxiliary.bindDesign? domain) true
  | .instrumental endogenous instruments responseGram =>
    let [response] := raw.responses | none
    if !spec.numericRoles (endogenous ++ instruments) then none else
    let reduced := { raw with
      responses := endogenous ++ [response]
      terms := raw.terms ++ instruments.map (fun ref => [ref])
      responseGram := responseGram }
    let structural := {raw with terms := raw.terms ++ endogenous.map (fun ref => [ref])}
    if !validIVDesigns reduced structural then none else
    return .instrumental (← {spec with design := reduced}.bindDesign? domain)
      (← {spec with design := structural}.bindDesign? domain)

end OpenDP
