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
    Option (VerifiedTransformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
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

def FitFactorSet.validSlot (fs : FitFactorSet) (d : MomentFieldDomain) : Bool :=
  let columns := fs.factors.map (·.column)
  !columns.isEmpty && columns.eraseDups == columns && fs.factors.all (·.validSlot d)

def FitFactorSet.domain (fs : FitFactorSet) (d : MomentDatasetDomain MomentFieldDomain) :
    MomentDatasetDomain MomentFieldDomain :=
  momentDatasetDomain (fs.fields d.vector.elementDomain) d.maxRows d.vector.size.isSome

def FitFactorSet.expand? (fs : FitFactorSet) := expandFactors? fs.factors

def FitFactorSet.makeRows? (fs : FitFactorSet) := makeFactorRows? fs.factors

end OpenDP
