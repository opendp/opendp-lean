module

public import OpenDP.Measurements.JointFit
public import OpenDP.Transformations.MomentGroupedProgram

@[expose] public section

namespace OpenDP

structure TemporalFitPart where
  lags : List Nat
  refs : List (Nat × Nat)
  joint : JointFitLayout
  consumers : FitConsumers

def TemporalFitPart.translate? (source : TemporalFitPart)
    (translate : LinearFieldRef → Option LinearFieldRef) (tag : FitPlanLayout) : Option FitPlanLayout := do
  let .linear l := tag.source | none
  let d ← source.joint.inputDomain?
  let design := l.design
  let responses ← design.responses.mapM translate
  let terms ← design.terms.mapM (·.mapM translate)
  let weight ← design.weight.mapM translate
  let layout : LinearFitLayout := ⟨d,{ design with responses,terms,weight }⟩
  if !layout.valid then none else some ⟨.linear layout,none,none⟩

structure BoundTemporalPart where
  part : TemporalFitPart
  binding : JointFitBinding part.joint
  start : Nat

structure BoundTemporalFit where
  domain : MomentGroupedDomain (List Nat)
  parts : List BoundTemporalPart
  physicalWidth : Nat
  rows : List (List (Nat × Rat))

def bindTemporalParts? (parts : List TemporalFitPart) : Option (Nat × List BoundTemporalPart) := do
  let (stop,rev) ← parts.foldlM (fun (start,acc) part => do
    let binding ← part.joint.bindSelection?
    return (start+binding.width,⟨part,binding,start⟩::acc)) (0, ([] : List BoundTemporalPart))
  return (stop,rev.reverse)

def BoundTemporalFit.bind? (domain : MomentGroupedDomain (List Nat)) (parts : List TemporalFitPart)
    (width : Nat) (rows : List (List (Nat × Rat))) : Option BoundTemporalFit := do
  let (stop,parts) ← bindTemporalParts? parts
  if stop != rows.length then none else
  return ⟨domain,parts,width,rows⟩

/-- Match window support and consumer coverage, then bind target logical slots
    in target order. Both checks use the same source term and field indices. -/
def temporalPartSelection? (source target : List BoundTemporalPart) : Option (List Nat) := do
  let all ← target.mapM fun t => do
    let s ← source.find? (fun p => p.part.lags == t.part.lags)
    let fields := t.part.refs.toArray.map fun ref => s.part.refs.findIdx? (· == ref)
    let translate : LinearFieldRef → Option LinearFieldRef := fun (i,j) => do
      return (← fields[i]?.join,j)
    let required := t.part.consumers.linear.flatMap fun c => c.tag :: c.auxiliary
    let _ ← required.mapM fun r => do s.binding.select (← s.part.translate? translate r)
    t.binding.index.ordered.toList.mapM fun term => do
      let mapped ← term.mapM translate
      return s.start + (← s.binding.index.find? mapped)
  return all.flatten

def BoundTemporalFit.selection? (source target : BoundTemporalFit) : Option (List Nat) := do
  if source.domain != target.domain then none else
  temporalPartSelection? source.parts target.parts

end OpenDP
