module

public import OpenDP.Measurements.JointFit
public import OpenDP.Measurements.GroupedLinearFit
public import OpenDP.Transformations.MomentGroupedProgram
public import OpenDP.Transformations.MomentDecoder

@[expose] public section

namespace OpenDP

structure TemporalFitPart extends PersonSampleSpec where
  joint : JointFitLayout
  consumers : FitConsumers

def TemporalFitPart.fieldAxes? (p : TemporalFitPart) : Option (List ((Nat × Nat) × Bool)) := do
  let factors := p.joint.mapping.bind (·.factor) |>.elim [] (·.factors)
  let indicators ← factors.mapM fun f => return (← p.refs[f.column]?,true)
  return p.refs.map (·,false) ++ indicators

structure BoundTemporalPart where
  part : TemporalFitPart
  binding : JointFitBinding part.joint
  start : Nat

structure TemporalFitResult where
  state : Option (FitPlanLayout × LinearFitState)
  invalidMass : Bool
  diagnostics : Option LinearFitDiagnostics

/-- Run the same row consumers on each aligned sample, with first-stage
    output occupying the original IV equation's position. -/
def BoundTemporalPart.fit? (span : BoundTemporalPart) (data : Array (Option Rat))
    (firstStage : Bool) (penalty : Option Rat := none) : Option (List TemporalFitResult) := do
  let ⟨t,binding,start⟩ := span
  let select ← binding.summaryReader.selector? (data.extract start (start+binding.width))
  let consumers ← penalty.elim (some t.consumers) t.consumers.withPenalty?
  let stages := consumers.linear.map fun c =>
    if !firstStage then some c else c.firstStage?
  let (_,states) ← ({ consumers with linear := stages.filterMap id, allowUnavailable := true }).fit? select
  let entries := (stages.foldl (fun (out,rest) c => match c,rest with
    | some request,state::rest => (out.push (some (request,state)),rest)
    | _,_ => (out.push none,rest)) (#[],states)).1
  return entries.toList.map fun entry => match entry with
  | none => ⟨none,false,none⟩
  | some (c,state) =>
    let invalidMass := (select c.tag).any FitSummary.hasNonpositiveMass
    let diagnostics := do
      let f ← state
      let .linear l := c.outputTag.source | none
      let summary ← c.diagnosticSummary? select
      return l.diagnostics summary f
    ⟨state.map (c.outputTag, ·),invalidMass,diagnostics⟩

structure BoundTemporalFit where
  domain : MomentGroupedDomain (List Nat)
  moments : BoundMomentRelease (List BoundTemporalPart) .physical
  factors : Option FitFactorSet := none

def BoundTemporalFit.parts (source : BoundTemporalFit) : List BoundTemporalPart :=
  source.moments.schema

def BoundTemporalFit.release (source : BoundTemporalFit) : MomentReleaseLayout :=
  source.moments.backing

def bindTemporalParts? (parts : List TemporalFitPart) : Option (Nat × List BoundTemporalPart) := do
  if !(parts.map (·.sample)).Nodup then none else
  let (stop,rev) ← parts.foldlM (fun (start,acc) part => do
    let binding ← part.joint.bindSelection?
    return (start+binding.width,⟨part,binding,start⟩::acc)) (0, ([] : List BoundTemporalPart))
  return (stop,rev.reverse)

def BoundTemporalFit.bind? (domain : MomentGroupedDomain (List Nat)) (parts : List TemporalFitPart)
    (width : Nat) (rows : List (List (Nat × Rat)))
    (factors : Option FitFactorSet := none) : Option BoundTemporalFit := do
  let (stop,parts) ← bindTemporalParts? parts
  if stop != rows.length then none else
  return ⟨domain,⟨parts,⟨width,rows.toArray⟩⟩,factors⟩

/-- Match window support and consumer coverage, then bind target logical slots
    in target order. Both checks use the same source term and field indices. -/
def temporalPartSelection? (source target : List BoundTemporalPart) : Option (List Nat) := do
  if !(source.map (·.part.sample)).Nodup || !(target.map (·.part.sample)).Nodup then none else
  let all ← target.mapM fun t => do
    let s ← source.find? (fun p => p.part.sample == t.part.sample)
    let sourceAxes ← s.part.fieldAxes?
    let fields := (← t.part.fieldAxes?).toArray.map fun ref => sourceAxes.findIdx? (· == ref)
    let translate : LinearFieldRef → Option LinearFieldRef := fun (i,j) => do
      return (← fields[i]?.join,j)
    let required := t.part.consumers.linear.flatMap fun c => c.tag :: c.auxiliary
    let _ ← required.mapM t.binding.select
    t.binding.index.ordered.toList.mapM fun term => do
      let read ← s.binding.index.translate? translate term
      return s.start + read.slot.val
  return all.flatten

def BoundTemporalFit.selection? (source target : BoundTemporalFit) : Option (List Nat) := do
  if source.domain != target.domain || source.factors != target.factors then none else
  temporalPartSelection? source.parts target.parts

structure TemporalFitSelection extends MomentReleaseSelection where
  parts : List BoundTemporalPart

def BoundTemporalFit.selectView? (root : BoundTemporalFit) (view target : List BoundTemporalPart) :
    Option TemporalFitSelection := do
  let selection ← MomentReleaseSelection.bindView? root.parts (some view) target temporalPartSelection?
  return ⟨selection,target⟩

end OpenDP
