module

public import OpenDP.Transformations.MomentCalendar
public import OpenDP.Transformations.MomentGroupedProgram
public import OpenDP.Transformations.MomentUnitProgram

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- Project each complete person, never a public roster of raw rows. The
    projection leaves repeated times in the input to the calendar kernel,
    which implements unique occupancy. It does not change pair support. -/
structure MomentPersonCalendar (d : MomentGroupedDomain (List Nat)) where
  domain : MomentCalendarDomain
  project : List (List Nat × Array FloatArray) → List (Nat × Array FloatArray)
  valid : ∀ xs, Domain.member d.vector.elementDomain xs → Domain.member domain (project xs)

def momentPersonCalendar? (d : MomentGroupedDomain (List Nat)) : Option (MomentPersonCalendar d) :=
  match h : d.vector.elementDomain.vector.elementDomain.time with
  | none => none
  | some (.key i slots) => some {
      domain := ⟨d.vector.elementDomain.vector.elementDomain.row,slots⟩
      project := List.map (fun r => (r.1[i]?.getD slots,r.2))
      valid := by
        intro xs hx r hr
        obtain ⟨row,hm,rfl⟩ := List.mem_map.mp hr
        have hrow := hx.1.2 row hm
        exact ⟨hrow.2 (.key i slots) (by simp [h]),hrow.1⟩ }

/-- Add/remove of a person changes at most one projected calendar. -/
theorem MomentPersonCalendar.close {d : MomentGroupedDomain (List Nat)}
    (p : MomentPersonCalendar d) {xs ys : List (List (List Nat × Array FloatArray))} {dist : Nat}
    (h : SymmetricClose xs ys dist) : SymmetricClose (xs.map p.project) (ys.map p.project) dist :=
  h.mapUnits p.project

def MomentPersonCalendar.program? {d : MomentGroupedDomain (List Nat)}
    (p : MomentPersonCalendar d) (blocks : List (CertifiedCalendarBlock p.domain)) :
    Option (MomentDatasetProgram d) :=
  let b := CertifiedUnitBlock.concat (blocks.map CertifiedCalendarBlock.unit)
  (b.pullback p.project p.valid).toDatasetProgram? d

end OpenDP
