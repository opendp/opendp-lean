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
  time : Nat
  slots : Nat
  time_eq : d.vector.elementDomain.vector.elementDomain.time = some (.key time slots)

def MomentPersonCalendar.domain {d : MomentGroupedDomain (List Nat)} (p : MomentPersonCalendar d) :
    MomentCalendarDomain :=
  ⟨d.vector.elementDomain.vector.elementDomain.row,p.slots⟩

def MomentPersonCalendar.project {d : MomentGroupedDomain (List Nat)} (p : MomentPersonCalendar d) :
    List (List Nat × Array FloatArray) → List (Nat × Array FloatArray) :=
  List.map (fun r => (r.1[p.time]?.getD p.slots,r.2))

theorem MomentPersonCalendar.valid {d : MomentGroupedDomain (List Nat)} (p : MomentPersonCalendar d)
    (xs : List (List Nat × Array FloatArray)) (hx : Domain.member d.vector.elementDomain xs) :
    Domain.member p.domain (p.project xs) := by
  intro r hr
  obtain ⟨row,hm,rfl⟩ := List.mem_map.mp hr
  have hrow := hx.1.2 row hm
  exact ⟨hrow.2 (.key p.time p.slots) (by simp [p.time_eq]),hrow.1⟩

def momentPersonCalendar? (d : MomentGroupedDomain (List Nat)) : Option (MomentPersonCalendar d) :=
  match h : d.vector.elementDomain.vector.elementDomain.time with
  | none => none
  | some (.key i slots) => some ⟨i,slots,h⟩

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
