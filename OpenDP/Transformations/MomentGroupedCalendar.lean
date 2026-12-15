module

public import OpenDP.Transformations.MomentCalendar
public import OpenDP.Transformations.MomentGrouping

@[expose] public section

namespace OpenDP

set_option warningAsError true

theorem momentCalendarSelect_perm
    (xs ys : List (Nat × Array FloatArray)) (h : xs.Perm ys) (slot : Nat) :
    momentCalendarSelect xs slot = momentCalendarSelect ys slot := by
  unfold momentCalendarSelect
  have hp := h.filter (fun r => r.1 == slot)
  cases hx : xs.filter (fun r => r.1 == slot) with
  | nil =>
    rw [hx] at hp
    have hl := hp.length_eq
    cases hy : ys.filter (fun r => r.1 == slot) with
    | nil => rfl
    | cons y ys =>
      rw [hy] at hl
      simp at hl
  | cons x tail =>
    rw [hx] at hp
    cases hy : ys.filter (fun r => r.1 == slot) with
    | nil =>
      have hl := hp.length_eq
      rw [hy] at hl
      simp at hl
    | cons y rest =>
      rw [hy] at hp
      have hl := hp.length_eq
      cases tail with
      | nil =>
        cases rest with
        | nil =>
          have hm : x ∈ [y] := hp.mem_iff.mp (by simp)
          have he : x = y := by simpa using hm
          subst y
          rfl
        | cons z rest => simp at hl
      | cons z tail =>
        cases rest with
        | nil => simp at hl
        | cons w rest => rfl

theorem momentCalendarSlot_perm (zero : Array FloatArray)
    (xs ys : List (Nat × Array FloatArray)) (h : xs.Perm ys) (slot : Nat) :
    momentCalendarSlot zero xs slot = momentCalendarSlot zero ys slot := by
  simp only [momentCalendarSlot,momentCalendarSelect_perm xs ys h slot]

theorem momentCalendarSlots_perm (slots : Nat)
    (xs ys : List (Nat × Array FloatArray)) (h : xs.Perm ys) :
    momentCalendarSlots slots xs = momentCalendarSlots slots ys := by
  unfold momentCalendarSlots
  exact List.map_congr_left (fun k _ => momentCalendarSelect_perm xs ys h k)

theorem momentCalendarPack_perm (d : MomentCalendarDomain) (zero : Array FloatArray)
    (xs ys : List (Nat × Array FloatArray)) (h : xs.Perm ys) :
    momentCalendarPack d zero xs = momentCalendarPack d zero ys := by
  unfold momentCalendarPack
  congr 1
  funext i
  rw [momentCalendarSlot_perm zero xs ys h]

/-- Both data and occupancy are invariant under a permutation of the calendar. -/
theorem momentCalendarOutput_perm (d : MomentCalendarDomain) (zero : Array FloatArray)
    (occupancy : Bool) (xs ys : List (Nat × Array FloatArray)) (h : xs.Perm ys) :
    momentCalendarOutput d zero occupancy xs = momentCalendarOutput d zero occupancy ys := by
  cases occupancy
  · exact momentCalendarPack_perm d zero xs ys h
  · unfold momentCalendarOutput
    simp only [ite_true,momentCalendarPack_perm d zero xs ys h]
    congr 1
    unfold momentCalendarOccupancy
    congr 1
    funext k
    rw [momentCalendarSelect_perm xs ys h]

/-- The input metric counts individual rows. The output has a fixed
    public roster of group records, each with a bounded calendar span.
    A group identifier is an integer in the public range [0,groups). -/
structure MomentGroupedCalendarDomain where
  calendar : MomentCalendarDomain
  groups : Nat
  deriving DecidableEq

@[reducible]
instance : Domain MomentGroupedCalendarDomain where
  Carrier := Nat × (Nat × Array FloatArray)
  member d r := r.1 < d.groups ∧ r.2.1 < d.calendar.slots ∧
    Domain.member d.calendar.row r.2.2

def MomentGroupedCalendarDomain.memberDecidable (d : MomentGroupedCalendarDomain)
    (r : Nat × (Nat × Array FloatArray)) : Decidable (Domain.member d r) := by
  change Decidable (r.1 < d.groups ∧ r.2.1 < d.calendar.slots ∧
    Domain.member d.calendar.row r.2.2)
  letI := d.calendar.row.memberDecidable r.2.2
  infer_instance

/-- Compose public-roster grouping and calendar packing directly.
    The output uses the existing fixed-size aligned-field domain, so
    downstream certificates charge a replacement, not two insertions.
    There is no intermediate order-sensitive grouping transformation. -/
def makeGroupedMomentCalendar? (d : MomentGroupedCalendarDomain) (n : Nat)
    (occupancy : Bool := false) :
    Option (VerifiedTransformation (MomentDatasetDomain MomentGroupedCalendarDomain)
      SymmetricDistance (MomentDatasetDomain MomentFieldDomain) SymmetricDistance) :=
  let zero := d.calendar.row.fields.map fun field => (⟨Array.replicate field.width 0⟩ : FloatArray)
  letI := d.calendar.row.memberDecidable zero
  letI (b : Bool) := momentOccupancyDomain.memberDecidable (momentOccupancyValue b)
  if hz : Domain.member d.calendar.row zero then
    if hm : ∀ b, Domain.member momentOccupancyDomain (momentOccupancyValue b) then
      let keys := List.range d.groups
      let pack (rs : List (Nat × (Nat × Array FloatArray))) :=
        momentCalendarOutput d.calendar zero occupancy (rs.map Prod.snd)
      some {
        inputDomain := momentDatasetDomain d n false
        inputMetric := .unit
        outputDomain := momentDatasetDomain (momentCalendarOutputLayout d.calendar occupancy) d.groups true
        outputMetric := .unit
        eval := momentGroupMap keys Prod.fst pack
        map d := 2*d
        inputCompatible := True.intro
        outputCompatible := True.intro
        valid xs hx := by
          refine ⟨⟨?_,?_⟩,?_⟩
          · simp [momentGroupMap,keys,momentDatasetDomain]
          · intro y hy
            change y ∈ keys.map (fun k => pack (xs.filter (fun r => r.1 == k))) at hy
            obtain ⟨k,_,rfl⟩ := List.mem_map.mp hy
            apply momentCalendarOutput_member d.calendar zero hz occupancy _ _ hm
            intro r hr
            obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hr
            exact (hx.1.2 x (List.mem_filter.mp hx').1).2
          · simp [momentGroupMap,keys,momentDatasetDomain]
        stable xs ys dist _ _ h := by
          exact momentGroupMap_close keys (List.nodup_range) Prod.fst pack
            (fun a b h => momentCalendarOutput_perm d.calendar zero occupancy _ _ (h.map Prod.snd))
            xs ys dist h }
    else none
  else none

end OpenDP
