module

public import OpenDP.Transformations.SelectedMoments
import all Init.Data.FloatArray.Basic

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- A deterministic map of complete privacy units preserves multiset
    edit distance, even when some mapped units coincide. -/
theorem SymmetricClose.mapUnits {A B : Type} {xs ys : List A} {d : Nat}
    (h : SymmetricClose xs ys d) (f : A → B) :
    SymmetricClose (xs.map f) (ys.map f) d := by
  obtain ⟨c,a,b,hx,hy,hd⟩ := h
  exact ⟨c.map f,a.map f,b.map f,by simpa using hx.map f,
    by simpa using hy.map f,by simpa using hd⟩

/-- All per-unit geometry changes use this same row-local lift.
    In particular, this is not a claim about grouping raw row neighbors. -/
def makeMomentUnitMap {D E : Type} [Domain D] [Domain E]
    (domain : D) (target : E) (n : Nat) (fixed : Bool)
    (f : Domain.Carrier D → Domain.Carrier E)
    (hf : ∀ x, Domain.member domain x → Domain.member target (f x)) :
    VerifiedTransformation (MomentDatasetDomain D) SymmetricDistance
      (MomentDatasetDomain E) SymmetricDistance where
  inputDomain := momentDatasetDomain domain n fixed
  inputMetric := .unit
  outputDomain := momentDatasetDomain target n fixed
  outputMetric := .unit
  eval xs := xs.map f
  map d := d
  inputCompatible := True.intro
  outputCompatible := True.intro
  valid xs hx := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · simpa [momentDatasetDomain] using hx.1.1
    · intro y hy
      obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hy
      exact hf x (hx.1.2 x hx')
    · simpa [momentDatasetDomain] using hx.2
  stable _ _ _ _ _ h := h.mapUnits f

/-- Each input record is already one complete privacy unit, with a public
    finite calendar span. Repeated occupied times contribute nothing.
    Rows outside the declared span are outside the input domain. -/
structure MomentCalendarDomain where
  row : MomentFieldDomain
  slots : Nat
  deriving DecidableEq

@[reducible]
instance : Domain MomentCalendarDomain where
  Carrier := List (Nat × Array FloatArray)
  member d xs := ∀ r ∈ xs, r.1 < d.slots ∧ Domain.member d.row r.2

def MomentCalendarDomain.memberDecidable (d : MomentCalendarDomain)
    (xs : List (Nat × Array FloatArray)) : Decidable (Domain.member d xs) := by
  change Decidable (∀ r ∈ xs, r.1 < d.slots ∧ Domain.member d.row r.2)
  letI (r : Nat × Array FloatArray) := d.row.memberDecidable r.2
  infer_instance

/-- Unique occupancy, independently of the observation's value.
    Repeated and missing times have the same empty-slot semantics. -/
def momentCalendarSelect (xs : List (Nat × Array FloatArray)) (slot : Nat) :
    Option (Array FloatArray) :=
  match xs.filter (fun r => r.1 == slot) with
  | [r] => some r.2
  | _ => none

def momentCalendarSlot (zero : Array FloatArray)
    (xs : List (Nat × Array FloatArray)) (slot : Nat) : Array FloatArray :=
  (momentCalendarSelect xs slot).getD zero

/-- The public calendar order is retained even when occupied values
    are numerically zero. Centering must use this mask, not a test of
    the values of the zero-padded fields. -/
def momentCalendarSlots (slots : Nat) (xs : List (Nat × Array FloatArray)) :
    List (Option (Array FloatArray)) :=
  (List.range slots).map (momentCalendarSelect xs)

def momentCalendarCount (slots : Nat) (xs : List (Nat × Array FloatArray)) : Nat :=
  ((momentCalendarSlots slots xs).filter Option.isSome).length

theorem momentCalendarCount_le (slots : Nat) (xs : List (Nat × Array FloatArray)) :
    momentCalendarCount slots xs ≤ slots := by
  unfold momentCalendarCount
  exact (List.length_filter_le _ _).trans (by simp [momentCalendarSlots])


/-- Membership of uniquely selected rows is shared by zero padding,
    occupied reductions and grouping. -/
theorem momentCalendarSelect_member (d : MomentCalendarDomain)
    (xs : List (Nat × Array FloatArray)) (hx : Domain.member d xs)
    (slot : Nat) (row : Array FloatArray)
    (h : momentCalendarSelect xs slot = some row) :
    Domain.member d.row row := by
  unfold momentCalendarSelect at h
  cases hf : xs.filter (fun r => r.1 == slot) with
  | nil => simp [hf] at h
  | cons r tail =>
    cases tail with
    | nil =>
      have hr : r ∈ xs.filter (fun r => r.1 == slot) := by rw [hf]; simp
      have hm := (hx r (List.mem_filter.mp hr).1).2
      simp only [hf,Option.some.injEq] at h
      rwa [← h]
    | cons q tail => simp [hf] at h

theorem momentCalendarSlot_member (d : MomentCalendarDomain)
    (zero : Array FloatArray) (hz : Domain.member d.row zero)
    (xs : List (Nat × Array FloatArray)) (hx : Domain.member d xs) (slot : Nat) :
    Domain.member d.row (momentCalendarSlot zero xs slot) := by
  unfold momentCalendarSlot
  cases h : momentCalendarSelect xs slot with
  | none => exact hz
  | some row => exact momentCalendarSelect_member d xs hx slot row h

/-- All occupied rows in public calendar order. The list is suitable for
    means and scatter; use the slot list instead when lag positions matter. -/
def momentCalendarOccupied (slots : Nat) (xs : List (Nat × Array FloatArray)) :
    List (Array FloatArray) :=
  (momentCalendarSlots slots xs).filterMap id

theorem momentCalendarOccupied_le (slots : Nat) (xs : List (Nat × Array FloatArray)) :
    (momentCalendarOccupied slots xs).length ≤ slots := by
  unfold momentCalendarOccupied
  exact (List.length_filterMap_le _ _).trans (by simp [momentCalendarSlots])

theorem momentCalendarOccupied_member (d : MomentCalendarDomain)
    (xs : List (Nat × Array FloatArray)) (hx : Domain.member d xs)
    (row : Array FloatArray) (hr : row ∈ momentCalendarOccupied d.slots xs) :
    Domain.member d.row row := by
  obtain ⟨o,ho,he⟩ := List.mem_filterMap.mp hr
  obtain ⟨slot,_,hs⟩ := List.mem_map.mp ho
  exact momentCalendarSelect_member d xs hx slot row (hs.trans he)

/-- Retain timestamps when collecting occupied rows for a complete
    calendar unit. Unlike zero padding this representation preserves
    the information needed by data-dependent normalization. -/
def momentCalendarRecords (slots : Nat) (xs : List (Nat × Array FloatArray)) :
    List (Nat × Array FloatArray) :=
  ((List.range slots).map fun slot =>
    (momentCalendarSelect xs slot).map (fun row => (slot,row))).filterMap id

theorem momentCalendarRecords_member (d : MomentCalendarDomain)
    (xs : List (Nat × Array FloatArray)) (hx : Domain.member d xs) :
    Domain.member d (momentCalendarRecords d.slots xs) := by
  intro r hr
  obtain ⟨o,ho,he⟩ := List.mem_filterMap.mp hr
  obtain ⟨slot,hs,hslot⟩ := List.mem_map.mp ho
  have h := hslot.trans he
  cases hsel : momentCalendarSelect xs slot with
  | none => simp [hsel] at h
  | some row =>
    simp only [hsel,Option.map_some,Option.some.injEq] at h
    subst r
    exact ⟨List.mem_range.mp hs,momentCalendarSelect_member d xs hx slot row hsel⟩

def momentCalendarField (d : MomentCalendarDomain)
    (i : Fin (d.slots*d.row.fields.size)) : Fin d.row.fields.size :=
  ⟨i.val % d.row.fields.size,Nat.mod_lt _ (by
    by_contra h
    have hz : d.row.fields.size = 0 := by omega
    have hi : i.val < d.slots * d.row.fields.size := i.isLt
    have hzero : d.slots * d.row.fields.size = 0 := by simp [hz]
    omega)⟩

/-- Slot-major layout, preserving each original field's bound. -/
def momentCalendarLayout (d : MomentCalendarDomain) : MomentFieldDomain :=
  ⟨Array.ofFn (fun i : Fin (d.slots*d.row.fields.size) =>
    d.row.fields[(momentCalendarField d i).val]'(momentCalendarField d i).isLt)⟩

def momentCalendarPack (d : MomentCalendarDomain) (zero : Array FloatArray)
    (xs : List (Nat × Array FloatArray)) : Array FloatArray :=
  Array.ofFn (fun i : Fin (d.slots*d.row.fields.size) =>
    momentField (momentCalendarSlot zero xs (i.val / d.row.fields.size))
      (momentCalendarField d i).val)

theorem momentCalendarPack_member (d : MomentCalendarDomain)
    (zero : Array FloatArray) (hz : Domain.member d.row zero)
    (xs : List (Nat × Array FloatArray)) (hx : Domain.member d xs) :
    Domain.member (momentCalendarLayout d) (momentCalendarPack d zero xs) := by
  have hsize : (momentCalendarLayout d).fields.size = d.slots*d.row.fields.size := by
    simp [momentCalendarLayout]
  refine ⟨by simp [momentCalendarPack,momentCalendarLayout],?_⟩
  intro i
  let j : Fin (d.slots*d.row.fields.size) := ⟨i.val,by simpa only [hsize] using i.isLt⟩
  have hfield : (momentCalendarLayout d).fields[i.val]'i.isLt =
      d.row.fields[(momentCalendarField d j).val]'(momentCalendarField d j).isLt := by
    simp [momentCalendarLayout,j]
  have hvalue : momentField (momentCalendarPack d zero xs) i.val =
      momentField (momentCalendarSlot zero xs (j.val / d.row.fields.size))
        (momentCalendarField d j).val := by
    unfold momentField momentCalendarPack
    rw [Array.getElem?_eq_getElem (by simpa only [Array.size_ofFn] using j.isLt)]
    simp [j,momentField]
  rw [hfield,hvalue]
  exact (momentCalendarSlot_member d zero hz xs hx _).2 _

/-- Public zero padding is checked at construction, then all private
    evaluation is selection/copying of native fields, without arithmetic. -/
def makeMomentCalendar? (d : MomentCalendarDomain) (n : Nat) (fixed : Bool := false) :
    Option (VerifiedTransformation (MomentDatasetDomain MomentCalendarDomain) SymmetricDistance
      (MomentDatasetDomain MomentFieldDomain) SymmetricDistance) :=
  let zero := d.row.fields.map fun field => (⟨Array.replicate field.width 0⟩ : FloatArray)
  letI := d.row.memberDecidable zero
  if hz : Domain.member d.row zero then
    some (makeMomentUnitMap d (momentCalendarLayout d) n fixed
      (momentCalendarPack d zero) (fun xs hx => momentCalendarPack_member d zero hz xs hx))
  else none

end OpenDP
