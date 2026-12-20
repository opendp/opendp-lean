module

public import OpenDP.Transformations.MomentBlocks
public import OpenDP.Transformations.TorchMoments
public import Mathlib.Logic.Equiv.Fin.Basic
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
    Transformation (MomentDatasetDomain D) SymmetricDistance
      (MomentDatasetDomain E) SymmetricDistance := .ofPure
  (momentDatasetDomain domain n fixed)
  (.unit)
  (momentDatasetDomain target n fixed)
  (.unit)
  (fun xs => xs.map f)
  (fun d => d)
  (True.intro)
  (True.intro)
  (fun xs hx => by
    refine ⟨⟨?_,?_⟩,?_⟩
    · simpa [momentDatasetDomain] using hx.1.1
    · intro y hy
      obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hy
      exact hf x (hx.1.2 x hx')
    · simpa [momentDatasetDomain] using hx.2)
  (fun _ _ _ _ _ h => h.mapUnits f)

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

/-- An insertion affects only the selected slot at its timestamp. -/
theorem momentCalendarSelect_cons_ne (r : Nat × Array FloatArray)
    (xs : List (Nat × Array FloatArray)) (slot : Nat) (h : r.1 ≠ slot) :
    momentCalendarSelect (r::xs) slot = momentCalendarSelect xs slot := by
  unfold momentCalendarSelect
  simp [h]

/-- Unique-occupancy selection never directly replaces one occupied
    value by another under an insertion. Duplicates toggle occupancy
    off, including when the inserted value equals the previous value. -/
theorem momentCalendarSelect_cons_empty (r : Nat × Array FloatArray)
    (xs : List (Nat × Array FloatArray)) :
    momentCalendarSelect (r::xs) r.1 = none ∨
      momentCalendarSelect xs r.1 = none := by
  unfold momentCalendarSelect
  simp only [List.filter_cons,beq_self_eq_true,ite_true]
  cases h : xs.filter (fun x => x.1 == r.1) with
  | nil => exact Or.inr rfl
  | cons x tail => exact Or.inl rfl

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

/-- Canonical occupied records retain exactly the selected value at
    each in-range timestamp. Re-selecting a canonicalized group does not
    alter any lag, centering, or other slot-based statistic. -/
theorem momentCalendarSelect_records (slots : Nat)
    (xs : List (Nat × Array FloatArray)) (slot : Nat) (hs : slot < slots) :
    momentCalendarSelect (momentCalendarRecords slots xs) slot =
      momentCalendarSelect xs slot := by
  let emit (k : Nat) := (momentCalendarSelect xs k).map (fun row => (k,row))
  have hf (keys : List Nat) (hk : keys.Nodup) :
      ((keys.map emit).filterMap id).filter (fun r => r.1 == slot) =
        if slot ∈ keys then (emit slot).toList else [] := by
    induction keys with
    | nil => simp
    | cons k ks ih =>
      have hn := List.nodup_cons.mp hk
      have ht := ih hn.2
      have hcons : ((k::ks).map emit).filterMap id =
          (emit k).toList ++ (ks.map emit).filterMap id := by
        cases h : emit k <;> simp [h]
      rw [hcons,List.filter_append,ht]
      by_cases h : k = slot
      · subst k
        have he : (emit slot).toList.filter (fun r => r.1 == slot) = (emit slot).toList := by
          cases hs' : momentCalendarSelect xs slot <;> simp [emit,hs']
        rw [he]
        simp [hn.1]
      · have he : (emit k).toList.filter (fun r => r.1 == slot) = [] := by
          cases hs' : momentCalendarSelect xs k <;> simp [emit,hs',h]
        rw [he,List.nil_append]
        simp [Ne.symm h]
  conv_lhs => unfold momentCalendarSelect
  have he := hf (List.range slots) List.nodup_range
  have hmem : slot ∈ List.range slots := List.mem_range.mpr hs
  rw [show (momentCalendarRecords slots xs).filter (fun r => r.1 == slot) =
      (emit slot).toList from by
        simpa only [momentCalendarRecords,emit,hmem,ite_true] using he]
  change (match (emit slot).toList with
    | [r] => some r.2
    | _ => none) = _
  cases h : momentCalendarSelect xs slot <;> simp [emit,h]

/-- Canonicalizing a calendar does not change its occupied rows. -/
theorem momentCalendarOccupied_records (slots : Nat)
    (xs : List (Nat × Array FloatArray)) :
    momentCalendarOccupied slots (momentCalendarRecords slots xs) =
      momentCalendarOccupied slots xs := by
  unfold momentCalendarOccupied momentCalendarSlots
  apply congrArg (List.filterMap id)
  apply List.map_congr_left
  intro j hj
  exact momentCalendarSelect_records slots xs j (List.mem_range.mp hj)

/-- A unique slot that was empty on one side can contribute at most one
    additional occupied value on the other. The order of the occupied
    rows may change, so the conclusion is a multiset permutation. -/
private theorem momentOccupied_toggle {A : Type}
    (keys : List Nat) (hk : keys.Nodup) (slot : Nat)
    (f g : Nat → Option A) (he : f slot = none)
    (hs : ∀ j, j ≠ slot → f j = g j) :
    ∃ o : Option A,
      ((keys.map g).filterMap id).Perm (o.toList ++ (keys.map f).filterMap id) := by
  have hcons (sel : Nat → Option A) (j : Nat) (js : List Nat) :
      ((j::js).map sel).filterMap id =
        (sel j).toList ++ (js.map sel).filterMap id := by
    cases h : sel j <;> simp [h]
  induction keys with
  | nil => exact ⟨none,by simp⟩
  | cons j js ih =>
    have hn := List.nodup_cons.mp hk
    by_cases hj : j = slot
    · subst j
      have ht : js.map f = js.map g := by
        apply List.map_congr_left
        intro k h
        exact hs k (fun e => hn.1 (e ▸ h))
      refine ⟨g slot,?_⟩
      rw [hcons g,hcons f,he,ht]
      simp
    · obtain ⟨o,ho⟩ := ih hn.2
      refine ⟨o,?_⟩
      rw [hcons g,hcons f,hs j hj]
      exact (ho.append_left (g j).toList).trans
        (by simpa only [List.append_assoc] using
          (List.perm_append_comm :
            ((g j).toList ++ o.toList).Perm (o.toList ++ (g j).toList)).append_right
              ((js.map f).filterMap id))

/-- Raw-row adjacency induces either an occupied-row insertion or deletion,
    including duplicate suppression and the unchanged case. -/
theorem momentCalendarOccupied_cons (slots : Nat)
    (r : Nat × Array FloatArray) (xs : List (Nat × Array FloatArray)) :
    (∃ o : Option (Array FloatArray),
      (momentCalendarOccupied slots (r::xs)).Perm
        (o.toList ++ momentCalendarOccupied slots xs)) ∨
    (∃ o : Option (Array FloatArray),
      (momentCalendarOccupied slots xs).Perm
        (o.toList ++ momentCalendarOccupied slots (r::xs))) := by
  rcases momentCalendarSelect_cons_empty r xs with h | h
  · right
    exact momentOccupied_toggle (List.range slots) List.nodup_range r.1
      (momentCalendarSelect (r::xs)) (momentCalendarSelect xs) h
      (fun j hj => momentCalendarSelect_cons_ne r xs j (Ne.symm hj))
  · left
    exact momentOccupied_toggle (List.range slots) List.nodup_range r.1
      (momentCalendarSelect xs) (momentCalendarSelect (r::xs)) h
      (fun j hj => (momentCalendarSelect_cons_ne r xs j (Ne.symm hj)).symm)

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

/-- Canonical zero-padding used by the native calendar compiler. -/
def momentCalendarZero (d : MomentCalendarDomain) : Array FloatArray :=
  d.row.fields.map fun field => (⟨Array.replicate field.width 0⟩ : FloatArray)

/-- A single directed aligned-slot contraction, indexed independently of
    the order in which its logical consumer requests the matrix axes. -/
structure CalendarLagCoordinate (d : MomentCalendarDomain) where
  left : MomentFieldIndex d.row
  right : MomentFieldIndex d.row
  lag : Nat
  deriving DecidableEq

def CalendarLagCoordinate.exact {d : MomentCalendarDomain} (c : CalendarLagCoordinate d)
    (xs : List (Nat × Array FloatArray)) : Rat :=
  ((List.range (d.slots-c.lag)).map fun j =>
    momentRowRat (momentField (momentCalendarSlot (momentCalendarZero d) xs j)
      c.left.1.val) c.left.2.val *
    momentRowRat (momentField (momentCalendarSlot (momentCalendarZero d) xs (j+c.lag))
      c.right.1.val) c.right.2.val).sum

/-- The logical order is row-major in the original left and right fields,
    even when the requested lag is negative. -/
def calendarLagCoordinates (d : MomentCalendarDomain)
    (left right : Fin d.row.fields.size) (lag : Nat) (reverse : Bool) :
    List (CalendarLagCoordinate d) :=
  let p := (d.row.fields[left.val]'left.isLt).width
  let q := (d.row.fields[right.val]'right.isLt).width
  List.ofFn fun i : Fin (p*q) =>
    let a := (finProdFinEquiv.symm i).1
    let b := (finProdFinEquiv.symm i).2
    if reverse then ⟨⟨right,b⟩,⟨left,a⟩,lag⟩
    else ⟨⟨left,a⟩,⟨right,b⟩,lag⟩

/-- Metadata for a direct lag block is grounded in the actual certified
    coordinates, not an independently compiled layout. -/
structure CalendarLagLayout {d : MomentCalendarDomain} (unit : CertifiedUnitBlock d) where
  terms : List (CalendarLagCoordinate d)
  sound : ∀ xs, unit.coordinates.map (fun c => c.ideal xs) =
    terms.map (fun c => c.exact xs)

structure CalendarCenteredCoordinate (d : MomentCalendarDomain) where
  between : Bool
  left : MomentFieldIndex d.row
  right : MomentFieldIndex d.row
  deriving DecidableEq

def CalendarCenteredCoordinate.exact {d : MomentCalendarDomain}
    (c : CalendarCenteredCoordinate d) (xs : List (Nat × Array FloatArray)) : Rat :=
  let occupied := momentCalendarOccupied d.slots xs
  let f (i : MomentFieldIndex d.row) (x : Array FloatArray) :=
    (decodeFloat (momentFieldCoordinate d.row x i)).getD 0
  let z (i : MomentFieldIndex d.row) (x : Array FloatArray) :=
    let mean := (occupied.map (f i)).sum / ((max 1 occupied.length : Nat) : Rat)
    if c.between then mean else f i x - mean
  (occupied.map (fun x => z c.left x * z c.right x)).sum

def CalendarCenteredCoordinate.normalize {d : MomentCalendarDomain}
    (c : CalendarCenteredCoordinate d) : CalendarCenteredCoordinate d :=
  if c.left.1.val > c.right.1.val ∨
    (c.left.1.val = c.right.1.val ∧ c.left.2.val > c.right.2.val) then
    ⟨c.between,c.right,c.left⟩
  else c

theorem CalendarCenteredCoordinate.normalize_sound {d : MomentCalendarDomain}
    (c : CalendarCenteredCoordinate d) (xs : List (Nat × Array FloatArray)) :
    c.normalize.exact xs = c.exact xs := by
  unfold normalize
  split
  · simp only [exact]
    congr 1
    apply List.map_congr_left
    intro x _
    exact mul_comm _ _
  · rfl

/-- Metadata is attached by the numeric kernel, with exact binary64
    scales (including zero off-diagonals) and the actual coordinate order. -/
structure CalendarCenteredLayout {d : MomentCalendarDomain} (unit : CertifiedUnitBlock d) where
  terms : List (CalendarCenteredCoordinate d × Rat)
  sound : ∀ xs, unit.coordinates.map (fun c => c.ideal xs) =
    terms.map (fun (c,q) => q*c.exact xs)

/-- Geometry for the native rectangular lag contraction. Unlike the sparse
rational lag reducer, it retains every possible slot pair in the inner fold. -/
structure CalendarNativeLag (d : MomentCalendarDomain) where
  left : Fin d.row.fields.size
  right : Fin d.row.fields.size
  lag : Nat

open TorchLean in
def CalendarNativeLag.finish {d : MomentCalendarDomain} (l : CalendarNativeLag d)
    (grams : List (Tensor Float [(d.row.fields[l.left.val]'l.left.isLt).width,
                                 (d.row.fields[l.right.val]'l.right.isLt).width])) : Array Float :=
  torchMoments (fun t i => Tensor.get2 t (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) grams

def CalendarNativeLag.run {d : MomentCalendarDomain} (l : CalendarNativeLag d)
    (units : List (List (Nat × Array FloatArray))) : Array Float :=
  let zero := momentCalendarZero d
  l.finish (units.map fun xs =>
    torchCrossMoments (fun r a => momentFieldCoordinate d.row r.1 ⟨l.left,a⟩)
      (fun r b => momentFieldCoordinate d.row r.2 ⟨l.right,b⟩)
      ((List.range (d.slots-l.lag)).map fun k =>
        (momentCalendarSlot zero xs k,momentCalendarSlot zero xs (k+l.lag))))

/-- An executor on occupied rows that depends on a row reference only through
its field coordinates. `map_eq` permits packed source-row indices without
changing the order of occupied rows or any floating-point operation. -/
structure CalendarNativeOccupied (d : MomentCalendarDomain) where
  run : (Nat → MomentFieldIndex d.row → Float) → List (List Nat) → Array Float
  reference : List (List (Array FloatArray)) → Array Float
  map_eq : ∀ (fields : Nat → Array FloatArray) xs,
    reference (xs.map (List.map fields)) = run (fun a i => momentFieldCoordinate d.row (fields a) i) xs

/-- Ordinary slot-major execution retains every person, including empty units.
A slot lookup selects a source row or the logical zero field. -/
abbrev CalendarSlotRun (d : MomentCalendarDomain) :=
  (Option Nat → MomentFieldIndex d.row → Float) → List (Nat → Option Nat) → List Float

/-- A calendar block carries an optional improvement over its full-unit
    replacement bound when used under raw-row adjacency. Both bounds
    refer to the same canonical occupied records and coordinates. -/
structure CertifiedCalendarBlock (d : MomentCalendarDomain) where
  unit : CertifiedUnitBlock d
  editSqBound : Rat
  edit_energy_le : ∀ r xs, Domain.member d (r::xs) →
    (unit.coordinates.map (fun c =>
      (c.ideal (momentCalendarRecords d.slots (r::xs)) -
        c.ideal (momentCalendarRecords d.slots xs))^2)).sum ≤ editSqBound
  lagLayout : Option (CalendarLagLayout unit) := none
  centeredLayout : Option (CalendarCenteredLayout unit) := none
  nativeLag : Option {l : CalendarNativeLag d // ∀ xs, (l.run xs).toList = unit.run xs} := none
  nativeOccupied : Option {o : CalendarNativeOccupied d // ∀ xs,
    (o.reference (xs.map (momentCalendarOccupied d.slots))).toList =
      unit.run xs} := none
  nativeSlot : Option {run : CalendarSlotRun d // ∀ (fields : Nat → Array FloatArray)
    (lookup : List (Nat × Nat) → Nat → Option Nat),
    (∀ xs k, ((lookup xs k).map fields).getD (momentCalendarZero d) =
      momentCalendarSlot (momentCalendarZero d) (xs.map fun (t,a) => (t,fields a)) k) →
    ∀ (xs : List (List (Nat × Nat))), run (fun r => momentFieldCoordinate d.row ((r.map fields).getD (momentCalendarZero d)))
      (xs.map lookup) = unit.run (xs.map (List.map fun (t,a) => (t,fields a)))} := none

def CertifiedCalendarBlock.ofUnit {d : MomentCalendarDomain} (b : CertifiedUnitBlock d) :
    CertifiedCalendarBlock d :=
  ⟨b,b.replacementSqBound,fun r xs hx =>
    b.replacement_energy_le _ _
      (momentCalendarRecords_member d _ hx)
      (momentCalendarRecords_member d _ (fun x hm => hx x (by simp [hm]))),none,none,none,none,none⟩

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

def momentCalendarSource (d : MomentCalendarDomain) (i : MomentFieldIndex (momentCalendarLayout d)) :
    Nat × MomentFieldIndex d.row :=
  let j : Fin (d.slots*d.row.fields.size) := ⟨i.1.val,by simpa [momentCalendarLayout] using i.1.isLt⟩
  let f := momentCalendarField d j
  (j.val / d.row.fields.size,⟨f,⟨i.2.val,by simpa [momentCalendarLayout,j,f] using i.2.isLt⟩⟩)

theorem momentCalendarSource_coordinate (d : MomentCalendarDomain) (zero : Array FloatArray)
    (xs : List (Nat × Array FloatArray)) (i : MomentFieldIndex (momentCalendarLayout d)) :
    momentFieldCoordinate (momentCalendarLayout d) (momentCalendarPack d zero xs) i =
      momentFieldCoordinate d.row (momentCalendarSlot zero xs (momentCalendarSource d i).1)
        (momentCalendarSource d i).2 := by
  unfold momentFieldCoordinate momentCalendarPack momentCalendarSource
  congr 1
  unfold momentField
  rw [Array.getElem?_eq_getElem (by simpa [momentCalendarLayout] using i.1.isLt)]
  simp

/-- Lower ordinary polynomial requests without allocating slot-major field arrays
in the packed path. The same program runs over the same sequence of persons. -/
def certifyCalendarSlotMajor? (d : MomentCalendarDomain)
    (hz : Domain.member d.row (momentCalendarZero d))
    (b : CertifiedMomentBlock (momentCalendarLayout d))
    (hr : ∀ i : Fin (momentCalendarLayout d).fields.size,
      0 ≤ ((momentCalendarLayout d).fields[i.val]'i.isLt).radius) : Option (CertifiedCalendarBlock d) := do
  let l ← b.lowerWithRun? hr
  let unit := l.val.pullback (momentCalendarPack d (momentCalendarZero d))
    (fun xs hx => momentCalendarPack_member d _ hz xs hx)
  let run : CalendarSlotRun d := fun read => b.program.run (fun ref i =>
    let (slot,f) := momentCalendarSource d i
    read (ref slot) f)
  return { CertifiedCalendarBlock.ofUnit unit with nativeSlot := some ⟨run,by
    intro fields lookup h xs
    dsimp only [CertifiedCalendarBlock.ofUnit,unit,CertifiedUnitBlock.pullback]
    rw [l.property]
    simp only [run,MomentProgram.sound,List.map_map,nativeMomentCoordinate_map,Function.comp_def]
    apply List.map_congr_left
    intro t _
    congr 1
    funext a
    congr 1
    funext i
    rw [h, momentCalendarSource_coordinate]⟩ }

/-- Concatenation preserves the componentwise field-domain contract. -/
theorem momentFieldAppend_member (d e : MomentFieldDomain)
    (xs ys : Array FloatArray) (hx : Domain.member d xs) (hy : Domain.member e ys) :
    Domain.member (⟨d.fields ++ e.fields⟩ : MomentFieldDomain) (xs ++ ys) := by
  refine ⟨by simp [hx.1,hy.1],?_⟩
  intro i
  by_cases h : i.val < d.fields.size
  · have hx' : i.val < xs.size := by rw [hx.1]; exact h
    have hd : (d.fields ++ e.fields)[i.val]'i.isLt = d.fields[i.val]'h := by
      simp [h]
    rw [show momentField (xs ++ ys) i.val = momentField xs i.val by
      unfold momentField
      rw [Array.getElem?_eq_getElem (by simp; omega),Array.getElem?_eq_getElem hx']
      simp [hx']]
    rw [hd]
    exact hx.2 ⟨i.val,h⟩
  · have he : i.val - d.fields.size < e.fields.size := by
      have hi := i.isLt
      simp only [Array.size_append] at hi
      omega
    have hy' : i.val - xs.size < ys.size := by simpa only [hx.1,hy.1] using he
    have hd : (d.fields ++ e.fields)[i.val]'i.isLt = e.fields[i.val-d.fields.size]'he := by
      simp [Array.getElem_append,h]
    rw [show momentField (xs ++ ys) i.val = momentField ys (i.val-d.fields.size) by
      unfold momentField
      have hi : i.val < (xs ++ ys).size := by
        simpa only [Array.size_append,hx.1,hy.1] using i.isLt
      rw [Array.getElem?_eq_getElem hi]
      simp only [Array.getElem_append,hx.1]
      rw [dite_eq_right h,Array.getElem?_eq_getElem (by simpa only [hy.1] using he)]]
    rw [hd]
    exact hy.2 ⟨i.val-d.fields.size,he⟩

def momentOccupancyDomain : L2FloatRowDomain := ⟨1,1,true⟩

def momentOccupancyValue (occupied : Bool) : FloatArray :=
  ⟨#[if occupied then 1 else 0]⟩

def momentCalendarOccupancyLayout (d : MomentCalendarDomain) : MomentFieldDomain :=
  ⟨Array.replicate d.slots momentOccupancyDomain⟩

def momentCalendarOccupancy (d : MomentCalendarDomain)
    (xs : List (Nat × Array FloatArray)) : Array FloatArray :=
  Array.ofFn (fun k : Fin d.slots =>
    momentOccupancyValue (momentCalendarSelect xs k.val).isSome)

theorem momentCalendarOccupancy_member (d : MomentCalendarDomain)
    (xs : List (Nat × Array FloatArray))
    (h : ∀ b, Domain.member momentOccupancyDomain (momentOccupancyValue b)) :
    Domain.member (momentCalendarOccupancyLayout d) (momentCalendarOccupancy d xs) := by
  refine ⟨by simp [momentCalendarOccupancyLayout,momentCalendarOccupancy],?_⟩
  intro i
  have hi : i.val < d.slots := by
    simpa [momentCalendarOccupancyLayout] using i.isLt
  have hv : momentField (momentCalendarOccupancy d xs) i.val =
      momentOccupancyValue (momentCalendarSelect xs i.val).isSome := by
    unfold momentField momentCalendarOccupancy
    rw [Array.getElem?_eq_getElem (by simpa only [Array.size_ofFn] using hi)]
    simp
  rw [hv]
  simpa [momentCalendarOccupancyLayout] using h (momentCalendarSelect xs i.val).isSome

def momentCalendarOutputLayout (d : MomentCalendarDomain) (occupancy : Bool) :
    MomentFieldDomain :=
  if occupancy then ⟨(momentCalendarLayout d).fields ++ (momentCalendarOccupancyLayout d).fields⟩
  else momentCalendarLayout d

def momentCalendarOutput (d : MomentCalendarDomain) (zero : Array FloatArray)
    (occupancy : Bool) (xs : List (Nat × Array FloatArray)) : Array FloatArray :=
  if occupancy then momentCalendarPack d zero xs ++ momentCalendarOccupancy d xs
  else momentCalendarPack d zero xs

theorem momentCalendarOutput_member (d : MomentCalendarDomain)
    (zero : Array FloatArray) (hz : Domain.member d.row zero)
    (occupancy : Bool) (xs : List (Nat × Array FloatArray)) (hx : Domain.member d xs)
    (h : ∀ b, Domain.member momentOccupancyDomain (momentOccupancyValue b)) :
    Domain.member (momentCalendarOutputLayout d occupancy)
      (momentCalendarOutput d zero occupancy xs) := by
  cases occupancy
  · exact momentCalendarPack_member d zero hz xs hx
  · exact momentFieldAppend_member _ _ _ _ (momentCalendarPack_member d zero hz xs hx)
      (momentCalendarOccupancy_member d xs h)

/-- Public zero padding is checked at construction, then all private
    evaluation is selection/copying of native fields, without arithmetic. -/
def makeMomentCalendar? (d : MomentCalendarDomain) (n : Nat) (fixed : Bool := false)
    (occupancy : Bool := false) :
    Option (Transformation (MomentDatasetDomain MomentCalendarDomain) SymmetricDistance
      (MomentDatasetDomain MomentFieldDomain) SymmetricDistance) :=
  let zero := d.row.fields.map fun field => (⟨Array.replicate field.width 0⟩ : FloatArray)
  letI := d.row.memberDecidable zero
  letI (b : Bool) := momentOccupancyDomain.memberDecidable (momentOccupancyValue b)
  if hz : Domain.member d.row zero then
    if hm : ∀ b, Domain.member momentOccupancyDomain (momentOccupancyValue b) then
      some (makeMomentUnitMap d (momentCalendarOutputLayout d occupancy) n fixed
        (momentCalendarOutput d zero occupancy)
        (fun xs hx => momentCalendarOutput_member d zero hz occupancy xs hx hm))
    else none
  else none

end OpenDP
