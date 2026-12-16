module

public import OpenDP.Transformations.MomentLagPair
public import OpenDP.Transformations.MomentCalendarViews
import all Init.Data.FloatArray.Basic

@[expose] public section

namespace OpenDP

open scoped BigOperators
set_option warningAsError true

theorem momentLagSelect_map {A B : Type} (f : A → B) (rows : List A) :
    momentLagSelect (rows.map f) = (momentLagSelect rows).map f := by
  cases rows with
  | nil => rfl
  | cons r rs => cases rs <;> rfl

theorem momentKeyBucket_map_payload {A B : Type} (f : A → B) (rows : List (Nat × A)) (t : Nat) :
    momentKeyBucket t (rows.map (fun (t,x) => (t,f x))) = (momentKeyBucket t rows).map f := by
  simp [momentKeyBucket,List.filter_map,List.map_map,Function.comp_def]

theorem momentCalendarSelect_eq_bucket (rows : List (Nat × Array FloatArray)) (t : Nat) :
    momentCalendarSelect rows t = momentLagSelect (momentKeyBucket t rows) := by
  unfold momentCalendarSelect momentKeyBucket
  have he : (fun r : Nat × Array FloatArray => r.1 == t) = (fun r => decide (r.1 = t)) := by
    funext r
    by_cases h : r.1 = t <;> simp [h]
  rw [he]
  cases rows.filter (fun r => decide (r.1 = t)) with
  | nil => rfl
  | cons r rs => cases rs <;> rfl

/-- Weight each occupied slot by its original multiplicity. When the
    weight is the selected forward product, nonunique slots vanish. -/
theorem momentLagSum_bySlot {A : Type} (rows : List (Nat × A)) (keys : Finset Nat) (f : Nat → Rat)
    (hk : ∀ r ∈ rows, r.1 ∈ keys) :
    (rows.map (fun r => f r.1)).sum = ∑ t ∈ keys, ((momentKeyBucket t rows).length : Rat)*f t := by
  induction rows with
  | nil => simp [momentKeyBucket]
  | cons r rows ih =>
    have hmem : r.1 ∈ keys := hk _ (by simp)
    simp only [List.map_cons,List.sum_cons]
    rw [ih (fun s hs => hk s (List.mem_cons_of_mem r hs))]
    conv_lhs =>
      rw [show f r.1 = ∑ t ∈ keys, if t = r.1 then f t else 0 by simp [hmem]]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    by_cases he : r.1 = t <;>
      simp [momentKeyBucket,he,eq_comm (a := t) (b := r.1),add_mul,add_comm]

theorem momentCalendarZero_coordinate (d : MomentCalendarDomain) (i : MomentFieldIndex d.row) :
    momentRowCoordinate (momentField (momentCalendarZero d) i.1.val) i.2.val = 0 := by
  simp [momentRowCoordinate,momentField,momentCalendarZero,i.1.isLt,i.2.isLt,
    FloatArray.get?,FloatArray.size,FloatArray.get]

theorem momentCalendarZero_rat (d : MomentCalendarDomain) (i : MomentFieldIndex d.row)
    (hz : (decodeFloat (0 : Float)).getD 0 = 0) :
    momentRowRat (momentField (momentCalendarZero d) i.1.val) i.2.val = 0 := by
  rw [momentRowRat,momentCalendarZero_coordinate d i]
  exact hz

set_option maxHeartbeats 600000 in
/-- The occupied forward contraction is the existing zero-padded lag
    coordinate on non-intercept features. Both endpoint fields must match.
    A missing endpoint contributes zero in either evaluation. -/
theorem momentLagCalendar_exact {A : Type} {d : MomentCalendarDomain}
    (c : CalendarLagCoordinate d) (hc : c.lag = 1) (l r : Nat)
    (rows : List (Nat × A)) (observe : A → MomentPairObservation) (fields : A → Array FloatArray)
    (hz : (decodeFloat (0 : Float)).getD 0 = 0)
    (ht : ∀ x ∈ rows, x.1 < d.slots)
    (hl : ∀ x, (observe x).value l = momentRowRat (momentField (fields x) c.left.1.val) c.left.2.val)
    (hr : ∀ x, (observe x).value r = momentRowRat (momentField (fields x) c.right.1.val) c.right.2.val) :
    (⟨none,.none,[l],[r]⟩ : MomentLagAtom).value [rows.map (fun (t,x) => (t,observe x))] =
      c.exact (rows.map (fun (t,x) => (t,fields x))) := by
  let a : MomentLagAtom := ⟨none,.none,[l],[r]⟩
  let bucket := fun t => momentKeyBucket t rows
  let prodAt := fun t =>
    match momentLagSelect (bucket t), momentLagSelect (bucket (t+1)) with
    | some x,some y => (observe x).value l * (observe y).value r
    | _,_ => 0
  have hsample (x : Nat × A) : a.sample (fun j =>
        momentKeyBucket j (rows.map (fun (t,y) => (t,observe y)))) (x.1,observe x.2) = prodAt x.1 := by
    simp only [MomentLagAtom.sample,momentKeyBucket_map_payload,momentLagSelect_map]
    dsimp only [prodAt,bucket]
    cases momentLagSelect (momentKeyBucket x.1 rows) <;>
      cases momentLagSelect (momentKeyBucket (x.1+1) rows) <;> simp [a,MomentLagAtom.contract]
  have hmass (t : Nat) : ((momentKeyBucket t rows).length : Rat)*prodAt t = prodAt t := by
    dsimp only [prodAt,bucket]
    cases momentKeyBucket t rows with
    | nil => simp [momentLagSelect]
    | cons x xs => cases xs <;> simp [momentLagSelect]
  have hlast (t : Nat) (h : d.slots ≤ t+1) : prodAt t = 0 := by
    have he : momentKeyBucket (t+1) rows = [] :=
      momentKeyBucket_absent _ _ (fun hm => by
        obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
        have hlt := ht x hx
        omega)
    simp only [prodAt,bucket,he]
    cases momentLagSelect (momentKeyBucket t rows) <;> simp [momentLagSelect]
  have hslots : ∀ x ∈ rows, x.1 ∈ Finset.range d.slots := by
    intro x hx
    exact Finset.mem_range.mpr (ht x hx)
  have hreduce :
      a.value [rows.map (fun (t,x) => (t,observe x))] = ∑ t ∈ Finset.range d.slots, prodAt t := by
    simp only [MomentLagAtom.value,MomentLagAtom.reduce,a,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,
      MomentLagAtom.samples_eq,List.map_map,Function.comp_def,hsample]
    rw [momentLagSum_bySlot rows _ prodAt hslots]
    exact Finset.sum_congr rfl (fun t _ => hmass t)
  change a.value _ = _
  rw [hreduce]
  have hbound : (∑ t ∈ Finset.range d.slots, prodAt t) = ∑ t ∈ Finset.range (d.slots-1), prodAt t := by
    symm
    apply Finset.sum_subset
    · exact Finset.range_mono (Nat.sub_le _ _)
    · intro t hm hn
      exact hlast t (by
        simp only [Finset.mem_range,not_lt] at hm hn
        omega)
  rw [hbound,CalendarLagCoordinate.exact,hc,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  apply Finset.sum_congr rfl
  intro t _
  simp only [momentCalendarSlot,momentCalendarSelect_eq_bucket,momentKeyBucket_map_payload,
    momentLagSelect_map]
  dsimp only [prodAt,bucket]
  cases momentLagSelect (momentKeyBucket t rows) <;>
    cases momentLagSelect (momentKeyBucket (t+1) rows) <;>
    simp [hl,hr,momentCalendarZero_rat _ _ hz]

theorem momentLag_unscaled_additive (a : MomentLagAtom) (ha : a.divisor = .none)
    (xs : List (List MomentLagRow)) :
    a.value xs = (xs.map (fun rows => a.value [rows])).sum := by
  induction xs with
  | nil => simp [MomentLagAtom.value,MomentLagAtom.reduce,ha]
  | cons x xs ih =>
    simp only [MomentLagAtom.value,MomentLagAtom.reduce,ha,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,
      List.append_nil,List.map_append,List.sum_append,List.sum_cons] at ih ⊢
    rw [ih]

structure MomentLagCalendarSeed {d : MomentGroupedDomain (List Nat)} (p : MomentPersonCalendar d)
    (features : Array (MomentFieldIndex p.domain.row)) (coord : CalendarViewAtom p.domain × Rat) where
  request : MomentLagRequest
  sound (xs : List (List (List Nat × Array FloatArray)))
    (hx : ∀ u ∈ xs, Domain.member d.vector.elementDomain u) :
    momentLagRequestValue request (xs.map (momentLagLift p.time p.slots features)) =
      (xs.map fun u => coord.2 * coord.1.exact (p.project u)).sum

def momentLagCalendarSeed? {d : MomentGroupedDomain (List Nat)} (p : MomentPersonCalendar d)
    (features : Array (MomentFieldIndex p.domain.row)) (coord : CalendarViewAtom p.domain × Rat) :
    Option (MomentLagCalendarSeed p features coord) := do
  match hcoord : coord with
  | (.centered _,_) => none
  | (.lag c,q) =>
    let l ← features.findIdx? (fun j => decide (j = c.left))
    let r ← features.findIdx? (fun j => decide (j = c.right))
    if hc : c.lag = 1 ∧ q ≠ 0 ∧ (decodeFloat (0 : Float)).getD 0 = 0 ∧
        features[l]? = some c.left ∧ features[r]? = some c.right then
      let a : MomentLagAtom := ⟨none,.none,[l],[r]⟩
      return ⟨[(q,a)],fun xs hx => by
        rw [hcoord]
        simp only [momentLagRequestValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
          add_zero,CalendarViewAtom.exact]
        rw [momentLag_unscaled_additive a rfl,List.map_map,← List.sum_map_mul_left]
        congr 1
        apply List.map_congr_left
        intro u hu
        let rows := u.map (fun x => (x.1[p.time]?.getD p.slots,x))
        let observe := momentPairLift (fun (k : List Nat) j => k[j]?.getD 0) features
        have htime (x : Nat × (List Nat × Array FloatArray)) (hm : x ∈ rows) : x.1 < p.slots := by
          exact (p.valid u (hx u hu) (x.1,x.2.2)
            (by simpa [rows,MomentPersonCalendar.project,List.map_map,Function.comp_def] using
              List.mem_map_of_mem (f := fun x => (x.1,x.2.2)) hm)).1
        have hread (i : Nat) (f : MomentFieldIndex p.domain.row) (hi : features[i]? = some f)
            (x : List Nat × Array FloatArray) :
            (observe x).value i = momentRowRat (momentField x.2 f.1.val) f.2.val := by
          obtain ⟨h,he⟩ := Array.getElem?_eq_some_iff.mp hi
          simp only [observe,momentPairLift,dite_eq_left h]
          rw [he]
          rfl
        simpa only [a,rows,observe,momentLagLift,MomentPersonCalendar.project,List.map_map,
          Function.comp_def] using congrArg (q * ·)
          (momentLagCalendar_exact c hc.1 l r rows observe Prod.snd hc.2.2.1 htime
            (hread l c.left hc.2.2.2.1) (hread r c.right hc.2.2.2.2))⟩
    else none

/-- A scalar with these axes represents an entire ordinary lag block.
    A coordinate selected from a wider field does not meet this condition. -/
def CalendarLagCoordinate.scalarLagOne {d : MomentCalendarDomain} (c : CalendarLagCoordinate d) : Bool :=
  c.lag == 1 && d.row.fields[c.left.1.val].width == 1 && d.row.fields[c.right.1.val].width == 1

def momentLagScalarCoordinate? {d : MomentCalendarDomain} (features : Array (MomentFieldIndex d.row))
    (request : MomentLagRequest) : Option (CalendarLagCoordinate d) := do
  let [(_,⟨none,.none,[l],[r]⟩)] := request | none
  let c : CalendarLagCoordinate d := ⟨← features[l]?,← features[r]?,1⟩
  if c.scalarLagOne && 1 < d.slots then some c else none

/-- Set the scale of a complete forward scalar coordinate to one in
    the shared encoding. The view checker verifies the resulting ratio. -/
def momentLagScalarRepresentative {d : MomentCalendarDomain} (features : Array (MomentFieldIndex d.row))
    (request : MomentLagRequest) : Rat × MomentLagRequest :=
  match request with
  | [(q,a)] => if (momentLagScalarCoordinate? (d := d) features request).isSome then (q,[(1,a)]) else (1,request)
  | _ => (1,request)

/-- Seed the same symbolic elimination with checked coordinates of the
    calendar blocks that actually run. These coordinates lead the symbolic
    layout and reference the existing native block instead of being run again. -/
def momentLagCalendarSeeds {d : MomentGroupedDomain (List Nat)} (p : MomentPersonCalendar d)
    (features : Array (MomentFieldIndex p.domain.row)) {bs : List (CertifiedCalendarBlock p.domain)}
    (layout : CalendarViewLayout bs) :
    Array ((i : Fin layout.terms.toArray.size) × MomentLagCalendarSeed p features layout.terms.toArray[i.val]) :=
  (List.finRange layout.terms.toArray.size |>.filterMap fun i =>
    (momentLagCalendarSeed? p features layout.terms.toArray[i.val]).map (fun s => ⟨i,s⟩)).toArray

end OpenDP
