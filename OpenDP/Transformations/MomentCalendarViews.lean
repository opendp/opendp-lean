module

public import OpenDP.Transformations.MomentCalendar

@[expose] public section

namespace OpenDP

set_option warningAsError true

inductive CalendarViewAtom (d : MomentCalendarDomain)
  | lag (c : CalendarLagCoordinate d)
  | centered (c : CalendarCenteredCoordinate d)
  deriving DecidableEq

def CalendarViewAtom.exact {d : MomentCalendarDomain} (a : CalendarViewAtom d)
    (xs : List (Nat × Array FloatArray)) : Rat :=
  match a with
  | .lag c => c.exact xs
  | .centered c => c.exact xs

def CalendarViewAtom.key {d : MomentCalendarDomain} (a : CalendarViewAtom d) :
    Nat × Nat × Nat × Nat × Nat × Nat :=
  match a with
  | .lag c => (0,c.lag,c.left.1.val,c.left.2.val,c.right.1.val,c.right.2.val)
  | .centered c => (1,c.between.toNat,c.left.1.val,c.left.2.val,c.right.1.val,c.right.2.val)

/-- Symbolic physical coordinates come from the blocks that actually run. -/
structure CalendarViewLayout {d : MomentCalendarDomain} (bs : List (CertifiedCalendarBlock d)) where
  terms : List (CalendarViewAtom d × Rat)
  sound : ∀ xs, (bs.flatMap (fun b => b.unit.coordinates)).map (fun c => c.ideal xs) =
    terms.map (fun (a,q) => q*a.exact xs)

def calendarViewLayout? {d : MomentCalendarDomain} :
    (bs : List (CertifiedCalendarBlock d)) → Option (CalendarViewLayout bs)
  | [] => some ⟨[],by intros; rfl⟩
  | b::bs => do
    let tail ← calendarViewLayout? bs
    let head : {ts : List (CalendarViewAtom d × Rat) //
        ∀ xs, b.unit.coordinates.map (fun c => c.ideal xs) =
          ts.map (fun (a,q) => q*a.exact xs)} ←
      match b.lagLayout,b.centeredLayout with
      | some l,_ => some ⟨l.terms.map (fun c => (.lag c,1)),fun xs => by
          rw [l.sound]; simp [CalendarViewAtom.exact]⟩
      | none,some l => some ⟨l.terms.map (fun (c,q) => (.centered c.normalize,q)),fun xs => by
          rw [l.sound]
          simp [CalendarViewAtom.exact,CalendarCenteredCoordinate.normalize_sound]⟩
      | none,none => none
    return ⟨head.val ++ tail.terms,fun xs => by
      simp only [List.flatMap_cons,List.map_append,head.property,tail.sound]⟩

/-- A sparse linear view is proved on every calendar, and extends by
    linearity to the sum across calendars. Lag and occupied scatter use
    different symbols, even when their public matrix shapes coincide. -/
structure CertifiedCalendarView {d : MomentCalendarDomain}
    (physical : Array (CalendarViewAtom d × Rat)) (logical : List (CalendarViewAtom d)) where
  weights : List (Fin physical.size × Rat)
  sound : ∀ xs,
    (logical.map (fun a => a.exact xs)).sum =
    (weights.map (fun (i,r) => r*(physical[i.val].2 * physical[i.val].1.exact xs))).sum

theorem CertifiedCalendarView.sum_exact {d : MomentCalendarDomain}
    {physical : Array (CalendarViewAtom d × Rat)} {logical : List (CalendarViewAtom d)}
    (v : CertifiedCalendarView physical logical) (units : List (List (Nat × Array FloatArray))) :
    (units.map (fun xs => (logical.map (fun a => a.exact xs)).sum)).sum =
    (v.weights.map (fun (i,r) => r*(units.map (fun xs =>
      physical[i.val].2 * physical[i.val].1.exact xs)).sum)).sum := by
  simp only [v.sound]
  induction units with
  | nil => simp
  | cons xs units ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    induction v.weights with
    | nil => simp
    | cons w ws ih' =>
      simp only [List.map_cons,List.sum_cons] at ih' ⊢
      rw [mul_add,← ih']
      ring

/-- Reconstruction on the ideal output of the actual concatenated blocks,
    with the same coordinate order used by execution. -/
theorem CertifiedCalendarView.blocks_exact {d : MomentCalendarDomain}
    {bs : List (CertifiedCalendarBlock d)} (layout : CalendarViewLayout bs)
    {logical : List (CalendarViewAtom d)} (v : CertifiedCalendarView layout.terms.toArray logical)
    (units : List (List (Nat × Array FloatArray))) :
    (units.map (fun xs => (logical.map (fun a => a.exact xs)).sum)).sum =
    (v.weights.map (fun (i,r) => r*(units.map (fun xs =>
      (((bs.flatMap (fun b => b.unit.coordinates)).map (fun c => c.ideal xs))[i.val]?).getD 0)).sum)).sum := by
  rw [v.sum_exact]
  congr 1
  apply List.map_congr_left
  intro ⟨i,r⟩ _
  apply congrArg (fun qs : List Rat => r*qs.sum)
  apply List.map_congr_left
  intro xs _
  rw [layout.sound]
  have hi : i.val < layout.terms.length := by simpa using i.isLt
  simp [hi]

open scoped BigOperators in
theorem CertifiedCalendarView.adjoint {d : MomentCalendarDomain} {n : Nat}
    {physical : Array (CalendarViewAtom d × Rat)} {logical : Fin n → List (CalendarViewAtom d)}
    (v : ∀ i, CertifiedCalendarView physical (logical i)) (u : Fin n → Rat)
    (z : Fin physical.size → Rat) :
    (∑ i, u i*(((v i).weights.map (fun w => w.2*z w.1)).sum)) =
    ∑ j, (∑ i, u i*(((v i).weights.map (fun w => if w.1 = j then w.2 else 0)).sum))*z j :=
  momentSparse_adjoint (fun i => (v i).weights) u z

def certifyCalendarView? {d : MomentCalendarDomain}
    (physical : Array (CalendarViewAtom d × Rat)) (lookup : CalendarViewAtom d → Option Nat) :
    (logical : List (CalendarViewAtom d)) → Option (CertifiedCalendarView physical logical)
  | [] => some ⟨[],fun _ => rfl⟩
  | a::as => do
    let i ← lookup a
    if h : i < physical.size then
      let b := physical[i].1
      let q := physical[i].2
      if he : b = a ∧ q ≠ 0 then
        let tail ← certifyCalendarView? physical lookup as
        return ⟨(⟨i,h⟩,q⁻¹)::tail.weights,fun xs => by
          simp only [List.map_cons,List.sum_cons,tail.sound xs]
          congr 1
          change a.exact xs = q⁻¹*(q*b.exact xs)
          rw [he.1,← mul_assoc,inv_mul_cancel₀ he.2,one_mul]⟩
      else none
    else none

end OpenDP
