module

public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.FinRange
public meta import Mathlib.Tactic.Linarith
public meta import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sums over lists

Rational sums and products over lists that mathlib states only for finsets or
multisets, or not at all: linearity, absolute bounds, Cauchy–Schwarz, regrouping
by key, and conversion to `Fin`-indexed sums.
-/

set_option warningAsError true

namespace OpenDP

open scoped BigOperators

theorem listDot_abs_le {I : Type*} (is : List I) (x y : I → Rat) :
    2*|(is.map (fun i => x i*y i)).sum| ≤
      (is.map (fun i => (x i)^2)).sum + (is.map (fun i => (y i)^2)).sum := by
  induction is with
  | nil => simp
  | cons i is ih =>
    have hp : 2*|x i*y i| ≤ (x i)^2+(y i)^2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|x i|-|y i|),sq_abs (x i),sq_abs (y i)]
    simp only [List.map_cons,List.sum_cons]
    have h := mul_le_mul_of_nonneg_left
      (abs_add_le (x i*y i) (is.map (fun j => x j*y j)).sum) (by decide : (0 : Rat) ≤ 2)
    linarith

theorem listSum_eq_fin {α : Type*} (L : List α) (f : α → Rat) :
    (L.map f).sum = ∑ i : Fin L.length, f L[i] := by
  rw [← List.sum_ofFn]
  congr 1
  exact (List.ofFn_getElem_eq_map L f).symm

theorem finSum_array {α : Type*} (a : Array α) (f : α → Rat) :
    ∑ i : Fin a.size, f a[i] = (a.toList.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

theorem listSum_sq_le {α : Type*} (L : List α) (u : α → Rat) :
    (L.map u).sum^2 ≤ L.length * (L.map fun x => u x^2).sum := by
  rw [listSum_eq_fin,listSum_eq_fin]
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Fin L.length))
    (r := fun i => u L[i]) (f := fun _ => 1) (g := fun i => u L[i]^2)
    (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by rw [one_mul])
  simpa using h

theorem listSum_abs_le {α : Type*} (xs : List α) (f bound : α → Rat)
    (h : ∀ x ∈ xs, |f x| ≤ bound x) : |(xs.map f).sum| ≤ (xs.map bound).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.map_cons,List.sum_cons] using (abs_add_le (f x) (xs.map f).sum).trans
      (add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy]))))

theorem listSum_weighted_sq_le {α : Type*} (L : List α) (a m : α → Rat) :
    (L.map fun x => a x * m x).sum^2 ≤
      (L.map fun x => |a x|).sum * (L.map fun x => |a x| * m x^2).sum := by
  have h1 : |(L.map fun x => a x * m x).sum| ≤ (L.map fun x => |a x| * |m x|).sum :=
    listSum_abs_le L _ _ (fun x _ => le_of_eq (abs_mul _ _))
  have h2 : (L.map fun x => |a x| * |m x|).sum^2 ≤
      (L.map fun x => |a x|).sum * (L.map fun x => |a x| * m x^2).sum := by
    rw [listSum_eq_fin,listSum_eq_fin,listSum_eq_fin]
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro i _; exact abs_nonneg _
    · intro i _; exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
    · intro i _
      apply le_of_eq
      rw [mul_pow,sq_abs,sq_abs,pow_two,← mul_assoc,abs_mul_abs_self]
  calc _ = |(L.map fun x => a x * m x).sum|^2 := (sq_abs _).symm
    _ ≤ (L.map fun x => |a x| * |m x|).sum^2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ _ := h2

/-- Collect a sum by the value of a key. -/
theorem listSum_regroup {α β : Type*} [DecidableEq β] (L : List α) (key : α → β)
    (f : α → Rat) (g : β → Rat) (D : List β) (hD : D.Nodup) (hk : ∀ x ∈ L, key x ∈ D) :
    (L.map fun x => f x * g (key x)).sum =
      (D.map fun k => ((L.filter fun x => key x = k).map f).sum * g k).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons,List.sum_cons,ih (fun y hy => hk y (by simp [hy]))]
    have he : (D.map fun k => (((x::L).filter fun y => key y = k).map f).sum * g k) =
        D.map fun k => (if key x = k then f x * g k else 0) +
          ((L.filter fun y => key y = k).map f).sum * g k := by
      apply List.map_congr_left
      intro k _
      by_cases h : key x = k <;> simp [h,add_mul]
    rw [he,List.sum_map_add]
    congr 1
    rw [← List.sum_toFinset _ hD,Finset.sum_ite_eq]
    simp [hk x (by simp)]

theorem listSum_neg {α : Type*} (L : List α) (f : α → Rat) :
    (L.map fun x => -f x).sum = -(L.map f).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons,List.sum_cons,ih]; ring

theorem listSum_sub {α : Type*} (L : List α) (f g : α → Rat) :
    (L.map fun a => f a - g a).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons,List.sum_cons,ih]; ring

theorem listSum_sub_zip {α : Type*} (f : α → Rat) :
    ∀ (a b : List α), a.length = b.length →
      (a.map f).sum - (b.map f).sum = ((a.zip b).map fun p => f p.1 - f p.2).sum
  | [], [], _ => by simp
  | x :: a, y :: b, h => by
    simp only [List.length_cons,Nat.add_right_cancel_iff] at h
    simp only [List.map_cons,List.sum_cons,List.zip_cons_cons]
    rw [← listSum_sub_zip f a b h]
    ring

theorem finSum_listSum_comm {α : Type*} {k : Nat} (L : List α) (g : α → Fin k → Rat) :
    ∑ i, (L.map fun p => g p i).sum = (L.map fun p => ∑ i, g p i).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]

theorem listSum_flatMap {α β : Type*} (L : List α) (g : α → List β) (Q : β → Rat) :
    ((L.flatMap g).map Q).sum = (L.map fun a => ((g a).map Q).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons,List.sum_append,ih]

theorem listSum_split3 {α : Type*} (L : List α) (p1 p2 : α → Bool) (Q : α → Rat) (k : Rat) :
    (L.map fun m => if p1 m then Q m else if p2 m then k * Q m else 0).sum =
      ((L.filter p1).map Q).sum + k * ((L.filter p2).map Q).sum - k * ((L.filter fun m => p1 m && p2 m).map Q).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.filter_cons]
    by_cases h1 : p1 a = true <;> by_cases h2 : p2 a = true <;> simp [h1,h2] <;> ring

theorem listSum_affine {α : Type*} (L : List α) (w p q r : α → Rat) (a : Rat) :
    (L.map fun K => w K * (p K + 2*q K*a - 2*r K*a^2)).sum =
      (L.map fun K => w K * p K).sum + 2*(L.map fun K => w K * q K).sum*a -
        2*(L.map fun K => w K * r K).sum*a^2 := by
  induction L with
  | nil => simp
  | cons K L ih => simp only [List.map_cons,List.sum_cons,ih]; ring

theorem listSum_box5 {α : Type*} (L : List α) (f1 f2 f3 f4 f5 : α → Rat) (e1 e2 e3 e4 e5 : Rat) :
    (L.map fun K => 2*(f1 K*e1 + f2 K*e2 + f3 K*e3 + f4 K*e4 + f5 K*e5)).sum =
      2*((L.map f1).sum*e1 + (L.map f2).sum*e2 + (L.map f3).sum*e3 + (L.map f4).sum*e4 + (L.map f5).sum*e5) := by
  induction L with
  | nil => simp
  | cons K L ih => simp only [List.map_cons,List.sum_cons,ih]; ring

theorem listSum_filter_fin {α : Type*} (rs : List α) (p : α → Bool) (f : α → Rat) :
    ((rs.filter p).map f).sum = ∑ i : Fin rs.length, if p rs[i] = true then f rs[i] else 0 := by
  rw [← List.sum_ofFn]
  simp only [Fin.getElem_fin]
  rw [List.ofFn_getElem_eq_map rs (fun x => if p x = true then f x else 0)]
  induction rs with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : p x = true
    · simp [hx,ih]
    · simp [hx,ih]

theorem listSum_filter_filter {α : Type*} (q p : α → Bool) (f : α → Rat) (hf : ∀ x, q x = false → f x = 0)
    (L : List α) : (((L.filter q).filter p).map f).sum = ((L.filter p).map f).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases hq : q x <;> cases hp : p x <;>
      simp only [List.filter_cons,hq,hp,Bool.false_eq_true,↓reduceIte,List.map_cons,List.sum_cons,ih]
    rw [hf x hq,zero_add]

/-- `Σ_i` over a list of counts at most 1 is at most its length. -/
theorem listSum_le_length {β : Type*} (I : List β) (f : β → Nat) (hf : ∀ i ∈ I, f i ≤ 1) :
    (I.map f).sum ≤ I.length := by
  induction I with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have := hf i (by simp)
    have := ih (fun j hj => hf j (by simp [hj]))
    omega

theorem countP_le_sum_cover {α β : Type*} (p : α → Bool) (q : β → α → Bool) (I : List β) (l : List α)
    (h : ∀ x ∈ l, p x = true → ∃ i ∈ I, q i x = true) :
    l.countP p ≤ (I.map fun i => l.countP (q i)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy => h y (by simp [hy]))
    simp only [List.countP_cons]
    have hsplit : (I.map fun i => xs.countP (q i) + (if q i x = true then 1 else 0)).sum =
        (I.map fun i => xs.countP (q i)).sum + (I.map fun i => if q i x = true then 1 else 0).sum := by
      rw [← List.sum_map_add]
    rw [hsplit]
    have hx : (if p x = true then 1 else 0) ≤ (I.map fun i => if q i x = true then 1 else 0).sum := by
      split
      · next hp =>
        obtain ⟨i,hi,hq⟩ := h x (by simp) hp
        have := List.single_le_sum (l := I.map fun i => if q i x = true then 1 else 0)
          (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
        simp only [hq,↓reduceIte] at this
        exact this
      · exact Nat.zero_le _
    omega

theorem listSum_ite_count {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α] (L : List α) (a : α) :
    (L.map fun c => if c = a then (1 : Rat) else 0).sum = L.count a := by
  induction L with
  | nil => simp
  | cons c L ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.count_cons]
    by_cases h : c = a
    · simp [h]; ring
    · simp [h]

theorem listSum_swap_mul {α β : Type*} (C : List α) (rs : List β) (g : β → Rat) (h : β → α → Rat) :
    (C.map fun c => (rs.map fun row => g row * h row c).sum).sum =
      (rs.map fun row => g row * (C.map (h row)).sum).sum := by
  induction C with
  | nil => simp
  | cons c C ih =>
    simp only [List.map_cons,List.sum_cons,ih,mul_add]
    rw [List.sum_map_add]

theorem listProd_abs_le_one {α : Type*} (K : List α) (v : α → Rat) (hv : ∀ f, |v f| ≤ 1) :
    |(K.map v).prod| ≤ 1 := by
  induction K with
  | nil => simp
  | cons f K ih =>
    simp only [List.map_cons,List.prod_cons,abs_mul]
    exact (mul_le_mul (hv f) ih (abs_nonneg _) zero_le_one).trans (by rw [one_mul])

theorem listProd_abs_le {α : Type*} (K : List α) (v : α → Rat) (hv : ∀ f, |v f| ≤ 1)
    {c : α} (hc : c ∈ K) : |(K.map v).prod| ≤ |v c| := by
  induction K with
  | nil => simp at hc
  | cons f K ih =>
    simp only [List.map_cons,List.prod_cons,abs_mul]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact mul_le_of_le_one_right (abs_nonneg _) (listProd_abs_le_one K v hv)
    · exact (mul_le_mul (hv f) (ih hc) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])

theorem finRange_map_getElem {α β : Type*} (rs : List α) (f : α → β) :
    (List.finRange rs.length).map (fun i => f rs[i]) = rs.map f := by
  apply List.ext_getElem <;> simp

theorem finRange_filter_getElem {α : Type*} (X : List α) (p : α → Bool) :
    ((List.finRange X.length).filter (fun j => p X[j])).map (fun j => X[j]) = X.filter p := by
  have h := finRange_map_getElem X id
  simp only [id,List.map_id] at h
  conv_rhs => rw [← h]
  rw [List.filter_map]
  rfl

end OpenDP
