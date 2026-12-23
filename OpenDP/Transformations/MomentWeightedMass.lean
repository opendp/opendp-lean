module

public import OpenDP.Transformations.MomentTermStability

@[expose] public section

/-!
# Weighted mass

A normalized term whose mass sums a weight field: with the weight once in
each monomial, its value is

  Σ_g ( Σ_h (Σ_{(g,h)} w·a) (Σ_{(g,h)} w·b) ) / (Σ_g w)

with the convention x/0 = 0. A diagonal (inner singleton) puts each row in its
own bucket. This is the stage 0 spike (`experiments/WeightedMassSpike.lean`)
on keyed rows, with weights in [0, W] and the endpoints without the weight
bounded by `A` and `B`:

* inserting one row into a shared bucket moves the statistic by at most
  `3·w·A·B` (`momentWStat_insert_row`);
* inserting rows whose buckets hold no other row (diagonals, or pairs whose
  outer and inner keys contain an exclusive grouping) moves it by at most
  `(Σ w)·A·B` (`momentWStat_insert_fresh`).

`MomentStatTerm.weightedRadius?` and `MomentStatTerm.close_le_weighted`
state these on the bounds distance.
-/

namespace OpenDP

open scoped BigOperators

set_option warningAsError true

/-- A row of a weighted pair statistic: outer key, inner key (`none`: the row
    is its own bucket), weight, and the two endpoints without the weight. -/
structure MomentWRow where
  g : List Nat
  h : Option (List Nat)
  w : Rat
  a : Rat
  b : Rat

def momentWBucket (rows : List MomentWRow) (g h : List Nat) (f : MomentWRow → Rat) : Rat :=
  ((rows.filter fun r => r.g == g && r.h == some h).map f).sum

def momentWMass (rows : List MomentWRow) (g : List Nat) : Rat :=
  ((rows.filter fun r => r.g == g).map (·.w)).sum

/-- Rows that are their own bucket. -/
def momentWSelf (rows : List MomentWRow) (g : List Nat) : Rat :=
  ((rows.filter fun r => r.g == g && r.h == none).map fun r => r.w^2*(r.a*r.b)).sum

def momentWNum (H : Finset (List Nat)) (rows : List MomentWRow) (g : List Nat) : Rat :=
  (∑ h ∈ H, momentWBucket rows g h (fun r => r.w*r.a) * momentWBucket rows g h (fun r => r.w*r.b)) +
    momentWSelf rows g

/-- The statistic over outer and inner key rosters `G` and `H`. -/
def momentWGram (G H : Finset (List Nat)) (rows : List MomentWRow) : Rat :=
  ∑ g ∈ G, momentWNum H rows g / momentWMass rows g

/-- The statistic over the keys the rows hold. -/
def momentWStat (rows : List MomentWRow) : Rat :=
  momentWGram (rows.map (·.g)).toFinset (rows.filterMap (·.h)).toFinset rows

structure MomentWBounded (W A B : Rat) (r : MomentWRow) : Prop where
  w_nonneg : 0 ≤ r.w
  w_le : r.w ≤ W
  a_le : |r.a| ≤ A
  b_le : |r.b| ≤ B

/-! ## Basic facts -/

theorem momentWBucket_cons (r : MomentWRow) (rows : List MomentWRow) (g h : List Nat) (f : MomentWRow → Rat) :
    momentWBucket (r::rows) g h f = (if r.g = g ∧ r.h = some h then f r else 0) + momentWBucket rows g h f := by
  unfold momentWBucket
  by_cases hc : r.g = g ∧ r.h = some h
  · simp [hc]
  · rw [List.filter_cons_of_neg (by simpa using hc)]
    simp [hc]

theorem momentWMass_cons (r : MomentWRow) (rows : List MomentWRow) (g : List Nat) :
    momentWMass (r::rows) g = (if r.g = g then r.w else 0) + momentWMass rows g := by
  unfold momentWMass
  by_cases hc : r.g = g
  · simp [hc]
  · rw [List.filter_cons_of_neg (by simpa using hc)]
    simp [hc]

theorem momentWSelf_cons (r : MomentWRow) (rows : List MomentWRow) (g : List Nat) :
    momentWSelf (r::rows) g = (if r.g = g ∧ r.h = none then r.w^2*(r.a*r.b) else 0) + momentWSelf rows g := by
  unfold momentWSelf
  by_cases hc : r.g = g ∧ r.h = none
  · simp [hc]
  · rw [List.filter_cons_of_neg (by simpa using hc)]
    simp [hc]

theorem momentWBucket_append (xs ys : List MomentWRow) (g h : List Nat) (f : MomentWRow → Rat) :
    momentWBucket (xs++ys) g h f = momentWBucket xs g h f + momentWBucket ys g h f := by
  simp [momentWBucket,List.filter_append]

theorem momentWMass_append (xs ys : List MomentWRow) (g : List Nat) :
    momentWMass (xs++ys) g = momentWMass xs g + momentWMass ys g := by
  simp [momentWMass,List.filter_append]

theorem momentWSelf_append (xs ys : List MomentWRow) (g : List Nat) :
    momentWSelf (xs++ys) g = momentWSelf xs g + momentWSelf ys g := by
  simp [momentWSelf,List.filter_append]

theorem momentWMass_nonneg (rows : List MomentWRow) (hr : ∀ r ∈ rows, 0 ≤ r.w) (g : List Nat) :
    0 ≤ momentWMass rows g := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hx
  exact hr r (List.mem_filter.mp hr').1

/-- Weighted endpoint sums over the inner roster are at most mass times the bound. -/
theorem momentWBuckets_abs_le (rows : List MomentWRow) (hr : ∀ r ∈ rows, 0 ≤ r.w)
    (H : Finset (List Nat)) (g : List Nat) (f : MomentWRow → Rat) (C : Rat)
    (hf : ∀ r ∈ rows, |f r| ≤ r.w*C) :
    (∑ h ∈ H, |momentWBucket rows g h f|) ≤ momentWMass rows g * C := by
  induction rows with
  | nil => simp [momentWBucket,momentWMass]
  | cons r rs ih =>
    have ih' := ih (fun x hx => hr x (by simp [hx])) (fun x hx => hf x (by simp [hx]))
    have hfr := hf r (by simp)
    have hw := hr r (by simp)
    have step : ∀ h ∈ H, |momentWBucket (r::rs) g h f| ≤
        (if r.g = g ∧ r.h = some h then |f r| else 0) + |momentWBucket rs g h f| := by
      intro h _
      rw [momentWBucket_cons]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      split <;> simp
    have hsel : (∑ h ∈ H, (if r.g = g ∧ r.h = some h then |f r| else 0)) ≤
        (if r.g = g then |f r| else 0) := by
      by_cases hg : r.g = g
      · simp only [hg,true_and,ite_true]
        cases hh : r.h with
        | none => simp
        | some h0 =>
          simp only [Option.some.injEq]
          rw [Finset.sum_ite_eq]
          split <;> simp
      · simp [hg]
    calc (∑ h ∈ H, |momentWBucket (r::rs) g h f|)
        ≤ ∑ h ∈ H, ((if r.g = g ∧ r.h = some h then |f r| else 0) + |momentWBucket rs g h f|) :=
          Finset.sum_le_sum step
      _ = (∑ h ∈ H, (if r.g = g ∧ r.h = some h then |f r| else 0)) + ∑ h ∈ H, |momentWBucket rs g h f| :=
          Finset.sum_add_distrib
      _ ≤ (if r.g = g then |f r| else 0) + momentWMass rs g * C := add_le_add hsel ih'
      _ ≤ momentWMass (r::rs) g * C := by
          rw [momentWMass_cons,add_mul]
          refine add_le_add ?_ le_rfl
          split
          · exact hfr
          · simp

theorem momentWBucket_abs_le (rows : List MomentWRow) (hr : ∀ r ∈ rows, 0 ≤ r.w)
    (g h : List Nat) (f : MomentWRow → Rat) (C : Rat) (hf : ∀ r ∈ rows, |f r| ≤ r.w*C) :
    |momentWBucket rows g h f| ≤ momentWMass rows g * C := by
  have := momentWBuckets_abs_le rows hr {h} g f C hf
  simpa using this

theorem momentWSelf_abs_le (rows : List MomentWRow) (W A B : Rat) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr : ∀ r ∈ rows, MomentWBounded W A B r) (g : List Nat) :
    |momentWSelf rows g| ≤ ((rows.filter fun r => r.g == g && r.h == none).map (·.w)).sum^2*(A*B) := by
  unfold momentWSelf
  set S := rows.filter fun r => r.g == g && r.h == none
  have hS : ∀ r ∈ S, MomentWBounded W A B r := fun r h => hr r (List.mem_filter.mp h).1
  have hAB : 0 ≤ A*B := mul_nonneg hA hB
  clear_value S
  induction S with
  | nil => simp
  | cons r rs ih =>
    have ih' := ih (fun x hx => hS x (by simp [hx]))
    have hb := hS r (by simp)
    have hpos : 0 ≤ (rs.map (·.w)).sum := List.sum_nonneg (fun x hx => by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx; exact (hS y (by simp [hy])).w_nonneg)
    have hab : |r.a*r.b| ≤ A*B := by rw [abs_mul]; exact mul_le_mul hb.a_le hb.b_le (abs_nonneg _) hA
    simp only [List.map_cons,List.sum_cons]
    calc |r.w^2*(r.a*r.b) + (rs.map fun r => r.w^2*(r.a*r.b)).sum|
        ≤ |r.w^2*(r.a*r.b)| + |(rs.map fun r => r.w^2*(r.a*r.b)).sum| := abs_add_le _ _
      _ ≤ r.w^2*(A*B) + (rs.map (·.w)).sum^2*(A*B) := by
          refine add_le_add ?_ ih'
          rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left hab (sq_nonneg _)
      _ ≤ (r.w + (rs.map (·.w)).sum)^2*(A*B) := by
          nlinarith [mul_nonneg (mul_nonneg hb.w_nonneg hpos) hAB]

/-- The numerator is at most the squared mass times `A·B`. -/
theorem momentWNum_abs_le (rows : List MomentWRow) (W A B : Rat) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr : ∀ r ∈ rows, MomentWBounded W A B r) (H : Finset (List Nat)) (g : List Nat) :
    |momentWNum H rows g| ≤ momentWMass rows g ^ 2 * (A*B) := by
  -- split the group's mass into keyed rows and self rows
  let K := rows.filter fun r => r.h.isSome
  let N := rows.filter fun r => r.h.isNone
  have hw : ∀ r ∈ rows, 0 ≤ r.w := fun r h => (hr r h).w_nonneg
  have hwK : ∀ r ∈ K, 0 ≤ r.w := fun r h => hw r (List.mem_filter.mp h).1
  have hbK (h : List Nat) (f : MomentWRow → Rat) : momentWBucket rows g h f = momentWBucket K g h f := by
    unfold momentWBucket
    simp only [K,List.filter_filter]
    congr 2
    apply List.filter_congr
    intro r _
    by_cases hh : r.h = some h <;> simp [hh]
  have hsN : momentWSelf rows g = momentWSelf N g := by
    unfold momentWSelf
    simp only [N,List.filter_filter]
    congr 2
    apply List.filter_congr
    intro r _
    by_cases hh : r.h = none <;> simp [hh]
  have hmass : momentWMass rows g = momentWMass K g +
      ((N.filter fun r => r.g == g && r.h == none).map (·.w)).sum := by
    unfold momentWMass
    simp only [K,N,List.filter_filter]
    have hp := List.filter_append_perm (fun r : MomentWRow => r.h.isSome) (rows.filter fun r => r.g == g)
    rw [← (hp.map (·.w)).sum_eq,List.map_append,List.sum_append,List.filter_filter,List.filter_filter]
    congr 3
    · apply List.filter_congr; intro r _; simp [Bool.and_comm]
    · apply List.filter_congr; intro r _
      cases r.h <;> simp [Bool.and_comm]
  have hMK := momentWMass_nonneg K hwK g
  have hMN : 0 ≤ ((N.filter fun r => r.g == g && r.h == none).map (·.w)).sum :=
    List.sum_nonneg (fun x hx => by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact hw y (List.mem_filter.mp (List.mem_filter.mp hy).1).1)
  have hfa : ∀ r ∈ K, |r.w*r.a| ≤ r.w*A := fun r hm => by
    have hb := hr r (List.mem_filter.mp hm).1
    rw [abs_mul,abs_of_nonneg hb.w_nonneg]; exact mul_le_mul_of_nonneg_left hb.a_le hb.w_nonneg
  have hfb : ∀ r ∈ K, |r.w*r.b| ≤ r.w*B := fun r hm => by
    have hb := hr r (List.mem_filter.mp hm).1
    rw [abs_mul,abs_of_nonneg hb.w_nonneg]; exact mul_le_mul_of_nonneg_left hb.b_le hb.w_nonneg
  have hkeyed : |∑ h ∈ H, momentWBucket rows g h (fun r => r.w*r.a) * momentWBucket rows g h (fun r => r.w*r.b)| ≤
      momentWMass K g ^ 2 * (A*B) := by
    simp only [hbK]
    have hsum := momentWBuckets_abs_le K hwK H g _ A hfa
    calc _ ≤ ∑ h ∈ H, |momentWBucket K g h (fun r => r.w*r.a) * momentWBucket K g h (fun r => r.w*r.b)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ h ∈ H, |momentWBucket K g h (fun r => r.w*r.a)| * |momentWBucket K g h (fun r => r.w*r.b)| := by
          simp [abs_mul]
      _ ≤ ∑ h ∈ H, |momentWBucket K g h (fun r => r.w*r.a)| * (momentWMass K g * B) := by
          apply Finset.sum_le_sum; intro h _
          exact mul_le_mul_of_nonneg_left (momentWBucket_abs_le K hwK g h _ B hfb) (abs_nonneg _)
      _ = (∑ h ∈ H, |momentWBucket K g h (fun r => r.w*r.a)|) * (momentWMass K g * B) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (momentWMass K g * A) * (momentWMass K g * B) :=
          mul_le_mul_of_nonneg_right hsum (mul_nonneg hMK hB)
      _ = _ := by ring
  have hself := momentWSelf_abs_le N W A B hA hB (fun r h => hr r (List.mem_filter.mp h).1) g
  unfold momentWNum
  rw [hsN,hmass]
  have hAB : 0 ≤ A*B := mul_nonneg hA hB
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ momentWMass K g ^ 2 * (A*B) + ((N.filter fun r => r.g == g && r.h == none).map (·.w)).sum^2*(A*B) :=
        add_le_add hkeyed hself
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hMK hMN) hAB]

/-! ## Insertion -/

/-- The spike's algebraic step: one row into a bucket with endpoint sums `sa sb`. -/
theorem momentWInsert_core (M N sa sb w a b A B : Rat)
    (hM : 0 ≤ M) (hw : 0 ≤ w) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : |a| ≤ A) (hb : |b| ≤ B)
    (hsa : |sa| ≤ M*A) (hsb : |sb| ≤ M*B) (hN : |N| ≤ M^2*(A*B)) :
    |(N + (w*a*sb + w*b*sa + w^2*(a*b)))/(M+w) - N/M| ≤ 3*w*(A*B) := by
  set q := w*a*sb + w*b*sa + w^2*(a*b) with hq_def
  have hab : |a*b| ≤ A*B := by rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hA
  have hq : |q| ≤ w*(2*M+w)*(A*B) := by
    have h1 : |w*a*sb| ≤ w*(M*(A*B)) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hw]
      have := mul_le_mul ha hsb (abs_nonneg _) hA
      nlinarith [abs_nonneg a, abs_nonneg sb]
    have h2 : |w*b*sa| ≤ w*(M*(A*B)) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hw]
      have := mul_le_mul hb hsa (abs_nonneg _) hB
      nlinarith [abs_nonneg b, abs_nonneg sa]
    have h3 : |w^2*(a*b)| ≤ w^2*(A*B) := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg w)]
      exact mul_le_mul_of_nonneg_left hab (sq_nonneg w)
    calc |q| ≤ |w*a*sb| + |w*b*sa| + |w^2*(a*b)| := by
          rw [hq_def]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ w*(M*(A*B)) + w*(M*(A*B)) + w^2*(A*B) := add_le_add (add_le_add h1 h2) h3
      _ = w*(2*M+w)*(A*B) := by ring
  have hAB : 0 ≤ A*B := mul_nonneg hA hB
  rcases hM.lt_or_eq with hMpos | hM0
  · have hMw : 0 < M + w := by linarith
    have he : (N + q)/(M+w) - N/M = (M*q - w*N)/(M*(M+w)) := by
      field_simp; ring
    rw [he,abs_div,abs_of_pos (mul_pos hMpos hMw),div_le_iff₀ (mul_pos hMpos hMw)]
    have hnum : |M*q - w*N| ≤ M*|q| + w*|N| := by
      calc |M*q - w*N| ≤ |M*q| + |w*N| := abs_sub _ _
        _ = M*|q| + w*|N| := by rw [abs_mul,abs_mul,abs_of_pos hMpos,abs_of_nonneg hw]
    have h1 : M*|q| ≤ M*(w*(2*M+w)*(A*B)) := mul_le_mul_of_nonneg_left hq hM
    have h2 : w*|N| ≤ w*(M^2*(A*B)) := mul_le_mul_of_nonneg_left hN hw
    nlinarith [mul_nonneg (mul_nonneg hw hMpos.le) hAB, mul_nonneg (mul_nonneg hw hw) hAB,
      mul_nonneg (mul_nonneg (mul_nonneg hw hw) hMpos.le) hAB]
  · subst hM0
    have hN0 : N = 0 := abs_nonpos_iff.mp (by simpa using hN)
    have hsa0 : sa = 0 := abs_nonpos_iff.mp (by simpa using hsa)
    have hsb0 : sb = 0 := abs_nonpos_iff.mp (by simpa using hsb)
    subst hN0 hsa0 hsb0
    simp only [zero_add,div_zero,sub_zero,mul_zero,add_zero,hq_def]
    rcases hw.lt_or_eq with hwpos | hw0
    · rw [show w^2*(a*b)/w = w*(a*b) by field_simp]
      rw [abs_mul,abs_of_pos hwpos]
      nlinarith [mul_le_mul_of_nonneg_left hab hwpos.le]
    · subst hw0; simp

/-- Rows added to a group without sharing a bucket: the change is at most the
    added mass times `K`. -/
theorem momentWFresh_core (M m N Δ K : Rat) (hM : 0 ≤ M) (hm : 0 ≤ m) (_hK : 0 ≤ K)
    (hN : |N| ≤ M^2*K) (hΔ : |Δ| ≤ m^2*K) :
    |(N + Δ)/(M+m) - N/M| ≤ m*K := by
  rcases hM.lt_or_eq with hMpos | hM0
  · rcases hm.lt_or_eq with hmpos | hm0
    · have hMm : 0 < M + m := by linarith
      have he : (N + Δ)/(M+m) - N/M = (M*Δ - m*N)/(M*(M+m)) := by
        field_simp; ring
      rw [he,abs_div,abs_of_pos (mul_pos hMpos hMm),div_le_iff₀ (mul_pos hMpos hMm)]
      have hnum : |M*Δ - m*N| ≤ M*|Δ| + m*|N| := by
        calc |M*Δ - m*N| ≤ |M*Δ| + |m*N| := abs_sub _ _
          _ = M*|Δ| + m*|N| := by rw [abs_mul,abs_mul,abs_of_pos hMpos,abs_of_nonneg hm]
      have h1 : M*|Δ| ≤ M*(m^2*K) := mul_le_mul_of_nonneg_left hΔ hM
      have h2 : m*|N| ≤ m*(M^2*K) := mul_le_mul_of_nonneg_left hN hm
      nlinarith
    · subst hm0
      have hΔ0 : Δ = 0 := abs_nonpos_iff.mp (by simpa using hΔ)
      simp [hΔ0]
  · subst hM0
    have hN0 : N = 0 := abs_nonpos_iff.mp (by simpa using hN)
    subst hN0
    simp only [zero_add,div_zero,sub_zero]
    rcases hm.lt_or_eq with hmpos | hm0
    · rw [abs_div,abs_of_pos hmpos,div_le_iff₀ hmpos]; nlinarith
    · subst hm0; simp

/-- Rosters need not be exact: groups and buckets without rows contribute 0. -/
theorem momentWGram_roster (G H G' H' : Finset (List Nat)) (rows : List MomentWRow)
    (hG : ∀ r ∈ rows, r.g ∈ G) (hH : ∀ r ∈ rows, ∀ h, r.h = some h → h ∈ H) (sG : G ⊆ G') (sH : H ⊆ H') :
    momentWGram G H rows = momentWGram G' H' rows := by
  have hnum (g : List Nat) : momentWNum H rows g = momentWNum H' rows g := by
    unfold momentWNum
    congr 1
    apply Finset.sum_subset sH
    intro h _ hn
    have : momentWBucket rows g h (fun r => r.w*r.a) = 0 := by
      unfold momentWBucket
      rw [List.filter_eq_nil_iff.mpr (fun r hr => by
        simp only [Bool.and_eq_true,beq_iff_eq,not_and]
        intro _ he; exact hn (hH r hr h he))]
      simp
    rw [this,zero_mul]
  unfold momentWGram
  simp only [hnum]
  apply Finset.sum_subset sG
  intro g _ hn
  have : momentWMass rows g = 0 := by
    unfold momentWMass
    rw [List.filter_eq_nil_iff.mpr (fun r hr => by
      simp only [beq_iff_eq]; intro he; exact hn (he ▸ hG r hr))]
    simp
  rw [this,div_zero]

theorem momentWStat_eq_gram (rows : List MomentWRow) (G H : Finset (List Nat))
    (hG : ∀ r ∈ rows, r.g ∈ G) (hH : ∀ r ∈ rows, ∀ h, r.h = some h → h ∈ H) :
    momentWStat rows = momentWGram G H rows := by
  unfold momentWStat
  rw [momentWGram_roster _ _ ((rows.map (·.g)).toFinset ∪ G) ((rows.filterMap (·.h)).toFinset ∪ H) rows
    (fun r hr => by simp; exact ⟨r,hr,rfl⟩)
    (fun r hr h he => by simp; exact ⟨r,hr,he⟩) Finset.subset_union_left Finset.subset_union_left]
  exact (momentWGram_roster G H _ _ rows hG hH Finset.subset_union_right Finset.subset_union_right).symm

theorem momentWStat_perm {xs ys : List MomentWRow} (hp : xs.Perm ys) : momentWStat xs = momentWStat ys := by
  unfold momentWStat momentWGram momentWNum momentWBucket momentWMass momentWSelf
  rw [List.toFinset_eq_of_perm _ _ (hp.map _),List.toFinset_eq_of_perm _ _ (hp.filterMap _)]
  apply Finset.sum_congr rfl
  intro g _
  congr 1
  · congr 1
    · apply Finset.sum_congr rfl
      intro h _
      rw [((hp.filter _).map _).sum_eq,((hp.filter _).map _).sum_eq]
    · exact ((hp.filter _).map _).sum_eq
  · exact ((hp.filter _).map _).sum_eq

/-- One row into a shared bucket moves the statistic by at most `3·w·A·B`. -/
theorem momentWGram_insert_row (G H : Finset (List Nat)) (rows : List MomentWRow) (r : MomentWRow)
    (W A B : Rat) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr : ∀ x ∈ rows, MomentWBounded W A B x) (hnew : MomentWBounded W A B r)
    (hg : r.g ∈ G) (hh : ∀ h, r.h = some h → h ∈ H) :
    |momentWGram G H (r::rows) - momentWGram G H rows| ≤ 3*r.w*(A*B) := by
  unfold momentWGram
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single r.g]
  · have hw : ∀ x ∈ rows, 0 ≤ x.w := fun x h => (hr x h).w_nonneg
    have hfa : ∀ x ∈ rows, |x.w*x.a| ≤ x.w*A := fun x hm => by
      rw [abs_mul,abs_of_nonneg (hr x hm).w_nonneg]
      exact mul_le_mul_of_nonneg_left (hr x hm).a_le (hr x hm).w_nonneg
    have hfb : ∀ x ∈ rows, |x.w*x.b| ≤ x.w*B := fun x hm => by
      rw [abs_mul,abs_of_nonneg (hr x hm).w_nonneg]
      exact mul_le_mul_of_nonneg_left (hr x hm).b_le (hr x hm).w_nonneg
    have hmass : momentWMass (r::rows) r.g = momentWMass rows r.g + r.w := by
      rw [momentWMass_cons]; simp; ring
    -- the bucket sums the row joins (zero for its own bucket)
    let sa := match r.h with | some h => momentWBucket rows r.g h (fun x => x.w*x.a) | none => 0
    let sb := match r.h with | some h => momentWBucket rows r.g h (fun x => x.w*x.b) | none => 0
    have hsa : |sa| ≤ momentWMass rows r.g * A := by
      simp only [sa]; split
      · exact momentWBucket_abs_le rows hw _ _ _ A hfa
      · simpa using mul_nonneg (momentWMass_nonneg rows hw r.g) hA
    have hsb : |sb| ≤ momentWMass rows r.g * B := by
      simp only [sb]; split
      · exact momentWBucket_abs_le rows hw _ _ _ B hfb
      · simpa using mul_nonneg (momentWMass_nonneg rows hw r.g) hB
    have hnum : momentWNum H (r::rows) r.g =
        momentWNum H rows r.g + (r.w*r.a*sb + r.w*r.b*sa + r.w^2*(r.a*r.b)) := by
      unfold momentWNum
      simp only [momentWBucket_cons,momentWSelf_cons,true_and]
      cases hrh : r.h with
      | none =>
        simp only [sa,sb,hrh,reduceCtorEq,ite_false,zero_add,ite_true]
        ring
      | some h0 =>
        have hh0 := hh h0 hrh
        simp only [sa,sb,hrh,Option.some.injEq,reduceCtorEq,ite_false,zero_add]
        rw [← Finset.add_sum_erase H _ hh0,← Finset.add_sum_erase H _ hh0]
        have hrest : ∑ x ∈ H.erase h0, ((if h0 = x then r.w*r.a else 0) + momentWBucket rows r.g x (fun x => x.w*x.a)) *
            ((if h0 = x then r.w*r.b else 0) + momentWBucket rows r.g x (fun x => x.w*x.b)) =
            ∑ x ∈ H.erase h0, momentWBucket rows r.g x (fun x => x.w*x.a) * momentWBucket rows r.g x (fun x => x.w*x.b) := by
          apply Finset.sum_congr rfl
          intro x hx
          have : h0 ≠ x := fun he => (Finset.mem_erase.mp hx).1 he.symm
          simp [this]
        rw [hrest]
        simp only [ite_true]
        ring
    rw [hnum,hmass]
    exact momentWInsert_core _ _ sa sb _ _ _ A B (momentWMass_nonneg rows hw r.g)
      hnew.w_nonneg hA hB hnew.a_le hnew.b_le hsa hsb (momentWNum_abs_le rows W A B hA hB hr H r.g)
  · intro g _ hne
    have hn : momentWNum H (r::rows) g = momentWNum H rows g := by
      unfold momentWNum
      have hc : ¬ r.g = g := fun he => hne he.symm
      simp [momentWBucket_cons,momentWSelf_cons,hc]
    have hm : momentWMass (r::rows) g = momentWMass rows g := by
      simp [momentWMass_cons,show ¬ r.g = g from fun he => hne he.symm]
    rw [hn,hm,sub_self]
  · intro h; exact absurd hg h

theorem momentWMass_sum (rows : List MomentWRow) (G : Finset (List Nat)) (hG : ∀ r ∈ rows, r.g ∈ G) :
    (∑ g ∈ G, momentWMass rows g) = (rows.map (·.w)).sum := by
  induction rows with
  | nil => simp [momentWMass]
  | cons r rs ih =>
    simp only [momentWMass_cons,Finset.sum_add_distrib,List.map_cons,List.sum_cons]
    rw [ih (fun x hx => hG x (by simp [hx])),Finset.sum_ite_eq G r.g]
    simp [hG r (by simp)]

/-- Rows that share no bucket with the other rows: the change is at most
    their total weight times `A·B`. -/
theorem momentWGram_insert_fresh (G H : Finset (List Nat)) (new old : List MomentWRow)
    (W A B : Rat) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr : ∀ x ∈ new++old, MomentWBounded W A B x)
    (hg : ∀ x ∈ new, x.g ∈ G)
    (hf : ∀ x ∈ new, ∀ y ∈ old, x.g = y.g → x.h = y.h → x.h = none) :
    |momentWGram G H (new++old) - momentWGram G H old| ≤ (new.map (·.w)).sum*(A*B) := by
  have hrn : ∀ x ∈ new, MomentWBounded W A B x := fun x h => hr x (List.mem_append_left _ h)
  have hro : ∀ x ∈ old, MomentWBounded W A B x := fun x h => hr x (List.mem_append_right _ h)
  have hAB : 0 ≤ A*B := mul_nonneg hA hB
  have hnum (g : List Nat) : momentWNum H (new++old) g = momentWNum H old g + momentWNum H new g := by
    unfold momentWNum
    simp only [momentWBucket_append,momentWSelf_append]
    have hb : ∀ h ∈ H, (momentWBucket new g h (fun r => r.w*r.a) + momentWBucket old g h (fun r => r.w*r.a)) *
        (momentWBucket new g h (fun r => r.w*r.b) + momentWBucket old g h (fun r => r.w*r.b)) =
        momentWBucket old g h (fun r => r.w*r.a) * momentWBucket old g h (fun r => r.w*r.b) +
        momentWBucket new g h (fun r => r.w*r.a) * momentWBucket new g h (fun r => r.w*r.b) := by
      intro h _
      by_cases hn : ∃ x ∈ new, x.g = g ∧ x.h = some h
      · obtain ⟨x,hx,hxg,hxh⟩ := hn
        have ho (f : MomentWRow → Rat) : momentWBucket old g h f = 0 := by
          unfold momentWBucket
          rw [List.filter_eq_nil_iff.mpr (fun y hy => by
            simp only [Bool.and_eq_true,beq_iff_eq,not_and]
            intro hyg hyh
            have := hf x hx y hy (hxg.trans hyg.symm) (hxh.trans hyh.symm)
            rw [hxh] at this; exact absurd this (by simp))]
          simp
        rw [ho,ho]; ring
      · have hn' (f : MomentWRow → Rat) : momentWBucket new g h f = 0 := by
          unfold momentWBucket
          rw [List.filter_eq_nil_iff.mpr (fun y hy => by
            simp only [Bool.and_eq_true,beq_iff_eq,not_and]
            intro hyg hyh; exact hn ⟨y,hy,hyg,hyh⟩)]
          simp
        rw [hn',hn']; ring
    rw [Finset.sum_congr rfl hb,Finset.sum_add_distrib]
    ring
  unfold momentWGram
  rw [← Finset.sum_sub_distrib]
  calc |∑ g ∈ G, (momentWNum H (new++old) g / momentWMass (new++old) g - momentWNum H old g / momentWMass old g)|
      ≤ ∑ g ∈ G, |momentWNum H (new++old) g / momentWMass (new++old) g - momentWNum H old g / momentWMass old g| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g ∈ G, momentWMass new g * (A*B) := by
        apply Finset.sum_le_sum
        intro g _
        rw [hnum,momentWMass_append,add_comm (momentWMass new g)]
        exact momentWFresh_core _ _ _ _ _ (momentWMass_nonneg old (fun x h => (hro x h).w_nonneg) g)
          (momentWMass_nonneg new (fun x h => (hrn x h).w_nonneg) g) hAB
          (momentWNum_abs_le old W A B hA hB hro H g) (momentWNum_abs_le new W A B hA hB hrn H g)
    _ = (new.map (·.w)).sum*(A*B) := by rw [← Finset.sum_mul,momentWMass_sum new G hg]

/-- Rows inserted one at a time into shared buckets: at most `3·(Σ w)·A·B`. -/
theorem momentWGram_insert_shared (G H : Finset (List Nat)) (new old : List MomentWRow)
    (W A B : Rat) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr : ∀ x ∈ new++old, MomentWBounded W A B x)
    (hk : ∀ x ∈ new, x.g ∈ G ∧ ∀ h, x.h = some h → h ∈ H) :
    |momentWGram G H (new++old) - momentWGram G H old| ≤ 3*(new.map (·.w)).sum*(A*B) := by
  induction new with
  | nil => simp
  | cons x xs ih =>
    have hxs : ∀ y ∈ xs ++ old, MomentWBounded W A B y := fun y hy => hr y (by simp at hy ⊢; tauto)
    have h1 := momentWGram_insert_row G H (xs++old) x W A B hA hB hxs (hr x (by simp))
      (hk x (by simp)).1 (hk x (by simp)).2
    have h2 := ih (fun y hy => hr y (by simp at hy ⊢; tauto)) (fun y hy => hk y (by simp [hy]))
    calc |momentWGram G H ((x::xs)++old) - momentWGram G H old|
        ≤ |momentWGram G H (x::(xs++old)) - momentWGram G H (xs++old)| +
          |momentWGram G H (xs++old) - momentWGram G H old| := by
          rw [List.cons_append]; exact abs_sub_le _ _ _
      _ ≤ 3*x.w*(A*B) + 3*(xs.map (·.w)).sum*(A*B) := add_le_add h1 h2
      _ = _ := by simp; ring

/-- The statistic over its own keys, with `factor` 1 when the inserted rows
    share no bucket with the others and 3 otherwise. -/
theorem momentWStat_insert (new old : List MomentWRow) (W A B : Rat) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr : ∀ x ∈ new++old, MomentWBounded W A B x) (fresh : Bool)
    (hf : fresh = true → ∀ x ∈ new, ∀ y ∈ old, x.g = y.g → x.h = y.h → x.h = none) :
    |momentWStat (new++old) - momentWStat old| ≤ (if fresh then 1 else 3)*(new.map (·.w)).sum*(A*B) := by
  let G := ((new++old).map (·.g)).toFinset
  let H := ((new++old).filterMap (·.h)).toFinset
  have hG : ∀ x ∈ new++old, x.g ∈ G := fun x hx => by simp only [G,List.mem_toFinset,List.mem_map]; exact ⟨x,hx,rfl⟩
  have hH : ∀ x ∈ new++old, ∀ h, x.h = some h → h ∈ H := fun x hx h he => by
    simp only [H,List.mem_toFinset,List.mem_filterMap]; exact ⟨x,hx,he⟩
  rw [momentWStat_eq_gram (new++old) G H hG hH,
    momentWStat_eq_gram old G H (fun x hx => hG x (List.mem_append_right _ hx))
      (fun x hx => hH x (List.mem_append_right _ hx))]
  cases fresh with
  | true =>
    simpa using momentWGram_insert_fresh G H new old W A B hA hB hr
      (fun x hx => hG x (List.mem_append_left _ hx)) (hf rfl)
  | false =>
    simpa [mul_assoc] using momentWGram_insert_shared G H new old W A B hA hB hr
      (fun x hx => ⟨hG x (List.mem_append_left _ hx),hH x (List.mem_append_left _ hx)⟩)

/-! ## Terms with weighted mass -/

/-- The inner key of a keyed row: its key columns, or its own bucket. -/
def MomentTermGroup.keyOf : MomentTermGroup → List Nat → Option (List Nat)
  | .keys h, ks => some (momentGroupKey h ks)
  | .singleton, _ => none

/-- A keyed row as a row of the weighted statistic: the weight factor is
    taken out of each monomial. -/
def momentWRowOf (g : List Nat) (h : MomentTermGroup) (wf : Nat) (l r : List MomentFactor)
    (row : List Nat × (Nat → Rat)) : MomentWRow :=
  ⟨momentGroupKey g row.1,h.keyOf row.1,row.2 wf,
    momentRowProduct row.2 (l.erase ⟨wf,0⟩),momentRowProduct row.2 (r.erase ⟨wf,0⟩)⟩

theorem momentRowProduct_weight (v : Nat → Rat) {wf : Nat} {l : List MomentFactor} (hl : ⟨wf,0⟩ ∈ l) :
    momentRowProduct v l = v wf * momentRowProduct v (l.erase ⟨wf,0⟩) := by
  unfold momentRowProduct
  rw [((List.perm_cons_erase hl).map _).prod_eq]
  simp

theorem momentList_filter_sum_fin {α : Type} (rs : List α) (p : α → Bool) (f : α → Rat) :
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

theorem momentTermValue_weighted (g : List Nat) (h : MomentTermGroup) (wf : Nat) (l r : List MomentFactor)
    (hl : ⟨wf,0⟩ ∈ l) (hr : ⟨wf,0⟩ ∈ r) (rs : MomentTermRows) :
    momentTermValue (MomentTermData.ofRows rs) .rows (.keys g) h ⟨.rows,some wf⟩ l r =
      momentWStat (rs.map (momentWRowOf g h wf l r)) := by
  set d := MomentTermData.ofRows rs
  let t := momentWRowOf g h wf l r
  let G := ((rs.map t).map (·.g)).toFinset
  let H := ((rs.map t).filterMap (·.h)).toFinset
  have hGi (i : Fin rs.length) : (t rs[i]).g ∈ G := by
    simp only [G,List.mem_toFinset,List.mem_map]; exact ⟨t rs[i],⟨rs[i],List.getElem_mem _,rfl⟩,rfl⟩
  -- the mass of row i's group
  have hmass (i : Fin rs.length) : MomentTermMass.at ⟨.rows,some wf⟩ d (.keys g) i =
      momentWMass (rs.map t) (t rs[i]).g := by
    unfold momentWMass
    rw [List.filter_map,List.map_map,momentList_filter_sum_fin]
    unfold MomentTermMass.at
    apply Finset.sum_congr rfl
    intro j _
    simp [MomentTermSample.unit,MomentTermMass.weightAt,MomentTermGroup.at,momentGroupKey,t,momentWRowOf,d,
      MomentTermData.ofRows]
  have hprod (i : Fin rs.length) : (MomentTermSample.rows.product d i l) = (t rs[i]).w * (t rs[i]).a := by
    rw [MomentTermSample.rows_product]
    exact momentRowProduct_weight _ hl
  have hprod' (i : Fin rs.length) : (MomentTermSample.rows.product d i r) = (t rs[i]).w * (t rs[i]).b := by
    rw [MomentTermSample.rows_product]
    exact momentRowProduct_weight _ hr
  have hstat : momentWStat (rs.map t) = momentWGram G H (rs.map t) := rfl
  rw [hstat]
  unfold momentTermValue momentWGram momentWNum
  simp only [MomentTermSample.unit,true_and,hprod,hprod',hmass]
  have hg (i : Fin rs.length) : (MomentTermGroup.keys g).at d i = (t rs[i]).g := rfl
  cases h with
  | singleton =>
    have hH : H = ∅ := by
      simp only [H,List.toFinset_eq_empty_iff,List.filterMap_eq_nil_iff]
      intro x hx
      obtain ⟨row,_,rfl⟩ := List.mem_map.mp hx
      rfl
    have hself (k : List Nat) : momentWSelf (rs.map t) k =
        ∑ i : Fin rs.length, if (t rs[i]).g = k then (t rs[i]).w^2*((t rs[i]).a*(t rs[i]).b) else 0 := by
      unfold momentWSelf
      rw [List.filter_map,List.map_map,momentList_filter_sum_fin]
      apply Finset.sum_congr rfl
      intro i _
      simp [t,momentWRowOf,MomentTermGroup.keyOf]
    simp only [hH,Finset.sum_empty,zero_add,hself,Finset.sum_div]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp only [MomentTermGroup.at,and_true,ite_true]
      have hz : ∀ k ∈ G, (if (t rs[i]).g = k then (t rs[i]).w^2*((t rs[i]).a*(t rs[i]).b) else 0) /
          momentWMass (rs.map t) k =
          if (t rs[i]).g = k then (t rs[i]).w^2*((t rs[i]).a*(t rs[i]).b) / momentWMass (rs.map t) k else 0 := by
        intro k _; split <;> simp
      rw [Finset.sum_congr rfl hz,Finset.sum_ite_eq]
      simp only [hGi i,ite_true]
      ring
    · intro j _ hj
      have : ¬ [i.val] = [j.val] := fun he => hj (Fin.ext (by simpa using he)).symm
      simp [MomentTermGroup.at,this]
    · simp
  | keys hk =>
    have hself (k : List Nat) : momentWSelf (rs.map t) k = 0 := by
      unfold momentWSelf
      rw [List.filter_eq_nil_iff.mpr]
      · simp
      · intro x hx
        obtain ⟨row,_,rfl⟩ := List.mem_map.mp hx
        simp [t,momentWRowOf,MomentTermGroup.keyOf]
    have hHi (i : Fin rs.length) : momentGroupKey hk rs[i].1 ∈ H := by
      simp only [H,List.mem_toFinset,List.mem_filterMap]
      exact ⟨t rs[i],List.mem_map.mpr ⟨rs[i],List.getElem_mem _,rfl⟩,rfl⟩
    have hbucket (k k' : List Nat) (f : MomentWRow → Rat) : momentWBucket (rs.map t) k k' f =
        ∑ i : Fin rs.length, if (t rs[i]).g = k ∧ momentGroupKey hk rs[i].1 = k' then f (t rs[i]) else 0 := by
      unfold momentWBucket
      rw [List.filter_map,List.map_map,momentList_filter_sum_fin]
      apply Finset.sum_congr rfl
      intro i _
      simp [t,momentWRowOf,MomentTermGroup.keyOf]
    have hhk (i : Fin rs.length) : (MomentTermGroup.keys hk).at d i = momentGroupKey hk rs[i].1 := rfl
    simp only [hself,add_zero,hbucket,hg,hhk]
    -- both sides as one sum over pairs of rows, grouped by the key pair
    have hlhs : ∀ i : Fin rs.length, (∑ j : Fin rs.length, if (t rs[i]).g = (t rs[j]).g ∧
        momentGroupKey hk rs[i].1 = momentGroupKey hk rs[j].1 then
          (t rs[i]).w * (t rs[i]).a * ((t rs[j]).w * (t rs[j]).b) / momentWMass (rs.map t) (t rs[i]).g else 0) =
        ∑ k ∈ G, ∑ k' ∈ H, ((if (t rs[i]).g = k ∧ momentGroupKey hk rs[i].1 = k' then (t rs[i]).w*(t rs[i]).a else 0) *
          ∑ j : Fin rs.length, if (t rs[j]).g = k ∧ momentGroupKey hk rs[j].1 = k' then (t rs[j]).w*(t rs[j]).b else 0) /
            momentWMass (rs.map t) k := by
      intro i
      rw [Finset.sum_eq_single (t rs[i]).g]
      · rw [Finset.sum_eq_single (momentGroupKey hk rs[i].1)]
        · simp only [and_self,ite_true,Finset.mul_sum,Finset.sum_div]
          apply Finset.sum_congr rfl
          intro j _
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd ⟨h1.1.symm,h1.2.symm⟩ h2
          · exact absurd ⟨h2.1.symm,h2.2.symm⟩ h1
          · simp
        · intro k' _ hk'
          split_ifs with hc
          · exact absurd hc.2.symm hk'
          · simp
        · intro hn; exact absurd (hHi i) hn
      · intro k _ hk'
        apply Finset.sum_eq_zero
        intro k' _
        split_ifs with hc
        · exact absurd hc.1.symm hk'
        · simp
      · intro hn; exact absurd (hGi i) hn
    rw [Finset.sum_congr rfl fun i _ => hlhs i,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k' _
    rw [← Finset.sum_div,← Finset.sum_mul]

/-! ## One weighted term under the bounds distance -/

/-- The insertion factor of a weighted term: 1 for a diagonal or when the outer
    and inner key columns contain an exclusive grouping, else 3. -/
def MomentStatTerm.weightFactor (t : MomentStatTerm) (bs : List MomentBound) : Rat :=
  match t.outer, t.inner with
  | .keys g, .keys h => if momentExclusive bs (g++h) then 1 else 3
  | _, _ => 1

/-- Whether `t` is a keyed term on raw rows whose mass sums the weight field
    `wf`, with the weight once in each monomial. -/
def MomentStatTerm.weightedBy (t : MomentStatTerm) (wf : Nat) : Bool :=
  t.sample == .rows && t.mass == ⟨.rows,some wf⟩ && t.left.contains ⟨wf,0⟩ && t.right.contains ⟨wf,0⟩ &&
    match t.outer with
    | .keys _ => true
    | .singleton => false

/-- How far a weighted term moves, with weights in `[0, W]` and the monomials
    without the weight bounded by `A` and `B`. -/
def MomentStatTerm.weightedRadius? (t : MomentStatTerm) (bs : List MomentBound) (W A B : Rat) : Option Rat :=
  match t.mass.weight with
  | some wf => if t.weightedBy wf then (momentTotal? bs).map fun T : Nat => t.weightFactor bs*T*W*A*B else none
  | none => none

theorem MomentStatTerm.close_le_weighted_rows (t : MomentStatTerm) (bs : List MomentBound)
    {X Y : MomentTermRows} (hxy : MomentRowsClose X Y bs)
    (W A B : Rat) (hW : 0 ≤ W) (hA : 0 ≤ A) (hB : 0 ≤ B) {wf : Nat} (hwf : t.mass.weight = some wf)
    (hw : ∀ row ∈ X++Y, 0 ≤ row.2 wf ∧ row.2 wf ≤ W)
    (hb : ∀ row ∈ X++Y, |momentRowProduct row.2 (t.left.erase ⟨wf,0⟩)| ≤ A ∧
      |momentRowProduct row.2 (t.right.erase ⟨wf,0⟩)| ≤ B)
    {ρ : Rat} (hr : t.weightedRadius? bs W A B = some ρ) :
    |t.rowsValue X - t.rowsValue Y| ≤ ρ := by
  unfold MomentStatTerm.weightedRadius? at hr
  rw [hwf] at hr
  simp only at hr
  split at hr
  · next hby =>
    obtain ⟨T,hT,rfl⟩ := Option.map_eq_some_iff.mp hr
    rcases t with ⟨s,go,h,l,r,m,c'⟩
    simp only [MomentStatTerm.weightedBy,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at hby
    obtain ⟨⟨⟨⟨hs,hm⟩,hl⟩,hr'⟩,ho⟩ := hby
    subst hs hm
    cases go with
    | singleton => simp at ho
    | keys g =>
    simp only at hb hw ⊢
    let tw := momentWRowOf g h wf l r
    have hval (u : MomentTermRows) : MomentStatTerm.rowsValue ⟨.rows,.keys g,h,l,r,⟨.rows,some wf⟩,c'⟩ u =
        momentWStat (u.map tw) := momentTermValue_weighted g h wf l r hl hr' _
    obtain ⟨c,a,b,hx,hy,hd,he⟩ := hxy
    have hlen := MomentRowsClose.total_le hd hT
    let fresh : Bool := match h with
      | .keys hk => momentExclusive bs (g++hk)
      | .singleton => true
    have hfac : MomentStatTerm.weightFactor ⟨.rows,.keys g,h,l,r,⟨.rows,some wf⟩,c'⟩ bs =
        if fresh then 1 else 3 := by
      cases h <;> simp [MomentStatTerm.weightFactor,fresh]
    have hmx : ∀ row ∈ c++a, row ∈ X++Y := fun row h => List.mem_append_left _ (hx.mem_iff.mpr h)
    have hmy : ∀ row ∈ c++b, row ∈ X++Y := fun row h => List.mem_append_right _ (hy.mem_iff.mpr h)
    have hbd : ∀ row ∈ X++Y, MomentWBounded W A B (tw row) := fun row hrow =>
      ⟨(hw row hrow).1,(hw row hrow).2,(hb row hrow).1,(hb row hrow).2⟩
    have hins (u : MomentTermRows) (hu : ∀ row ∈ u, row ∈ a++b) (hm' : ∀ row ∈ u++c, row ∈ X++Y) :
        |momentWStat (u.map tw ++ c.map tw) - momentWStat (c.map tw)| ≤
          (if fresh then 1 else 3)*u.length*W*A*B := by
      have h := momentWStat_insert (u.map tw) (c.map tw) W A B hA hB ?_ fresh ?_
      · refine h.trans ?_
        have hsum : ((u.map tw).map (·.w)).sum ≤ u.length*W := by
          have := List.sum_le_length_nsmul ((u.map tw).map (·.w)) W (fun v hv => by
            simp only [List.map_map,List.mem_map] at hv
            obtain ⟨row,hrow,rfl⟩ := hv
            exact (hw row (hm' row (List.mem_append_left _ hrow))).2)
          simpa using this
        have hf : (0 : Rat) ≤ if fresh then 1 else 3 := by split <;> norm_num
        calc _ ≤ (if fresh then 1 else 3)*(u.length*W)*(A*B) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hf) (mul_nonneg hA hB)
          _ = _ := by ring
      · intro v hv
        rw [← List.map_append] at hv
        obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hv
        exact hbd row (hm' row hrow)
      · intro hfr v hv v' hv' hg hh
        obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hv
        obtain ⟨row',hrow',rfl⟩ := List.mem_map.mp hv'
        cases h with
        | singleton => rfl
        | keys hk =>
          exfalso
          simp only [fresh] at hfr
          refine momentRowsExclusive_holds he hfr row (hu row hrow) row' hrow' ?_
          simp only [tw,momentWRowOf,MomentTermGroup.keyOf,Option.some.injEq] at hg hh
          rw [momentGroupKey_append,momentGroupKey_append,hg,hh]
    have hpx : momentWStat (X.map tw) = momentWStat (a.map tw ++ c.map tw) := by
      apply momentWStat_perm
      rw [← List.map_append]
      exact (hx.trans List.perm_append_comm).map tw
    have hpy : momentWStat (Y.map tw) = momentWStat (b.map tw ++ c.map tw) := by
      apply momentWStat_perm
      rw [← List.map_append]
      exact (hy.trans List.perm_append_comm).map tw
    have ha := hins a (fun r h => List.mem_append_left _ h)
      (fun r h => hmx r ((List.perm_append_comm).mem_iff.mp h))
    have hb' := hins b (fun r h => List.mem_append_right _ h)
      (fun r h => hmy r ((List.perm_append_comm).mem_iff.mp h))
    rw [hval,hval,hpx,hpy,hfac]
    have hf : (0 : Rat) ≤ if fresh then 1 else 3 := by split <;> norm_num
    have hWAB : 0 ≤ W*A*B := mul_nonneg (mul_nonneg hW hA) hB
    calc _ ≤ |momentWStat (a.map tw ++ c.map tw) - momentWStat (c.map tw)| +
          |momentWStat (b.map tw ++ c.map tw) - momentWStat (c.map tw)| := by
          have h := abs_sub_le (momentWStat (a.map tw ++ c.map tw))
            (momentWStat (c.map tw)) (momentWStat (b.map tw ++ c.map tw))
          rwa [abs_sub_comm (momentWStat (c.map tw))] at h
      _ ≤ (if fresh then 1 else 3)*a.length*W*A*B + (if fresh then 1 else 3)*b.length*W*A*B := add_le_add ha hb'
      _ = (if fresh then 1 else 3)*(a.length+b.length)*(W*A*B) := by ring
      _ ≤ (if fresh then 1 else 3)*T*(W*A*B) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlen hf) hWAB
      _ = _ := by ring
  · exact absurd hr (by simp)

theorem MomentStatTerm.close_le_weighted (t : MomentStatTerm) (bs : List MomentBound)
    (φ : MomentKeyedRow → Nat → Rat) {x y : List MomentKeyedRow} (hxy : MomentBoundsClose x y bs)
    (W A B : Rat) (hW : 0 ≤ W) (hA : 0 ≤ A) (hB : 0 ≤ B) {wf : Nat} (hwf : t.mass.weight = some wf)
    (hw : ∀ row ∈ x++y, 0 ≤ φ row wf ∧ φ row wf ≤ W)
    (hb : ∀ row ∈ x++y, |momentRowProduct (φ row) (t.left.erase ⟨wf,0⟩)| ≤ A ∧
      |momentRowProduct (φ row) (t.right.erase ⟨wf,0⟩)| ≤ B)
    {ρ : Rat} (hr : t.weightedRadius? bs W A B = some ρ) :
    |t.rowsValue (x.map fun row => (row.1,φ row)) - t.rowsValue (y.map fun row => (row.1,φ row))| ≤ ρ := by
  have hmem {P : List Nat × (Nat → Rat) → Prop} (h : ∀ row ∈ x++y, P (row.1,φ row)) :
      ∀ row ∈ x.map (fun row => (row.1,φ row)) ++ y.map (fun row => (row.1,φ row)), P row := by
    intro row hrow
    rw [← List.map_append] at hrow
    obtain ⟨row',hrow',rfl⟩ := List.mem_map.mp hrow
    exact h row' hrow'
  exact t.close_le_weighted_rows bs (hxy.rows φ) W A B hW hA hB hwf (hmem hw) (hmem hb) hr

end OpenDP
