import OpenDP

/-!
Stage 0 weighted-mass proof spike (MOMENT_MODEL_DESIGN.md, "Weighted mass").

A normalized pair term with weighted mass, outer group `g` and inner group
`h`, has value

  Σ_g ( Σ_h (Σ_{rows in (g,h)} w·a) (Σ_{rows in (g,h)} w·b) ) / (Σ_{rows in g} w)

with the weight entering each endpoint once and the convention x/0 = 0.
With w ≡ 1 this is `momentSharedGram` and the existing count-mass term.

Assumptions: weights are nonnegative and at most a public `W`; the
unweighted endpoints are bounded, |a| ≤ A and |b| ≤ B. No lower bound on
weights is assumed: groups of zero mass are allowed.

Results, all without `sorry`:

* `weightedInsert_core`: the algebraic step. Inserting one row of weight w
  moves its group's term by at most 3·w·A·B. With w = 1 this is the 3·A·B of
  `momentGroupedGram_insert_cross`.
* `weightedGram_insert_row`: the same bound for the whole statistic on keyed
  rows (shared outer and inner keys).
* `weightedGram_insert_unit`: inserting a protected person's rows (shared
  keys) moves it by at most 3·(Σ w)·A·B ≤ 3·b·W·A·B for at most b rows —
  the analog of `momentSharedGram_append_cross`.
* `weightedGram_insert_fresh`: when the person's outer group is new (outer =
  privacy unit, a structural key), the bound is (Σ w)·A·B ≤ b·W·A·B — the
  factor-1 analog.

Run with `lake env lean experiments/WeightedMassSpike.lean`.
-/

namespace WeightedMassSpike

open scoped BigOperators

set_option warningAsError true

/-- The algebraic insertion step for one outer group. `M` is the group's mass,
    `N` its numerator, and `sa sb` the weighted endpoint sums of the inner
    bucket that receives the row (w, a, b). -/
theorem weightedInsert_core (M N sa sb w a b A B : Rat)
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
  · -- Positive mass: a common denominator.
    have hMw : 0 < M + w := by linarith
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
  · -- Zero mass: the numerator and both bucket sums vanish (0/0 = 0).
    subst hM0
    have hN0 : N = 0 := by
      have : |N| ≤ 0 := by simpa using hN
      exact abs_nonpos_iff.mp this
    have hsa0 : sa = 0 := abs_nonpos_iff.mp (by simpa using hsa)
    have hsb0 : sb = 0 := abs_nonpos_iff.mp (by simpa using hsb)
    subst hN0 hsa0 hsb0
    simp only [zero_add,div_zero,sub_zero,mul_zero,add_zero,hq_def]
    rcases hw.lt_or_eq with hwpos | hw0
    · rw [show w^2*(a*b)/w = w*(a*b) by field_simp]
      rw [abs_mul,abs_of_pos hwpos]
      nlinarith [mul_le_mul_of_nonneg_left hab hwpos.le]
    · subst hw0; simp

/-! Keyed rows: outer key `g`, inner key `h`, weight and unweighted endpoints. -/

structure WRow where
  g : Nat
  h : Nat
  w : Rat
  a : Rat
  b : Rat

def bucketSum (rows : List WRow) (g h : Nat) (f : WRow → Rat) : Rat :=
  ((rows.filter (fun r => r.g == g && r.h == h)).map f).sum

def groupMass (rows : List WRow) (g : Nat) : Rat :=
  ((rows.filter (fun r => r.g == g)).map (·.w)).sum

def groupNum (H : Finset Nat) (rows : List WRow) (g : Nat) : Rat :=
  ∑ h ∈ H, bucketSum rows g h (fun r => r.w*r.a) * bucketSum rows g h (fun r => r.w*r.b)

/-- The weighted-mass normalized pair statistic over public key rosters
    `G` (outer) and `H` (inner); rows with keys outside the rosters are not
    counted in numerators. -/
def weightedGram (G H : Finset Nat) (rows : List WRow) : Rat :=
  ∑ g ∈ G, groupNum H rows g / groupMass rows g

structure Bounded (W A B : Rat) (r : WRow) : Prop where
  w_nonneg : 0 ≤ r.w
  w_le : r.w ≤ W
  a_le : |r.a| ≤ A
  b_le : |r.b| ≤ B

theorem bucketSum_cons (r : WRow) (rows : List WRow) (g h : Nat) (f : WRow → Rat) :
    bucketSum (r::rows) g h f = (if r.g = g ∧ r.h = h then f r else 0) + bucketSum rows g h f := by
  unfold bucketSum
  by_cases hc : r.g = g ∧ r.h = h
  · simp [hc]
  · have : ¬ (r.g == g && r.h == h) = true := by simpa using hc
    simp [this,hc]

theorem groupMass_cons (r : WRow) (rows : List WRow) (g : Nat) :
    groupMass (r::rows) g = (if r.g = g then r.w else 0) + groupMass rows g := by
  unfold groupMass
  by_cases hc : r.g = g <;> simp [hc]

theorem groupMass_nonneg (rows : List WRow) (W A B : Rat) (hr : ∀ r ∈ rows, Bounded W A B r)
    (g : Nat) : 0 ≤ groupMass rows g := by
  unfold groupMass
  apply List.sum_nonneg
  intro x hx
  obtain ⟨r,hm,rfl⟩ := List.mem_map.mp hx
  exact (hr r (List.mem_filter.mp hm).1).w_nonneg

/-- Weighted bucket sums of a bounded endpoint, summed over the inner roster,
    are bounded by the group's mass. -/
theorem bucketSums_abs_le (rows : List WRow) (W A B : Rat) (hr : ∀ r ∈ rows, Bounded W A B r)
    (H : Finset Nat) (g : Nat) (f : WRow → Rat) (C : Rat) (_hC : 0 ≤ C)
    (hf : ∀ r ∈ rows, |f r| ≤ r.w*C) :
    ∑ h ∈ H, |bucketSum rows g h f| ≤ groupMass rows g * C := by
  induction rows with
  | nil => simp [bucketSum,groupMass]
  | cons r rs ih =>
    have ih := ih (fun x hx => hr x (by simp [hx])) (fun x hx => hf x (by simp [hx]))
    have hfr := hf r (by simp)
    have hw := (hr r (by simp)).w_nonneg
    simp only [bucketSum_cons,groupMass_cons]
    calc ∑ h ∈ H, |(if r.g = g ∧ r.h = h then f r else 0) + bucketSum rs g h f|
        ≤ ∑ h ∈ H, (|if r.g = g ∧ r.h = h then f r else 0| + |bucketSum rs g h f|) :=
          Finset.sum_le_sum (fun _ _ => abs_add_le _ _)
      _ = ∑ h ∈ H, |if r.g = g ∧ r.h = h then f r else 0| + ∑ h ∈ H, |bucketSum rs g h f| :=
          Finset.sum_add_distrib
      _ ≤ (if r.g = g then r.w else 0)*C + groupMass rs g * C := by
          refine add_le_add ?_ ih
          by_cases hg : r.g = g
          · simp only [hg,true_and,ite_true]
            calc ∑ h ∈ H, |if r.h = h then f r else 0| ≤ |f r| := by
                  rw [show (fun h => |if r.h = h then f r else 0|) =
                    (fun h => if r.h = h then |f r| else 0) by funext h; split <;> simp]
                  rw [Finset.sum_ite_eq]
                  split <;> simp
              _ ≤ r.w*C := hfr
          · simp [hg]
      _ = _ := by ring

theorem bucketSum_abs_le (rows : List WRow) (W A B : Rat) (hr : ∀ r ∈ rows, Bounded W A B r)
    (g h : Nat) (f : WRow → Rat) (C : Rat) (hC : 0 ≤ C) (hf : ∀ r ∈ rows, |f r| ≤ r.w*C) :
    |bucketSum rows g h f| ≤ groupMass rows g * C := by
  have := bucketSums_abs_le rows W A B hr {h} g f C hC hf
  simpa using this

theorem groupNum_abs_le (rows : List WRow) (W A B : Rat) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr : ∀ r ∈ rows, Bounded W A B r) (H : Finset Nat) (g : Nat) :
    |groupNum H rows g| ≤ (groupMass rows g)^2*(A*B) := by
  have hfa : ∀ r ∈ rows, |r.w*r.a| ≤ r.w*A := fun r hm => by
    rw [abs_mul,abs_of_nonneg (hr r hm).w_nonneg]
    exact mul_le_mul_of_nonneg_left (hr r hm).a_le (hr r hm).w_nonneg
  have hfb : ∀ r ∈ rows, |r.w*r.b| ≤ r.w*B := fun r hm => by
    rw [abs_mul,abs_of_nonneg (hr r hm).w_nonneg]
    exact mul_le_mul_of_nonneg_left (hr r hm).b_le (hr r hm).w_nonneg
  have hM := groupMass_nonneg rows W A B hr g
  have hsum := bucketSums_abs_le rows W A B hr H g _ A hA hfa
  unfold groupNum
  calc |∑ h ∈ H, bucketSum rows g h (fun r => r.w*r.a) * bucketSum rows g h (fun r => r.w*r.b)|
      ≤ ∑ h ∈ H, |bucketSum rows g h (fun r => r.w*r.a)| * (groupMass rows g * B) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (bucketSum_abs_le rows W A B hr g h _ B hB hfb) (abs_nonneg _)
    _ = (∑ h ∈ H, |bucketSum rows g h (fun r => r.w*r.a)|) * (groupMass rows g * B) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (groupMass rows g * A) * (groupMass rows g * B) :=
        mul_le_mul_of_nonneg_right hsum (mul_nonneg hM hB)
    _ = _ := by ring

/-- One inserted row moves the whole statistic by at most 3·w·A·B. Only the
    row's own outer group changes. -/
theorem weightedGram_insert_row (G H : Finset Nat) (rows : List WRow) (r : WRow)
    (W A B : Rat) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr : ∀ x ∈ rows, Bounded W A B x) (hnew : Bounded W A B r)
    (hg : r.g ∈ G) (hh : r.h ∈ H) :
    |weightedGram G H (r::rows) - weightedGram G H rows| ≤ 3*r.w*(A*B) := by
  unfold weightedGram
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single r.g]
  · -- The inserted row's group.
    let sa := bucketSum rows r.g r.h (fun x => x.w*x.a)
    let sb := bucketSum rows r.g r.h (fun x => x.w*x.b)
    have hnum : groupNum H (r::rows) r.g =
        groupNum H rows r.g + (r.w*r.a*sb + r.w*r.b*sa + r.w^2*(r.a*r.b)) := by
      unfold groupNum
      simp only [bucketSum_cons,true_and]
      rw [← Finset.add_sum_erase H _ hh,← Finset.add_sum_erase H _ hh]
      have hrest : ∑ x ∈ H.erase r.h, ((if r.h = x then r.w*r.a else 0) + bucketSum rows r.g x (fun x => x.w*x.a)) *
          ((if r.h = x then r.w*r.b else 0) + bucketSum rows r.g x (fun x => x.w*x.b)) =
          ∑ x ∈ H.erase r.h, bucketSum rows r.g x (fun x => x.w*x.a) * bucketSum rows r.g x (fun x => x.w*x.b) := by
        apply Finset.sum_congr rfl
        intro x hx
        have : r.h ≠ x := fun he => (Finset.mem_erase.mp hx).1 he.symm
        simp [this]
      rw [hrest]
      simp only [ite_true]
      ring
    have hmass : groupMass (r::rows) r.g = groupMass rows r.g + r.w := by
      rw [groupMass_cons]; simp; ring
    rw [hnum,hmass]
    have hfa : ∀ x ∈ rows, |x.w*x.a| ≤ x.w*A := fun x hm => by
      rw [abs_mul,abs_of_nonneg (hr x hm).w_nonneg]
      exact mul_le_mul_of_nonneg_left (hr x hm).a_le (hr x hm).w_nonneg
    have hfb : ∀ x ∈ rows, |x.w*x.b| ≤ x.w*B := fun x hm => by
      rw [abs_mul,abs_of_nonneg (hr x hm).w_nonneg]
      exact mul_le_mul_of_nonneg_left (hr x hm).b_le (hr x hm).w_nonneg
    exact weightedInsert_core _ _ sa sb _ _ _ A B (groupMass_nonneg rows W A B hr r.g)
      hnew.w_nonneg hA hB hnew.a_le hnew.b_le
      (bucketSum_abs_le rows W A B hr r.g r.h _ A hA hfa)
      (bucketSum_abs_le rows W A B hr r.g r.h _ B hB hfb)
      (groupNum_abs_le rows W A B hA hB hr H r.g)
  · -- Other groups are unchanged.
    intro g _ hne
    have hn : groupNum H (r::rows) g = groupNum H rows g := by
      unfold groupNum
      apply Finset.sum_congr rfl
      intro h _
      simp [bucketSum_cons,show ¬ r.g = g from fun he => hne he.symm]
    have hm : groupMass (r::rows) g = groupMass rows g := by
      simp [groupMass_cons,show ¬ r.g = g from fun he => hne he.symm]
    rw [hn,hm,sub_self]
  · intro h; exact absurd hg h

/-- Inserting one protected person's rows (shared outer and inner keys)
    moves the statistic by at most 3·(Σ w)·A·B. -/
theorem weightedGram_insert_unit (G H : Finset Nat) (unit rows : List WRow)
    (W A B : Rat) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr : ∀ x ∈ rows, Bounded W A B x) (hu : ∀ x ∈ unit, Bounded W A B x)
    (hk : ∀ x ∈ unit, x.g ∈ G ∧ x.h ∈ H) :
    |weightedGram G H (unit++rows) - weightedGram G H rows| ≤ 3*(unit.map (·.w)).sum*(A*B) := by
  induction unit with
  | nil => simp
  | cons x xs ih =>
    have hxs : ∀ y ∈ xs ++ rows, Bounded W A B y := fun y hy =>
      (List.mem_append.mp hy).elim (fun h => hu y (by simp [h])) (hr y)
    have h1 := weightedGram_insert_row G H (xs++rows) x W A B hA hB hxs (hu x (by simp))
      (hk x (by simp)).1 (hk x (by simp)).2
    have h2 := ih (fun y hy => hu y (by simp [hy])) (fun y hy => hk y (by simp [hy]))
    calc |weightedGram G H ((x::xs)++rows) - weightedGram G H rows|
        ≤ |weightedGram G H (x::(xs++rows)) - weightedGram G H (xs++rows)| +
          |weightedGram G H (xs++rows) - weightedGram G H rows| := by
          rw [List.cons_append]; exact abs_sub_le _ _ _
      _ ≤ 3*x.w*(A*B) + 3*(xs.map (·.w)).sum*(A*B) := add_le_add h1 h2
      _ = _ := by simp; ring

theorem unit_weight_le (unit : List WRow) (W A B : Rat) (b : Nat)
    (hu : ∀ x ∈ unit, Bounded W A B x) (hb : unit.length ≤ b) (hW : 0 ≤ W) :
    (unit.map (·.w)).sum ≤ b*W := by
  have : (unit.map (·.w)).sum ≤ unit.length * W := by
    have := List.sum_le_length_nsmul (unit.map (·.w)) W (fun y hy => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy; exact (hu x hx).w_le)
    simpa using this
  exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hW)

/-- The design's headline form: at most b rows per person, weights in [0,W]. -/
theorem weightedGram_insert_unit_capped (G H : Finset Nat) (unit rows : List WRow)
    (W A B : Rat) (b : Nat) (hW : 0 ≤ W) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr : ∀ x ∈ rows, Bounded W A B x) (hu : ∀ x ∈ unit, Bounded W A B x)
    (hk : ∀ x ∈ unit, x.g ∈ G ∧ x.h ∈ H) (hb : unit.length ≤ b) :
    |weightedGram G H (unit++rows) - weightedGram G H rows| ≤ 3*b*W*(A*B) := by
  have h := weightedGram_insert_unit G H unit rows W A B hA hB hr hu hk
  have hs := unit_weight_le unit W A B b hu hb hW
  calc _ ≤ 3*(unit.map (·.w)).sum*(A*B) := h
    _ ≤ 3*(b*W)*(A*B) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hA hB)
        linarith
    _ = _ := by ring

/-- A structural outer key: every row of the inserted person carries an outer
    key `g` that no existing row has (outer = privacy unit). Only the new
    group's term appears, and it is bounded by (Σ w)·A·B. -/
theorem weightedGram_insert_fresh (G H : Finset Nat) (unit rows : List WRow) (g : Nat)
    (W A B : Rat) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr : ∀ x ∈ rows, Bounded W A B x) (hu : ∀ x ∈ unit, Bounded W A B x)
    (hug : ∀ x ∈ unit, x.g = g) (hfresh : ∀ x ∈ rows, x.g ≠ g) (hg : g ∈ G) :
    |weightedGram G H (unit++rows) - weightedGram G H rows| ≤ (unit.map (·.w)).sum*(A*B) := by
  have hall : ∀ x ∈ unit++rows, Bounded W A B x := fun x hx =>
    (List.mem_append.mp hx).elim (hu x) (hr x)
  have hmass_old : groupMass rows g = 0 := by
    unfold groupMass
    rw [List.filter_eq_nil_iff.mpr (fun x hx => by simpa using hfresh x hx)]
    simp
  have hnum_old : groupNum H rows g = 0 := by
    have := groupNum_abs_le rows W A B hA hB hr H g
    rw [hmass_old] at this
    exact abs_nonpos_iff.mp (by simpa using this)
  have hmass_new : groupMass (unit++rows) g = (unit.map (·.w)).sum := by
    unfold groupMass
    rw [List.filter_append,List.filter_eq_self.mpr (fun x hx => by simp [hug x hx]),
      List.filter_eq_nil_iff.mpr (fun x hx => by simpa using hfresh x hx)]
    simp
  unfold weightedGram
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single g]
  · rw [hnum_old,hmass_old,div_zero,sub_zero,abs_div,hmass_new]
    have hM : 0 ≤ (unit.map (·.w)).sum := by
      apply List.sum_nonneg; intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy; exact (hu x hx).w_nonneg
    have hN := groupNum_abs_le (unit++rows) W A B hA hB hall H g
    rw [hmass_new] at hN
    rcases hM.lt_or_eq with hpos | h0
    · rw [abs_of_pos hpos,div_le_iff₀ hpos]; nlinarith
    · rw [← h0]; simp
  · intro g' _ hne
    have hn : groupNum H (unit++rows) g' = groupNum H rows g' := by
      unfold groupNum
      apply Finset.sum_congr rfl
      intro h _
      unfold bucketSum
      rw [List.filter_append,List.filter_eq_nil_iff.mpr (fun x hx => by
        simp [hug x hx, show g ≠ g' from fun he => hne he.symm])]
      simp
    have hm : groupMass (unit++rows) g' = groupMass rows g' := by
      unfold groupMass
      rw [List.filter_append,List.filter_eq_nil_iff.mpr (fun x hx => by
        simp [hug x hx, show g ≠ g' from fun he => hne he.symm])]
      simp
    rw [hn,hm,sub_self]
  · intro h; exact absurd hg h

/-! Rosters need not be public: groups and buckets without rows contribute
    0/0 = 0 and 0, so any finite superset of the keys present gives the same
    value. The statistic of a dataset is taken over its own key sets. -/

theorem weightedGram_roster (G H G' H' : Finset Nat) (rows : List WRow)
    (hG : ∀ r ∈ rows, r.g ∈ G) (hH : ∀ r ∈ rows, r.h ∈ H) (sG : G ⊆ G') (sH : H ⊆ H') :
    weightedGram G H rows = weightedGram G' H' rows := by
  have hnum (g : Nat) : groupNum H rows g = groupNum H' rows g := by
    unfold groupNum
    apply Finset.sum_subset sH
    intro h _ hn
    have : bucketSum rows g h (fun r => r.w*r.a) = 0 := by
      unfold bucketSum
      rw [List.filter_eq_nil_iff.mpr (fun r hr => by
        simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        intro _ he; exact hn (he ▸ hH r hr))]
      simp
    rw [this,zero_mul]
  unfold weightedGram
  simp only [hnum]
  apply Finset.sum_subset sG
  intro g _ hn
  have : groupMass rows g = 0 := by
    unfold groupMass
    rw [List.filter_eq_nil_iff.mpr (fun r hr => by
      simp only [beq_iff_eq]; intro he; exact hn (he ▸ hG r hr))]
    simp
  rw [this,div_zero]

/-- The statistic of a dataset over the outer and inner keys it contains. -/
def weightedStat (rows : List WRow) : Rat :=
  weightedGram (rows.map (·.g)).toFinset (rows.map (·.h)).toFinset rows

/-- Headline: private keys, shared across people. Inserting one person with
    at most b rows, weights in [0,W], moves the statistic by at most 3·b·W·A·B. -/
theorem weightedStat_insert_unit (unit rows : List WRow) (W A B : Rat) (b : Nat)
    (hW : 0 ≤ W) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr : ∀ x ∈ rows, Bounded W A B x) (hu : ∀ x ∈ unit, Bounded W A B x)
    (hb : unit.length ≤ b) :
    |weightedStat (unit++rows) - weightedStat rows| ≤ 3*b*W*(A*B) := by
  let G := ((unit++rows).map (·.g)).toFinset
  let H := ((unit++rows).map (·.h)).toFinset
  have hold : weightedStat rows = weightedGram G H rows :=
    weightedGram_roster _ _ G H rows (fun r hr => by simp; exact ⟨r,hr,rfl⟩) (fun r hr => by simp; exact ⟨r,hr,rfl⟩)
      (fun g hg => by simp only [G, List.mem_toFinset, List.mem_map] at hg ⊢
                      obtain ⟨r,hr,rfl⟩ := hg; exact ⟨r,by simp [hr],rfl⟩)
      (fun h hh => by simp only [H, List.mem_toFinset, List.mem_map] at hh ⊢
                      obtain ⟨r,hr,rfl⟩ := hh; exact ⟨r,by simp [hr],rfl⟩)
  rw [hold]
  exact weightedGram_insert_unit_capped G H unit rows W A B b hW hA hB hr hu
    (fun x hx => ⟨by simp only [G,List.mem_toFinset,List.mem_map]; exact ⟨x,by simp [hx],rfl⟩,
      by simp only [H,List.mem_toFinset,List.mem_map]; exact ⟨x,by simp [hx],rfl⟩⟩) hb

/-- Sanity check of the design's inferred mean bound: a weighted mean of
    values in [-B,B] can move by more than w·B/(M+w) under one insertion.
    Here M = w = B = 1: the mean moves from -1 to 0, a change of 1 > 1/2. -/
example : let old : Rat := (1*(-1))/1; let new : Rat := (1*(-1) + 1*1)/(1+1)
    |new - old| = 1 ∧ (1 : Rat)*1/(1+1) < 1 := by norm_num

end WeightedMassSpike

#print axioms WeightedMassSpike.weightedInsert_core
#print axioms WeightedMassSpike.weightedGram_insert_row
#print axioms WeightedMassSpike.weightedGram_insert_unit_capped
#print axioms WeightedMassSpike.weightedGram_insert_fresh
#print axioms WeightedMassSpike.weightedStat_insert_unit
