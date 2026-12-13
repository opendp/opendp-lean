module

public import OpenDP.Metrics

@[expose] public section

namespace OpenDP

set_option warningAsError true

private theorem sum_abs_le (xs : List Rat) (C : Rat)
    (h : ∀ x ∈ xs, |x| ≤ C) :
    |xs.sum| ≤ (xs.length : Rat)*C := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    calc
      |(x::xs).sum| ≤ |x|+|xs.sum| := abs_add_le _ _
      _ ≤ C+(xs.length : Rat)*C := add_le_add hx ht
      _ = ((x::xs).length : Rat)*C := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring

/-- Exact bounded sum under unordered insertion/deletion adjacency.
    The output carrier retains its exact rational value. -/
def makeBoundedRatSum (lo hi : Rat) (size : Option Nat := none) :
    Transformation (VectorDomain RatDomain) SymmetricDistance RatDomain RatAbsoluteDistance where
  inputDomain := ⟨⟨⟨some lo,some hi⟩⟩,size⟩
  inputMetric := .unit
  outputDomain := {}
  outputMetric := .unit
  eval := List.sum
  map (d : Nat) := (d : Rat)*max |lo| |hi|
  inputCompatible := True.intro
  outputCompatible := True.intro
  valid _ _ := ⟨True.intro,True.intro⟩
  stable (xs : List Rat) (ys : List Rat) (d : Nat) hx hy hxy := by
    let C := max |lo| |hi|
    have hC : 0 ≤ C := (abs_nonneg lo).trans (le_max_left _ _)
    have bounded (r : Rat) (h : lo ≤ r ∧ r ≤ hi) : |r| ≤ C := by
      apply abs_le.mpr
      constructor
      · have hl : |lo| ≤ C := le_max_left _ _
        linarith [neg_abs_le lo,h.1]
      · exact h.2.trans ((le_abs_self hi).trans (le_max_right _ _))
    change SymmetricClose xs ys d at hxy
    obtain ⟨c,a,b,px,py,hd⟩ := hxy
    have ha : |a.sum| ≤ (a.length : Rat)*C := by
      apply sum_abs_le
      intro r hr
      apply bounded
      exact hx.2 r (px.mem_iff.mpr (by simp [hr]))
    have hb : |b.sum| ≤ (b.length : Rat)*C := by
      apply sum_abs_le
      intro r hr
      apply bounded
      exact hy.2 r (py.mem_iff.mpr (by simp [hr]))
    have hd' : (a.length : Rat)+(b.length : Rat) ≤ (d : Rat) := by exact_mod_cast hd
    change |xs.sum-ys.sum| ≤ (d : Rat)*C
    rw [px.sum_eq,py.sum_eq,List.sum_append,List.sum_append]
    rw [show c.sum+a.sum-(c.sum+b.sum) = a.sum-b.sum by ring]
    calc
      |a.sum-b.sum| ≤ |a.sum|+|b.sum| := by
        simpa only [sub_zero,zero_sub,abs_neg] using (abs_sub_le a.sum 0 b.sum)
      _ ≤ (a.length : Rat)*C+(b.length : Rat)*C := add_le_add ha hb
      _ ≤ (d : Rat)*C := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right hd' hC

end OpenDP
