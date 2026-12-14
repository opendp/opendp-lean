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

/-- Only unmatched contributions affect an exact sum. Row locality is
    expressed by the same function on both datasets. -/
theorem boundedRowSum {A : Type} (row : A → Rat) (C : Rat) (hC : 0 ≤ C)
    (xs ys : List A) (d : Nat)
    (hx : ∀ r ∈ xs, |row r| ≤ C)
    (hy : ∀ r ∈ ys, |row r| ≤ C)
    (hxy : SymmetricClose xs ys d) :
    |(xs.map row).sum-(ys.map row).sum| ≤ (d : Rat)*C := by
  obtain ⟨c,a,b,px,py,hd⟩ := hxy
  have ha : |(a.map row).sum| ≤ (a.length : Rat)*C := by
    have h : |(a.map row).sum| ≤ ((a.map row).length : Rat)*C := by
      apply sum_abs_le
      intro q hq
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      exact hx r (px.mem_iff.mpr (by simp [hr]))
    simpa only [List.length_map] using h
  have hb : |(b.map row).sum| ≤ (b.length : Rat)*C := by
    have h : |(b.map row).sum| ≤ ((b.map row).length : Rat)*C := by
      apply sum_abs_le
      intro q hq
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      exact hy r (py.mem_iff.mpr (by simp [hr]))
    simpa only [List.length_map] using h
  have hd' : (a.length : Rat)+(b.length : Rat) ≤ (d : Rat) := by exact_mod_cast hd
  rw [(px.map row).sum_eq,(py.map row).sum_eq,List.map_append,List.map_append,
    List.sum_append,List.sum_append]
  rw [show (c.map row).sum+(a.map row).sum-((c.map row).sum+(b.map row).sum) =
    (a.map row).sum-(b.map row).sum by ring]
  calc
    |(a.map row).sum-(b.map row).sum| ≤ |(a.map row).sum|+|(b.map row).sum| := by
      simpa only [sub_zero,zero_sub,abs_neg] using
        (abs_sub_le (a.map row).sum 0 (b.map row).sum)
    _ ≤ (a.length : Rat)*C+(b.length : Rat)*C := add_le_add ha hb
    _ ≤ (d : Rat)*C := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hd' hC

/-- Transfer the exact bounded-row argument to the decoded result of an
    approximate reduction. Even permutations at distance zero may incur
    the error term. The hypotheses must hold on the entire input domain
    when this result is used to construct a transformation. -/
theorem boundedApproxRowSum {A : Type} (row : A → Rat) (C E : Rat)
    (hC : 0 ≤ C) (impl : List A → Rat) (xs ys : List A) (d : Nat)
    (hx : ∀ r ∈ xs, |row r| ≤ C)
    (hy : ∀ r ∈ ys, |row r| ≤ C)
    (hxy : SymmetricClose xs ys d)
    (hex : |impl xs - (xs.map row).sum| ≤ E)
    (hey : |impl ys - (ys.map row).sum| ≤ E) :
    |impl xs - impl ys| ≤ (d : Rat)*C + 2*E := by
  have hs := boundedRowSum row C hC xs ys d hx hy hxy
  have h := abs_le.mp hs
  have h₁ := abs_le.mp hex
  have h₂ := abs_le.mp hey
  apply abs_le.mpr
  constructor <;> linarith

/-- Exact bounded sum under unordered insertion/deletion adjacency.
    The output carrier retains its exact rational value. -/
def makeBoundedRatSum (lo hi : Rat) (size : Option Nat := none) :
    VerifiedTransformation (VectorDomain RatDomain) SymmetricDistance RatDomain RatAbsoluteDistance where
  inputDomain := ⟨⟨⟨some lo,some hi⟩⟩,size⟩
  inputMetric := .unit
  outputDomain := {}
  outputMetric := .unit
  eval (xs : List Rat) := xs.sum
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
    change |xs.sum-ys.sum| ≤ (d : Rat)*C
    simpa only [List.map_id] using
      boundedRowSum id C hC xs ys d
        (fun r hr => bounded r (hx.2 r hr))
        (fun r hr => bounded r (hy.2 r hr)) hxy

end OpenDP
