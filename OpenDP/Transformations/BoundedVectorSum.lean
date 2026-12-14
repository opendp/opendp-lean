module

public import OpenDP.Metrics
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace OpenDP

set_option warningAsError true

private theorem norm_list_sum_le {V : Type*} [NormedAddCommGroup V]
    (xs : List V) (C : ℝ) (h : ∀ x ∈ xs, ‖x‖ ≤ C) :
    ‖xs.sum‖ ≤ (xs.length : ℝ) * C := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    calc
      ‖(x :: xs).sum‖ ≤ ‖x‖ + ‖xs.sum‖ := norm_add_le _ _
      _ ≤ C + (xs.length : ℝ) * C := add_le_add hx ht
      _ = ((x :: xs).length : ℝ) * C := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring

/-- A joint moment vector is one contribution, with one norm bound.
    Multiset cancellation is independent of the number of coordinates. -/
theorem boundedVectorSum {A V : Type*} [NormedAddCommGroup V]
    (row : A → V) (C : ℝ) (hC : 0 ≤ C)
    (xs ys : List A) (d : Nat)
    (hx : ∀ r ∈ xs, ‖row r‖ ≤ C)
    (hy : ∀ r ∈ ys, ‖row r‖ ≤ C)
    (hxy : SymmetricClose xs ys d) :
    ‖(xs.map row).sum - (ys.map row).sum‖ ≤ (d : ℝ) * C := by
  obtain ⟨c,a,b,px,py,hd⟩ := hxy
  have bound (zs unmatched : List A) (p : zs.Perm (c ++ unmatched))
      (hz : ∀ r ∈ zs, ‖row r‖ ≤ C) :
      ‖(unmatched.map row).sum‖ ≤ (unmatched.length : ℝ) * C := by
    simpa only [List.length_map] using
      norm_list_sum_le (unmatched.map row) C (fun q hq => by
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
        exact hz r (p.mem_iff.mpr (by simp [hr])))
  have hd' : (a.length : ℝ) + (b.length : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [(px.map row).sum_eq, (py.map row).sum_eq, List.map_append, List.map_append,
    List.sum_append, List.sum_append]
  rw [show (c.map row).sum + (a.map row).sum -
    ((c.map row).sum + (b.map row).sum) =
    (a.map row).sum - (b.map row).sum by abel]
  calc
    ‖(a.map row).sum - (b.map row).sum‖ ≤
        ‖(a.map row).sum‖ + ‖(b.map row).sum‖ := norm_sub_le _ _
    _ ≤ (a.length : ℝ) * C + (b.length : ℝ) * C :=
      add_le_add (bound xs a px hx) (bound ys b py hy)
    _ ≤ (d : ℝ) * C := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hd' hC

/-- One uniform end-to-end error bound suffices for a joint moment kernel.
    The error includes row construction as well as reduction. -/
theorem boundedApproxVectorSum {A V : Type*} [NormedAddCommGroup V]
    (row : A → V) (C E : ℝ) (hC : 0 ≤ C)
    (xs ys : List A) (d : Nat) (u v : V)
    (hx : ∀ r ∈ xs, ‖row r‖ ≤ C)
    (hy : ∀ r ∈ ys, ‖row r‖ ≤ C)
    (hxy : SymmetricClose xs ys d)
    (hu : ‖u - (xs.map row).sum‖ ≤ E)
    (hv : ‖v - (ys.map row).sum‖ ≤ E) :
    ‖u - v‖ ≤ (d : ℝ) * C + 2 * E := by
  let x := (xs.map row).sum
  let y := (ys.map row).sum
  have h := boundedVectorSum row C hC xs ys d hx hy hxy
  change ‖x - y‖ ≤ (d : ℝ) * C at h
  change ‖u - x‖ ≤ E at hu
  change ‖v - y‖ ≤ E at hv
  rw [show u - v = (u - x) + (x - y) + (y - v) by abel]
  have h₁ := norm_add_le (u - x) (x - y)
  have h₂ := norm_add_le ((u - x) + (x - y)) (y - v)
  rw [norm_sub_rev y v] at h₂
  linarith

end OpenDP
