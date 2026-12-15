module

public import OpenDP.Metrics.Definitions
public meta import Mathlib.Tactic.Abel
public meta import Mathlib.Tactic.Ring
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

/-- Transfer an ideal distance bound through two uniform errors. -/
theorem approxVectorDistance {V : Type*} [NormedAddCommGroup V]
    (x y u v : V) (B E : ℝ) (h : ‖x-y‖ ≤ B)
    (hu : ‖u-x‖ ≤ E) (hv : ‖v-y‖ ≤ E) :
    ‖u-v‖ ≤ B+2*E := by
  rw [show u - v = (u - x) + (x - y) + (y - v) by abel]
  have h₁ := norm_add_le (u - x) (x - y)
  have h₂ := norm_add_le ((u - x) + (x - y)) (y - v)
  rw [norm_sub_rev y v] at h₂
  linarith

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
  exact approxVectorDistance _ _ u v _ E
    (boundedVectorSum row C hC xs ys d hx hy hxy) hu hv

/-- Equal-size symmetric neighbors have equally many unmatched rows.
    Pairing these rows permits a replacement-diameter certificate instead
    of paying twice the insertion radius. -/
theorem boundedReplacementVectorSum {A V : Type*} [NormedAddCommGroup V]
    (row : A → V) (D : ℝ) (hD : 0 ≤ D)
    (xs ys : List A) (d : Nat) (hlen : xs.length = ys.length)
    (hpair : ∀ x ∈ xs, ∀ y ∈ ys, ‖row x - row y‖ ≤ D)
    (hxy : SymmetricClose xs ys d) :
    ‖(xs.map row).sum - (ys.map row).sum‖ ≤ ((d / 2 : Nat) : ℝ) * D := by
  obtain ⟨c,a,b,px,py,hd⟩ := hxy
  have hxlen := px.length_eq
  have hylen := py.length_eq
  simp only [List.length_append] at hxlen hylen
  have hab : a.length = b.length := by omega
  have hcount : a.length ≤ d / 2 := by omega
  have pairBound (as bs : List A) (h : as.length = bs.length)
      (hp : ∀ x ∈ as, ∀ y ∈ bs, ‖row x - row y‖ ≤ D) :
      ‖(as.map row).sum - (bs.map row).sum‖ ≤ (as.length : ℝ)*D := by
    induction as generalizing bs with
    | nil =>
      cases bs with
      | nil => simp
      | cons y bs => simp at h
    | cons x as ih =>
      cases bs with
      | nil => simp at h
      | cons y bs =>
        have htail : as.length = bs.length := by simpa using h
        have hhead := hp x (by simp) y (by simp)
        have ht := ih bs htail (fun u hu v hv => hp u (by simp [hu]) v (by simp [hv]))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [show row x + (as.map row).sum - (row y + (bs.map row).sum) =
          (row x - row y) + ((as.map row).sum - (bs.map row).sum) by abel]
        exact (norm_add_le _ _).trans (by linarith)
  have hbound := pairBound a b hab (fun x hx y hy =>
    hpair x (px.mem_iff.mpr (by simp [hx])) y (py.mem_iff.mpr (by simp [hy])))
  rw [(px.map row).sum_eq, (py.map row).sum_eq, List.map_append, List.map_append,
    List.sum_append, List.sum_append]
  rw [show (c.map row).sum + (a.map row).sum -
    ((c.map row).sum + (b.map row).sum) =
    (a.map row).sum - (b.map row).sum by abel]
  exact hbound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hD)

/-- Lift a replacement certificate through the same uniform numerical
    error allowance. Odd symmetric distances count only complete pairs. -/
theorem boundedApproxReplacementVectorSum {A V : Type*} [NormedAddCommGroup V]
    (row : A → V) (D E : ℝ) (hD : 0 ≤ D)
    (xs ys : List A) (d : Nat) (u v : V) (hlen : xs.length = ys.length)
    (hpair : ∀ x ∈ xs, ∀ y ∈ ys, ‖row x - row y‖ ≤ D)
    (hxy : SymmetricClose xs ys d)
    (hu : ‖u - (xs.map row).sum‖ ≤ E)
    (hv : ‖v - (ys.map row).sum‖ ≤ E) :
    ‖u - v‖ ≤ ((d / 2 : Nat) : ℝ) * D + 2 * E := by
  exact approxVectorDistance _ _ u v _ E
    (boundedReplacementVectorSum row D hD xs ys d hlen hpair hxy) hu hv

end OpenDP
