import OpenDP
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

set_option warningAsError true

namespace OpenDP.Dynamic.External

/-- A native implementation may replace an ideal transformation only
    with a correspondence proof. No new transformation type is needed. -/
def refine (t : Transformation X Y) (impl : X.Carrier → Y.Carrier)
    (h : ∀ x, X.member x → impl x = t.eval x) : Transformation X Y where
  eval := impl
  map := t.map
  valid x hx := by rw [h x hx]; exact t.valid x hx
  stable x y d hx hy hd := by
    rw [h x hx, h y hy]
    exact t.stable x y d hx hy hd

/-- Uniform numerical correspondence transfers ideal sensitivity.
    The theorem does not establish its own error-bound hypothesis. -/
theorem error_transfer [PseudoMetricSpace V] (ideal impl : R → V)
    (E s : ℝ) (x y : R)
    (hx : dist (impl x) (ideal x) ≤ E)
    (hy : dist (impl y) (ideal y) ≤ E)
    (hs : dist (ideal x) (ideal y) ≤ s) :
    dist (impl x) (impl y) ≤ s + 2*E := by
  have h := dist_triangle4 (impl x) (ideal x) (ideal y) (impl y)
  rw [dist_comm (ideal y) (impl y)] at h
  linarith

variable {R V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Ideal per-example clipping in a real normed vector space. -/
noncomputable def clip (C : ℝ) (v : V) : V :=
  if ‖v‖ ≤ C then v else (C / ‖v‖) • v

theorem clip_bound (C : ℝ) (hC : 0 ≤ C) (v : V) :
    ‖clip C v‖ ≤ C := by
  unfold clip
  split
  next h => exact h
  next h =>
    have hp : 0 < ‖v‖ := lt_of_le_of_lt hC (lt_of_not_ge h)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hC (norm_nonneg _)),
      div_mul_cancel₀ _ (ne_of_gt hp)]

/-- A row function is fixed across neighboring datasets. Public model
    parameters may be captured by it; batch-dependent gradients may not. -/
noncomputable def aggregate (row : R → V) (C : ℝ) (xs : List R) : V :=
  (xs.map (fun r => clip C (row r))).sum

theorem insert_bound (row : R → V) (C : ℝ) (hC : 0 ≤ C)
    (pre post : List R) (r : R) :
    dist (aggregate row C (pre ++ r :: post)) (aggregate row C (pre ++ post)) ≤ C := by
  rw [dist_eq_norm]
  have h : aggregate row C (pre ++ r :: post) - aggregate row C (pre ++ post) =
      clip C (row r) := by
    simp only [aggregate, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    abel
  rw [h]
  exact clip_bound C hC _

/-- Symmetric one-row insertion/deletion adjacency. -/
def Adjacent (xs ys : List R) : Prop :=
  (∃ pre post r, xs = pre ++ r :: post ∧ ys = pre ++ post) ∨
  (∃ pre post r, ys = pre ++ r :: post ∧ xs = pre ++ post)

theorem aggregate_bound (row : R → V) (C : ℝ) (hC : 0 ≤ C)
    (xs ys : List R) (h : Adjacent xs ys) :
    dist (aggregate row C xs) (aggregate row C ys) ≤ C := by
  rcases h with ⟨pre,post,r,rfl,rfl⟩ | ⟨pre,post,r,rfl,rfl⟩
  · exact insert_bound row C hC pre post r
  · rw [dist_comm]
    exact insert_bound row C hC pre post r

/-- Conditional external-backend guarantee, for a fixed row function and
    a globally certified implementation error. The error proof must cover
    the actual backend and valid input domain; tests cannot discharge it. -/
theorem external_aggregate_bound (row : R → V) (C E : ℝ) (hC : 0 ≤ C)
    (impl : List R → V)
    (err : ∀ xs, dist (impl xs) (aggregate row C xs) ≤ E)
    (xs ys : List R) (h : Adjacent xs ys) :
    dist (impl xs) (impl ys) ≤ C + 2*E :=
  error_transfer (aggregate row C) impl E C xs ys
    (err xs) (err ys) (aggregate_bound row C hC xs ys h)

/-- Privacy needs a fixed bounded row contribution, not correctness of
    differentiation or exact Euclidean projection. -/
theorem bounded_row_sum (row : R → V) (C : ℝ)
    (bound : ∀ r, ‖row r‖ ≤ C)
    (xs ys : List R) (h : Adjacent xs ys) :
    dist (xs.map row).sum (ys.map row).sum ≤ C := by
  have insert (pre post : List R) (r : R) :
      dist ((pre ++ r :: post).map row).sum ((pre ++ post).map row).sum ≤ C := by
    rw [dist_eq_norm]
    have eq : ((pre ++ r :: post).map row).sum - ((pre ++ post).map row).sum =
        row r := by
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      abel
    rw [eq]
    exact bound r
  rcases h with ⟨pre,post,r,rfl,rfl⟩ | ⟨pre,post,r,rfl,rfl⟩
  · exact insert pre post r
  · rw [dist_comm]
    exact insert pre post r

/-- A summation schedule with bounded local addition error. The second
    conclusion certifies the accumulator bound needed by the next step.
    The backend must establish the local arithmetic contract and schedule. -/
theorem foldr_error (add : V → V → V) (C e : ℝ) (N : Nat)
    (hC : 0 ≤ C) (he : 0 ≤ e)
    (step : ∀ a b, ‖a‖ ≤ C → ‖b‖ ≤ (N : ℝ) * (C + e) →
      dist (add a b) (a + b) ≤ e)
    (xs : List V) (hlen : xs.length ≤ N)
    (rows : ∀ a ∈ xs, ‖a‖ ≤ C) :
    dist (xs.foldr add 0) xs.sum ≤ (xs.length : ℝ) * e ∧
      ‖xs.foldr add 0‖ ≤ (xs.length : ℝ) * (C + e) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hn : xs.length ≤ N := by
      simp only [List.length_cons] at hlen
      omega
    have ha : ‖a‖ ≤ C := rows a (by simp)
    have ht : ∀ v ∈ xs, ‖v‖ ≤ C := fun v hv => rows v (by simp [hv])
    obtain ⟨herr, hnorm⟩ := ih hn ht
    let b := xs.foldr add 0
    have hn' : (xs.length : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
    have hb : ‖b‖ ≤ (N : ℝ) * (C + e) :=
      le_trans hnorm (mul_le_mul_of_nonneg_right hn' (add_nonneg hC he))
    have hs := step a b ha hb
    have hd : dist (a + b) (a + xs.sum) = dist b xs.sum := by
      simp only [dist_eq_norm]
      congr 1
      abel
    have hd' := dist_triangle (add a b) (a + b) (a + xs.sum)
    rw [hd] at hd'
    have hnorm' : ‖add a b‖ ≤ e + (‖a‖ + ‖b‖) := by
      calc
        ‖add a b‖ = dist (add a b) 0 := by simp [dist_eq_norm]
        _ ≤ dist (add a b) (a + b) + dist (a + b) 0 := dist_triangle _ _ _
        _ ≤ e + (‖a‖ + ‖b‖) :=
          add_le_add hs (by simpa [dist_eq_norm] using norm_add_le a b)
    change dist (add a b) (a + xs.sum) ≤ ((a :: xs).length : ℝ) * e ∧
      ‖add a b‖ ≤ ((a :: xs).length : ℝ) * (C + e)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    constructor
    · change dist b xs.sum ≤ (xs.length : ℝ) * e at herr
      linarith
    · change ‖b‖ ≤ (xs.length : ℝ) * (C + e) at hnorm
      linarith

/-- Bounded row semantics plus a numerical aggregation contract suffice
    for sensitivity. Error is only required on the two valid inputs. -/
theorem bounded_external_sum (row : R → V) (C E : ℝ)
    (bound : ∀ r, ‖row r‖ ≤ C) (impl : List R → V)
    (xs ys : List R) (h : Adjacent xs ys)
    (hx : dist (impl xs) (xs.map row).sum ≤ E)
    (hy : dist (impl ys) (ys.map row).sum ≤ E) :
    dist (impl xs) (impl ys) ≤ C + 2*E :=
  error_transfer (fun zs => (zs.map row).sum) impl E C xs ys hx hy
    (bounded_row_sum row C bound xs ys h)

#print axioms bounded_external_sum
#print axioms foldr_error

#print axioms refine
#print axioms clip_bound
#print axioms external_aggregate_bound
end OpenDP.Dynamic.External
