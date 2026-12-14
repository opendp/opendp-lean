module

public import OpenDP.Samplers.PermuteAndFlip

@[expose] public section

open scoped ENNReal BigOperators

namespace OpenDP.Compact.Sampler

set_option warningAsError true

/-- Select positions without replacement, retaining the original
    candidate identifiers. Only the selected position is removed. -/
def peel (draw : (n : Nat) → Vector A (n+1) → Sampler (Fin (n+1))) :
    Nat → (n : Nat) → Vector A n → Sampler (List A)
  | 0, _, _ => pure []
  | _+1, 0, _ => pure []
  | k+1, n+1, xs =>
    (draw n xs).bind fun i =>
      map (List.cons xs[i.val]) (peel draw k n (removeCandidate xs i))

theorem peel_normalized
    (draw : (n : Nat) → Vector A (n+1) → Sampler (Fin (n+1)))
    (hd : ∀ n xs, (draw n xs).Normalized) (k n : Nat) (xs : Vector A n) :
    (peel draw k n xs).Normalized := by
  induction k generalizing n with
  | zero => exact pure_normalized _
  | succ k ih =>
    cases n with
    | zero => exact pure_normalized _
    | succ n =>
      unfold peel
      apply normalized_bind _ _ (hd _ _)
      intro i
      exact map_normalized _ _ (ih _ _)

/-- Adaptive peeling composes uniform conditional pointwise bounds.
    The remaining candidate vector depends only on previously selected
    positions, so the same state is used on both sides of the bound. -/
theorem peel_point_bound
    (p q : (n : Nat) → Vector A (n+1) → Sampler (Fin (n+1)))
    (c : ℝ≥0∞)
    (h : ∀ n xs i, (p n xs).law i ≤ c * (q n xs).law i)
    (k n : Nat) (xs : Vector A n) (hk : k ≤ n) (z : List A) :
    (peel p k n xs).law z ≤ c^k * (peel q k n xs).law z := by
  induction k generalizing n z with
  | zero => simp [peel]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hn : k ≤ n := Nat.le_of_succ_le_succ hk
      simp only [peel,law_bind]
      rw [← ENNReal.tsum_mul_left]
      apply tsum_le_tsum
      intro i
      have hcont :
          (map (List.cons xs[i.val]) (peel p k n (removeCandidate xs i))).law z ≤
            c^k * (map (List.cons xs[i.val]) (peel q k n (removeCandidate xs i))).law z := by
        apply Law.point_le_mul
        intro event
        unfold map
        rw [mass_bind_pure,mass_bind_pure]
        exact Law.mass_le_mul _ _ _ (ih n (removeCandidate xs i) hn) _
      calc
        _ ≤ (c * (q n xs).law i) *
            (c^k * (map (List.cons xs[i.val]) (peel q k n (removeCandidate xs i))).law z) :=
          mul_le_mul' (h n xs i) hcont
        _ = _ := by rw [pow_succ]; ac_rfl

end OpenDP.Compact.Sampler
