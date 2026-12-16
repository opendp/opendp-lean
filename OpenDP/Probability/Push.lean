module

public import OpenDP.Probability.Law

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

/-- A deterministic observation can be applied inside each branch of
    a joint law. -/
theorem Law.push_bind_right (p : Law A) (f : A → Law B) (g : B → C) :
    (p.bind f).push g = p.bind (fun a => (f a).push g) := by
  classical
  funext c
  unfold Law.push Law.bind
  calc
    (∑' b, if g b = c then ∑' a, p a * f a b else 0) =
        ∑' b, ∑' a, if g b = c then p a * f a b else 0 := by
      apply tsum_congr
      intro b
      by_cases h : g b = c <;> simp [h]
    _ = ∑' a, ∑' b, if g b = c then p a * f a b else 0 := tsum_comm
    _ = ∑' a, p a * ∑' b, if g b = c then f a b else 0 := by
      apply tsum_congr
      intro a
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro b
      by_cases h : g b = c <;> simp [h]

/-- Pointwise domination of a weighted witness survives a deterministic
    pushforward. -/
theorem Law.weighted_push_le (p q : Law A) (f : A → B) (c : ℝ≥0∞) (h : ∀ t, c * p t ≤ q t) :
    ∀ t, c * p.push f t ≤ q.push f t := by
  classical
  intro t
  unfold Law.push
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro j
  by_cases eq : f j = t <;> simp [eq,h]

end OpenDP
