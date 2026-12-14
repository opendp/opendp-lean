module

public import OpenDP.Samplers.PermuteAndFlip
public import OpenDP.AdaptiveRenyi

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
      map (List.cons xs[i.val])
        (if k = 0 then pure [] else peel draw k n (removeCandidate xs i))

/-- Skip candidate removal after the final draw. The original recursion
    equation still holds, so the law proofs need not distinguish that case. -/
private theorem peel_succ
    (draw : (n : Nat) → Vector A (n+1) → Sampler (Fin (n+1)))
    (k n : Nat) (xs : Vector A (n+1)) :
    peel draw (k+1) (n+1) xs =
      (draw n xs).bind (fun i =>
        map (List.cons xs[i.val]) (peel draw k n (removeCandidate xs i))) := by
  cases k <;> rfl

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
      rw [peel_succ]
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
      simp only [peel_succ,law_bind]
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

/-- Compose conditional concentrated privacy bounds along the public
    sequence of selected positions, using the existing bind theorem. -/
theorem peel_zCDP
    (p q : (n : Nat) → Vector A (n+1) → Sampler (Fin (n+1)))
    (hp : ∀ n xs, (p n xs).Normalized) (hq : ∀ n xs, (q n xs).Normalized)
    (rho : Rat) (hr : 0 ≤ rho)
    (h : ∀ n xs, ZCDP.Holds rho (p n xs).law (q n xs).law)
    (k n : Nat) (xs : Vector A n) (hk : k ≤ n) :
    ZCDP.Holds ((k : Rat)*rho) (peel p k n xs).law (peel q k n xs).law := by
  classical
  induction k generalizing n with
  | zero =>
    refine ⟨by simp,fun z => ⟨(Law.point_ne_top _ (peel_normalized p hp 0 n xs) z),
      (Law.point_ne_top _ (peel_normalized q hq 0 n xs) z)⟩,?_⟩
    intro a ha
    simp only [peel, Nat.cast_zero, zero_mul]
    rw [tsum_eq_single ([] : List A)]
    · simp [law_pure]
    · intro z hz
      simp [law_pure,hz,ENNReal.zero_rpow_of_pos (by linarith : 0 < a)]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hn : k ≤ n := Nat.le_of_succ_le_succ hk
      refine ⟨by positivity,fun z => ⟨(Law.point_ne_top _ (peel_normalized p hp _ _ xs) z),
        (Law.point_ne_top _ (peel_normalized q hq _ _ xs) z)⟩,?_⟩
      intro a ha
      let f (i : Fin (n+1)) := map (List.cons xs[i.val]) (peel p k n (removeCandidate xs i))
      let g (i : Fin (n+1)) := map (List.cons xs[i.val]) (peel q k n (removeCandidate xs i))
      have hf (i : Fin (n+1)) : (f i).Normalized :=
        map_normalized _ _ (peel_normalized p hp _ _ _)
      have hg (i : Fin (n+1)) : (g i).Normalized :=
        map_normalized _ _ (peel_normalized q hq _ _ _)
      have hc (i : Fin (n+1)) :
          (∑' z, (f i).law z^a*(g i).law z^(1-a)) ≤
            ENNReal.ofReal (Real.exp ((((k : Rat)*rho : Rat) : ℝ)*a*(a-1))) := by
        dsimp only [f,g]
        rw [map_law_push,map_law_push]
        exact (renyiMoment_push _ _ (peel_normalized p hp _ _ _)
          (peel_normalized q hq _ _ _) _ a ha).trans
          ((ih n (removeCandidate xs i) hn).2.2 a ha)
      have hb := renyiMoment_bind_le (p n xs).law (q n xs).law
        (fun i => (f i).law) (fun i => (g i).law) (hp n xs) (hq n xs) hf hg
        a ha _ _ ((h n xs).2.2 a ha) hc
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add] at hb
      simp only [peel_succ,law_bind]
      change (∑' z, (Law.bind (p n xs).law fun i => (f i).law) z^a *
        (Law.bind (q n xs).law fun i => (g i).law) z^(1-a)) ≤ _
      have he : (rho : ℝ)*a*(a-1) + (((k : Rat)*rho : Rat) : ℝ)*a*(a-1) =
          ((((k+1 : Nat) : Rat)*rho : Rat) : ℝ)*a*(a-1) := by
        push_cast
        ring
      rw [he] at hb
      exact hb

end OpenDP.Compact.Sampler
