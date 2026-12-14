module

public import OpenDP.Samplers.CKS20

@[expose] public section

open scoped ENNReal BigOperators

namespace OpenDP.Compact.Sampler

set_option warningAsError true

/-- Remove the sampled position by moving the last candidate into its
    slot. The order of the remaining candidates is immaterial. -/
def removeCandidate (xs : Vector A (k+1)) (j : Fin (k+1)) : Vector A k :=
  (xs.swap j.val k j.isLt (Nat.lt_succ_self k)).pop

theorem mem_removeCandidate (xs : Vector A (k+1)) (j : Fin (k+1)) (a : A)
    (ha : a ∈ xs) (hne : a ≠ xs[j.val]'j.isLt) :
    a ∈ removeCandidate xs j := by
  obtain ⟨i,hi,he⟩ := Vector.mem_iff_getElem.mp ha
  have hij : i ≠ j.val := by
    intro h
    subst i
    exact hne he.symm
  by_cases hik : i = k
  · subst i
    have hj : j.val < k := by omega
    apply Vector.mem_iff_getElem.mpr
    refine ⟨j.val,hj,?_⟩
    unfold removeCandidate
    rw [Vector.getElem_pop',Vector.getElem_swap_left]
    exact he
  · have hik' : i < k := by omega
    apply Vector.mem_iff_getElem.mpr
    refine ⟨i,hik',?_⟩
    unfold removeCandidate
    rw [Vector.getElem_pop',Vector.getElem_swap_of_ne hij hik]
    exact he

/-- Lazy Fisher–Yates: draw one uniformly random remaining candidate,
    accept its exponential coin, or remove it and continue. The option
    distinguishes exhausting an arbitrary coin table from a successful
    release. An actual permute-and-flip table has a zero gap. -/
def permuteAndFlipAux (num den : A → Nat) (hd : ∀ a, 0 < den a) :
    (k : Nat) → Vector A k → Sampler (Option A)
  | 0, _ => pure none
  | k+1, xs =>
    (uniformBelow (k+1) (Nat.succ_pos k)).bind fun j =>
      let a := xs[j.val]'j.isLt
      (expCoin (num a) (den a) (hd a)).bind fun accepted =>
        if accepted then pure (some a)
        else permuteAndFlipAux num den hd k (removeCandidate xs j)

theorem permuteAndFlipAux_normalized (num den : A → Nat) (hd : ∀ a, 0 < den a)
    (k : Nat) (xs : Vector A k) :
    (permuteAndFlipAux num den hd k xs).Normalized := by
  induction k with
  | zero => exact pure_normalized _
  | succ k ih =>
    unfold permuteAndFlipAux
    apply normalized_bind _ _ (uniformBelow_normalized _ _)
    intro j
    apply normalized_bind _ _ (expCoin_normalized _ _ _)
    intro b
    cases b
    · exact ih _
    · exact pure_normalized _

/-- One-step law of lazy permutation. No full permutation is constructed,
    and the recursion samples each rejected candidate at most once. -/
theorem permuteAndFlipAux_step [DecidableEq A]
    (num den : A → Nat) (hd : ∀ a, 0 < den a)
    (k : Nat) (xs : Vector A (k+1)) (z : Option A) :
    (permuteAndFlipAux num den hd (k+1) xs).law z =
      ∑' j : Fin (k+1),
        ((k+1 : Nat) : ℝ≥0∞)⁻¹ *
          ((expCoin (num xs[j.val]) (den xs[j.val]) (hd xs[j.val])).law true *
              (if z = some xs[j.val] then 1 else 0) +
            (expCoin (num xs[j.val]) (den xs[j.val]) (hd xs[j.val])).law false *
              (permuteAndFlipAux num den hd k (removeCandidate xs j)).law z) := by
  rw [permuteAndFlipAux, law_bind]
  apply tsum_congr
  intro j
  rw [uniformBelow_law, law_bind, tsum_fintype, Fintype.sum_bool]
  by_cases h : z = some xs[j.val]
  · simp [law_pure, h]
  · simp [law_pure, h]

private theorem expCoin_zero_false (num den : Nat) (hd : 0 < den) (h : num = 0) :
    (expCoin num den hd).law false = 0 := by
  have hn := expCoin_normalized num den hd
  change (∑' b, (expCoin num den hd).law b) = 1 at hn
  subst num
  rw [tsum_fintype,Fintype.sum_bool, expCoin_true] at hn
  simp only [Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, ENNReal.ofReal_one] at hn
  have hf := ne_top_of_le_ne_top (by simp) (law_le_one (expCoin 0 den hd) false)
  have he := congrArg ENNReal.toReal hn
  rw [ENNReal.toReal_add (by simp) hf, ENNReal.toReal_one] at he
  have hr : ((expCoin 0 den hd).law false).toReal = 0 := by linarith
  rw [← ENNReal.ofReal_toReal hf,hr,ENNReal.ofReal_zero]

/-- If any candidate accepts surely, exhausting the candidate set has
    probability zero. This is the invariant required by score-based
    permute-and-flip, where at least one gap is zero. -/
theorem permuteAndFlipAux_none [DecidableEq A]
    (num den : A → Nat) (hd : ∀ a, 0 < den a)
    (k : Nat) (xs : Vector A k) (a : A) (ha : a ∈ xs)
    (hz : num a = 0) : (permuteAndFlipAux num den hd k xs).law none = 0 := by
  induction k with
  | zero =>
    obtain ⟨i,hi,_⟩ := Vector.mem_iff_getElem.mp ha
    omega
  | succ k ih =>
    rw [permuteAndFlipAux_step]
    trans ∑' _ : Fin (k+1), (0 : ℝ≥0∞)
    · apply tsum_congr
      intro j
      simp only [show (none : Option A) ≠ some xs[j.val] by simp, ite_false, mul_zero, zero_add]
      by_cases h : a = xs[j.val]'j.isLt
      · have hh := expCoin_zero_false _ _ (hd xs[j.val]) (h ▸ hz)
        rw [hh,zero_mul,mul_zero]
      · rw [ih (removeCandidate xs j) (mem_removeCandidate xs j a ha h),mul_zero,mul_zero]
    · simp

def permuteAndFlip (n : Nat) (num den : Fin n → Nat) (hd : ∀ i, 0 < den i) :
    Sampler (Option (Fin n)) :=
  permuteAndFlipAux num den hd n (Vector.ofFn id)

end OpenDP.Compact.Sampler
