module

public import OpenDP.Measurements.GroupPrivacy
public import OpenDP.Measurements.AmplificationNumerics
public meta import Mathlib.Tactic.Ring

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

/-- A conservative geometric-sum bound, exact for one step and for unit
    likelihood ratios. This avoids a division by a near-zero expm1. -/
theorem groupEventBound_slack (c d : ℝ≥0∞) (hc : 1 ≤ c) (n : Nat) :
    groupEventBound c d n 0 ≤ (n : ℝ≥0∞)*c^(n-1)*d := by
  induction n with
  | zero => simp [groupEventBound]
  | succ n ih =>
    cases n with
    | zero => simp [groupEventBound]
    | succ k =>
      rw [groupEventBound]
      have hp : 1 ≤ c^(k+1) := one_le_pow₀ hc
      calc
        _ ≤ c*((↑(k+1) : ℝ≥0∞)*c^k*d)+d :=
          add_le_add (mul_le_mul' le_rfl ih) le_rfl
        _ = (↑(k+1) : ℝ≥0∞)*c^(k+1)*d+d := by
          rw [pow_succ]
          ac_rfl
        _ ≤ (↑(k+1) : ℝ≥0∞)*c^(k+1)*d+c^(k+1)*d :=
          add_le_add le_rfl (by simpa using mul_le_mul' hp (le_rfl : d ≤ d))
        _ = _ := by
          push_cast
          ring

/-- Cap at one. Evaluate the product directly for bounded exponents;
    otherwise shift into log space before taking the exponential. -/
def groupSlackUpper (e d : Rat) (n : Nat) : Rat :=
  if n = 0 ∨ d = 0 then 0
  else if n = 1 ∨ e = 0 then min 1 (n*d)
  else
    let x := (n-1 : Nat)*e
    let w := n*d
    if x ≤ 80 then min 1 (w*Numerics.shiftedExpUpper x)
    else
      let l := Numerics.logUpper w+x
      if 0 ≤ l then 1 else min 1 (Numerics.shiftedExpUpper l)

theorem groupSlackUpper_sound (e d : Rat) (n : Nat)
    (hd : 0 ≤ d) :
    min 1 (ENNReal.ofReal ((n : ℝ)*(d : ℝ)*Real.exp ((↑(n-1) : ℝ)*(e : ℝ)))) ≤
      slack (groupSlackUpper e d n) := by
  have hw : 0 ≤ (n : Rat)*d := mul_nonneg (by positivity) hd
  have hw' : 0 ≤ (n : ℝ)*(d : ℝ) := by positivity
  have hcap (x : Rat) :
      slack (min 1 x) = min 1 (ENNReal.ofReal (x : ℝ)) := by
    unfold slack
    rw [Rat.cast_min, Rat.cast_one]
    rcases le_total (x : ℝ) 1 with h | h
    · rw [min_eq_right h,min_eq_right (ENNReal.ofReal_le_one.mpr h)]
    · rw [min_eq_left h,ENNReal.ofReal_one,min_eq_left (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal h)]
  by_cases hn : n = 0 ∨ d = 0
  · unfold groupSlackUpper
    rw [ite_eq_left hn]
    rcases hn with h | h <;> simp [h,slack]
  unfold groupSlackUpper
  rw [ite_eq_right hn]
  split
  next h =>
    rw [hcap]
    rcases h with h | h
    · subst n
      simp
    · subst e
      push_cast
      simp
  dsimp only
  split
  next _ =>
    rw [hcap]
    apply min_le_min le_rfl
    apply ENNReal.ofReal_le_ofReal
    push_cast
    exact mul_le_mul_of_nonneg_left (by simpa only [Rat.cast_mul,Rat.cast_natCast] using Numerics.shiftedExpUpper_sound ((↑(n-1) : Rat)*e)) hw'
  split
  next _ => simp [slack]
  next _ =>
    rw [hcap]
    apply min_le_min le_rfl
    apply ENNReal.ofReal_le_ofReal
    have hpos : 0 < (n : Rat)*d := by
      rcases lt_or_eq_of_le hw with h | h
      · exact h
      · exfalso
        have hz := mul_eq_zero.mp h.symm
        apply hn
        rcases hz with h | h
        · left
          exact_mod_cast h
        · exact Or.inr h
    have hlog := Numerics.logUpper_sound (n*d) hpos
    have hlog' : (n : ℝ)*(d : ℝ) ≤ Real.exp (Numerics.logUpper (n*d) : ℝ) := by
      push_cast at hlog
      exact hlog
    calc
      _ ≤ Real.exp (Numerics.logUpper (n*d) : ℝ) *
          Real.exp ((↑(n-1) : ℝ)*(e : ℝ)) :=
        mul_le_mul_of_nonneg_right hlog' (Real.exp_nonneg _)
      _ = Real.exp ((Numerics.logUpper (n*d)+(↑(n-1) : Rat)*e : Rat) : ℝ) := by
        push_cast
        rw [Real.exp_add]
      _ ≤ _ := Numerics.shiftedExpUpper_sound _

end OpenDP
