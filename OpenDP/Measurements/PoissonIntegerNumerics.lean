module

public import OpenDP.Measurements.PoissonIntegerRenyi
public meta import Mathlib.Tactic.Ring
public meta import Mathlib.Tactic.Linarith

@[expose] public section

open scoped ENNReal BigOperators

namespace OpenDP

set_option warningAsError true

def poissonZCDPLogMoment (rho : Rat) (j : Nat) : Rat :=
  rho*(j : Rat)*((j : Rat)-1)

theorem poissonZCDPLogMoment_nonneg (rho : Rat) (j : Nat) (hr : 0 ≤ rho) :
    0 ≤ poissonZCDPLogMoment rho j := by
  cases j with
  | zero => simp [poissonZCDPLogMoment]
  | succ j =>
    unfold poissonZCDPLogMoment
    push_cast
    exact mul_nonneg (mul_nonneg hr (by positivity)) (by linarith : 0 ≤ (j : Rat)+1-1)

theorem poissonBinomialWeight_sum (q : Rat) (n : Nat) :
    (∑ j ∈ Finset.range (n+1), poissonBinomialWeight q n j) = 1 := by
  calc
    _ = ∑ j ∈ Finset.range (n+1), q^j*(1-q)^(n-j)*(n.choose j : Rat) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold poissonBinomialWeight
      ring
    _ = (q+(1-q))^n := (add_pow q (1-q) n).symm
    _ = 1 := by rw [show q+(1-q)=1 by ring,one_pow]

/-- Avoid cancellation at low rates by summing only moment excesses.
    The exact zeroth and first moments add no excess. -/
def poissonZCDPExcess (q rho : Rat) (n : Nat) : Rat :=
  ∑ j ∈ Finset.range (n+1), poissonBinomialWeight q n j*
    (if j ≤ 1 then 0 else Numerics.shiftedExpUpper (poissonZCDPLogMoment rho j)-1)

private theorem poissonZCDPExcess_sound (q rho : Rat) (n : Nat)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hr : 0 ≤ rho) :
    0 ≤ poissonZCDPExcess q rho n ∧
      (∑ j ∈ Finset.range (n+1), (poissonBinomialWeight q n j : ℝ)*
        Real.exp (poissonZCDPLogMoment rho j : ℝ)) ≤ 1+(poissonZCDPExcess q rho n : ℝ) := by
  let v (j : Nat) := if j ≤ 1 then (0 : Rat)
    else Numerics.shiftedExpUpper (poissonZCDPLogMoment rho j)-1
  have hv (j : Nat) : Real.exp (poissonZCDPLogMoment rho j : ℝ)-1 ≤ (v j : ℝ) := by
    unfold v
    split
    next hj =>
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hj' with rfl | rfl <;> simp [poissonZCDPLogMoment]
    next _ =>
      push_cast
      exact sub_le_sub_right (Numerics.shiftedExpUpper_sound _) _
  have hv0 (j : Nat) : 0 ≤ v j := by
    have he : 1 ≤ Real.exp (poissonZCDPLogMoment rho j : ℝ) := by
      simpa using Real.exp_le_exp.mpr (show 0 ≤ (poissonZCDPLogMoment rho j : ℝ) by
        exact_mod_cast poissonZCDPLogMoment_nonneg rho j hr)
    exact_mod_cast (sub_nonneg.mpr he).trans (hv j)
  have hw (j : Nat) : 0 ≤ (poissonBinomialWeight q n j : ℝ) := by
    exact_mod_cast poissonBinomialWeight_nonneg q n j hq hq1
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (poissonBinomialWeight_nonneg q n j hq hq1) (hv0 j)
  · have hsum : (∑ j ∈ Finset.range (n+1), (poissonBinomialWeight q n j : ℝ)) = 1 := by
      exact_mod_cast poissonBinomialWeight_sum q n
    calc
      _ ≤ ∑ j ∈ Finset.range (n+1), (poissonBinomialWeight q n j : ℝ)*(1+(v j : ℝ)) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (by linarith [hv j]) (hw j)
      _ = _ := by
        simp only [mul_add,mul_one,Finset.sum_add_distrib,hsum,poissonZCDPExcess]
        push_cast
        rfl

/-- Above the bounded direct-exponential regime, factor out the largest
    exponent. All executable exponentials then have nonpositive inputs. -/
def poissonZCDPScaledSum (q rho : Rat) (n : Nat) : Rat :=
  ∑ j ∈ Finset.range (n+1), poissonBinomialWeight q n j*
    Numerics.shiftedExpUpper (poissonZCDPLogMoment rho j-poissonZCDPLogMoment rho n)

private theorem poissonZCDPScaledSum_sound (q rho : Rat) (n : Nat)
    (hq : 0 ≤ q) (hq1 : q < 1) :
    0 < poissonZCDPScaledSum q rho n ∧
      (∑ j ∈ Finset.range (n+1), (poissonBinomialWeight q n j : ℝ)*
        Real.exp (poissonZCDPLogMoment rho j : ℝ)) ≤
        Real.exp (poissonZCDPLogMoment rho n : ℝ)*(poissonZCDPScaledSum q rho n : ℝ) := by
  let m := poissonZCDPLogMoment rho n
  let e (j : Nat) := Numerics.shiftedExpUpper (poissonZCDPLogMoment rho j-m)
  have he (j : Nat) : 0 < e j := by
    exact_mod_cast (Real.exp_pos _).trans_le (Numerics.shiftedExpUpper_sound (poissonZCDPLogMoment rho j-m))
  have hw (j : Nat) : 0 ≤ poissonBinomialWeight q n j :=
    poissonBinomialWeight_nonneg q n j hq hq1.le
  have hw0 : 0 < poissonBinomialWeight q n 0 := by
    unfold poissonBinomialWeight
    simp
    exact pow_pos (sub_pos.mpr hq1) _
  constructor
  · exact (mul_pos hw0 (he 0)).trans_le
      (Finset.single_le_sum (fun j _ => mul_nonneg (hw j) (he j).le) (by simp))
  · have hs :
        (∑ j ∈ Finset.range (n+1), (poissonBinomialWeight q n j : ℝ)*
          Real.exp ((poissonZCDPLogMoment rho j-m : Rat) : ℝ)) ≤
          (poissonZCDPScaledSum q rho n : ℝ) := by
      unfold poissonZCDPScaledSum
      push_cast
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (Numerics.shiftedExpUpper_sound _) (by exact_mod_cast hw j)
    calc
      _ = Real.exp (m : ℝ)*∑ j ∈ Finset.range (n+1), (poissonBinomialWeight q n j : ℝ)*
          Real.exp ((poissonZCDPLogMoment rho j-m : Rat) : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [← mul_assoc,mul_comm (Real.exp (m : ℝ)),mul_assoc,← Real.exp_add]
        push_cast
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (Real.exp_nonneg _)

def poissonZCDPForwardLogUpper (q rho : Rat) (n : Nat) : Rat :=
  if poissonZCDPLogMoment rho n ≤ 80 then
    let t := poissonZCDPExcess q rho n
    min t (Numerics.logUpper (1+t))
  else max 0 (poissonZCDPLogMoment rho n+Numerics.logUpper (poissonZCDPScaledSum q rho n))

theorem poissonZCDPForwardLogUpper_sound (q rho : Rat) (n : Nat)
    (hq : 0 ≤ q) (hq1 : q < 1) (hr : 0 ≤ rho) :
    0 ≤ poissonZCDPForwardLogUpper q rho n ∧
      (∑ j ∈ Finset.range (n+1), (poissonBinomialWeight q n j : ℝ)*
        Real.exp (poissonZCDPLogMoment rho j : ℝ)) ≤
        Real.exp (poissonZCDPForwardLogUpper q rho n : ℝ) := by
  unfold poissonZCDPForwardLogUpper
  split
  · let t := poissonZCDPExcess q rho n
    have h := poissonZCDPExcess_sound q rho n hq hq1.le hr
    have ht : 0 ≤ t := h.1
    have hl := Numerics.logUpper_sound (1+t) (by linarith : 0 < 1+t)
    have hlog : 0 ≤ Numerics.logUpper (1+t) := by
      have he : Real.exp 0 ≤ Real.exp (Numerics.logUpper (1+t) : ℝ) := by
        rw [Real.exp_zero]
        exact (by exact_mod_cast (show (1 : Rat) ≤ 1+t by linarith)).trans hl
      exact_mod_cast Real.exp_le_exp.mp he
    refine ⟨le_min ht hlog,?_⟩
    rw [Rat.cast_min,Real.exp_min]
    apply le_min
    · exact h.2.trans (by simpa only [add_comm] using Real.add_one_le_exp (t : ℝ))
    · exact h.2.trans (by simpa only [Rat.cast_add,Rat.cast_one] using hl)
  · have h := poissonZCDPScaledSum_sound q rho n hq hq1
    refine ⟨le_max_left _ _,h.2.trans ?_⟩
    apply (mul_le_mul_of_nonneg_left (Numerics.logUpper_sound _ h.1) (Real.exp_nonneg _)).trans
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    exact_mod_cast le_max_right 0 (poissonZCDPLogMoment rho n+
      Numerics.logUpper (poissonZCDPScaledSum q rho n))

end OpenDP
