module

public import OpenDP.Measurements.PoissonRenyi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public meta import Mathlib.Tactic.Ring

@[expose] public section

open scoped ENNReal BigOperators

namespace OpenDP

set_option warningAsError true

/-- Public binomial weights for integer-order mixture moments. -/
def poissonBinomialWeight (q : Rat) (n j : Nat) : Rat :=
  (n.choose j : Rat)*q^j*(1-q)^(n-j)

theorem poissonBinomialWeight_nonneg (q : Rat) (n j : Nat)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ poissonBinomialWeight q n j := by
  unfold poissonBinomialWeight
  exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hq _))
    (pow_nonneg (sub_nonneg.mpr hq1) _)

private theorem poissonBinomialWeight_slack (q : Rat) (n j : Nat)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    slack (poissonBinomialWeight q n j) =
      (n.choose j : ℝ≥0∞)*(slack q)^j*(1-slack q)^(n-j) := by
  have hq' : 0 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1' : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
  unfold slack poissonBinomialWeight
  push_cast
  rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (pow_nonneg hq' _)),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow hq',
    ENNReal.ofReal_pow (sub_nonneg.mpr hq1'),
    ENNReal.ofReal_sub _ hq',ENNReal.ofReal_one]
  simp

/-- The forward Poisson moment admits the exact binomial expansion
    on positive denominator mass. At common zeros the inequality is
    immediate, without assigning a likelihood ratio at zero. -/
theorem poissonMomentInteger_forward (q : Rat) (n : Nat) (p r : Law B)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hn : 1 < n)
    (hp : p.IsProbability)
    (hfinite : (∑' y, r y^(2 : ℝ)*p y^(1-(2 : ℝ))) ≠ ∞) :
    (∑' y, (Law.mixture q p r) y^(n : ℝ)*p y^(1-(n : ℝ))) ≤
      ∑ j ∈ Finset.range (n+1), slack (poissonBinomialWeight q n j)*
        (∑' y, r y^(j : ℝ)*p y^(1-(j : ℝ))) := by
  classical
  have habs (y : B) (hy : p y = 0) : r y = 0 := by
    by_contra hz
    have htop : r y^(2 : ℝ)*p y^(1-(2 : ℝ)) = ∞ := by
      rw [hy,ENNReal.rpow_two,ENNReal.zero_rpow_of_neg (by norm_num : 1-(2 : ℝ) < 0)]
      simp [hz]
    exact hfinite (top_unique (htop ▸
      (le_tsum (fun y => r y^(2 : ℝ)*p y^(1-(2 : ℝ))) y)))
  let term (j : Nat) (y : B) :=
    slack (poissonBinomialWeight q n j)*(r y^(j : ℝ)*p y^(1-(j : ℝ)))
  have point (y : B) :
      (Law.mixture q p r) y^(n : ℝ)*p y^(1-(n : ℝ)) ≤
        ∑ j ∈ Finset.range (n+1), term j y := by
    by_cases hy : p y = 0
    · have hzero : Law.mixture q p r y = 0 := by simp [Law.mixture,hy,habs y hy]
      rw [hzero,ENNReal.zero_rpow_of_pos (by exact_mod_cast (by omega : 0 < n)),zero_mul]
      exact bot_le
    rw [ENNReal.rpow_natCast]
    unfold Law.mixture
    rw [add_comm,add_pow,Finset.sum_mul]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    unfold term
    rw [poissonBinomialWeight_slack q n j hq hq1,mul_pow,mul_pow,
      ← ENNReal.rpow_natCast (r y) j,← ENNReal.rpow_natCast (p y) (n-j)]
    calc
      _ = ((n.choose j : ℝ≥0∞)*(slack q)^j*(1-slack q)^(n-j))*
          (r y^(j : ℝ)*(p y^((n-j : Nat) : ℝ)*p y^(1-(n : ℝ)))) := by ac_rfl
      _ = _ := by
        rw [← ENNReal.rpow_add _ _ hy (p.point_ne_top hp y),
          show ((n-j : Nat) : ℝ)+(1-(n : ℝ))=1-(j : ℝ) by rw [Nat.cast_sub hjn]; ring]
  have commute (s : Finset Nat) :
      (∑' y, ∑ j ∈ s, term j y) = ∑ j ∈ s, ∑' y, term j y := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => simp only [Finset.sum_insert hj,tsum_add,ih]
  calc
    _ ≤ ∑' y, ∑ j ∈ Finset.range (n+1), term j y := tsum_le_tsum point
    _ = _ := by
      rw [commute]
      simp only [term,ENNReal.tsum_mul_left]

end OpenDP
