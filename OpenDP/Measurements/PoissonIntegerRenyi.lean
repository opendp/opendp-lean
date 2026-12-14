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

/-- Algebraic remainder bound for a negative integer power.  If
    u = 1/(1+x), expanding the telescoping geometric sums twice
    bounds u^k-1+k*x by k^2*x^2*b^k, where b ≥ max(1,u). -/
private theorem inversePow_remainder (u x b : ℝ)
    (hu : 0 ≤ u) (hb : 1 ≤ b) (hub : u ≤ b)
    (h : u*(1+x)=1) (k : Nat) :
    u^k+(k : ℝ)*x ≤ 1+x^2*(k : ℝ)^2*b^k := by
  have hb0 : 0 ≤ b := by linarith
  have hpow (n : Nat) : u^n ≤ b^n := pow_le_pow_left₀ hu hub _
  have hmono (n : Nat) : b^n ≤ b^(n+1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (pow_nonneg hb0 _) hb
  have step (n : Nat) : u^(n+1)+x*u^(n+1)=u^n := by
    calc
      _ = u^n*(u*(1+x)) := by rw [pow_succ]; ring
      _ = _ := by rw [h,mul_one]
  have hs (n : Nat) : x*(1-u^n) ≤ x^2*(n : ℝ)*b^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = x*(1-u^n)+x^2*u^(n+1) := by
          nlinarith only [congrArg (fun z : ℝ => x*z) (step n)]
        _ ≤ x^2*(n : ℝ)*b^n+x^2*b^(n+1) :=
          add_le_add ih (mul_le_mul_of_nonneg_left (hpow _) (sq_nonneg _))
        _ ≤ x^2*(n : ℝ)*b^(n+1)+x^2*b^(n+1) :=
          add_le_add (mul_le_mul_of_nonneg_left (hmono n)
            (mul_nonneg (sq_nonneg _) (by positivity))) le_rfl
        _ = _ := by push_cast; ring
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = (u^k+(k : ℝ)*x)+x*(1-u^(k+1)) := by
        push_cast
        linarith only [step k]
      _ ≤ (1+x^2*(k : ℝ)^2*b^k)+x^2*((k+1 : Nat) : ℝ)*b^(k+1) :=
        add_le_add ih (hs (k+1))
      _ ≤ (1+x^2*(k : ℝ)^2*b^(k+1))+x^2*((k+1 : Nat) : ℝ)*b^(k+1) :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmono k)
          (mul_nonneg (sq_nonneg _) (sq_nonneg _)))) le_rfl
      _ = 1+(x^2*b^(k+1))*((k : ℝ)^2+((k+1 : Nat) : ℝ)) := by ring
      _ ≤ 1+(x^2*b^(k+1))*((k+1 : Nat) : ℝ)^2 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (by push_cast; nlinarith)
          (mul_nonneg (sq_nonneg _) (pow_nonneg hb0 _)))
      _ = _ := by ring

/-- Reverse order n=k+1: a quadratic bound in the likelihood-ratio
    difference, with the denominator bounded by (1-q)*p.  Add the
    linear terms to the two sides before summing nonnegative masses. -/
theorem poissonMomentInteger_reverse_point (q p r : ℝ) (k : Nat)
    (hq : 0 ≤ q) (hq1 : q < 1) (hp : 0 < p) (hr : 0 ≤ r) :
    let w := (1-q)*p+q*r
    let K := (k : ℝ)^2*q^2/(1-q)^k
    p^(k+1)/w^k+((k : ℝ)*q+2*K)*r ≤
      (1+(k : ℝ)*q+K)*p+K*(r^2/p) := by
  dsimp only
  let w := (1-q)*p+q*r
  let x := q*(r-p)/p
  let u := p/w
  let b := (1-q)⁻¹
  let K := (k : ℝ)^2*q^2/(1-q)^k
  have hq' : 0 < 1-q := sub_pos.mpr hq1
  have hw : 0 < w := add_pos_of_pos_of_nonneg (mul_pos hq' hp) (mul_nonneg hq hr)
  have hu : 0 ≤ u := div_nonneg hp.le hw.le
  have hb : 1 ≤ b := by
    change 1 ≤ (1-q)⁻¹
    rw [← one_div]
    exact (le_div_iff₀ hq').mpr (by linarith)
  have hub : u ≤ b := by
    change p/w ≤ (1-q)⁻¹
    rw [← one_div]
    apply (div_le_div_iff₀ hw hq').mpr
    dsimp [w]
    nlinarith [mul_nonneg hq hr]
  have hux : u*(1+x)=1 := by
    dsimp [u,x,w]
    field_simp [ne_of_gt hp,ne_of_gt (show 0 < (1-q)*p+q*r from hw)]
    ring
  have h := inversePow_remainder u x b hu hb hub hux k
  have he1 : p*u^k=p^(k+1)/w^k := by
    dsimp [u]
    rw [div_pow,pow_succ']
    ring
  have he2 : p*x=q*(r-p) := by
    dsimp [x]
    field_simp [ne_of_gt hp]
  have he3 : p*x^2*(k : ℝ)^2*b^k=K*(r-p)^2/p := by
    dsimp [x,b,K]
    rw [div_pow,inv_pow]
    field_simp [ne_of_gt hp,ne_of_gt hq']
    ring
  have hscaled := mul_le_mul_of_nonneg_left h hp.le
  have hleft : p*(u^k+(k : ℝ)*x)=p^(k+1)/w^k+(k : ℝ)*q*(r-p) := by
    calc
      _ = p*u^k+(k : ℝ)*(p*x) := by ring
      _ = _ := by rw [he1,he2]; ring
  have hright : p*(1+x^2*(k : ℝ)^2*b^k)=p+K*(r-p)^2/p := by
    calc
      _ = p+p*x^2*(k : ℝ)^2*b^k := by ring
      _ = _ := by rw [he3]
  rw [hleft,hright] at hscaled
  change p^(k+1)/w^k+((k : ℝ)*q+2*K)*r ≤
      (1+(k : ℝ)*q+K)*p+K*(r^2/p)
  calc
    _ = (p^(k+1)/w^k+(k : ℝ)*q*(r-p))+(k : ℝ)*q*p+2*K*r := by ring
    _ ≤ (p+K*(r-p)^2/p)+(k : ℝ)*q*p+2*K*r :=
      add_le_add (add_le_add hscaled le_rfl) le_rfl
    _ = _ := by field_simp [ne_of_gt hp]; ring

end OpenDP
