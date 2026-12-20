module

public import OpenDP.Measurements.PrivateCandidateMaximumRenyi

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

/-- Account for the exact rational-rate count sampler. The public mean
    bound is the same certificate used to admit the count distribution. -/
theorem negativeBinomialAtRateMaximum_renyi {A : Type} [LinearOrder S] (p q : Law A)
    (score : A → S) (hp : p.IsProbability) (hq : q.IsProbability)
    (mean rate eta : Rat) (hr : 0 < rate) (he : -1 < eta ∧ eta ≤ 1)
    (hm : Sampler.certifyNegativeBinomialRate mean eta = some rate)
    (a b : ℝ) (ha : 1 < a) (hb : 1 < b) (F R : ℝ≥0∞) (hRf : R ≠ ∞)
    (hF : (∑' z,p z^a*q z^(1-a)) ≤ F)
    (hR : (∑' z,q z^b*p z^(1-b)) ≤ R) :
    let count := Sampler.negativeBinomialAtRate rate eta hr he
    (∑' z,(randomMaximumLaw count.law p score) z^a*
      (randomMaximumLaw count.law q score) z^(1-a)) ≤
      ENNReal.ofReal (mean : ℝ) *
        (ENNReal.ofReal (1-Real.exp (-(rate : ℝ))))⁻¹^(((eta : ℝ)+1)*(a-1)/b) *
        R^(((eta : ℝ)+1)*(a-1)/b)*F := by
  dsimp only
  let count := Sampler.negativeBinomialAtRate rate eta hr he
  let r := Real.exp (-(rate : ℝ))
  let s := (eta : ℝ)+1
  let m := Sampler.negativeBinomialMeanReal rate eta
  have hr' : 0 < (rate : ℝ) := by exact_mod_cast hr
  have hs' : -1 < (eta : ℝ) := by exact_mod_cast he.1
  have hr1 : r < 1 := by
    dsimp [r]
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hmean := Sampler.negativeBinomialAtRate_expected rate eta hr he
  have hm0 : 0 ≤ m := by
    change 0 ≤ Sampler.negativeBinomialMeanReal rate eta
    rw [← hmean.tsum_eq]
    exact tsum_nonneg fun _ => by positivity
  have hmean' := Sampler.negativeBinomialAtRate_certified mean eta rate hm hr he
  rw [hmean.tsum_eq] at hmean'
  have h := randomMaximum_renyi count p q score hp hq r s m
    ⟨Real.exp_nonneg _,hr1⟩ hs0 hm0 a b ha hb F R hRf
    (Sampler.negativeBinomialAtRate_zero rate eta hr he) hF hR
    (Sampler.negativeBinomialAtRate_derivative rate eta hr he)
  exact h.trans (mul_le_mul' (mul_le_mul' (mul_le_mul'
    (ENNReal.ofReal_le_ofReal hmean') le_rfl) le_rfl) le_rfl)

end OpenDP
