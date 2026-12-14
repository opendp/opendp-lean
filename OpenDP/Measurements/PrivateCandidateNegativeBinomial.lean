module

public import OpenDP.Measurements.PrivateCandidatePure
public import OpenDP.Samplers.NegativeBinomialDerivative
public import OpenDP.Samplers.NegativeBinomialRate

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

/-- Pure privacy of selection with the executable negative-binomial count.
    The shape is represented as the positive rational shift/shapeDen. -/
theorem negativeBinomialMaximum_pure [LinearOrder S] (p q : Sampler A)
    (score : A → S) (hp : p.Normalized) (hq : q.Normalized)
    (num rateDen shift shapeDen : Nat)
    (hr : 0 < rateDen) (hn : 0 < num) (hs : 0 < shapeDen)
    (hle : shift ≤ 2*shapeDen)
    (ef er : ℝ) (hef : 0 ≤ ef) (her : 0 ≤ er)
    (hf : ∀ a, p.law a ≤ ENNReal.ofReal (Real.exp ef)*q.law a)
    (hb : ∀ a, q.law a ≤ ENNReal.ofReal (Real.exp er)*p.law a) :
    let count := Sampler.negativeBinomialExp num rateDen shift shapeDen hr hn hs
    ∀ z, (randomMaximum count p score).law z ≤
      ENNReal.ofReal (Real.exp (ef+((shift : ℝ)/(shapeDen : ℝ))*er)) *
        (randomMaximum count q score).law z := by
  dsimp only
  let count := Sampler.negativeBinomialExp num rateDen shift shapeDen hr hn hs
  let r := Real.exp (-(num : ℝ)/(rateDen : ℝ))
  let s := (shift : ℝ)/(shapeDen : ℝ)
  let m := ∑' n : Nat, (n+1 : ℝ)*(count.law (n+1)).toReal
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    dsimp [r]
    rw [← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hn)) (by exact_mod_cast hr)
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hm : 0 ≤ m := tsum_nonneg fun _ => by positivity
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasSum (fun n : Nat => (n+1 : ℝ)*(count.law (n+1)).toReal*t^n)
        (m*((1-r)/(1-r*t))^s) := by
    have h := Sampler.negativeBinomialExp_derivative num rateDen shift shapeDen
      hr hn hs hle t ht
    change HasSum (fun n : Nat => (n+1 : ℝ)*(count.law (n+1)).toReal*t^n)
      (m*((1-r)^s/(1-r*t)^s)) at h
    rw [Real.div_rpow (sub_nonneg.mpr hr1.le)
      (sub_nonneg.mpr ((mul_le_of_le_one_right hr0.le ht.2).trans hr1.le))]
    exact h
  have h := randomMaximum_pure count p q score hp hq r s m
    (Real.exp ef) (Real.exp er) ⟨hr0.le,hr1⟩ hs0 hm
    (by simpa using Real.exp_le_exp.mpr hef)
    (by simpa using Real.exp_le_exp.mpr her) hf hb hderiv
  rw [← Real.exp_mul,← Real.exp_add,mul_comm er s] at h
  exact h

end OpenDP
