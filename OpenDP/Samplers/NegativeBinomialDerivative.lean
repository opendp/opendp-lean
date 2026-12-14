module

public import OpenDP.Samplers.NegativeBinomialMean

@[expose] public section

namespace OpenDP.Compact.Sampler

set_option warningAsError true

/-- The derivative series of the count PGF, divided by its value at one.
    The normalization constant of the rejection sampler cancels.
    This identity covers every supported shape, including eta=0. -/
theorem negativeBinomialExp_derivative (num rateDen shift shapeDen : Nat)
    (hr : 0 < rateDen) (hn : 0 < num) (hs : 0 < shapeDen)
    (hle : shift ≤ 2*shapeDen) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) :
    let p := negativeBinomialExp num rateDen shift shapeDen hr hn hs
    let q := Real.exp (-(num : ℝ)/(rateDen : ℝ))
    let shape := (shift : ℝ)/(shapeDen : ℝ)
    HasSum (fun n : Nat => (n+1 : ℝ)*(p.law (n+1)).toReal*t^n)
      ((∑' n : Nat, (n+1 : ℝ)*(p.law (n+1)).toReal) *
        ((1-q)^shape / (1-q*t)^shape)) := by
  dsimp only
  let p := negativeBinomialExp num rateDen shift shapeDen hr hn hs
  let q := Real.exp (-(num : ℝ)/(rateDen : ℝ))
  let shape := (shift : ℝ)/(shapeDen : ℝ)
  change HasSum (fun n : Nat => (n+1 : ℝ)*(p.law (n+1)).toReal*t^n)
      ((∑' n : Nat, (n+1 : ℝ)*(p.law (n+1)).toReal) *
        ((1-q)^shape / (1-q*t)^shape))
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    dsimp [q]
    rw [← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hn)) (by exact_mod_cast hr)
  have hqt : 0 ≤ q*t := mul_nonneg hq.le ht.1
  have hqt1 : q*t < 1 := (mul_le_of_le_one_right hq.le ht.2).trans_lt hq1
  have habs : |q| < 1 := by rwa [abs_of_pos hq]
  have habst : |q*t| < 1 := by rwa [abs_of_nonneg hqt]
  obtain ⟨c,hc⟩ := negativeBinomialExp_proportional num rateDen shift shapeDen hr hn hs hle
  change ∀ n : Nat, (p.law (n+1)).toReal =
      c*((negativeBinomialWeight shift shapeDen n).toReal*q^n) at hc
  have hseries : HasSum (fun n : Nat => (n+1 : ℝ)*(p.law (n+1)).toReal*t^n)
      (c/(1-q*t)^shape) := by
    have h := (negativeBinomial_firstMoment_hasSum shift shapeDen hs (q*t) habst).mul_left c
    change HasSum (fun n : Nat => c*((n+1 : ℝ)*
      (negativeBinomialWeight shift shapeDen n).toReal*(q*t)^n))
        (c*(1/(1-q*t)^shape)) at h
    convert h using 1
    · funext n
      rw [hc,mul_pow]
      ring
    · ring
  have hmean : HasSum (fun n : Nat => (n+1 : ℝ)*(p.law (n+1)).toReal)
      (c/(1-q)^shape) := by
    have h := (negativeBinomial_firstMoment_hasSum shift shapeDen hs q habs).mul_left c
    change HasSum (fun n : Nat => c*((n+1 : ℝ)*
      (negativeBinomialWeight shift shapeDen n).toReal*q^n)) (c*(1/(1-q)^shape)) at h
    convert h using 1
    · funext n
      rw [hc]
      ring
    · ring
  rw [hmean.tsum_eq]
  have hpow : (1-q)^shape ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos (sub_pos.mpr hq1) _)
  have hpowt : (1-q*t)^shape ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos (sub_pos.mpr hqt1) _)
  convert hseries using 1
  field_simp

end OpenDP.Compact.Sampler
