module

public import OpenDP.Measures
public meta import Mathlib.Probability.Moments.SubGaussian
public meta import Mathlib.Probability.ProbabilityMassFunction.Integrals
public meta import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

open scoped ENNReal BigOperators

namespace OpenDP

open MeasureTheory ProbabilityTheory

set_option warningAsError true

/-- Bounded privacy loss implies zCDP with one eighth of its squared range.
    Apply Hoeffding under the first law at -1 (to bound the mean using
    normalization of the second law), then at alpha-1. -/
theorem boundedRange_moment (p q : Law (Fin n))
    (hp : p.IsProbability) (hq : q.IsProbability) (loss : Fin n → ℝ)
    (lo width : ℝ) (hw : 0 ≤ width)
    (hRange : ∀ i, lo ≤ loss i ∧ loss i ≤ lo+width)
    (hrel : ∀ i, (q i).toReal = (p i).toReal * Real.exp (-loss i))
    (alpha : ℝ) (ha : 1 < alpha) :
    (∑' i, p i ^ alpha * q i ^ (1-alpha)) ≤
      ENNReal.ofReal (Real.exp (width^2/8*alpha*(alpha-1))) := by
  classical
  have hpSum : (∑ i, p i) = 1 := by simpa only [Law.IsProbability, tsum_fintype] using hp
  have hqSum : (∑ i, q i) = 1 := by simpa only [Law.IsProbability, tsum_fintype] using hq
  let pmf := PMF.ofFintype p hpSum
  let m : ℝ := ∫ i, loss i ∂pmf.toMeasure
  let F (t : ℝ) : ℝ := ∑ i, (p i).toReal * Real.exp (t*loss i)
  have hw' : 0 ≤ (width : ℝ) := hw
  have hWidth : (((‖lo+(width : ℝ)-lo‖₊ / 2)^2 : NNReal) : ℝ) =
      (width : ℝ)^2/4 := by
    rw [add_sub_cancel_left]
    push_cast
    rw [Real.norm_eq_abs, abs_of_nonneg hw']
    ring
  have hHoeffding := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
    (μ := pmf.toMeasure) (X := loss) (a := lo) (b := lo+(width : ℝ))
    (measurable_of_finite loss).aemeasurable (ae_of_all _ hRange)
  have hmgf (t : ℝ) :
      (∑ i, (p i).toReal * Real.exp (t*(loss i-m))) ≤
        Real.exp ((width : ℝ)^2*t^2/8) := by
    have h := hHoeffding.mgf_le t
    rw [ProbabilityTheory.mgf, PMF.integral_eq_sum, hWidth] at h
    change (∑ i, (p i).toReal * Real.exp (t*(loss i-m))) ≤ _ at h
    rw [show (width : ℝ)^2/4*t^2/2 = (width : ℝ)^2*t^2/8 by ring] at h
    exact h
  have hcenter (t : ℝ) :
      (∑ i, (p i).toReal * Real.exp (t*(loss i-m))) =
        Real.exp (-t*m)*F t := by
    unfold F
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show t*(loss i-m) = -t*m+t*loss i by ring, Real.exp_add]
    ring
  have hFneg : F (-1) = 1 := by
    unfold F
    simp only [neg_one_mul, ← hrel]
    rw [← ENNReal.toReal_sum (fun i _ => q.point_ne_top hq i), hqSum, ENNReal.toReal_one]
  have hmean : m ≤ (width : ℝ)^2/8 := by
    have h := hmgf (-1)
    rw [hcenter, hFneg, mul_one] at h
    have hh := Real.exp_le_exp.mp h
    norm_num at hh
    linarith
  have hFbound (t : ℝ) (ht : 0 ≤ t) :
      F t ≤ Real.exp ((width : ℝ)^2*t*(t+1)/8) := by
    have h := hmgf t
    rw [hcenter] at h
    have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (t*m)).le
    rw [← mul_assoc, ← Real.exp_add, show t*m + -t*m = 0 by ring,
      Real.exp_zero, one_mul, ← Real.exp_add] at hh
    apply hh.trans
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hmean ht]
  have hterm (i : Fin n) :
      p i^alpha*q i^(1-alpha) =
        ENNReal.ofReal ((p i).toReal * Real.exp ((alpha-1)*loss i)) := by
    have hpf := p.point_ne_top hp i
    have hqf := q.point_ne_top hq i
    by_cases hp0 : p i = 0
    · have hq0 : q i = 0 := by
        have h := hrel i
        rw [hp0,ENNReal.toReal_zero,zero_mul,ENNReal.toReal_eq_zero_iff] at h
        exact h.resolve_right hqf
      simp [hp0,hq0,ENNReal.zero_rpow_of_pos (by linarith : 0 < alpha)]
    have hpr := ENNReal.toReal_pos hp0 hpf
    have hqr : 0 < (q i).toReal := by rw [hrel i]; positivity
    calc
      _ = ENNReal.ofReal ((p i).toReal^alpha * (q i).toReal^(1-alpha)) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (p i).toReal^alpha),
          ← ENNReal.ofReal_rpow_of_pos hpr, ← ENNReal.ofReal_rpow_of_pos hqr,
          ENNReal.ofReal_toReal hpf, ENNReal.ofReal_toReal hqf]
      _ = _ := by
        congr 1
        rw [hrel i, Real.mul_rpow hpr.le (Real.exp_nonneg _), ← mul_assoc,
          ← Real.rpow_add hpr, show alpha+(1-alpha)=1 by ring, Real.rpow_one,
          Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        congr 2
        ring
  rw [tsum_fintype]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change F (alpha-1) ≤ _
  calc
    _ ≤ Real.exp ((width : ℝ)^2*(alpha-1)*(alpha-1+1)/8) :=
      hFbound _ (by linarith)
    _ = _ := by congr 1; ring

theorem boundedRange_zCDP (p q : Law (Fin n))
    (hp : p.IsProbability) (hq : q.IsProbability) (loss : Fin n → ℝ)
    (lo : ℝ) (width : Rat) (hw : 0 ≤ width)
    (hRange : ∀ i, lo ≤ loss i ∧ loss i ≤ lo+(width : ℝ))
    (hrel : ∀ i, (q i).toReal = (p i).toReal * Real.exp (-loss i)) :
    ZCDP.Holds (width^2/8) p q := by
  refine ⟨by positivity, fun i => ⟨p.point_ne_top hp i,q.point_ne_top hq i⟩, ?_⟩
  intro alpha ha
  refine (boundedRange_moment p q hp hq loss lo width (by exact_mod_cast hw) hRange hrel alpha ha).trans ?_
  push_cast
  exact le_rfl

end OpenDP
