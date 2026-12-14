module

public import OpenDP.Samplers.ContinuousLaw
public import OpenDP.Measures
public meta import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section

open scoped ENNReal
open MeasureTheory

namespace OpenDP.Compact.Sampler

open OpenDP.Numerics
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- Integrating over a rounding cell contracts its contribution to the
    Renyi moment. Zero-mass cells contribute zero, even at negative
    exponents. This lemma requires strictly positive finite densities,
    as supplied by Gaussian noise. -/
private theorem cellMoment (mu : Measure ℝ) (f g : ℝ → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g)
    (hg0 : ∀ z, g z ≠ 0) (hgt : ∀ z, g z ≠ ∞)
    (alpha : ℝ) (ha : 1 < alpha)
    (hQ : lintegral mu g ≠ ∞) :
    (lintegral mu f)^alpha * (lintegral mu g)^(1-alpha) ≤
      lintegral mu (fun z => (f z)^alpha*(g z)^(1-alpha)) := by
  let m (z : ℝ) := (f z)^alpha*(g z)^(1-alpha)
  let P := lintegral mu f
  let Q := lintegral mu g
  let M := lintegral mu m
  have hα : 0 < alpha := by linarith
  have hβ : 0 ≤ 1-1/alpha := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ hα).2 (by linarith)
  have hm : Measurable m := (hf.pow_const _).mul (hg.pow_const _)
  have he (z : ℝ) : (m z)^(1/alpha)*(g z)^(1-1/alpha) = f z := by
    dsimp [m]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul,mul_assoc,← ENNReal.rpow_add _ _ (hg0 z) (hgt z)]
    have h1 : alpha*(1/alpha) = 1 := by field_simp
    have h2 : (1-alpha)*(1/alpha)+(1-1/alpha) = 0 := by field_simp; ring
    rw [h1,h2,ENNReal.rpow_one,ENNReal.rpow_zero,mul_one]
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := mu) hm.aemeasurable hg.aemeasurable
    (show 0 ≤ 1/alpha by positivity) hβ (by ring : 1/alpha+(1-1/alpha) = 1)
  simp_rw [he] at h
  change P ≤ M^(1/alpha)*Q^(1-1/alpha) at h
  have hp := (ENNReal.rpow_le_rpow_iff hα).2 h
  rw [ENNReal.mul_rpow_of_nonneg _ _ hα.le,← ENNReal.rpow_mul,← ENNReal.rpow_mul,
    show (1/alpha)*alpha = 1 by field_simp,
    show (1-1/alpha)*alpha = alpha-1 by field_simp,
    ENNReal.rpow_one] at hp
  change P^alpha*Q^(1-alpha) ≤ M
  by_cases hQ0 : Q = 0
  · rw [hQ0,ENNReal.zero_rpow_of_pos (show 0 < alpha-1 by linarith),mul_zero] at hp
    rw [le_antisymm hp bot_le,zero_mul]
    exact bot_le
  · calc
      _ ≤ (M*Q^(alpha-1))*Q^(1-alpha) := mul_le_mul' hp le_rfl
      _ = M := by
        rw [mul_assoc,← ENNReal.rpow_add _ _ hQ0 hQ,
          show alpha-1+(1-alpha) = 0 by ring,ENNReal.rpow_zero,mul_one]

/-- Completing the square does not require the Gaussian normalizer. -/
private theorem continuousMoment (z d alpha : ℝ) :
    (noiseWeight true z)^alpha*(noiseWeight true (z+d))^(1-alpha) =
      ENNReal.ofReal (Real.exp (d^2/2*alpha*(alpha-1))) *
        noiseWeight true (z+(1-alpha)*d) := by
  change (ENNReal.ofReal (Real.exp (-z^2/2-1/2)))^alpha *
      (ENNReal.ofReal (Real.exp (-(z+d)^2/2-1/2)))^(1-alpha) = _
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ← Real.exp_mul,← Real.exp_mul,← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← Real.exp_add]
  change ENNReal.ofReal (Real.exp _) =
    ENNReal.ofReal (Real.exp (d^2/2*alpha*(alpha-1))) *
      ENNReal.ofReal (Real.exp (-(z+(1-alpha)*d)^2/2-1/2))
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  congr 2
  ring

/-- The support of canonical rounded encodings partitions the latent
    real up to (at most) unused values. We only need disjointness. -/
theorem continuousGaussian_zCDP (fmt : ReleaseFormat) (x y scale : Rat) (hs : scale ≠ 0) :
    ZCDP.Holds ((x-y)^2/(2*scale^2))
      (continuousRelease fmt true x scale).law (continuousRelease fmt true y scale).law := by
  classical
  let _ : Countable (Model fmt.val) := Function.Injective.countable (Function.LeftInverse.injective Model.ofNatBits_toNatBits)
  let d : ℝ := ((x : ℝ)-(y : ℝ))/(scale : ℝ)
  let C := noiseConstant true
  let mu : Measure ℝ := C • volume
  let f := noiseWeight true
  let g (z : ℝ) := noiseWeight true (z+d)
  let h (z : ℝ) := releaseReal fmt ((x : ℝ)+(scale : ℝ)*z)
  let cell (r : (Model fmt.val)) : Set ℝ :=
    if r ∈ Set.range (roundRelease fmt) then h ⁻¹' {Model.toReal r} else ∅
  have hf : Measurable f := noiseWeight_measurable true
  have hg : Measurable g := (noiseWeight_measurable true).comp (by fun_prop)
  have hh : Measurable h := (releaseReal_mono fmt).measurable.comp (by fun_prop)
  have hcell (r : (Model fmt.val)) : MeasurableSet (cell r) := by
    unfold cell
    split
    · exact hh (measurableSet_singleton _)
    · exact MeasurableSet.empty
  have cell_eq (r : (Model fmt.val)) (hr : r ∈ Set.range (roundRelease fmt)) :
      cell r = h ⁻¹' {Model.toReal r} := ite_eq_left hr
  have cell_empty (r : (Model fmt.val)) (hr : r ∉ Set.range (roundRelease fmt)) :
      cell r = ∅ := ite_eq_right hr
  have hdis : Pairwise (fun r s : (Model fmt.val) => Disjoint (cell r) (cell s)) := by
    intro r s hrs
    apply Set.disjoint_left.mpr
    intro z hr hz
    by_cases h1 : r ∈ Set.range (roundRelease fmt)
    · by_cases h2 : s ∈ Set.range (roundRelease fmt)
      · rw [cell_eq r h1] at hr
        rw [cell_eq s h2] at hz
        have er : h z = Model.toReal r := hr
        have es : h z = Model.toReal s := hz
        exact hrs (release_range_injOn fmt h1 h2 (er.symm.trans es))
      · rw [cell_empty s h2] at hz
        exact hz
    · rw [cell_empty r h1] at hr
      exact hr
  have cell_mass (a : Rat) (weight : ℝ → ℝ≥0∞)
      (he : ∀ obs : ℝ → ℝ≥0∞, Measurable obs →
        (∑' b : (Model fmt.val), (continuousRelease fmt true a scale).law b * obs (Model.toReal b)) =
          C * lintegral volume (fun z => weight z * obs (h z)))
      (r : (Model fmt.val)) :
      (continuousRelease fmt true a scale).law r = lintegral (mu.restrict (cell r)) weight := by
    by_cases hr : r ∈ Set.range (roundRelease fmt)
    · let obs : ℝ → ℝ≥0∞ := Set.indicator {Model.toReal r} (fun _ => 1)
      have ho : Measurable obs := measurable_const.indicator (measurableSet_singleton _)
      have hsum : (∑' b : (Model fmt.val), (continuousRelease fmt true a scale).law b * obs (Model.toReal b)) =
          (continuousRelease fmt true a scale).law r := by
        rw [tsum_eq_single r]
        · simp [obs]
        · intro b hb
          by_cases hbr : b ∈ Set.range (roundRelease fmt)
          · have hn : Model.toReal b ≠ Model.toReal r :=
              fun he => hb (release_range_injOn fmt hbr hr he)
            simp [obs,hn]
          · rw [continuousRelease_outside fmt true a scale b hbr,zero_mul]
      have hi := he obs ho
      rw [hsum] at hi
      rw [hi,show mu = C • volume from rfl,Measure.restrict_smul,lintegral_smul_measure]
      rw [← lintegral_indicator (hcell r)]
      congr 1
      apply lintegral_congr
      intro z
      rw [cell_eq r hr]
      by_cases hz : h z = Model.toReal r <;> simp [obs,hz]
    · rw [continuousRelease_outside fmt true a scale r hr,cell_empty r hr]
      simp
  have hp (r : (Model fmt.val)) :
      (continuousRelease fmt true x scale).law r = lintegral (mu.restrict (cell r)) f :=
    cell_mass x f (continuousRelease_integral fmt true x scale hs) r
  have hq (r : (Model fmt.val)) :
      (continuousRelease fmt true y scale).law r = lintegral (mu.restrict (cell r)) g :=
    cell_mass y g (continuousRelease_shift fmt true x y scale hs) r
  have hft (r : (Model fmt.val)) : (continuousRelease fmt true x scale).law r ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one _ _)
  have hgt (r : (Model fmt.val)) : (continuousRelease fmt true y scale).law r ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one _ _)
  refine ⟨by positivity,fun r => ⟨hft r,hgt r⟩,?_⟩
  intro alpha ha
  let E := ENNReal.ofReal (Real.exp (d^2/2*alpha*(alpha-1)))
  let m (z : ℝ) := (f z)^alpha*(g z)^(1-alpha)
  have hm : Measurable m := (hf.pow_const _).mul (hg.pow_const _)
  have hglobal : lintegral mu m = E := by
    have he (z : ℝ) : m z = E*f (z+(1-alpha)*d) := continuousMoment z d alpha
    rw [show mu = C • volume from rfl,lintegral_smul_measure]
    change C * lintegral volume m = E
    rw [show m = (fun z => E*f (z+(1-alpha)*d)) from funext he]
    have ht : Measurable (fun z : ℝ => f (z+(1-alpha)*d)) := hf.comp (by fun_prop)
    rw [lintegral_const_mul E ht,
      (measurePreserving_add_right volume ((1-alpha)*d)).lintegral_comp hf]
    change C*(E*lintegral volume f) = E
    rw [← mul_assoc,mul_comm C E,mul_assoc]
    change E*(noiseConstant true*lintegral volume (noiseWeight true)) = E
    rw [noiseWeight_normalized,mul_one]
  calc
    _ ≤ ∑' r : (Model fmt.val), lintegral (mu.restrict (cell r)) m := by
      apply tsum_le_tsum
      intro r
      change (continuousRelease fmt true x scale).law r ^ alpha *
        (continuousRelease fmt true y scale).law r ^ (1-alpha) ≤ lintegral (mu.restrict (cell r)) m
      rw [hp r,hq r]
      have hg0 (z : ℝ) : g z ≠ 0 := by
        change ENNReal.ofReal (Real.exp _) ≠ 0
        exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
      have hgt' (z : ℝ) : g z ≠ ∞ := by
        change ENNReal.ofReal (Real.exp _) ≠ ∞
        exact ENNReal.ofReal_ne_top
      have hQ : lintegral (mu.restrict (cell r)) g ≠ ∞ := by
        rw [← hq r]
        exact hgt r
      exact cellMoment _ f g hf hg hg0 hgt' alpha ha hQ
    _ = lintegral (mu.restrict (⋃ r, cell r)) m :=
      (lintegral_iUnion hcell hdis m).symm
    _ ≤ lintegral mu m := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      rw [hglobal]
      dsimp [E,d]
      push_cast
      congr 3
      ring

end OpenDP.Compact.Sampler
