module

public import OpenDP.Measurements.FloatMapAlignment
public import FloatLib.Numerics.Enclosure.Rational.Sqrt
public meta import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public meta import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open scoped ENNReal
open FloatLib.Floats.Formats.BinaryInterchange

namespace OpenDP

open Compact (Sampler)
open Numerics

set_option warningAsError true

/-- Compare the canonical release to the threshold in the release format.
    The comparison is executable rational arithmetic. -/
def continuousThresholdKeep (fmt : ReleaseFormat) (threshold : Rat)
    (z : Model fmt.val) : Bool :=
  let t := (Model.toRat? (roundRelease fmt threshold)).getD 0
  let v := (Model.toRat? z).getD 0
  if threshold < 0 then decide (v < t) else decide (t < v)

def continuousThresholdAt (fmt : ReleaseFormat) (gaussian : Bool)
    (scale threshold x : Rat) : Sampler (Option (Model fmt.val)) :=
  if x = 0 then Sampler.pure none
  else Sampler.map (thresholdOutput (continuousThresholdKeep fmt threshold))
    (Sampler.continuousRelease fmt gaussian x scale)

theorem continuousThresholdAt_normalized (fmt : ReleaseFormat) (gaussian : Bool)
    (scale threshold x : Rat) (hs : 0 < scale) :
    (continuousThresholdAt fmt gaussian scale threshold x).Normalized := by
  unfold continuousThresholdAt
  split
  · exact Sampler.pure_normalized _
  · exact Sampler.map_normalized _ _
      (Sampler.continuousRelease_normalized fmt gaussian x scale (ne_of_gt hs))

/-- The strict comparison is equivalent to a measurable comparison of
    the real interpretations of the rounded words. -/
theorem continuousThresholdKeep_real (fmt : ReleaseFormat) (threshold : Rat)
    (z : Model fmt.val) :
    continuousThresholdKeep fmt threshold z =
      (if threshold < 0 then decide (Model.toReal z < releaseReal fmt (threshold : ℝ))
       else decide (releaseReal fmt (threshold : ℝ) < Model.toReal z)) := by
  unfold continuousThresholdKeep
  have ht := Model.cast_toRat_eq_toReal (roundRelease fmt threshold)
  have hz := Model.cast_toRat_eq_toReal z
  rw [roundRelease_real] at ht
  split
  · change decide (z.toRat?.getD 0 < (roundRelease fmt threshold).toRat?.getD 0) = _
    rw [← hz,← ht]
    by_cases h : z.toRat?.getD 0 < (roundRelease fmt threshold).toRat?.getD 0
    · have hr : ((z.toRat?.getD 0 : Rat) : ℝ) <
          (((roundRelease fmt threshold).toRat?.getD 0 : Rat) : ℝ) := by exact_mod_cast h
      simp only [h,hr,decide_true]
    · have hr : ¬ ((z.toRat?.getD 0 : Rat) : ℝ) <
          (((roundRelease fmt threshold).toRat?.getD 0 : Rat) : ℝ) := by exact_mod_cast h
      simp only [h,hr,decide_false]
  · change decide ((roundRelease fmt threshold).toRat?.getD 0 < z.toRat?.getD 0) = _
    rw [← ht,← hz]
    by_cases h : (roundRelease fmt threshold).toRat?.getD 0 < z.toRat?.getD 0
    · have hr : (((roundRelease fmt threshold).toRat?.getD 0 : Rat) : ℝ) <
          ((z.toRat?.getD 0 : Rat) : ℝ) := by exact_mod_cast h
      simp only [h,hr,decide_true]
    · have hr : ¬ (((roundRelease fmt threshold).toRat?.getD 0 : Rat) : ℝ) <
          ((z.toRat?.getD 0 : Rat) : ℝ) := by exact_mod_cast h
      simp only [h,hr,decide_false]

open MeasureTheory in
/-- Strict canonical thresholding only retains points beyond the latent
    real threshold. The standardized Gaussian half-line integral supplies
    its probability bound without a host floating-point CDF. -/
theorem continuousGaussianThresholdTail_bound (fmt : ReleaseFormat) (upper : Bool)
    (x t scale : Rat) (hs : 0 < scale)
    (hx : if upper then x ≤ t else t ≤ x)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) (hg1 : ∀ r, g r ≤ 1)
    (hkeep : ∀ r, g r ≠ 0 →
      if upper then releaseReal fmt (t : ℝ) < r else r < releaseReal fmt (t : ℝ)) :
    (∑' r : Model fmt.val, (Sampler.continuousRelease fmt true x scale).law r*g (Model.toReal r)) ≤
      ENNReal.ofReal (FloatLib.Numerics.erfc
        (Real.sqrt (1/2)*|((x : ℝ)-(t : ℝ))/(scale : ℝ)|)/2) := by
  let d : ℝ := |((x : ℝ)-(t : ℝ))/(scale : ℝ)|
  let f (z : ℝ) := Real.exp (-(1/2 : ℝ)*z^2)
  let w := Sampler.noiseWeight true
  let C := Sampler.noiseConstant true
  let B := ENNReal.ofReal (Real.exp (-1/2 : ℝ))
  let Z := ENNReal.ofReal (Real.sqrt (Real.pi/(1/2)))
  let u := FloatLib.Numerics.erfc (Real.sqrt (1/2)*d)/2
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hi : Integrable f := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/2)
  have hw (z : ℝ) : w z = B*ENNReal.ofReal (f z) := by
    dsimp [w,B,f,Sampler.noiseWeight]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    congr 2
    ring
  have hweight (mu : Measure ℝ) (hm : Integrable f mu) :
      lintegral mu w = B * ENNReal.ofReal (∫ z, f z ∂mu) := by
    rw [show w = (fun z => B*ENNReal.ofReal (f z)) from funext hw]
    rw [lintegral_const_mul B (show Measurable (fun z => ENNReal.ofReal (f z)) from
      ENNReal.measurable_ofReal.comp hf),
      ← ofReal_integral_eq_lintegral_ofReal hm
        (Filter.Eventually.of_forall (fun z => Real.exp_nonneg _))]
  have hfull : C*(B*Z) = 1 := by
    have h := Sampler.noiseWeight_normalized true
    change C*lintegral volume w = 1 at h
    rw [hweight volume hi] at h
    change C*(B*ENNReal.ofReal (∫ z : ℝ, Real.exp (-(1/2 : ℝ)*z^2))) = 1 at h
    rw [integral_gaussian] at h
    exact h
  have htail : C * lintegral (volume.restrict (Set.Ioi d)) w = ENNReal.ofReal u := by
    rw [hweight _ hi.integrableOn]
    change C*(B*ENNReal.ofReal (∫ z in Set.Ioi d, Real.exp (-(1/2 : ℝ)*z^2))) = _
    rw [gaussianTailIntegral _ _ (by norm_num)]
    change C*(B*ENNReal.ofReal (Real.sqrt (Real.pi/(1/2))*u)) = _
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),← mul_assoc B,← mul_assoc C]
    change (C*(B*Z))*ENNReal.ofReal u = _
    rw [hfull,one_mul]
  have hsr : 0 < (scale : ℝ) := by exact_mod_cast hs
  let obs (z : ℝ) := g (releaseReal fmt ((x : ℝ)+(scale : ℝ)*z))
  have ho : Measurable obs := hg.comp ((releaseReal_mono fmt).measurable.comp (by fun_prop))
  let sign (z : ℝ) := if upper then z else -z
  have hsign : MeasurePreserving sign volume volume := by
    cases upper
    · exact Measure.measurePreserving_neg volume
    · exact MeasurePreserving.id volume
  have hpoint (z : ℝ) : w (sign z)*obs (sign z) ≤
      Set.indicator (Set.Ioi d) w z := by
    have hsym : w (sign z) = w z := by
      cases upper <;> simp [sign,w,Sampler.noiseWeight_neg]
    rw [hsym]
    by_cases hz : z ∈ Set.Ioi d
    · rw [Set.indicator_of_mem hz]
      simpa only [mul_one] using mul_le_mul' (le_refl (w z)) (hg1 _)
    · rw [Set.indicator_of_notMem hz]
      have hzero : obs (sign z) = 0 := by
        by_contra hne
        have hk := hkeep _ hne
        have hzd : z ≤ d := le_of_not_gt hz
        cases upper
        · simp only [Bool.false_eq_true,ite_false] at hx hk
          have hxt : (t : ℝ) ≤ x := by exact_mod_cast hx
          have hd : d = ((x : ℝ)-(t : ℝ))/(scale : ℝ) :=
            abs_of_nonneg (div_nonneg (sub_nonneg.mpr hxt) hsr.le)
          rw [hd] at hzd
          have hh := (le_div_iff₀ hsr).mp hzd
          change releaseReal fmt ((x : ℝ)+(scale : ℝ)*(-z)) < releaseReal fmt (t : ℝ) at hk
          exact (not_le_of_gt hk) (releaseReal_mono fmt (by linarith))
        · simp only [ite_true] at hx hk
          have hxt : (x : ℝ) ≤ t := by exact_mod_cast hx
          have hd : d = ((t : ℝ)-(x : ℝ))/(scale : ℝ) := by
            unfold d
            rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxt) hsr.le),
              ← neg_div,neg_sub]
          rw [hd] at hzd
          have hh := (le_div_iff₀ hsr).mp hzd
          change releaseReal fmt (t : ℝ) < releaseReal fmt ((x : ℝ)+(scale : ℝ)*z) at hk
          exact (not_le_of_gt hk) (releaseReal_mono fmt (by linarith))
      rw [hzero,mul_zero]
  rw [Sampler.continuousRelease_integral fmt true x scale (ne_of_gt hs) g hg]
  change C*lintegral volume (fun z => w z*obs z) ≤ ENNReal.ofReal u
  have hmeas : Measurable (fun z => w z*obs z) :=
    (Sampler.noiseWeight_measurable true).mul ho
  rw [← hsign.lintegral_comp hmeas,← htail,← lintegral_indicator measurableSet_Ioi]
  exact mul_le_mul' le_rfl (lintegral_mono hpoint)

def continuousThresholdTailUpper (gaussian : Bool) (scale gap : Rat) : Rat :=
  min 1 (max 0 (if gaussian then gaussianTailUpper (gap/scale)
    else shiftedExpUpper (-(gap/scale))/2))

noncomputable def continuousThresholdTail (gaussian : Bool) (r : ℝ) : ℝ :=
  if gaussian then FloatLib.Numerics.erfc (Real.sqrt (1/2)*r)/2
  else Real.exp (-r)/2

theorem continuousThresholdTail_bounds (gaussian : Bool) (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ continuousThresholdTail gaussian r ∧ continuousThresholdTail gaussian r ≤ 1/2 := by
  cases gaussian
  · simp only [continuousThresholdTail,Bool.false_eq_true,ite_false]
    have h := Real.exp_le_exp.mpr (neg_nonpos.mpr hr)
    rw [Real.exp_zero] at h
    exact ⟨by positivity,by linarith⟩
  · simp only [continuousThresholdTail,ite_true]
    have h := FloatLib.Numerics.erf_nonneg (mul_nonneg (Real.sqrt_nonneg (1/2 : ℝ)) hr)
    have hp := FloatLib.Numerics.erfc_pos (Real.sqrt (1/2)*r)
    refine ⟨by linarith,?_⟩
    unfold FloatLib.Numerics.erfc
    linarith

theorem continuousThresholdTailUpper_sound (gaussian : Bool) (scale gap : Rat)
    (hs : 0 < scale) (hg : 0 ≤ gap) :
    continuousThresholdTail gaussian ((gap/scale : Rat) : ℝ) ≤
      (continuousThresholdTailUpper gaussian scale gap : ℝ) := by
  let r := gap/scale
  have hr : 0 ≤ r := div_nonneg hg hs.le
  have hr' : 0 ≤ (r : ℝ) := by exact_mod_cast hr
  have hh := (continuousThresholdTail_bounds gaussian r hr').2
  unfold continuousThresholdTailUpper
  rw [Rat.cast_min,Rat.cast_max,Rat.cast_one,Rat.cast_zero]
  apply le_min (hh.trans (by norm_num))
  apply le_trans _ (le_max_right _ _)
  cases gaussian
  · simp only [continuousThresholdTail,Bool.false_eq_true,ite_false,Rat.cast_div]
    have h := shiftedExpUpper_sound (-r)
    rw [Rat.cast_neg] at h
    linarith
  · simp only [continuousThresholdTail,ite_true]
    exact gaussianTailUpper_sound r hr

theorem continuousThresholdRetention_bound (fmt : ReleaseFormat) (gaussian : Bool)
    (scale threshold x a : Rat) (hs : 0 < scale) (hx : |x| ≤ a)
    (ht : a ≤ |threshold|) :
    Law.mass (Sampler.continuousRelease fmt gaussian x scale).law
      (continuousThresholdKeep fmt threshold) ≤
      ENNReal.ofReal (continuousThresholdTail gaussian (((|threshold|-a)/scale : Rat) : ℝ)) := by
  classical
  let p := Sampler.continuousRelease fmt gaussian x scale
  let t := releaseReal fmt (threshold : ℝ)
  let upper := decide (0 ≤ threshold)
  let g : ℝ → ℝ≥0∞ := fun r => if (if upper then t < r else r < t) then 1 else 0
  have hg : Measurable g := by
    cases hu : upper
    · simp only [g,hu,Bool.false_eq_true,ite_false]
      exact measurable_const.indicator (measurableSet_Iio (a := t))
    · simp only [g,hu,ite_true]
      exact measurable_const.indicator (measurableSet_Ioi (a := t))
  have hg1 (r : ℝ) : g r ≤ 1 := by
    change (if (if upper then t < r else r < t) then (1 : ℝ≥0∞) else 0) ≤ 1
    by_cases h : (if upper then t < r else r < t)
    · simp only [h,ite_true,le_refl]
    · simp only [h,ite_false]
      exact zero_le
  have hkeep (r : ℝ) (h : g r ≠ 0) :
      if upper then t < r else r < t := by
    change (if (if upper then t < r else r < t) then (1 : ℝ≥0∞) else 0) ≠ 0 at h
    by_contra hn
    apply h
    simp only [hn,ite_false]
  have hloc : if upper then x ≤ threshold else threshold ≤ x := by
    by_cases h : 0 ≤ threshold
    · simpa [upper,h] using (le_abs_self x).trans (hx.trans (by simpa [abs_of_nonneg h] using ht))
    · have hneg : threshold < 0 := lt_of_not_ge h
      have hx' := (abs_le.mp (hx.trans ht)).1
      simpa [upper,h,abs_of_neg hneg] using hx'
  have hsum : Law.mass p.law (continuousThresholdKeep fmt threshold) =
      ∑' r : Model fmt.val, p.law r*g (Model.toReal r) := by
    unfold Law.mass
    apply tsum_congr
    intro r
    rw [continuousThresholdKeep_real]
    by_cases h : threshold < 0
    · have hn : ¬ 0 ≤ threshold := not_le_of_gt h
      simp only [h,ite_true,upper,hn,decide_false,Bool.false_eq_true,ite_false,g,t]
      split <;> simp_all
    · have hn : 0 ≤ threshold := le_of_not_gt h
      simp only [h,ite_false,upper,hn,decide_true,ite_true,g,t]
      split <;> simp_all
  have hmass := Sampler.continuousRelease_threshold_bound fmt gaussian upper x threshold scale hs
    hloc g hg hg1 hkeep
  have hd : |threshold|-a ≤ |x-threshold| := by
    have h := abs_add_le (threshold-x) x
    rw [sub_add_cancel,abs_sub_comm threshold x] at h
    linarith
  have hreal : ((|threshold|-a : Rat) : ℝ) / (scale : ℝ) ≤
      |((x : ℝ)-(threshold : ℝ))/(scale : ℝ)| := by
    rw [abs_div,abs_of_pos (by exact_mod_cast hs : 0 < (scale : ℝ))]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hd) (by positivity)
  rw [hsum]
  have hreal' : (((|threshold|-a)/scale : Rat) : ℝ) ≤
      |((x : ℝ)-(threshold : ℝ))/(scale : ℝ)| := by
    rw [Rat.cast_div]
    exact hreal
  cases gaussian
  · simp only [continuousThresholdTail,Bool.false_eq_true,ite_false] at hmass ⊢
    apply hmass.trans
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have h := Real.exp_le_exp.mpr (neg_le_neg hreal')
    linarith
  · simp only [continuousThresholdTail,ite_true]
    apply (continuousGaussianThresholdTail_bound fmt upper x threshold scale hs
      hloc g hg hg1 hkeep).trans
    apply ENNReal.ofReal_le_ofReal
    have h := FloatLib.Numerics.strictMono_erf.monotone
      (mul_le_mul_of_nonneg_left hreal' (Real.sqrt_nonneg (1/2)))
    unfold FloatLib.Numerics.erfc
    linarith

theorem continuousThresholdAt_suppression (fmt : ReleaseFormat) (gaussian : Bool)
    (scale threshold x a : Rat) (hs : 0 < scale) (hx : |x| ≤ a)
    (ht : a ≤ |threshold|) :
    1-slack (continuousThresholdTailUpper gaussian scale (|threshold|-a)) ≤
      (continuousThresholdAt fmt gaussian scale threshold x).law none := by
  let p := Sampler.continuousRelease fmt gaussian x scale
  have h := continuousThresholdRetention_bound fmt gaussian scale threshold x a hs hx ht
  have hbound : Law.mass p.law (continuousThresholdKeep fmt threshold) ≤
      slack (continuousThresholdTailUpper gaussian scale (|threshold|-a)) :=
    h.trans (ENNReal.ofReal_le_ofReal (continuousThresholdTailUpper_sound gaussian scale
      (|threshold|-a) hs (sub_nonneg.mpr ht)))
  unfold continuousThresholdAt
  split
  · simp only [Sampler.law_pure,ite_true]
    exact tsub_le_self
  · exact (tsub_le_tsub_left hbound 1).trans
      (thresholdOutput_suppression p
        (Sampler.continuousRelease_normalized fmt gaussian x scale (ne_of_gt hs)) _)

/-- Certified cap amplitude and tangent decay, with exact rational
    scale and threshold. -/
def continuousThresholdAmplitude (gaussian : Bool) (scale threshold b : Rat) : Rat :=
  min (1/2) (continuousThresholdTailUpper gaussian scale (|threshold|-b))

def continuousThresholdRate (gaussian : Bool) (scale threshold b : Rat) : Rat :=
  if gaussian then (|threshold|-b)/scale^2 else 1/scale

def continuousThresholdEnvelope (gaussian : Bool) (scale threshold b a : Rat) : Rat :=
  min 1 (max 0 (continuousThresholdAmplitude gaussian scale threshold b *
    shiftedExpUpper (continuousThresholdRate gaussian scale threshold b*(a-b))))

theorem continuousThresholdAmplitude_bounds (gaussian : Bool) (scale threshold b : Rat) :
    0 ≤ continuousThresholdAmplitude gaussian scale threshold b ∧
      continuousThresholdAmplitude gaussian scale threshold b ≤ 1/2 :=
  ⟨le_min (by norm_num) (le_min (by norm_num) (le_max_left _ _)),min_le_left _ _⟩

theorem continuousThresholdRate_nonneg (gaussian : Bool) (scale threshold b : Rat)
    (hs : 0 < scale) (ht : b ≤ |threshold|) :
    0 ≤ continuousThresholdRate gaussian scale threshold b := by
  cases gaussian
  · exact div_nonneg zero_le_one hs.le
  · exact div_nonneg (sub_nonneg.mpr ht) (sq_nonneg _)

theorem continuousThresholdAt_geometric_suppression (fmt : ReleaseFormat) (gaussian : Bool)
    (scale threshold x a b : Rat) (hs : 0 < scale) (hx : |x| ≤ a)
    (hab : a ≤ b) (ht : b ≤ |threshold|) :
    ENNReal.ofReal (rationalThresholdSuppression
      (continuousThresholdAmplitude gaussian scale threshold b : ℝ)
      (continuousThresholdRate gaussian scale threshold b : ℝ) b a) ≤
      (continuousThresholdAt fmt gaussian scale threshold x).law none := by
  let A := continuousThresholdAmplitude gaussian scale threshold b
  let rate := continuousThresholdRate gaussian scale threshold b
  let u : Rat := (|threshold|-b)/scale
  let v : Rat := (|threshold|-a)/scale
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht) hs.le
  have huv : u ≤ v := div_le_div_of_nonneg_right (sub_le_sub_left hab _) hs.le
  have hu' : 0 ≤ (u : ℝ) := by exact_mod_cast hu
  have huv' : (u : ℝ) ≤ v := by exact_mod_cast huv
  have ha0 : 0 ≤ (A : ℝ) := by
    exact_mod_cast (continuousThresholdAmplitude_bounds gaussian scale threshold b).1
  have hA : continuousThresholdTail gaussian u ≤ (A : ℝ) := by
    unfold A continuousThresholdAmplitude
    rw [Rat.cast_min]
    push_cast
    apply le_min
    · simpa only [u,Rat.cast_div,Rat.cast_sub,Rat.cast_abs] using
        (continuousThresholdTail_bounds gaussian u hu').2
    · exact continuousThresholdTailUpper_sound gaussian scale (|threshold|-b) hs (sub_nonneg.mpr ht)
  have hshift : continuousThresholdTail gaussian v ≤
      continuousThresholdTail gaussian u * Real.exp ((rate : ℝ)*((a : ℝ)-b)) := by
    cases gaussian
    · simp only [continuousThresholdTail,Bool.false_eq_true,ite_false]
      have he : -(v : ℝ) = -(u : ℝ)+(rate : ℝ)*((a : ℝ)-b) := by
        unfold rate continuousThresholdRate u v
        simp only [Bool.false_eq_true,ite_false]
        push_cast
        ring
      rw [he,Real.exp_add]
      ring
    · simp only [continuousThresholdTail,ite_true]
      have he : -(u : ℝ)*((v : ℝ)-u) = (rate : ℝ)*((a : ℝ)-b) := by
        unfold rate continuousThresholdRate u v
        simp only [ite_true]
        push_cast
        ring
      rw [← he]
      exact gaussianTail_shift u v hu' huv'
  let p := Sampler.continuousRelease fmt gaussian x scale
  have h := continuousThresholdRetention_bound fmt gaussian scale threshold x a hs hx (hab.trans ht)
  have hbound : Law.mass p.law (continuousThresholdKeep fmt threshold) ≤
      ENNReal.ofReal ((A : ℝ)*Real.exp ((rate : ℝ)*((a : ℝ)-b))) :=
    h.trans (ENNReal.ofReal_le_ofReal (hshift.trans
      (mul_le_mul_of_nonneg_right hA (Real.exp_nonneg _))))
  unfold rationalThresholdSuppression
  rw [ENNReal.ofReal_sub _ (mul_nonneg ha0 (Real.exp_nonneg _)),ENNReal.ofReal_one]
  unfold continuousThresholdAt
  split
  · simp only [Sampler.law_pure,ite_true]
    exact tsub_le_self
  · exact (tsub_le_tsub_left hbound 1).trans
      (thresholdOutput_suppression p
        (Sampler.continuousRelease_normalized fmt gaussian x scale (ne_of_gt hs)) _)

/-- Coordinate zCDP is preserved by thresholding whenever both inputs
    belong to the shared support. -/
theorem continuousThresholdAt_zCDP (fmt : ReleaseFormat) (scale threshold x y : Rat)
    (hs : 0 < scale) (hx : x ≠ 0) (hy : y ≠ 0) :
    ZCDP.Holds ((x-y)^2/(2*scale^2))
      (continuousThresholdAt fmt true scale threshold x).law
      (continuousThresholdAt fmt true scale threshold y).law := by
  let p := Sampler.continuousRelease fmt true x scale
  let q := Sampler.continuousRelease fmt true y scale
  let f := thresholdOutput (continuousThresholdKeep fmt threshold)
  have hp := Sampler.continuousRelease_normalized fmt true x scale (ne_of_gt hs)
  have hq := Sampler.continuousRelease_normalized fmt true y scale (ne_of_gt hs)
  have hz := Sampler.continuousGaussian_zCDP fmt x y scale (ne_of_gt hs)
  simp only [continuousThresholdAt,hx,hy,ite_false,Sampler.map_law_push]
  refine ⟨hz.1,fun z => ⟨ne_top_of_le_ne_top (by simp) (Law.push_mass_le_one p.law hp f z),
    ne_top_of_le_ne_top (by simp) (Law.push_mass_le_one q.law hq f z)⟩,?_⟩
  intro alpha ha
  exact (renyiMoment_push p.law q.law hp hq f alpha ha).trans (hz.2.2 alpha ha)

theorem continuousThresholdAt_point (fmt : ReleaseFormat) (scale threshold x y : Rat)
    (hs : 0 < scale) (hx : x ≠ 0) (hy : y ≠ 0) (z : Option (Model fmt.val)) :
    (continuousThresholdAt fmt false scale threshold x).law z ≤
      ENNReal.ofReal (Real.exp ((|x-y|/scale : Rat) : ℝ)) *
        (continuousThresholdAt fmt false scale threshold y).law z := by
  classical
  simp only [continuousThresholdAt,hx,hy,ite_false,Sampler.map_law_push]
  unfold Law.push
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro a
  by_cases he : thresholdOutput (continuousThresholdKeep fmt threshold) a = z
  · simp only [he,ite_true]
    have h := Sampler.continuousLaplace_point fmt x y scale (ne_of_gt hs) a
    rw [abs_div,abs_of_pos (by exact_mod_cast hs : 0 < (scale : ℝ))] at h
    push_cast
    exact h
  · simp [he]

/-- Nonfinite words remain fixed under noise. A shared infinity has zero
    cost; an exclusive infinity has no finite partition radius. -/
def floatThresholdAt (fmt : ReleaseFormat) (gaussian : Bool)
    (scale threshold : Rat) (x : FloatMapLocation fmt) : Sampler (Option (Model fmt.val)) :=
  match x with
  | .inl q => if q = 0 then Sampler.pure none
      else if scale = 0 then Sampler.pure (thresholdOutput
        (continuousThresholdKeep fmt threshold) (roundRelease fmt q))
      else continuousThresholdAt fmt gaussian scale threshold q
  | .inr z => Sampler.pure
      (if (if threshold < 0 then z = Model.negInf fmt.val else z = Model.posInf fmt.val)
       then some z else none)

theorem floatThresholdAt_normalized (fmt : ReleaseFormat) (gaussian : Bool)
    (scale threshold : Rat) (hs : 0 ≤ scale) (x : FloatMapLocation fmt) :
    (floatThresholdAt fmt gaussian scale threshold x).Normalized := by
  cases x with
  | inl q =>
    by_cases hq : q = 0
    · simp only [floatThresholdAt,hq,ite_true]
      exact Sampler.pure_normalized _
    · by_cases hs0 : scale = 0
      · simp only [floatThresholdAt,hq,hs0,ite_false,ite_true]
        exact Sampler.pure_normalized _
      · simp only [floatThresholdAt,hq,hs0,ite_false]
        exact continuousThresholdAt_normalized fmt gaussian scale threshold q
          (lt_of_le_of_ne hs (Ne.symm hs0))
  | inr z => exact Sampler.pure_normalized _

theorem floatThresholdAt_suppression (fmt : ReleaseFormat) (gaussian : Bool)
    (scale threshold a : Rat) (hs : 0 < scale) (ht : a ≤ |threshold|)
    (x : FloatMapLocation fmt) (h : ∃ c, floatMapLocationDistance x 0 = some c ∧ c ≤ a) :
    1-slack (continuousThresholdTailUpper gaussian scale (|threshold|-a)) ≤
      (floatThresholdAt fmt gaussian scale threshold x).law none := by
  obtain ⟨c,hc,ha⟩ := h
  cases x with
  | inl q =>
    have he : |q| = c := by simpa [floatMapLocationDistance] using hc
    by_cases hz : q = 0
    · simp only [floatThresholdAt,hz,ite_true,Sampler.law_pure]
      exact tsub_le_self
    · simpa only [floatThresholdAt,hz,ne_of_gt hs,ite_false] using
        continuousThresholdAt_suppression fmt gaussian scale threshold q a hs
          (by rw [he]; exact ha) ht
  | inr z => simp [floatMapLocationDistance] at hc

theorem floatThresholdAt_zCDP (fmt : ReleaseFormat) (scale threshold : Rat)
    (hs : 0 < scale) (x y : FloatMapLocation fmt) (hx : x ≠ 0) (hy : y ≠ 0)
    (c : Rat) (hc : floatMapLocationDistance x y = some c) :
    ZCDP.Holds (c^2/(2*scale^2))
      (floatThresholdAt fmt true scale threshold x).law
      (floatThresholdAt fmt true scale threshold y).law := by
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      have ha : a ≠ 0 := fun he => hx (congrArg Sum.inl he)
      have hb : b ≠ 0 := fun he => hy (congrArg Sum.inl he)
      have he : |a-b| = c := Option.some.inj hc
      subst c
      simpa only [floatThresholdAt,ha,hb,ne_of_gt hs,ite_false,sq_abs] using
        continuousThresholdAt_zCDP fmt scale threshold a b hs ha hb
    | inr b => simp [floatMapLocationDistance] at hc
  | inr a =>
    cases y with
    | inl b => simp [floatMapLocationDistance] at hc
    | inr b =>
      change (if a = b then some 0 else none) = some c at hc
      by_cases he : a = b
      · subst b
        simp only [ite_true] at hc
        have hz : c = 0 := (Option.some.inj hc).symm
        subst c
        exact same_pure_zCDP _ _ (by positivity)
      · simp [he] at hc

theorem floatThresholdAt_point (fmt : ReleaseFormat) (scale threshold : Rat)
    (hs : 0 < scale) (x y : FloatMapLocation fmt) (hx : x ≠ 0) (hy : y ≠ 0)
    (c : Rat) (hc : floatMapLocationDistance x y = some c) (z : Option (Model fmt.val)) :
    (floatThresholdAt fmt false scale threshold x).law z ≤
      ENNReal.ofReal (Real.exp ((c/scale : Rat) : ℝ)) *
        (floatThresholdAt fmt false scale threshold y).law z := by
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      have ha : a ≠ 0 := fun he => hx (congrArg Sum.inl he)
      have hb : b ≠ 0 := fun he => hy (congrArg Sum.inl he)
      have he : |a-b| = c := Option.some.inj hc
      subst c
      simpa only [floatThresholdAt,ha,hb,ne_of_gt hs,ite_false] using
        continuousThresholdAt_point fmt scale threshold a b hs ha hb z
    | inr b => simp [floatMapLocationDistance] at hc
  | inr a =>
    cases y with
    | inl b => simp [floatMapLocationDistance] at hc
    | inr b =>
      change (if a = b then some 0 else none) = some c at hc
      by_cases he : a = b
      · subst b
        simp only [ite_true] at hc
        have hz : c = 0 := (Option.some.inj hc).symm
        subst c
        simp
      · simp [he] at hc

/-- A common uniform bound on exclusive keys, independent of distribution.
    Each shared coordinate contributes its exact metric cost. -/
/-- Convert a powered contribution bound to an L1 bound for exclusive
    coordinates. Rational square-root enclosures round outward. -/
def continuousThresholdL1 (power n : Nat) (total cap : Rat) : Rat :=
  min (n*cap) (if power = 1 then total else
    (FloatLib.Numerics.Interval.sqrtPointBounds (n*total) 64).hi)

theorem continuousThresholdL1_sound (power n : Nat) (total cap : Rat)
    (hp : power = 1 ∨ power = 2) (ht : 0 ≤ total) (hb : 0 ≤ cap)
    (xs : List Rat) (hcap : ∀ a ∈ xs, 0 ≤ a ∧ a ≤ cap)
    (hlen : xs.length ≤ n) (hsum : (xs.map (fun a => a^power)).sum ≤ total) :
    xs.sum ≤ continuousThresholdL1 power n total cap := by
  have hsum0 : 0 ≤ xs.sum := List.sum_nonneg (fun a ha => (hcap a ha).1)
  have hs (ys : List Rat) (hy : ∀ a ∈ ys, a ≤ cap) : ys.sum ≤ ys.length*cap := by
    induction ys with
    | nil => simp
    | cons a ys ih =>
      have ha := hy a (by simp)
      have hh := ih (fun x hx => hy x (List.mem_cons_of_mem _ hx))
      simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith
  unfold continuousThresholdL1
  apply le_min ((hs xs (fun a ha => (hcap a ha).2)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hb))
  rcases hp with rfl | rfl
  · simpa using hsum
  · simp only [Nat.reduceEqDiff,ite_false]
    let q : Rat := n*total
    have hq : 0 ≤ q := mul_nonneg (Nat.cast_nonneg _) ht
    have hsq : xs.sum^2 ≤ q := (listCauchy xs).trans
      (mul_le_mul (by exact_mod_cast hlen) hsum
        (List.sum_nonneg (fun a ha => by
          obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
          exact sq_nonneg x)) (Nat.cast_nonneg _))
    have hsq' : (xs.sum : ℝ)^2 ≤ (q : ℝ) := by exact_mod_cast hsq
    have hq' : 0 ≤ (q : ℝ) := by exact_mod_cast hq
    have hle : (xs.sum : ℝ) ≤ Real.sqrt (q : ℝ) :=
      (sq_le_sq₀ (by exact_mod_cast hsum0) (Real.sqrt_nonneg _)).mp
        (hsq'.trans_eq (Real.sq_sqrt hq').symm)
    exact_mod_cast hle.trans
      (FloatLib.Numerics.RationalInterval.sqrtPointBounds_hi_bounds hq 64).1

def continuousMajorizedSlack (gaussian : Bool) (power : Nat)
    (scale threshold : Rat) (n : Nat) (total cap : Rat) : Rat :=
  if cap = 0 then 0 else
    rationalThresholdSlack (continuousThresholdEnvelope gaussian scale threshold cap)
      (continuousThresholdL1 power n total cap) cap n

theorem continuousMajorizedSlack_sound (gaussian : Bool) (power : Nat)
    (scale threshold : Rat) (n : Nat) (total cap : Rat)
    (hp : power = 1 ∨ power = 2) (hs : 0 < scale) (ht : cap ≤ |threshold|)
    (htotal : 0 ≤ total) (hb : 0 ≤ cap)
    (xs : List Rat) (hcap : ∀ a ∈ xs, 0 < a ∧ a ≤ cap)
    (hlen : xs.length ≤ n) (hsum : (xs.map (fun a => a^power)).sum ≤ total) :
    let f (a : Rat) := rationalThresholdSuppression
      (continuousThresholdAmplitude gaussian scale threshold cap : ℝ)
      (continuousThresholdRate gaussian scale threshold cap : ℝ) cap a
    let d := continuousMajorizedSlack gaussian power scale threshold n total cap
    0 ≤ d ∧ d ≤ 1 ∧ 1-(d : ℝ) ≤ (xs.map f).prod := by
  by_cases hz : cap = 0
  · have he : xs = [] := by
      cases xs with
      | nil => rfl
      | cons a ys =>
        obtain ⟨ha,hle⟩ := hcap a (by simp)
        rw [hz] at hle
        exact (not_lt_of_ge hle ha).elim
    simp [continuousMajorizedSlack,hz,he]
  · let A := continuousThresholdAmplitude gaussian scale threshold cap
    let rate := continuousThresholdRate gaussian scale threshold cap
    let s := continuousThresholdL1 power n total cap
    have hA : 0 ≤ (A : ℝ) := by
      exact_mod_cast (continuousThresholdAmplitude_bounds gaussian scale threshold cap).1
    have hA1 : (A : ℝ) < 1 := by
      exact_mod_cast (continuousThresholdAmplitude_bounds gaussian scale threshold cap).2.trans_lt
        (by norm_num : (1/2 : Rat) < 1)
    have hr : 0 ≤ (rate : ℝ) := by
      exact_mod_cast continuousThresholdRate_nonneg gaussian scale threshold cap hs ht
    have hsum' : xs.sum ≤ s := continuousThresholdL1_sound power n total cap hp htotal hb
      xs (fun a ha => ⟨(hcap a ha).1.le,(hcap a ha).2⟩) hlen hsum
    have hs0 : 0 ≤ s := (List.sum_nonneg (fun a ha => (hcap a ha).1.le)).trans hsum'
    have hsn : s ≤ n*cap := min_le_left _ _
    simp only [continuousMajorizedSlack,hz,ite_false]
    apply rationalThresholdSlack_sound _ A rate s cap n xs hA hA1 hr
      (lt_of_le_of_ne hb (Ne.symm hz)) hs0 hsn _ _ _ hsum' hlen
    · intro a
      exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
    · intro a _ ha
      have ha' : (a : ℝ) ≤ cap := by exact_mod_cast ha
      have hpos := (rationalThresholdSuppression_bounds A rate cap a hA hA1 hr ha').1
      have hle : (A : ℝ)*Real.exp ((rate : ℝ)*((a : ℝ)-cap)) ≤ 1 := by
        unfold rationalThresholdSuppression at hpos
        linarith
      have h := shiftedExpUpper_sound (rate*(a-cap))
      push_cast at h
      have hh : (A : ℝ)*Real.exp ((rate : ℝ)*((a : ℝ)-cap)) ≤
          (continuousThresholdEnvelope gaussian scale threshold cap a : ℝ) := by
        unfold continuousThresholdEnvelope
        push_cast
        exact le_min hle ((mul_le_mul_of_nonneg_left h hA).trans (le_max_right _ _))
      unfold rationalThresholdSuppression
      linarith
    · exact fun a ha => ⟨(hcap a ha).1.le,(hcap a ha).2⟩

theorem floatThresholdAligned_mixture (fmt : ReleaseFormat) (gaussian : Bool)
    (power : Nat) (hpower : power = 1 ∨ power = 2)
    (scale threshold : Rat) (hs : 0 < scale) (xs : List A)
    (left right : A → FloatMapLocation fmt) (l0 : Nat) (total powered linf : Rat)
    (htotal : 0 ≤ total) (hb : 0 ≤ linf)
    (hpartition : (xs.map (fun a => (floatMapLocationDistance (left a) (right a)).getD 0 ^ power)).sum ≤ total)
    (ht : linf ≤ |threshold|)
    (hcost : (xs.map (fun a => (floatMapLocationDistance (left a) (right a)).getD 0 ^
      (if gaussian then 2 else 1 : Nat))).sum ≤ powered)
    (hcount : (xs.filter (fun a => decide (left a ≠ right a))).length ≤ l0)
    (hcap : ∀ a ∈ xs, ∃ c, floatMapLocationDistance (left a) (right a) = some c ∧ c ≤ linf) :
    let noise := floatThresholdAt fmt gaussian scale threshold
    let d := continuousMajorizedSlack gaussian power scale threshold l0 total linf
    WithMixture d (vectorNoise (noise ∘ left) xs).law (vectorNoise (noise ∘ right) xs).law
      (if gaussian then ZCDP.Holds (powered/(2*scale^2))
       else fun p q => ∀ event, Law.mass p event ≤
         ENNReal.ofReal (Real.exp ((powered/scale : Rat) : ℝ))*Law.mass q event) := by
  classical
  let noise := floatThresholdAt fmt gaussian scale threshold
  let cost (a : A) := (floatMapLocationDistance (left a) (right a)).getD 0
  let shared (a : A) := decide (left a ≠ 0 ∧ right a ≠ 0)
  have hnrm := floatThresholdAt_normalized fmt gaussian scale threshold hs.le
  have hz : (noise 0).law none = 1 := by simp [noise,floatThresholdAt,Sampler.law_pure]
  let dist (x y : FloatMapLocation fmt) := (floatMapLocationDistance x y).getD (linf+1)
  let mag (x : FloatMapLocation fmt) := dist x 0
  let amp := continuousThresholdAmplitude gaussian scale threshold linf
  let rate := continuousThresholdRate gaussian scale threshold linf
  let suppression (a : Rat) := rationalThresholdSuppression (amp : ℝ) (rate : ℝ) linf a
  have hA : 0 ≤ (amp : ℝ) := by
    exact_mod_cast (continuousThresholdAmplitude_bounds gaussian scale threshold linf).1
  have hA1 : (amp : ℝ) < 1 := by
    exact_mod_cast (continuousThresholdAmplitude_bounds gaussian scale threshold linf).2.trans_lt
      (by norm_num : (1/2 : Rat) < 1)
  have hr : 0 ≤ (rate : ℝ) := by
    exact_mod_cast continuousThresholdRate_nonneg gaussian scale threshold linf hs ht
  have hd (a : A) (ha : a ∈ xs) : dist (left a) (right a) = cost a := by
    obtain ⟨v,hv,_⟩ := hcap a ha
    simp only [dist,cost,hv,Option.getD_some]
  have hcost' : (xs.map (fun a => dist (left a) (right a)^power)).sum ≤ total := by
    have he : xs.map (fun a => dist (left a) (right a)^power) =
        xs.map (fun a => cost a^power) := List.map_congr_left (fun a ha => by rw [hd a ha])
    rw [he]
    exact hpartition
  refine thresholdAlignedMajorized_mixture noise mag dist (fun a => a^power)
    (fun _ => rfl) (fun x y => by unfold dist; rw [floatMapLocationDistance_comm])
    (fun x y => by
      have h0 : 0 ≤ dist x y := by
        unfold dist
        cases he : floatMapLocationDistance x y with
        | none => simp only [Option.getD_none]; linarith
        | some v => simpa only [he,Option.getD_some] using floatMapLocationDistance_nonneg x y
      exact pow_nonneg h0 _)
    (fun x hx => by
      unfold mag dist
      cases he : floatMapLocationDistance x 0 with
      | none => simp only [Option.getD_none]; linarith
      | some v =>
        have h0 : 0 ≤ v := by
          simpa only [he,Option.getD_some] using floatMapLocationDistance_nonneg x 0
        have hne : v ≠ 0 := by
          intro hv
          subst v
          exact hx ((floatMapLocationDistance_zero x 0).mp he)
        exact lt_of_le_of_ne h0 (Ne.symm hne))
    xs left right l0 total linf suppression
    (continuousMajorizedSlack gaussian power scale threshold l0 total linf)
    hnrm hz (fun a ha => (rationalThresholdSuppression_bounds _ _ _ _ hA hA1 hr
      (by exact_mod_cast ha)).1.le) ?_ ?_ hcost' hcount ?_ _ ?_
  · intro x hx
    have hfinite : ∃ v, floatMapLocationDistance x 0 = some v ∧ v = mag x := by
      unfold mag dist at hx ⊢
      cases he : floatMapLocationDistance x 0 with
      | none => simp only [Option.getD_none] at hx; linarith
      | some v => exact ⟨v,rfl,rfl⟩
    obtain ⟨v,hv,he⟩ := hfinite
    cases x with
    | inl q =>
      have hq : |q| = v := by simpa [floatMapLocationDistance] using hv
      by_cases hzero : q = 0
      · simp only [noise,floatThresholdAt,hzero,ite_true,Sampler.law_pure]
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal
          (rationalThresholdSuppression_bounds _ _ _ _ hA hA1 hr
            (by exact_mod_cast hx)).2
      · simpa only [noise,floatThresholdAt,hzero,ne_of_gt hs,ite_false,suppression] using
          continuousThresholdAt_geometric_suppression fmt gaussian scale threshold q
            (mag (Sum.inl q)) linf hs (by rw [hq,he]) hx ht
    | inr z => simp [floatMapLocationDistance] at hv
  · intro mags hm hl hsum
    exact continuousMajorizedSlack_sound gaussian power scale threshold l0 total linf
      hpower hs ht htotal hb mags hm hl hsum
  · intro a ha
    obtain ⟨v,hv,hle⟩ := hcap a ha
    simpa only [dist,hv,Option.getD_some] using hle
  · cases gaussian
    · simp only [Bool.false_eq_true,ite_false,pow_one] at hcost ⊢
      let k (a : A) : ℝ := ((cost a/scale : Rat) : ℝ)
      have hsum (ys : List A) : (ys.map k).sum =
          (((ys.map cost).sum / scale : Rat) : ℝ) := by
        induction ys with
        | nil => simp [k]
        | cons a ys ih =>
          simp only [List.sum_cons,List.map_cons,ih,k]
          push_cast
          ring
      refine thresholdSharedDP_bound (noise ∘ left) (noise ∘ right) shared xs k _
        (fun a _ => by
          dsimp [k]
          exact_mod_cast (div_nonneg (floatMapLocationDistance_nonneg (left a) (right a)) hs.le)) ?_ ?_
      · rw [hsum]
        exact_mod_cast div_le_div_of_nonneg_right hcost hs.le
      · intro a ha hsh z
        obtain ⟨hl,hr⟩ : left a ≠ 0 ∧ right a ≠ 0 := of_decide_eq_true hsh
        obtain ⟨c,hc,_⟩ := hcap a ha
        simpa only [Function.comp_apply,k,cost,hc,Option.getD_some] using
          floatThresholdAt_point fmt scale threshold hs (left a) (right a) hl hr c hc z
    · simp only [ite_true] at hcost ⊢
      let k (a : A) : Rat := cost a ^ 2 / (2*scale^2)
      have hsum (ys : List A) : (ys.map k).sum =
          (ys.map (fun a => cost a^2)).sum/(2*scale^2) := by
        induction ys with
        | nil => simp [k]
        | cons a ys ih =>
          simp only [List.map_cons,List.sum_cons]
          rw [ih]
          unfold k
          ring
      refine thresholdSharedZCDP_bound (noise ∘ left) (noise ∘ right) shared xs k
        (powered/(2*scale^2)) (fun _ _ => by unfold k; positivity)
        (by rw [hsum]; exact div_le_div_of_nonneg_right hcost (by positivity)) ?_
      intro a ha hsh
      obtain ⟨hl,hr⟩ : left a ≠ 0 ∧ right a ≠ 0 := of_decide_eq_true hsh
      obtain ⟨c,hc,_⟩ := hcap a ha
      simpa only [Function.comp_apply,k,cost,hc,Option.getD_some] using
        floatThresholdAt_zCDP fmt scale threshold hs (left a) (right a) hl hr c hc

/-- Convert the normalized metric to the powered norm used by the noise law. -/
def floatThresholdPowered (gaussian : Bool) (power : Nat) (b : PartitionBounds) : Rat :=
  if gaussian && power == 1 then rationalMajorizingSquare b.cap b.powered
  else b.powered

def floatThresholdCalibration (gaussian : Bool) (power : Nat) (scale threshold : Rat)
    (l0 : Nat) (b : PartitionBounds) : Option (Rat × Rat) :=
  if scale = 0 then none
  else if b.cap ≤ |threshold| then
    some (if gaussian then floatThresholdPowered gaussian power b/(2*scale^2) else b.powered/scale,
      continuousMajorizedSlack gaussian power scale threshold l0 b.powered b.cap)
  else none

theorem floatThresholdCalibration_sound (fmt : ReleaseFormat) (gaussian : Bool) (power : Nat)
    (hpower : power = 1 ∨ (gaussian = true ∧ power = 2))
    (scale threshold : Rat) (hs : 0 ≤ scale) (keys : List K)
    (left right : K → FloatMapLocation fmt) (n : Nat) (b : PartitionBounds) (e delta : Rat)
    (hp : 0 ≤ b.powered) (hb : 0 ≤ b.cap)
    (he : floatThresholdCalibration gaussian power scale threshold n b = some (e,delta))
    (hcount : (keys.filter (fun k => decide (left k ≠ right k))).length ≤ n)
    (hcost : (keys.map (fun k => (floatMapLocationDistance (left k) (right k)).getD 0 ^
      power)).sum ≤ b.powered)
    (hcap : ∀ k ∈ keys, ∃ v, floatMapLocationDistance (left k) (right k) = some v ∧ v ≤ b.cap) :
    let noise := floatThresholdAt fmt gaussian scale threshold
    0 ≤ e ∧ WithMixture delta (vectorNoise (noise ∘ left) keys).law
      (vectorNoise (noise ∘ right) keys).law (thresholdCore gaussian e) := by
  let cost (k : K) := (floatMapLocationDistance (left k) (right k)).getD 0
  let powered := floatThresholdPowered gaussian power b
  have hc (k : K) (hk : k ∈ keys) : 0 ≤ cost k ∧ cost k ≤ b.cap := by
    obtain ⟨v,hv,hvle⟩ := hcap k hk
    exact ⟨floatMapLocationDistance_nonneg _ _,by simpa only [cost,hv,Option.getD_some] using hvle⟩
  have hcost' : (keys.map (fun k => cost k^(if gaussian then 2 else 1 : Nat))).sum ≤ powered := by
    rcases hpower with rfl | ⟨rfl,rfl⟩
    · cases gaussian
      · simpa only [powered,floatThresholdPowered,Bool.false_and,ite_false,Bool.false_eq_true,pow_one,cost] using hcost
      · have h := rationalMajorizingSquare_sound (keys.map cost) b.cap b.powered hb hp
          (fun a ha => by obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha; exact hc k hk)
          (by simpa only [pow_one,cost] using hcost)
        simpa [powered,floatThresholdPowered,List.map_map,Function.comp_def] using h
    · exact hcost
  have hp' : 0 ≤ powered := by
    apply le_trans _ hcost'
    apply List.sum_nonneg
    intro a ha
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
    exact pow_nonneg (floatMapLocationDistance_nonneg _ _) _
  by_cases hs0 : scale = 0
  · simp [floatThresholdCalibration,hs0] at he
  · have hs' : 0 < scale := lt_of_le_of_ne hs (Ne.symm hs0)
    by_cases ht : b.cap ≤ |threshold|
    · have heq := Option.some.inj (show some
          (if gaussian then powered/(2*scale^2) else b.powered/scale,
            continuousMajorizedSlack gaussian power scale threshold n b.powered b.cap) =
          some (e,delta) from by simpa [floatThresholdCalibration,hs0,ht,powered] using he)
      have he' : e = (if gaussian then powered/(2*scale^2) else b.powered/scale) :=
        (congrArg Prod.fst heq).symm
      have hd' : delta = continuousMajorizedSlack gaussian power scale threshold n b.powered b.cap :=
        (congrArg Prod.snd heq).symm
      subst e
      subst delta
      have hm := floatThresholdAligned_mixture fmt gaussian power (hpower.imp id And.right)
        scale threshold hs' keys left right n b.powered powered b.cap hp hb hcost ht hcost' hcount hcap
      cases gaussian
      · exact ⟨div_nonneg hp hs,hm⟩
      · exact ⟨div_nonneg hp' (by positivity),hm⟩
    · simp [floatThresholdCalibration,hs0,ht] at he

/-- Native continuous thresholding uses the common sparse-measurement
    constructor with exact floating locations and canonical releases. -/
def makeFloatThreshold [Domain K] [LinearOrder (Domain.Carrier K)]
    [LE A] [FloatCarrier A] [ExactRatCast Q]
    (gaussian : Bool) {power : Nat} (hpower : power = 1 ∨ (gaussian = true ∧ power = 2))
    (domain : MapDomain K (FloatDomain A))
    (metric : L0PInfDistance power (AbsoluteDistance Q))
    (hc : domain.valueDomain.nan = false) (scale threshold : Rat) (hs : 0 ≤ scale) :
    VerifiedMeasurement (MapDomain K (FloatDomain A))
      (L0PInfDistance power (AbsoluteDistance Q)) (List (Domain.Carrier K × A)) :=
  let fmt := FloatCarrier.format (A := A)
  let noise := floatThresholdAt fmt gaussian scale threshold
  let hp : power = 1 ∨ power = 2 := hpower.imp id And.right
  let m := makeThresholdMap (power := power)
    hp gaussian false domain metric
    (show 0 < power ∧ domain.valueDomain.nan = false from
      ⟨by rcases hp with rfl | rfl <;> decide,hc⟩)
    floatMapEmbed noise
    (floatThresholdAt_normalized fmt gaussian scale threshold hs)
    (by intro c; simp [noise,floatThresholdAt,Sampler.run_pure])
    floatMapLocationDistance floatMapLocationDistance_zero floatMapLocationDistance_nonneg
    floatMapLocationDistance_comm (by intro h; contradiction)
    (by
      intro x y d h
      have h' : (letI : DecidableEq (Domain.Carrier K) := Classical.decEq _;
          floatMapClose power x y d) := h
      have he : Classical.decEq (Domain.Carrier K) =
          (inferInstance : DecidableEq (Domain.Carrier K)) := Subsingleton.elim _ _
      rw [he] at h'
      change partitionClose power (mapKeys x y)
        (fun k => floatMapCost (mapLookup x k) (mapLookup y k)) d at h'
      have hcost : (fun k => floatMapCost (mapLookup x k) (mapLookup y k)) =
          fun k => floatMapLocationDistance (alignedMapValue floatMapEmbed 0 x k)
            (alignedMapValue floatMapEmbed 0 y k) := by
        funext k
        exact (floatMapLocationDistance_agrees _ _).symm
      rwa [hcost] at h')
    (floatThresholdCalibration gaussian power scale threshold)
    (fun keys left right n b e delta htotal hcap0 he hcnt hsum hcap =>
      floatThresholdCalibration_sound fmt gaussian power hpower scale threshold hs keys left right n b e delta
        htotal hcap0 he hcnt hsum hcap)
  m.postprocess (List.map (fun kv => (kv.1,FloatCarrier.decode kv.2)))

def makeFloatThresholdFloat [Domain K] [LinearOrder (Domain.Carrier K)]
    [LE A] [FloatCarrier A] [ExactRatCast Q]
    (gaussian : Bool) {power : Nat} (hpower : power = 1 ∨ (gaussian = true ∧ power = 2))
    (domain : MapDomain K (FloatDomain A))
    (metric : L0PInfDistance power (AbsoluteDistance Q))
    (scale : Float) (threshold : Rat) :
    Option (VerifiedMeasurement (MapDomain K (FloatDomain A))
      (L0PInfDistance power (AbsoluteDistance Q)) (List (Domain.Carrier K × A))) :=
  match decodeFloat scale with
  | none => none
  | some s =>
    if hc : domain.valueDomain.nan = false then
      if hs : 0 ≤ s then some (makeFloatThreshold gaussian hpower domain metric hc s threshold hs)
      else none
    else none

end OpenDP
