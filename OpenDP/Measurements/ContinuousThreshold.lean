module

public import OpenDP.Measurements.Threshold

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

def continuousThresholdTailUpper (gaussian : Bool) (scale gap : Rat) : Rat :=
  min 1 (max 0 (shiftedExpUpper (if gaussian then -(gap/scale)^2/2 else -(gap/scale))))

theorem continuousThresholdAt_suppression (fmt : ReleaseFormat) (gaussian : Bool)
    (scale threshold x a : Rat) (hs : 0 < scale) (hx : |x| ≤ a)
    (ht : a ≤ |threshold|) :
    1-slack (continuousThresholdTailUpper gaussian scale (|threshold|-a)) ≤
      (continuousThresholdAt fmt gaussian scale threshold x).law none := by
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
  have ha : 0 ≤ a := (abs_nonneg x).trans hx
  have hgap : 0 ≤ |threshold|-a := sub_nonneg.mpr ht
  have hd : |threshold|-a ≤ |x-threshold| := by
    have h := abs_add_le (threshold-x) x
    rw [sub_add_cancel,abs_sub_comm threshold x] at h
    linarith
  have hreal : ((|threshold|-a : Rat) : ℝ) / (scale : ℝ) ≤
      |((x : ℝ)-(threshold : ℝ))/(scale : ℝ)| := by
    rw [abs_div,abs_of_pos (by exact_mod_cast hs : 0 < (scale : ℝ))]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hd) (by positivity)
  have hbound : Law.mass p.law (continuousThresholdKeep fmt threshold) ≤
      slack (continuousThresholdTailUpper gaussian scale (|threshold|-a)) := by
    rw [hsum]
    unfold continuousThresholdTailUpper slack
    rw [Rat.cast_min,Rat.cast_max,Rat.cast_one,Rat.cast_zero,ENNReal.ofReal_min]
    apply le_min
    · rw [← hsum]
      simpa using Law.mass_le_one_of_probability p.law
        (Sampler.continuousRelease_normalized fmt gaussian x scale (ne_of_gt hs)) _
    · apply hmass.trans
      apply ENNReal.ofReal_le_ofReal
      apply le_trans _ (le_max_right _ _)
      apply le_trans _ (shiftedExpUpper_sound _)
      apply Real.exp_le_exp.mpr
      push_cast at hreal
      cases gaussian
      · simp only [Bool.false_eq_true,ite_false]
        push_cast
        linarith
      · simp only [ite_true]
        push_cast
        have hh : 0 ≤ ((|threshold|-a : Rat) : ℝ)/(scale : ℝ) :=
          div_nonneg (by exact_mod_cast hgap) (by positivity)
        push_cast at hh
        have hsq := pow_le_pow_left₀ hh hreal 2
        rw [sq_abs] at hsq
        linarith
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

end OpenDP
