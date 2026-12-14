module

public import OpenDP.Measurements.CanonicalEventBound
public import OpenDP.Measurements.CanonicalMeasureShift
public import OpenDP.Samplers.CanonicalLaw

@[expose] public section

namespace OpenDP.Canonical

open Set MeasureTheory
open scoped ENNReal NNReal
open OpenDP.Numerics
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

theorem noiseMeasure_shift_bound (s : Constraints Rat) (hs : s.Valid)
    (hc0 : 0 < s.fixed) (hc : s.fixed < 1/2) (a : Rat) (ha : 0 ≤ a)
    (d : ℝ) (hd : |d| ≤ 1) (E : Set ℝ) (hE : MeasurableSet E) :
    noiseMeasure s.toReal ((fun z : ℝ => z-d) ⁻¹' E) ≤
      ENNReal.ofReal (1+(a : ℝ))*noiseMeasure s.toReal E+
        slack (profile s a) := by
  let t := s.toReal
  have hv := s.valid_toReal hs
  have hw : t.fixed < 1/2 := by
    change s.toReal.fixed < 1/2
    rw [Constraints.fixed_toReal]
    have hh := Rat.cast_lt (K := ℝ).mpr hc
    norm_num at hh
    exact hh
  have ha' : 0 ≤ (a : ℝ) := by exact_mod_cast ha
  have positive (b : ℝ) (hb : 0 ≤ b) (hb1 : b ≤ 1) (S : Set ℝ) (hS : MeasurableSet S) :
      noiseMeasure t ((fun z : ℝ => z-b) ⁻¹' S) ≤
        ENNReal.ofReal (1+(a : ℝ))*noiseMeasure t S+slack (profile s a) := by
    have h := subunitShift_event_bound s hs hc0 hc a ha b hb hb1 S hS
    dsimp only at h
    rw [shiftStieltjes_eq_map t hv hw b,shiftStieltjes_eq_map t hv hw 0,
      Measure.map_apply (by fun_prop) hS,Measure.map_apply (by fun_prop) hS] at h
    simp only [sub_zero] at h
    change noiseMeasure t ((fun z : ℝ => z-b) ⁻¹' S) ≤ _ * noiseMeasure t S + _ at h
    let r : ℝ≥0 := ⟨1+(a : ℝ),add_nonneg zero_le_one ha'⟩
    change noiseMeasure t ((fun z : ℝ => z-b) ⁻¹' S) ≤
      (r : ℝ≥0∞)*noiseMeasure t S+ENNReal.ofReal (profile s a : ℝ) at h
    have hr : ENNReal.ofReal (1+(a : ℝ)) = (r : ℝ≥0∞) := by
      change ENNReal.ofReal (r : ℝ) = (r : ℝ≥0∞)
      exact ENNReal.ofReal_coe_nnreal
    rw [hr]
    exact h
  by_cases h : 0 ≤ d
  · exact positive d h (by rwa [abs_of_nonneg h] at hd) E hE
  · have hd0 : 0 ≤ -d := by linarith
    have hd1 : -d ≤ 1 := by rwa [abs_of_neg (lt_of_not_ge h)] at hd
    let S := (fun z : ℝ => -z) ⁻¹' E
    have hS : MeasurableSet S := hE.preimage measurable_neg
    have hh := positive (-d) hd0 hd1 S hS
    have he : (fun z : ℝ => -z) ⁻¹' ((fun z : ℝ => z-d) ⁻¹' E) =
        (fun z : ℝ => z-(-d)) ⁻¹' S := by
      ext z
      change -z-d ∈ E ↔ -(z-(-d)) ∈ E
      rw [show -z-d = -(z-(-d)) by ring]
    rw [← he,noiseMeasure_reflect_event t hv hw _
      (hE.preimage (by fun_prop)),noiseMeasure_reflect_event t hv hw E hE] at hh
    exact hh

theorem canonicalRelease_event_bound (fmt : ReleaseFormat) (s : Constraints Rat)
    (hs : s.Valid) (hc0 : 0 < s.fixed) (hc : s.fixed < 1/2)
    (x y scale : Rat) (hscale : 0 < scale) (hd : |x-y| ≤ scale)
    (e : Rat) (he : 0 ≤ e) (event : Model fmt.val → Bool) :
    Law.mass (Compact.Sampler.canonicalRelease fmt s x scale).law event ≤
      ENNReal.ofReal (Real.exp (e : ℝ))*
        Law.mass (Compact.Sampler.canonicalRelease fmt s y scale).law event+
        slack (profile s (slopeLower e)) := by
  rw [Compact.Sampler.canonicalRelease_mass fmt s hs hc x scale hscale,
    Compact.Sampler.canonicalRelease_mass fmt s hs hc y scale hscale]
  let d : ℝ := ((y : ℝ)-(x : ℝ))/(scale : ℝ)
  have hsr : 0 < (scale : ℝ) := by exact_mod_cast hscale
  have hdist : |(x : ℝ)-(y : ℝ)| ≤ (scale : ℝ) := by exact_mod_cast hd
  have hd' : |d| ≤ 1 := by
    dsimp [d]
    rw [abs_div,abs_of_pos hsr,abs_sub_comm]
    exact (div_le_one hsr).mpr hdist
  let F : Set ℝ := Compact.Sampler.canonicalRealEvent fmt event
  let E := (fun z : ℝ => releaseReal fmt ((y : ℝ)+(scale : ℝ)*z)) ⁻¹' F
  have hE : MeasurableSet E := (Compact.Sampler.canonicalRealEvent_measurable fmt event).preimage
    ((releaseReal_mono fmt).measurable.comp (by fun_prop))
  have h := noiseMeasure_shift_bound s hs hc0 hc (slopeLower e) (slopeLower_nonneg e) d hd' E hE
  have heq : (fun z : ℝ => z-d) ⁻¹' E =
      (fun z : ℝ => releaseReal fmt ((x : ℝ)+(scale : ℝ)*z)) ⁻¹' F := by
    ext z
    change releaseReal fmt ((y : ℝ)+(scale : ℝ)*(z-d)) ∈ F ↔
      releaseReal fmt ((x : ℝ)+(scale : ℝ)*z) ∈ F
    have hval : (y : ℝ)+(scale : ℝ)*(z-d) = (x : ℝ)+(scale : ℝ)*z := by
      dsimp [d]
      field_simp; ring
    rw [hval]
  rw [heq] at h
  apply h.trans
  apply add_le_add _ le_rfl
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  linarith [slopeLower_sound e he]

theorem compiledProfile_release_sound (fmt : ReleaseFormat) (s : Constraints Rat)
    (hs : s.Valid) (hc0 : 0 < s.fixed) (hc : s.fixed < 1/2)
    (x y scale : Rat) (hscale : 0 < scale) (hd : |x-y| ≤ scale) :
    (compiledProfile s).Holds
      (Compact.Sampler.canonicalRelease fmt s x scale).law
      (Compact.Sampler.canonicalRelease fmt s y scale).law := by
  apply compiledProfile_sound s hs hc0.le _ _
    (Compact.Sampler.canonicalRelease_normalized fmt s hs hc x scale hscale)
  exact canonicalRelease_event_bound fmt s hs hc0 hc x y scale hscale hd

#print axioms canonicalRelease_event_bound
#print axioms compiledProfile_release_sound

end OpenDP.Canonical
