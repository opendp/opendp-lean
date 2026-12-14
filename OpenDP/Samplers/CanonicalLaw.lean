module

public import OpenDP.Samplers.Canonical
public import OpenDP.Samplers.ContinuousRounding
public import OpenDP.Measurements.CanonicalMeasure
public meta import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

open scoped ENNReal
open MeasureTheory Set

namespace OpenDP.Compact.Sampler

open OpenDP.Canonical OpenDP.Numerics
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

theorem canonicalDecision_range (fmt : ReleaseFormat) (s : Constraints Rat)
    (location scale : Rat) (p : UniformPrefix) (r : Model fmt.val)
    (h : canonicalDecision fmt s location scale p = some r) :
    r ∈ range (roundRelease fmt) := by
  unfold canonicalDecision at h
  split at h
  · unfold roundReleaseInterval at h
    dsimp only at h
    split at h
    · exact ⟨_,Option.some.inj h⟩
    · contradiction
  · contradiction

theorem refinePrefix_range (fmt : ReleaseFormat) (decideAt : UniformPrefix → Option (Model fmt.val))
    (rangeSound : ∀ p r, decideAt p = some r → r ∈ range (roundRelease fmt)) (p q : UniformPrefix) (xs : List OpenDP.Sampling.Byte)
    (r : Model fmt.val)
    (hr : (refinePrefix fmt decideAt p).logical xs =
      some ((r,q),[])) : r ∈ range (roundRelease fmt) := by
  cases hd : decideAt p with
  | some a =>
    rw [refinePrefix_step,hd] at hr
    have ha : a = r := congrArg (fun z => z.1.1) (Option.some.inj hr)
    subst a
    exact rangeSound p r hd
  | none =>
    rw [refinePrefix_step,hd] at hr
    cases xs with
    | nil => contradiction
    | cons b rest =>
      exact refinePrefix_range fmt decideAt rangeSound (p.append b) q rest r hr
termination_by xs.length

theorem refinePrefix_outside (fmt : ReleaseFormat) (decideAt : UniformPrefix → Option (Model fmt.val))
    (rangeSound : ∀ p r, decideAt p = some r → r ∈ range (roundRelease fmt)) (r : Model fmt.val) (q : UniformPrefix)
    (hr : r ∉ range (roundRelease fmt)) :
    (refinePrefix fmt decideAt UniformPrefix.empty).law (r,q) = 0 := by
  unfold law Sampling.denote
  apply tsum_eq_zero_iff.mpr
  intro t
  exact (hr (refinePrefix_range fmt decideAt rangeSound _ q t.val r t.property)).elim

theorem canonicalPrefix_range (fmt : ReleaseFormat) (s : Constraints Rat)
    (location scale : Rat) (p q : UniformPrefix) (xs : List OpenDP.Sampling.Byte)
    (r : Model fmt.val)
    (hr : (refinePrefix fmt (canonicalDecision fmt s location scale) p).logical xs =
      some ((r,q),[])) : r ∈ range (roundRelease fmt) :=
  refinePrefix_range fmt (canonicalDecision fmt s location scale)
    (canonicalDecision_range fmt s location scale) p q xs r hr

theorem canonicalPrefix_outside (fmt : ReleaseFormat) (s : Constraints Rat)
    (location scale : Rat) (r : Model fmt.val) (q : UniformPrefix)
    (hr : r ∉ range (roundRelease fmt)) :
    (canonicalPrefix fmt s location scale).law (r,q) = 0 :=
  refinePrefix_outside fmt (canonicalDecision fmt s location scale)
    (canonicalDecision_range fmt s location scale) r q hr

/-- Restrict the event to actual canonical words, then interpret it in
    the real release space. In particular noncanonical NaNs and negative
    zero do not acquire probability through the interpretation. -/
noncomputable def canonicalRealEvent (fmt : ReleaseFormat) (event : Model fmt.val → Bool) :
    Set ℝ := Model.toReal '' {r | r ∈ range (roundRelease fmt) ∧ event r = true}

theorem canonicalRealEvent_measurable (fmt : ReleaseFormat)
    (event : Model fmt.val → Bool) : MeasurableSet (canonicalRealEvent fmt event) := by
  let _ : Countable (Model fmt.val) := Function.Injective.countable Model.toNatBits_injective
  exact ((Set.to_countable _).image _).measurableSet

theorem canonicalRealEvent_iff (fmt : ReleaseFormat) (event : Model fmt.val → Bool)
    (r : Model fmt.val) (hr : r ∈ range (roundRelease fmt)) :
    Model.toReal r ∈ canonicalRealEvent fmt event ↔ event r = true := by
  constructor
  · rintro ⟨q,⟨hq,he⟩,h⟩
    have heq := release_range_injOn fmt hq hr h
    rwa [heq] at he
  · intro he
    exact ⟨r,⟨hr,he⟩,rfl⟩

theorem canonicalRefinement_mass (fmt : ReleaseFormat) (s : Constraints Rat)
    (hs : s.Valid) (hc : s.fixed < 1/2) (location scale : Rat)
    (decideAt : UniformPrefix → Option (Model fmt.val))
    (sound : ∀ p w r, p.contains w → decideAt p = some r → Model.toReal r = canonicalTarget fmt s location scale w)
    (eventual : ∀ᵐ w : ℝ ∂(volume : Measure ℝ), ∃ n : Nat, ∀ p : UniformPrefix,
      p.contains w → n ≤ p.length → decideAt p ≠ none)
    (rangeSound : ∀ p r, decideAt p = some r → r ∈ range (roundRelease fmt))
    (event : Model fmt.val → Bool) :
    Law.mass (map Prod.fst (refinePrefix fmt decideAt UniformPrefix.empty)).law event =
      noiseMeasure s.toReal ((fun z : ℝ =>
        releaseReal fmt ((location : ℝ)+(scale : ℝ)*z)) ⁻¹'
          canonicalRealEvent fmt event) := by
  classical
  let E := canonicalRealEvent fmt event
  have hE : MeasurableSet E := canonicalRealEvent_measurable fmt event
  let g : ℝ → ℝ≥0∞ := E.indicator (fun _ => 1)
  let f : ℝ → ℝ := fun z => releaseReal fmt ((location : ℝ)+(scale : ℝ)*z)
  have hf : Measurable f := (releaseReal_mono fmt).measurable.comp (by fun_prop)
  unfold map
  rw [OpenDP.mass_bind_pure]
  unfold Law.mass
  have he : (∑' z : Model fmt.val × UniformPrefix,
      if event z.1 then (refinePrefix fmt decideAt UniformPrefix.empty).law z else 0) =
      ∑' z : Model fmt.val × UniformPrefix,
        (refinePrefix fmt decideAt UniformPrefix.empty).law z*g (Model.toReal z.1) := by
    apply tsum_congr
    intro z
    by_cases hz : z.1 ∈ range (roundRelease fmt)
    · have h := canonicalRealEvent_iff fmt event z.1 hz
      cases hh : event z.1
      · have hn : Model.toReal z.1 ∉ E := by
          intro hm
          have he := h.mp hm
          simp [hh] at he
        simp [g,Set.indicator_of_notMem hn]
      · have hm : Model.toReal z.1 ∈ E := h.mpr hh
        simp [g,Set.indicator_of_mem hm]
    · obtain ⟨r,q⟩ := z
      rw [refinePrefix_outside fmt decideAt rangeSound r q hz]
      cases event r <;> simp
  change (∑' z : Model fmt.val × UniformPrefix,
      if event z.1 then (refinePrefix fmt decideAt UniformPrefix.empty).law z else 0) = _
  rw [he,refinePrefix_integral fmt decideAt (canonicalTarget fmt s location scale) sound eventual]
  change (∫⁻ w, UniformPrefix.empty.density w*g (f (quantile s.toReal w))) =
    noiseMeasure s.toReal (f ⁻¹' E)
  have hcell : UniformPrefix.empty.density = fun v =>
      if v ∈ Ico (0 : ℝ) 1 then 1 else 0 := by
    funext v
    simp [UniformPrefix.density,UniformPrefix.contains,UniformPrefix.empty,blockSize,Set.mem_Ico]
  have hfun : (fun w => UniformPrefix.empty.density w*g (f (quantile s.toReal w))) =
      (Ico (0 : ℝ) 1).indicator (fun w => g (f (quantile s.toReal w))) := by
    funext w
    rw [hcell,Set.indicator_apply]
    by_cases hw : w ∈ Ico (0 : ℝ) 1 <;> simp [hw]
  rw [hfun,lintegral_indicator measurableSet_Ico]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
  have hc' : s.toReal.fixed < 1/2 := by
    rw [Constraints.fixed_toReal]
    have hh := Rat.cast_lt (K := ℝ).mpr hc
    norm_num at hh
    exact hh
  have hq := quantile_aemeasurable s.toReal (s.valid_toReal hs) hc'
  have hg : Measurable g := measurable_const.indicator hE
  change (∫⁻ w in Ioo (0 : ℝ) 1, (g ∘ f) (quantile s.toReal w)) = _
  rw [← lintegral_map' (hg.comp hf).aemeasurable hq]
  change (∫⁻ z, g (f z) ∂noiseMeasure s.toReal) = _
  rw [show (fun z => g (f z)) = (f ⁻¹' E).indicator (fun _ => (1 : ℝ≥0∞)) by
    funext z
    simp [g,Set.indicator_apply]]
  rw [lintegral_indicator_const (hE.preimage hf),one_mul]

theorem canonicalRelease_mass (fmt : ReleaseFormat) (s : Constraints Rat)
    (hs : s.Valid) (hc : s.fixed < 1/2) (location scale : Rat) (hscale : 0 < scale)
    (event : Model fmt.val → Bool) :
    Law.mass (canonicalRelease fmt s location scale).law event =
      noiseMeasure s.toReal ((fun z : ℝ =>
        releaseReal fmt ((location : ℝ)+(scale : ℝ)*z)) ⁻¹'
          canonicalRealEvent fmt event) :=
  canonicalRefinement_mass fmt s hs hc location scale (canonicalDecision fmt s location scale)
    (canonicalDecision_sound fmt s hs hc location scale hscale)
    (canonicalDecision_ae fmt s hs hc location scale hscale)
    (canonicalDecision_range fmt s location scale) event

end OpenDP.Compact.Sampler
