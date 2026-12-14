module

public import OpenDP.Samplers.Continuous
public import OpenDP.Samplers.Affine

@[expose] public section

open scoped ENNReal
open MeasureTheory

namespace OpenDP.Compact.Sampler

open OpenDP.Numerics
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- Apply the signed affine transformation to the existing latent prefix. -/
def roundDeviate (fmt : ReleaseFormat) (location scale : Rat) (z : LazyDeviate) : Sampler (Model fmt.val) :=
  let signedScale := if z.negative then -scale else scale
  map Prod.fst (affinePrefix fmt (location+signedScale*z.magnitude.1) signedScale z.magnitude.2)

def continuousRelease (fmt : ReleaseFormat) (gaussian : Bool) (location scale : Rat) : Sampler (Model fmt.val) :=
  (continuousDeviate gaussian).bind (roundDeviate fmt location scale)

theorem roundDeviate_normalized (fmt : ReleaseFormat) (location scale : Rat) (hs : scale ≠ 0)
    (z : LazyDeviate) : (roundDeviate fmt location scale z).Normalized := by
  unfold roundDeviate
  apply map_normalized
  apply affinePrefix_normalized
  split <;> simp_all

theorem continuousRelease_normalized (fmt : ReleaseFormat) (gaussian : Bool) (location scale : Rat) (hs : scale ≠ 0) :
    (continuousRelease fmt gaussian location scale).Normalized :=
  normalized_bind _ _ (continuousDeviate_normalized gaussian)
    (roundDeviate_normalized fmt location scale hs)

private theorem expect_bind {A B : Type} (p : Sampler A) (f : A → Sampler B)
    (g : B → ℝ≥0∞) :
    (∑' b, (p.bind f).law b * g b) =
      ∑' a, p.law a * (∑' b, (f a).law b * g b) := by
  simp_rw [law_bind,← ENNReal.tsum_mul_right,mul_assoc]
  rw [tsum_comm]
  apply tsum_congr
  intro a
  rw [ENNReal.tsum_mul_left]

private theorem expect_map {A B : Type} (p : Sampler A) (f : A → B)
    (g : B → ℝ≥0∞) :
    (∑' b, (map f p).law b * g b) = ∑' a, p.law a * g (f a) := by
  classical
  unfold map
  rw [expect_bind]
  apply tsum_congr
  intro a
  congr 1
  rw [tsum_eq_single (f a)]
  · simp [law_pure]
  · intro b hb
    simp [law_pure,hb]

private theorem sign_law (b : Bool) :
    (expTrial 1 2 (by decide) 0).law b = 1/2 := by
  cases b
  · rw [expTrial_false 1 2 (by decide) (by decide)]
    norm_num
  · rw [expTrial_true 1 2 (by decide) (by decide)]
    norm_num

/-- Unnormalized density on the k-th magnitude cell. Its common factor
    is determined by the verified normalization of the rejection sampler. -/
noncomputable def magnitudeCellDensity (gaussian : Bool) (k : Nat) (w : ℝ) : ℝ≥0∞ :=
  Set.indicator (Set.Ico (0 : ℝ) 1)
    (fun w => ((expCoin 1 1 (by decide)).law false /
      ENNReal.ofReal (magnitudeAcceptance gaussian)) *
      ENNReal.ofReal (Real.exp (if gaussian then -((k : ℝ)+w)^2/2-1/2
        else -((k : ℝ)+w)))) w

theorem magnitudeCellDensity_eq (gaussian : Bool) (k : Nat) (w : ℝ) :
    (∑' p : UniformPrefix, (continuousMagnitude gaussian).law (k,p)*p.density w) =
      magnitudeCellDensity gaussian k w := by
  classical
  by_cases hw : w ∈ Set.Ico (0 : ℝ) 1
  · rw [magnitudeCellDensity,Set.indicator_of_mem hw]
    exact continuousMagnitude_density gaussian k w hw.1 hw.2
  · rw [magnitudeCellDensity,Set.indicator_of_notMem hw]
    have hz (p : UniformPrefix) : p.density w = 0 := by
      have hn : ¬ p.contains w := fun h =>
        let hb := (p.contains_bounds w).1 h
        hw ⟨p.lower_nonneg.trans hb.1,hb.2.trans_le p.upper_le_one⟩
      simp [UniformPrefix.density,hn]
    simp [hz]

/-- Integrating a nonnegative observation of a magnitude cell commutes
    with summation over its possible revealed prefixes. -/
theorem magnitudeCell_integral (gaussian : Bool) (k : Nat)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∑' p : UniformPrefix, (continuousMagnitude gaussian).law (k,p) *
      lintegral volume (fun w => p.density w*g w)) =
      lintegral volume (fun w => magnitudeCellDensity gaussian k w*g w) := by
  calc
    _ = ∑' p : UniformPrefix, lintegral volume (fun w =>
          (continuousMagnitude gaussian).law (k,p)* (p.density w*g w)) := by
      apply tsum_congr
      intro p
      exact (lintegral_const_mul _ (p.measurable_density.mul hg)).symm
    _ = lintegral volume (fun w => ∑' p : UniformPrefix,
          (continuousMagnitude gaussian).law (k,p)*(p.density w*g w)) := by
      symm
      exact lintegral_tsum (fun p =>
        (measurable_const.mul (p.measurable_density.mul hg)).aemeasurable)
    _ = _ := by
      apply lintegral_congr
      intro w
      simp_rw [← mul_assoc]
      rw [ENNReal.tsum_mul_right,magnitudeCellDensity_eq]

private theorem roundDeviate_expectation (fmt : ReleaseFormat) (location scale : Rat) (hs : scale ≠ 0)
    (z : LazyDeviate) (g : ℝ → ℝ≥0∞) :
    (∑' r : (Model fmt.val), (roundDeviate fmt location scale z).law r*g (Model.toReal r)) =
      lintegral volume (fun w => z.magnitude.2.density w *
        g (releaseReal fmt ((location : ℝ)+(if z.negative then -(scale : ℝ) else scale) *
          ((z.magnitude.1 : ℝ)+w)))) := by
  unfold roundDeviate
  rw [expect_map,affinePrefix_integral fmt _ _ (by split <;> simp_all)]
  apply lintegral_congr
  intro w
  have he : ((location + (if z.negative then -scale else scale)*z.magnitude.1 : Rat) : ℝ) +
      ((if z.negative then -scale else scale : Rat) : ℝ)*w =
      (location : ℝ)+(if z.negative then -(scale : ℝ) else scale)*((z.magnitude.1 : ℝ)+w) := by
    cases z.negative
    · simp only [Bool.false_eq_true,ite_false]
      push_cast
      ring
    · simp only [ite_true]
      push_cast
      ring
  rw [he]

/-- Complete release law in unit cells of the signed latent real. This
    statement gives every output probability by taking a singleton
    observation, without any further claims about the entropy trace.
    The remaining analytic step is to combine the translated unit
    integrals into the standard continuous Laplace/Gaussian integral. -/
theorem continuousRelease_expectation (fmt : ReleaseFormat) (gaussian : Bool) (location scale : Rat)
    (hs : scale ≠ 0) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∑' r : (Model fmt.val), (continuousRelease fmt gaussian location scale).law r*g (Model.toReal r)) =
      ∑' k : Nat, ∑' b : Bool, (1/2 : ℝ≥0∞) *
        lintegral volume (fun w => magnitudeCellDensity gaussian k w *
          g (releaseReal fmt ((location : ℝ)+(if b then -(scale : ℝ) else scale)*((k : ℝ)+w)))) := by
  let f (k : Nat) (b : Bool) (w : ℝ) :=
    g (releaseReal fmt ((location : ℝ)+(if b then -(scale : ℝ) else scale)*((k : ℝ)+w)))
  have hf (k : Nat) (b : Bool) : Measurable (f k b) :=
    hg.comp ((releaseReal_mono fmt).measurable.comp (by fun_prop))
  unfold continuousRelease continuousDeviate
  rw [expect_bind,expect_bind]
  simp_rw [expect_map,roundDeviate_expectation fmt location scale hs,sign_law]
  rw [tsum_prod']
  apply tsum_congr
  intro k
  change (∑' p : UniformPrefix, (continuousMagnitude gaussian).law (k,p) *
      ∑' b : Bool, (1/2 : ℝ≥0∞)*lintegral volume (fun w => p.density w*f k b w)) = _
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  apply tsum_congr
  intro b
  calc
    _ = (1/2 : ℝ≥0∞) * (∑' p : UniformPrefix, (continuousMagnitude gaussian).law (k,p) *
          lintegral volume (fun w => p.density w*f k b w)) := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro p
      exact mul_left_comm _ _ _
    _ = _ := by rw [magnitudeCell_integral gaussian k (f k b) (hf k b)]

/-- Every successful finite trace returns a word in the range of the
    canonical rounding function. This rules out NaNs, infinities and
    the alternate zero encoding, not merely their real interpretations. -/
private theorem affinePrefix_range (fmt : ReleaseFormat) (location scale : Rat) (p q : UniformPrefix)
    (xs : List OpenDP.Sampling.Byte) (r : (Model fmt.val))
    (hr : (affinePrefix fmt location scale p).logical xs = some ((r,q),[])) :
    r ∈ Set.range (roundRelease fmt) := by
  cases hd : affineDecision fmt location scale p with
  | some a =>
    rw [affinePrefix_step,hd] at hr
    have ha : a = r := congrArg (fun z => z.1.1) (Option.some.inj hr)
    subst a
    unfold affineDecision roundReleaseInterval at hd
    change (if roundRelease fmt (affineLower location scale p) =
      roundRelease fmt (affineUpper location scale p) then
      some (roundRelease fmt (affineLower location scale p)) else none) = some r at hd
    split at hd
    · exact ⟨_,Option.some.inj hd⟩
    · contradiction
  | none =>
    rw [affinePrefix_step,hd] at hr
    cases xs with
    | nil => contradiction
    | cons b rest =>
      exact affinePrefix_range fmt location scale (p.append b) q rest r hr
termination_by xs.length

private theorem affinePrefix_outside (fmt : ReleaseFormat) (location scale : Rat) (p q : UniformPrefix)
    (r : (Model fmt.val)) (hr : r ∉ Set.range (roundRelease fmt)) :
    (affinePrefix fmt location scale p).law (r,q) = 0 := by
  unfold law Sampling.denote
  apply tsum_eq_zero_iff.mpr
  intro t
  exact (hr (affinePrefix_range fmt location scale p q t.val r t.property)).elim

theorem continuousRelease_outside (fmt : ReleaseFormat) (gaussian : Bool) (location scale : Rat)
    (r : (Model fmt.val)) (hr : r ∉ Set.range (roundRelease fmt)) :
    (continuousRelease fmt gaussian location scale).law r = 0 := by
  classical
  unfold continuousRelease roundDeviate map
  rw [law_bind]
  apply tsum_eq_zero_iff.mpr
  intro z
  rw [law_bind]
  have hz (a : (Model fmt.val) × UniformPrefix) :
      (affinePrefix fmt (location+(if z.negative then -scale else scale)*z.magnitude.1)
        (if z.negative then -scale else scale) z.magnitude.2).law a *
        (pure a.1).law r = 0 := by
    by_cases he : r = a.1
    · subst r
      obtain ⟨b,p⟩ := a
      rw [affinePrefix_outside fmt _ _ _ _ _ hr,zero_mul]
    · simp [law_pure,he]
  simp only [hz,tsum_zero,mul_zero]

/-- The real interpretation is injective on the released words.
    Privacy of the real interpretation therefore suffices for privacy
    of the actual output bits. -/
theorem release_range_injOn (fmt : ReleaseFormat) : Set.InjOn Model.toReal (Set.range (roundRelease fmt)) := by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h
  apply roundRelease_eq_of_real_eq fmt
  simpa only [roundRelease_real] using h

theorem continuousRelease_word_law (fmt : ReleaseFormat) (gaussian : Bool) (location scale : Rat)
    (hs : scale ≠ 0) (r : (Model fmt.val)) (hr : r ∈ Set.range (roundRelease fmt)) :
    (continuousRelease fmt gaussian location scale).law r =
      ∑' k : Nat, ∑' b : Bool, (1/2 : ℝ≥0∞) *
        lintegral volume (fun w => magnitudeCellDensity gaussian k w *
          (Set.indicator {Model.toReal r} (fun _ : ℝ => (1 : ℝ≥0∞)))
            (releaseReal fmt ((location : ℝ)+(if b then -(scale : ℝ) else scale)*((k : ℝ)+w)))) := by
  classical
  let g : ℝ → ℝ≥0∞ := Set.indicator {Model.toReal r} (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator (measurableSet_singleton _)
  rw [← continuousRelease_expectation fmt gaussian location scale hs g hg]
  symm
  rw [tsum_eq_single r]
  · simp [g]
  · intro y hy
    by_cases h : y ∈ Set.range (roundRelease fmt)
    · have hn : Model.toReal y ≠ Model.toReal r :=
        fun he => hy (release_range_injOn fmt h hr he)
      simp [g,hn]
    · rw [continuousRelease_outside fmt gaussian location scale y h,zero_mul]

/-- Uniform noise on a rational half-open interval, rounded by the existing
    exact affine-prefix sampler. -/
def uniformIntervalRelease (fmt : ReleaseFormat) (lo width : Rat) :
    Sampler (Model fmt.val) :=
  map Prod.fst (affinePrefix fmt lo width UniformPrefix.empty)

theorem uniformIntervalRelease_normalized (fmt : ReleaseFormat) (lo width : Rat)
    (hw : 0 < width) : (uniformIntervalRelease fmt lo width).Normalized :=
  map_normalized _ _ (affinePrefix_normalized fmt lo width (ne_of_gt hw) _)

theorem uniformIntervalRelease_outside (fmt : ReleaseFormat) (lo width : Rat)
    (r : Model fmt.val) (hr : r ∉ Set.range (roundRelease fmt)) :
    (uniformIntervalRelease fmt lo width).law r = 0 := by
  classical
  unfold uniformIntervalRelease map
  rw [law_bind]
  apply tsum_eq_zero_iff.mpr
  rintro ⟨a,p⟩
  by_cases h : r = a
  · subst a
    rw [affinePrefix_outside fmt lo width _ p r hr,zero_mul]
  · simp [law_pure,h]

/-- The rounded word law is normalized Lebesgue measure of its rounding
    cell intersected with the original interval. This includes saturation
    and avoids a separate analysis of floating-point rounding cells. -/
theorem uniformIntervalRelease_law (fmt : ReleaseFormat) (lo width : Rat)
    (hw : 0 < width) (r : Model fmt.val) (hr : r ∈ Set.range (roundRelease fmt)) :
    (uniformIntervalRelease fmt lo width).law r =
      ENNReal.ofReal ((width : ℝ)⁻¹) *
        volume (Set.Ico (lo : ℝ) ((lo : ℝ)+width) ∩
          (releaseReal fmt ⁻¹' {Model.toReal r})) := by
  classical
  let p := uniformIntervalRelease fmt lo width
  let g : ℝ → ℝ≥0∞ := Set.indicator {Model.toReal r} (fun _ => 1)
  have hpoint : (∑' a, p.law a * g (Model.toReal a)) = p.law r := by
    rw [tsum_eq_single r]
    · simp [g]
    · intro a ha
      by_cases hm : a ∈ Set.range (roundRelease fmt)
      · have hn : Model.toReal a ≠ Model.toReal r :=
          fun h => ha (release_range_injOn fmt hm hr h)
        simp [g,hn]
      · rw [show p.law a = 0 from uniformIntervalRelease_outside _ _ _ _ hm,zero_mul]
  rw [← hpoint]
  change (∑' a, (map Prod.fst (affinePrefix fmt lo width UniformPrefix.empty)).law a *
      g (Model.toReal a)) = _
  rw [expect_map,affinePrefix_integral fmt lo width (ne_of_gt hw)]
  let S := Set.Ico (lo : ℝ) ((lo : ℝ)+width) ∩
    (releaseReal fmt ⁻¹' {Model.toReal r})
  let f := fun v : ℝ => (lo : ℝ)+(width : ℝ)*v
  have hw' : 0 < (width : ℝ) := by exact_mod_cast hw
  have hcell : UniformPrefix.empty.density = fun v =>
      if v ∈ Set.Ico (0 : ℝ) 1 then 1 else 0 := by
    funext v
    simp [UniformPrefix.density,UniformPrefix.contains,UniformPrefix.empty,blockSize,Set.mem_Ico]
  have hpre (v : ℝ) : v ∈ f ⁻¹' S ↔
      v ∈ Set.Ico (0 : ℝ) 1 ∧ releaseReal fmt (f v) = Model.toReal r := by
    change ((lo : ℝ) ≤ f v ∧ f v < (lo : ℝ)+width) ∧
      releaseReal fmt (f v) = Model.toReal r ↔ _
    dsimp [f]
    simp only [Set.mem_Ico]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      exact ⟨⟨by nlinarith,by nlinarith⟩,h₃⟩
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      exact ⟨⟨by nlinarith,by nlinarith⟩,h₃⟩
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hS : MeasurableSet S := measurableSet_Ico.inter
    ((measurableSet_singleton _).preimage (releaseReal_mono fmt).measurable)
  have hfun : (fun w => UniformPrefix.empty.density w * g (releaseReal fmt (f w))) =
      (f ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext w
    rw [hcell,Set.indicator_apply,hpre]
    by_cases h₁ : w ∈ Set.Ico (0 : ℝ) 1 <;>
      by_cases h₂ : releaseReal fmt (f w) = Model.toReal r <;>
      simp [h₁,h₂,g]
  change (∫⁻ w, UniformPrefix.empty.density w * g (releaseReal fmt (f w))) = _
  rw [hfun,lintegral_indicator_const (hS.preimage hf)]
  simp only [one_mul]
  have hsplit : f ⁻¹' S = ((width : ℝ)*·) ⁻¹' ((·+(lo : ℝ)) ⁻¹' S) := by
    ext w
    simp [f,add_comm]
  rw [hsplit,Real.volume_preimage_mul_left (ne_of_gt hw'),abs_of_pos (inv_pos.mpr hw')]
  have hshift := measurePreserving_add_right volume (lo : ℝ)
  rw [hshift.measure_preimage hS.nullMeasurableSet]

/-- Domination of a narrower uniform interval by a containing wider one,
    after exact rounding, with the ratio of widths as likelihood bound. -/
theorem uniformIntervalRelease_point (fmt : ReleaseFormat) (lo width lo' width' : Rat)
    (hw : 0 < width) (hw' : 0 < width')
    (hlo : lo' ≤ lo) (hhi : lo+width ≤ lo'+width') (z : Model fmt.val) :
    (uniformIntervalRelease fmt lo width).law z ≤
      ENNReal.ofReal ((width' : ℝ)/(width : ℝ)) *
        (uniformIntervalRelease fmt lo' width').law z := by
  by_cases hr : z ∈ Set.range (roundRelease fmt)
  · rw [uniformIntervalRelease_law _ _ _ hw _ hr,
      uniformIntervalRelease_law _ _ _ hw' _ hr,← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    have hwidth : (width' : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hw')
    rw [show (width' : ℝ)/(width : ℝ)*(width' : ℝ)⁻¹ = (width : ℝ)⁻¹ by
      field_simp]
    apply mul_le_mul' le_rfl
    apply measure_mono
    have hl : (lo' : ℝ) ≤ lo := by exact_mod_cast hlo
    have hh : (lo : ℝ)+width ≤ (lo' : ℝ)+width' := by exact_mod_cast hhi
    intro v hv
    exact ⟨⟨hl.trans hv.1.1,hv.1.2.trans_le hh⟩,hv.2⟩
  · rw [uniformIntervalRelease_outside _ _ _ _ hr]
    exact bot_le

#print axioms uniformIntervalRelease_law
#print axioms uniformIntervalRelease_point


/-- Density of the signed real conditional on a revealed magnitude cell.
    The transformation from the fraction is a unit translation or reflection. -/
noncomputable def LazyDeviate.density (z : LazyDeviate) (u : ℝ) : ℝ≥0∞ :=
  z.magnitude.2.density ((if z.negative then -u else u) - z.magnitude.1)

theorem LazyDeviate.measurable_density (z : LazyDeviate) : Measurable z.density := by
  unfold LazyDeviate.density
  apply z.magnitude.2.measurable_density.comp
  cases z.negative <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

private def signedCell (z : LazyDeviate) (w : ℝ) : ℝ :=
  if z.negative then -((z.magnitude.1 : ℝ)+w) else (z.magnitude.1 : ℝ)+w

private theorem signedCell_preserving (z : LazyDeviate) :
    MeasurePreserving (signedCell z) volume volume := by
  cases h : z.negative
  · have he : signedCell z = fun w : ℝ => (z.magnitude.1 : ℝ)+w := by
      funext w
      simp [signedCell,h]
    rw [he]
    exact measurePreserving_add_left volume (z.magnitude.1 : ℝ)
  · have he : signedCell z = (fun x : ℝ => -x) ∘ (fun w : ℝ => (z.magnitude.1 : ℝ)+w) := by
      funext w
      simp [signedCell,h]
    rw [he]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).comp
      (measurePreserving_add_left volume (z.magnitude.1 : ℝ))

private theorem density_signedCell (z : LazyDeviate) (w : ℝ) :
    z.density (signedCell z w) = z.magnitude.2.density w := by
  unfold LazyDeviate.density signedCell
  cases z.negative <;> simp

theorem LazyDeviate.density_integral (z : LazyDeviate) :
    lintegral volume z.density = 1 := by
  rw [← (signedCell_preserving z).lintegral_comp z.measurable_density]
  simp_rw [density_signedCell]
  exact z.magnitude.2.density_integral

theorem roundDeviate_real_expectation (fmt : ReleaseFormat) (location scale : Rat)
    (hs : scale ≠ 0) (z : LazyDeviate) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∑' r : Model fmt.val, (roundDeviate fmt location scale z).law r * g (Model.toReal r)) =
      lintegral volume (fun u => z.density u *
        g (releaseReal fmt ((location : ℝ)+(scale : ℝ)*u))) := by
  rw [roundDeviate_expectation fmt location scale hs]
  let f (u : ℝ) := z.density u * g (releaseReal fmt ((location : ℝ)+(scale : ℝ)*u))
  have hf : Measurable f := z.measurable_density.mul
    (hg.comp ((releaseReal_mono fmt).measurable.comp (by fun_prop)))
  change _ = lintegral volume f
  rw [← (signedCell_preserving z).lintegral_comp hf]
  apply lintegral_congr
  intro w
  dsimp [f]
  rw [density_signedCell]
  congr 2
  unfold signedCell
  cases z.negative
  · simp
  · simp
    congr 1
    ring

theorem roundDeviate_outside (fmt : ReleaseFormat) (location scale : Rat)
    (z : LazyDeviate) (r : Model fmt.val) (hr : r ∉ Set.range (roundRelease fmt)) :
    (roundDeviate fmt location scale z).law r = 0 := by
  classical
  unfold roundDeviate map
  rw [law_bind]
  apply tsum_eq_zero_iff.mpr
  rintro ⟨a,p⟩
  by_cases h : r = a
  · subst a
    rw [affinePrefix_outside fmt _ _ _ _ r hr,zero_mul]
  · simp [law_pure,h]

/-- Real observation of an actual release word, including words outside
    the range of canonical rounding. -/
noncomputable def releaseWordIndicator (fmt : ReleaseFormat) (r : Model fmt.val)
    (v : ℝ) : ℝ≥0∞ := by
  classical
  exact if r ∈ Set.range (roundRelease fmt) then
    Set.indicator {Model.toReal r} (fun _ => 1) (releaseReal fmt v) else 0

theorem releaseWordIndicator_measurable (fmt : ReleaseFormat) (r : Model fmt.val) :
    Measurable (releaseWordIndicator fmt r) := by
  classical
  unfold releaseWordIndicator
  split
  · exact (measurable_const.indicator (measurableSet_singleton _)).comp
      (releaseReal_mono fmt).measurable
  · exact measurable_const

theorem roundDeviate_word_law (fmt : ReleaseFormat) (location scale : Rat)
    (hs : scale ≠ 0) (z : LazyDeviate) (r : Model fmt.val) :
    (roundDeviate fmt location scale z).law r =
      lintegral volume (fun u => z.density u *
        releaseWordIndicator fmt r ((location : ℝ)+(scale : ℝ)*u)) := by
  classical
  by_cases hr : r ∈ Set.range (roundRelease fmt)
  · let g : ℝ → ℝ≥0∞ := Set.indicator {Model.toReal r} (fun _ => 1)
    have hg : Measurable g := measurable_const.indicator (measurableSet_singleton _)
    simp only [releaseWordIndicator,ite_eq_left hr]
    change _ = lintegral volume (fun u => z.density u *
      g (releaseReal fmt ((location : ℝ)+(scale : ℝ)*u)))
    rw [← roundDeviate_real_expectation fmt location scale hs z g hg]
    symm
    rw [tsum_eq_single r]
    · simp [g]
    · intro a ha
      by_cases hm : a ∈ Set.range (roundRelease fmt)
      · have hn : Model.toReal a ≠ Model.toReal r :=
          fun he => ha (release_range_injOn fmt hm hr he)
        simp [g,hn]
      · rw [roundDeviate_outside fmt location scale z a hm,zero_mul]
  · simp [releaseWordIndicator,hr,roundDeviate_outside fmt location scale z r hr]

#print axioms roundDeviate_word_law
#print axioms LazyDeviate.density_integral


end OpenDP.Compact.Sampler
