module

public import OpenDP.Samplers.ContinuousRounding
public meta import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public meta import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public meta import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

open scoped ENNReal
open MeasureTheory

namespace OpenDP.Compact.Sampler

open OpenDP.Numerics
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- A symmetric unnormalized density. The extra constant in the Gaussian
    exponent comes from the geometric rejection proposal and cancels
    in every likelihood ratio. -/
noncomputable def noiseWeight (gaussian : Bool) (z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (if gaussian then -z^2/2-1/2 else -|z|))

theorem noiseWeight_measurable (gaussian : Bool) : Measurable (noiseWeight gaussian) := by
  cases gaussian
  · change Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (-|z|)))
    fun_prop
  · change Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (-z^2/2-1/2)))
    fun_prop

theorem noiseWeight_neg (gaussian : Bool) (z : ℝ) :
    noiseWeight gaussian (-z) = noiseWeight gaussian z := by
  simp [noiseWeight,abs_neg]

noncomputable def noiseConstant (gaussian : Bool) : ℝ≥0∞ :=
  (1/2 : ℝ≥0∞) * ((expCoin 1 1 (by decide)).law false /
    ENNReal.ofReal (magnitudeAcceptance gaussian))

/-- Unit cells partition the nonnegative half-line. -/
private theorem unitCells :
    (⋃ k : Nat, Set.Ico (k : ℝ) ((k : ℝ)+1)) = Set.Ici 0 := by
  ext x
  constructor
  · intro hx
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx
    exact (Nat.cast_nonneg k).trans hk.1
  · intro hx
    exact Set.mem_iUnion.mpr ⟨⌊x⌋₊,Nat.floor_le hx,Nat.lt_floor_add_one x⟩

private theorem unitCells_disjoint :
    Pairwise (fun i j : Nat => Disjoint (Set.Ico (i : ℝ) ((i : ℝ)+1)) (Set.Ico (j : ℝ) ((j : ℝ)+1))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  have hne : i < j ∨ j < i := lt_or_gt_of_ne hij
  rcases hne with h | h
  · have h' : (i : ℝ)+1 ≤ j := by exact_mod_cast h
    exact (not_lt_of_ge (h'.trans hj.1)) hi.2
  · have h' : (j : ℝ)+1 ≤ i := by exact_mod_cast h
    exact (not_lt_of_ge (h'.trans hi.1)) hj.2

/-- The density on each proposal cell is the same global weight.
    Translating each interval then summing removes the implementation's
    integer/fraction split from the mathematical specification. -/
private theorem halfLine_integral (gaussian : Bool) (g : ℝ → ℝ≥0∞)
    (hg : Measurable g) :
    (∑' k : Nat, (1/2 : ℝ≥0∞) *
      lintegral volume (fun w => magnitudeCellDensity gaussian k w*g ((k : ℝ)+w))) =
      noiseConstant gaussian * lintegral (volume.restrict (Set.Ici 0))
        (fun z => noiseWeight gaussian z*g z) := by
  let C := (expCoin 1 1 (by decide)).law false /
    ENNReal.ofReal (magnitudeAcceptance gaussian)
  let f (z : ℝ) := noiseWeight gaussian z*g z
  have hf : Measurable f := (noiseWeight_measurable gaussian).mul hg
  have hcell (k : Nat) :
      lintegral volume (fun w => magnitudeCellDensity gaussian k w*g ((k : ℝ)+w)) =
        C * lintegral (volume.restrict (Set.Ico (k : ℝ) ((k : ℝ)+1))) f := by
    have he (w : ℝ) :
        magnitudeCellDensity gaussian k w*g ((k : ℝ)+w) =
          C * Set.indicator (Set.Ico (0 : ℝ) 1) (fun w => f ((k : ℝ)+w)) w := by
      by_cases hw : w ∈ Set.Ico (0 : ℝ) 1
      · rw [magnitudeCellDensity,Set.indicator_of_mem hw,Set.indicator_of_mem hw]
        have hn : 0 ≤ (k : ℝ)+w := add_nonneg (Nat.cast_nonneg k) hw.1
        simp only [f,noiseWeight,abs_of_nonneg hn,C,mul_assoc]
      · rw [magnitudeCellDensity,Set.indicator_of_notMem hw,Set.indicator_of_notMem hw,
          zero_mul,mul_zero]
    simp_rw [he]
    have hm : Measurable (fun w : ℝ => f ((k : ℝ)+w)) := hf.comp (by fun_prop)
    rw [lintegral_const_mul C (hm.indicator measurableSet_Ico),
      lintegral_indicator measurableSet_Ico]
    congr 1
    let shift (w : ℝ) := (k : ℝ)+w
    have hshift : MeasurePreserving shift volume volume := measurePreserving_add_left volume _
    have hpre : shift ⁻¹' Set.Ico (k : ℝ) ((k : ℝ)+1) = Set.Ico (0 : ℝ) 1 := by
      ext w
      simp only [Set.mem_preimage,Set.mem_Ico,shift]
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    rw [← hpre]
    exact hshift.setLIntegral_comp_preimage measurableSet_Ico hf
  simp_rw [hcell,← mul_assoc]
  rw [ENNReal.tsum_mul_left,← lintegral_iUnion (fun _ => measurableSet_Ico)
    unitCells_disjoint f,unitCells]
  rfl

/-- Reflection uses the same positive-half-line density. The common
    endpoint zero is a null singleton. -/
private theorem reflectHalf (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    lintegral (volume.restrict (Set.Ici (0 : ℝ))) (fun z => f (-z)) =
      lintegral (volume.restrict (Set.Iio (0 : ℝ))) f := by
  have hn : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    Measure.measurePreserving_neg volume
  have he : (fun x : ℝ => -x) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici 0 := by
    ext x
    simp
  rw [← he,hn.setLIntegral_comp_preimage measurableSet_Iic hf,
    Measure.restrict_congr_set Iio_ae_eq_Iic]

/-- The rounded continuous law has no dependence on proposal cells,
    prefix length, or rejection decisions. -/
theorem continuousRelease_integral (fmt : ReleaseFormat) (gaussian : Bool) (location scale : Rat)
    (hs : scale ≠ 0) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∑' r : (Model fmt.val), (continuousRelease fmt gaussian location scale).law r*g (Model.toReal r)) =
      noiseConstant gaussian * lintegral volume (fun z =>
        noiseWeight gaussian z*g (releaseReal fmt ((location : ℝ)+(scale : ℝ)*z))) := by
  let h (z : ℝ) := g (releaseReal fmt ((location : ℝ)+(scale : ℝ)*z))
  have hh : Measurable h := hg.comp ((releaseReal_mono fmt).measurable.comp (by fun_prop))
  have hhneg : Measurable (fun z : ℝ => h (-z)) := hh.comp measurable_neg
  rw [continuousRelease_expectation fmt gaussian location scale hs g hg]
  simp_rw [tsum_fintype,Fintype.sum_bool]
  rw [tsum_add]
  have he (k : Nat) (w : ℝ) :
      g (releaseReal fmt ((location : ℝ)+ -(scale : ℝ)*((k : ℝ)+w))) = h (-((k : ℝ)+w)) := by
    unfold h
    congr 2
    ring
  simp only [Bool.false_eq_true,ite_false]
  change ((∑' k : Nat, (1/2 : ℝ≥0∞)*lintegral volume (fun w => magnitudeCellDensity gaussian k w*g (releaseReal fmt ((location : ℝ)+ -(scale : ℝ)*((k : ℝ)+w))))) + (∑' k : Nat, (1/2 : ℝ≥0∞)*lintegral volume (fun w => magnitudeCellDensity gaussian k w*h ((k : ℝ)+w)))) = _
  simp_rw [he]
  rw [halfLine_integral gaussian _ hhneg,halfLine_integral gaussian _ hh,← mul_add]
  congr 1
  let f (z : ℝ) := noiseWeight gaussian z*h z
  have hf : Measurable f := (noiseWeight_measurable gaussian).mul hh
  have hneg : (fun z : ℝ => noiseWeight gaussian z*h (-z)) = fun z => f (-z) := by
    funext z
    simp [f,noiseWeight_neg]
  rw [hneg,reflectHalf f hf,add_comm]
  change lintegral (volume.restrict (Set.Ici (0 : ℝ))) f + lintegral (volume.restrict (Set.Iio (0 : ℝ))) f = lintegral volume f
  simpa only [Set.compl_Ici] using (lintegral_add_compl (μ := (volume : Measure ℝ)) f (measurableSet_Ici (a := (0 : ℝ))))

/-- The normalizing constant is justified by the sampler rather than
    evaluated by the implementation. -/
theorem noiseWeight_normalized (gaussian : Bool) :
    noiseConstant gaussian * lintegral volume (noiseWeight gaussian) = 1 := by
  have h := continuousRelease_integral release64 gaussian 0 1 (by norm_num)
    (fun _ => 1) measurable_const
  simp only [mul_one] at h
  rw [continuousRelease_normalized release64 gaussian 0 1 (by norm_num)] at h
  exact h.symm

/-- Recenter the continuous law at a second input without changing the
    released event. The same shift identity serves both mechanisms. -/
theorem continuousRelease_shift (fmt : ReleaseFormat) (gaussian : Bool) (x y scale : Rat)
    (hs : scale ≠ 0) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∑' r : (Model fmt.val), (continuousRelease fmt gaussian y scale).law r*g (Model.toReal r)) =
      noiseConstant gaussian * lintegral volume (fun z =>
        noiseWeight gaussian (z+((x : ℝ)-(y : ℝ))/(scale : ℝ)) *
        g (releaseReal fmt ((x : ℝ)+(scale : ℝ)*z))) := by
  let d : ℝ := ((x : ℝ)-(y : ℝ))/(scale : ℝ)
  let f (z : ℝ) := noiseWeight gaussian z*g (releaseReal fmt ((y : ℝ)+(scale : ℝ)*z))
  have hf : Measurable f :=
    (noiseWeight_measurable gaussian).mul
      (hg.comp ((releaseReal_mono fmt).measurable.comp (by fun_prop)))
  have hm : MeasurePreserving (fun z : ℝ => z+d) volume volume :=
    measurePreserving_add_right volume d
  have hn : (scale : ℝ) ≠ 0 := by exact_mod_cast hs
  rw [continuousRelease_integral fmt gaussian y scale hs g hg]
  change noiseConstant gaussian * lintegral volume f = _
  rw [← hm.lintegral_comp hf]
  congr 1
  apply lintegral_congr
  intro z
  have he : (y : ℝ)+(scale : ℝ)*(z+d) = (x : ℝ)+(scale : ℝ)*z := by
    dsimp [d]
    field_simp
    ring
  simp only [f,he,d]

theorem laplaceWeight_bound (z d : ℝ) :
    noiseWeight false z ≤ ENNReal.ofReal (Real.exp |d|)*noiseWeight false (z+d) := by
  simp only [noiseWeight,Bool.false_eq_true,ite_false]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  linarith [abs_add_le z d]

/-- Rounded Laplace satisfies the ordinary continuous likelihood-ratio
    bound, for every nonnegative measurable observation. -/
theorem continuousLaplace_expect_bound (fmt : ReleaseFormat) (x y scale : Rat) (hs : scale ≠ 0)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∑' r : (Model fmt.val), (continuousRelease fmt false x scale).law r*g (Model.toReal r)) ≤
      ENNReal.ofReal (Real.exp |((x : ℝ)-(y : ℝ))/(scale : ℝ)|) *
        (∑' r : (Model fmt.val), (continuousRelease fmt false y scale).law r*g (Model.toReal r)) := by
  rw [continuousRelease_integral fmt false x scale hs g hg,
    continuousRelease_shift fmt false x y scale hs g hg]
  let d : ℝ := ((x : ℝ)-(y : ℝ))/(scale : ℝ)
  let c := ENNReal.ofReal (Real.exp |d|)
  let f (z : ℝ) := g (releaseReal fmt ((x : ℝ)+(scale : ℝ)*z))
  have hf : Measurable f := hg.comp ((releaseReal_mono fmt).measurable.comp (by fun_prop))
  change noiseConstant false * lintegral volume (fun z => noiseWeight false z*f z) ≤
    c*(noiseConstant false * lintegral volume (fun z => noiseWeight false (z+d)*f z))
  have hm : Measurable (fun z : ℝ => noiseWeight false (z+d)*f z) :=
    ((noiseWeight_measurable false).comp (by fun_prop)).mul hf
  rw [← mul_assoc,mul_comm c, mul_assoc,← lintegral_const_mul c hm]
  apply mul_le_mul' le_rfl
  apply lintegral_mono
  intro z
  change noiseWeight false z * f z ≤ c * (noiseWeight false (z+d) * f z)
  rw [← mul_assoc]
  exact mul_le_mul' (laplaceWeight_bound z d) le_rfl

/-- Pointwise privacy includes the exact floating-point representation, since
    the sampler cannot return a noncanonical encoding. -/
theorem continuousLaplace_point (fmt : ReleaseFormat) (x y scale : Rat) (hs : scale ≠ 0) (r : (Model fmt.val)) :
    (continuousRelease fmt false x scale).law r ≤
      ENNReal.ofReal (Real.exp |((x : ℝ)-(y : ℝ))/(scale : ℝ)|) *
        (continuousRelease fmt false y scale).law r := by
  classical
  by_cases hr : r ∈ Set.range (roundRelease fmt)
  · let g : ℝ → ℝ≥0∞ := Set.indicator {Model.toReal r} (fun _ => 1)
    have hg : Measurable g := measurable_const.indicator (measurableSet_singleton _)
    have he (a : Rat) :
        (∑' b : (Model fmt.val), (continuousRelease fmt false a scale).law b*g (Model.toReal b)) =
          (continuousRelease fmt false a scale).law r := by
      rw [tsum_eq_single r]
      · simp [g]
      · intro b hb
        by_cases h : b ∈ Set.range (roundRelease fmt)
        · have hn : Model.toReal b ≠ Model.toReal r :=
            fun he => hb (release_range_injOn fmt h hr he)
          simp [g,hn]
        · rw [continuousRelease_outside fmt false a scale b h,zero_mul]
    simpa only [he] using continuousLaplace_expect_bound fmt x y scale hs g hg
  · rw [continuousRelease_outside fmt false x scale r hr]
    exact bot_le

/-- Symmetry and normalization fix the mass of the positive half-line. -/
private theorem noiseWeight_half (gaussian : Bool) :
    noiseConstant gaussian * lintegral (volume.restrict (Set.Ioi (0 : ℝ)))
      (noiseWeight gaussian) = ENNReal.ofReal (1/2 : ℝ) := by
  let w := noiseWeight gaussian
  let c := noiseConstant gaussian
  let m := lintegral (volume.restrict (Set.Ici (0 : ℝ))) w
  have he : m = lintegral (volume.restrict (Set.Iio (0 : ℝ))) w := by
    exact (by
      simpa only [noiseWeight_neg] using reflectHalf (noiseWeight gaussian) (noiseWeight_measurable gaussian))
  have hwhole : m+m = lintegral volume w := by
    calc
      _ = lintegral (volume.restrict (Set.Ici (0 : ℝ))) w +
          lintegral (volume.restrict (Set.Iio (0 : ℝ))) w := congrArg (fun v => m+v) he
      _ = _ := by simpa only [Set.compl_Ici] using
        (lintegral_add_compl (μ := (volume : Measure ℝ)) w
          (measurableSet_Ici (a := (0 : ℝ))))
  have htwo : c*m+c*m = 1 := by
    rw [← mul_add,hwhole]
    exact noiseWeight_normalized gaussian
  have hhalf : c*m = ENNReal.ofReal (1/2 : ℝ) := by
    have hle : c*m ≤ 1 := by
      calc
        _ = c*m+0 := (add_zero _).symm
        _ ≤ c*m+c*m := add_le_add le_rfl zero_le
        _ = 1 := htwo
    have hn : c*m ≠ ∞ := ne_top_of_le_ne_top (by simp) hle
    have hr := congrArg ENNReal.toReal htwo
    rw [ENNReal.toReal_add hn hn,ENNReal.toReal_one] at hr
    rw [← ENNReal.ofReal_toReal hn]
    congr 1
    linarith
  rw [Measure.restrict_congr_set (Ioi_ae_eq_Ici : Set.Ioi (0 : ℝ) =ᵐ[volume] Set.Ici 0)]
  exact hhalf

private theorem gaussianWeight_tail (d : ℝ) :
    noiseConstant true * lintegral (volume.restrict (Set.Ioi d)) (noiseWeight true) =
      ENNReal.ofReal (FloatLib.Numerics.erfc (Real.sqrt (1/2)*d)/2) := by
  let f (z : ℝ) := Real.exp (-(1/2 : ℝ)*z^2)
  let w := noiseWeight true
  let C := noiseConstant true
  let B := ENNReal.ofReal (Real.exp (-1/2 : ℝ))
  let Z := ENNReal.ofReal (Real.sqrt (Real.pi/(1/2)))
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hi : Integrable f := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/2)
  have hw (z : ℝ) : w z = B*ENNReal.ofReal (f z) := by
    dsimp [w,B,f,noiseWeight]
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
    have h := noiseWeight_normalized true
    change C*lintegral volume w = 1 at h
    rw [hweight volume hi] at h
    change C*(B*ENNReal.ofReal (∫ z : ℝ, Real.exp (-(1/2 : ℝ)*z^2))) = 1 at h
    rw [integral_gaussian] at h
    exact h
  let u := FloatLib.Numerics.erfc (Real.sqrt (1/2)*d)/2
  change C * lintegral (volume.restrict (Set.Ioi d)) w = ENNReal.ofReal u
  rw [hweight _ hi.integrableOn]
  change C*(B*ENNReal.ofReal (∫ z in Set.Ioi d, Real.exp (-(1/2 : ℝ)*z^2))) = _
  rw [gaussianTailIntegral _ _ (by norm_num)]
  change C*(B*ENNReal.ofReal (Real.sqrt (Real.pi/(1/2))*u)) = _
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),← mul_assoc B,← mul_assoc C]
  change (C*(B*Z))*ENNReal.ofReal u = _
  rw [hfull,one_mul]

/-- The exact standardized upper-tail mass, before canonical rounding. -/
noncomputable def continuousNoiseTail (gaussian : Bool) (d : ℝ) : ℝ :=
  if gaussian then FloatLib.Numerics.erfc (Real.sqrt (1/2)*d)/2 else Real.exp (-d)/2

theorem noiseWeight_tail (gaussian : Bool) (d : ℝ) (hd : 0 ≤ d) :
    noiseConstant gaussian * lintegral (volume.restrict (Set.Ioi d)) (noiseWeight gaussian) =
      ENNReal.ofReal (continuousNoiseTail gaussian d) := by
  cases gaussian
  · have hmass (a : ℝ) (ha : 0 ≤ a) :
        lintegral (volume.restrict (Set.Ioi a)) (noiseWeight false) =
          ENNReal.ofReal (Real.exp (-a)) := by
      have he : noiseWeight false =ᵐ[volume.restrict (Set.Ioi a)]
          (fun z => ENNReal.ofReal (Real.exp (-z))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
        simp [noiseWeight,abs_of_nonneg (ha.trans hz.le)]
      rw [lintegral_congr_ae he,← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_exp_neg_Ioi a) (Filter.Eventually.of_forall fun z => Real.exp_nonneg (-z)),
        integral_exp_neg_Ioi]
    have h := noiseWeight_half false
    rw [hmass 0 le_rfl,neg_zero,Real.exp_zero,ENNReal.ofReal_one,mul_one] at h
    rw [hmass d hd,h,continuousNoiseTail]
    simp only [Bool.false_eq_true,ite_false,← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2)]
    congr 1
    ring
  · exact gaussianWeight_tail d

/-- Strict canonical rounding cannot retain a point on the suppressed
    side of the latent threshold. Use the exact standardized tail. -/
theorem continuousRelease_threshold_bound (fmt : ReleaseFormat) (gaussian upper : Bool)
    (x t scale : Rat) (hs : 0 < scale)
    (hx : if upper then x ≤ t else t ≤ x)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) (hg1 : ∀ r, g r ≤ 1)
    (hkeep : ∀ r, g r ≠ 0 →
      if upper then releaseReal fmt (t : ℝ) < r else r < releaseReal fmt (t : ℝ)) :
    (∑' r : Model fmt.val, (continuousRelease fmt gaussian x scale).law r*g (Model.toReal r)) ≤
      ENNReal.ofReal (continuousNoiseTail gaussian |((x : ℝ)-(t : ℝ))/(scale : ℝ)|) := by
  let d : ℝ := |((x : ℝ)-(t : ℝ))/(scale : ℝ)|
  let w := noiseWeight gaussian
  let C := noiseConstant gaussian
  let u := continuousNoiseTail gaussian d
  have htail : C * lintegral (volume.restrict (Set.Ioi d)) w = ENNReal.ofReal u :=
    noiseWeight_tail gaussian d (abs_nonneg _)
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
      cases upper <;> simp [sign,w,noiseWeight_neg]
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
  rw [continuousRelease_integral fmt gaussian x scale (ne_of_gt hs) g hg]
  change C*lintegral volume (fun z => w z*obs z) ≤ ENNReal.ofReal u
  have hmeas : Measurable (fun z => w z*obs z) :=
    (noiseWeight_measurable gaussian).mul ho
  rw [← hsign.lintegral_comp hmeas,← htail,← lintegral_indicator measurableSet_Ioi]
  exact mul_le_mul' le_rfl (lintegral_mono hpoint)


end OpenDP.Compact.Sampler
