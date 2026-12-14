module

public import OpenDP.Samplers.ContinuousRounding
public meta import Mathlib.MeasureTheory.Integral.Lebesgue.Map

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

/-- Strict thresholding after canonical rounding cannot retain a real
    value on the suppressed side of a representable threshold. Comparing
    to the law centered at that threshold bounds the retained mass
    without evaluating a normalizing constant. -/
theorem continuousRelease_threshold_bound (fmt : ReleaseFormat) (gaussian upper : Bool)
    (x t scale : Rat) (hs : 0 < scale)
    (hx : if upper then x ≤ t else t ≤ x)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) (hg1 : ∀ r, g r ≤ 1)
    (hkeep : ∀ r, g r ≠ 0 →
      if upper then releaseReal fmt (t : ℝ) < r else r < releaseReal fmt (t : ℝ)) :
    (∑' r : Model fmt.val, (continuousRelease fmt gaussian x scale).law r*g (Model.toReal r)) ≤
      ENNReal.ofReal (Real.exp (if gaussian then
        -(((x : ℝ)-(t : ℝ))/(scale : ℝ))^2/2 else -|((x : ℝ)-(t : ℝ))/(scale : ℝ)|)) := by
  let d : ℝ := ((x : ℝ)-(t : ℝ))/(scale : ℝ)
  let c := ENNReal.ofReal (Real.exp (if gaussian then -d^2/2 else -|d|))
  let f (z : ℝ) := g (releaseReal fmt ((x : ℝ)+(scale : ℝ)*z))
  have hf : Measurable f := hg.comp ((releaseReal_mono fmt).measurable.comp (by fun_prop))
  have hm : Measurable (fun z : ℝ => noiseWeight gaussian (z+d)*f z) :=
    ((noiseWeight_measurable gaussian).comp (by fun_prop)).mul hf
  have hsr : 0 < (scale : ℝ) := by exact_mod_cast hs
  have hsign (z : ℝ) (hz : f z ≠ 0) :
      (0 ≤ z+d ∧ d ≤ 0) ∨ (z+d ≤ 0 ∧ 0 ≤ d) := by
    have hk := hkeep _ hz
    have he : (scale : ℝ)*(z+d) = (x : ℝ)+(scale : ℝ)*z-(t : ℝ) := by
      dsimp [d]
      field_simp
      ring
    cases upper
    · simp only [Bool.false_eq_true,ite_false] at hx hk
      have hxt : (t : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      have h : (x : ℝ)+(scale : ℝ)*z < (t : ℝ) :=
        lt_of_not_ge (fun h => (not_le_of_gt hk) (releaseReal_mono fmt h))
      right
      refine ⟨?_,div_nonneg (sub_nonneg.mpr hxt) hsr.le⟩
      have hp : (scale : ℝ)*(z+d) ≤ 0 := by rw [he]; linarith
      exact nonpos_of_mul_nonpos_right hp hsr
    · simp only [ite_true] at hx hk
      have hxt : (x : ℝ) ≤ (t : ℝ) := by exact_mod_cast hx
      have h : (t : ℝ) < (x : ℝ)+(scale : ℝ)*z :=
        lt_of_not_ge (fun h => (not_le_of_gt hk) (releaseReal_mono fmt h))
      left
      refine ⟨?_,div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxt) hsr.le⟩
      have hp : 0 ≤ (scale : ℝ)*(z+d) := by rw [he]; linarith
      exact nonneg_of_mul_nonneg_right hp hsr
  have hpoint (z : ℝ) : noiseWeight gaussian z*f z ≤
      c*(noiseWeight gaussian (z+d)*f z) := by
    by_cases hz : f z = 0
    · simp [hz]
    · rw [← mul_assoc]
      apply mul_le_mul' _ le_rfl
      have hsg := hsign z hz
      have habs : |z| = |d|+|z+d| := by
        rcases hsg with ⟨ha,hb⟩ | ⟨ha,hb⟩
        · rw [abs_of_nonneg (by linarith : 0 ≤ z),abs_of_nonpos hb,abs_of_nonneg ha]
          ring
        · rw [abs_of_nonpos (by linarith : z ≤ 0),abs_of_nonneg hb,abs_of_nonpos ha]
          ring
      have hsq : d^2+(z+d)^2 ≤ z^2 := by
        rcases hsg with ⟨ha,hb⟩ | ⟨ha,hb⟩
        · nlinarith [mul_nonpos_of_nonpos_of_nonneg hb ha]
        · nlinarith [mul_nonpos_of_nonneg_of_nonpos hb ha]
      dsimp only [c]
      rw [noiseWeight,noiseWeight,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      cases gaussian
      · simp only [Bool.false_eq_true,ite_false]
        linarith
      · simp only [ite_true]
        linarith
  have hcompare :
      (∑' r : Model fmt.val, (continuousRelease fmt gaussian x scale).law r*g (Model.toReal r)) ≤
        c*(∑' r : Model fmt.val, (continuousRelease fmt gaussian t scale).law r*g (Model.toReal r)) := by
    rw [continuousRelease_integral fmt gaussian x scale (ne_of_gt hs) g hg,
      continuousRelease_shift fmt gaussian x t scale (ne_of_gt hs) g hg]
    change noiseConstant gaussian * lintegral volume (fun z => noiseWeight gaussian z*f z) ≤
      c*(noiseConstant gaussian * lintegral volume (fun z => noiseWeight gaussian (z+d)*f z))
    rw [← mul_assoc,mul_comm c,mul_assoc,← lintegral_const_mul c hm]
    exact mul_le_mul' le_rfl (lintegral_mono hpoint)
  have hmass : (∑' r : Model fmt.val,
      (continuousRelease fmt gaussian t scale).law r*g (Model.toReal r)) ≤ 1 := by
    calc
      _ ≤ ∑' r : Model fmt.val, (continuousRelease fmt gaussian t scale).law r := by
        apply tsum_le_tsum
        intro r
        simpa only [mul_one] using mul_le_mul' (le_refl ((continuousRelease fmt gaussian t scale).law r)) (hg1 _)
      _ = 1 := continuousRelease_normalized fmt gaussian t scale (ne_of_gt hs)
  exact hcompare.trans (by simpa only [mul_one] using mul_le_mul' (le_refl c) hmass)

/-- Symmetry puts exactly half of the standardized continuous noise on
    either side of zero. Strict rounded retention at the center can
    only reduce that mass. -/
theorem continuousRelease_center_threshold_bound (fmt : ReleaseFormat) (gaussian upper : Bool)
    (t scale : Rat) (hs : 0 < scale)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) (hg1 : ∀ r, g r ≤ 1)
    (hkeep : ∀ r, g r ≠ 0 →
      if upper then releaseReal fmt (t : ℝ) < r else r < releaseReal fmt (t : ℝ)) :
    (∑' r : Model fmt.val, (continuousRelease fmt gaussian t scale).law r*g (Model.toReal r)) ≤
      ENNReal.ofReal (1/2 : ℝ) := by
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
  let S := if upper then Set.Ici (0 : ℝ) else Set.Iio 0
  have hS : MeasurableSet S := by
    cases upper
    · exact measurableSet_Iio
    · exact measurableSet_Ici
  have hm : lintegral (volume.restrict S) w = m := by
    cases upper
    · simpa [S] using he.symm
    · rfl
  have hsR : 0 < (scale : ℝ) := by exact_mod_cast hs
  rw [continuousRelease_integral fmt gaussian t scale (ne_of_gt hs) g hg]
  change c * lintegral volume (fun z => w z*g (releaseReal fmt ((t : ℝ)+(scale : ℝ)*z))) ≤ _
  rw [← hhalf,← hm,← lintegral_indicator hS]
  apply mul_le_mul' le_rfl
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem hz]
    simpa only [mul_one] using mul_le_mul' (le_refl (w z)) (hg1 _)
  · rw [Set.indicator_of_notMem hz]
    have hzero : g (releaseReal fmt ((t : ℝ)+(scale : ℝ)*z)) = 0 := by
      by_contra hn
      have h := hkeep _ hn
      cases upper
      · simp only [Bool.false_eq_true,ite_false] at h
        have hz' : 0 ≤ z := by simpa [S] using hz
        exact (not_le_of_gt h) (releaseReal_mono fmt (by nlinarith))
      · simp only [ite_true] at h
        have hz' : z < 0 := by simpa [S] using hz
        exact (not_le_of_gt h) (releaseReal_mono fmt (by nlinarith))
    change w z*g (releaseReal fmt ((t : ℝ)+(scale : ℝ)*z)) ≤ 0
    rw [hzero,mul_zero]

end OpenDP.Compact.Sampler
