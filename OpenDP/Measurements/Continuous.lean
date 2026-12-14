module

public import OpenDP.Measurements.ZeroScale
public import OpenDP.Samplers.ContinuousGaussian

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

private theorem continuousLaplace_bound (scale : Rat) (hs : 0 < scale)
    (x y d : Rat) (hd : |x-y| ≤ d) :
    MaxDivergence.Holds (Numerics.roundUp (d/scale))
      (Sampler.continuousRelease Numerics.release64 false x scale).law
      (Sampler.continuousRelease Numerics.release64 false y scale).law := by
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hd
  apply MaxDivergence.of_exp_bound (d/scale) (div_nonneg hd0 hs.le)
  intro event
  apply Law.mass_le_mul
  intro r
  apply (Sampler.continuousLaplace_point Numerics.release64 x y scale (ne_of_gt hs) r).trans
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hsr : 0 < (scale : ℝ) := by exact_mod_cast hs
  have hdr : |(x : ℝ)-(y : ℝ)| ≤ (d : ℝ) := by exact_mod_cast hd
  rw [abs_div,abs_of_pos hsr]
  push_cast
  exact div_le_div_of_nonneg_right hdr hsr.le

/-- Continuous Laplace with exact rational location, positive scale and
    one canonical binary64 release. -/
def makeContinuousLaplace (domain : RatDomain) (metric : RatAbsoluteDistance) (scale : Rat) (hs : 0 < scale) :
    VerifiedMeasurement RatDomain RatAbsoluteDistance Numerics.Binary64 where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := True.intro
  eval x := Sampler.continuousRelease Numerics.release64 false x scale
  map (d : Rat) := PrivacyGuarantee.pureDP (Numerics.roundUp (d/scale))
  normalized x _ := Sampler.continuousRelease_normalized Numerics.release64 false x scale (ne_of_gt hs)
  private' (x : Rat) (y : Rat) (d : Rat) _ _ h := by
    change |x-y| ≤ d at h
    apply PrivacyGuarantee.pureDP_sound
    · exact continuousLaplace_bound scale hs x y d h
    · exact continuousLaplace_bound scale hs y x d (by rwa [abs_sub_comm])

private theorem continuousGaussian_bound (scale : Rat) (hs : 0 < scale)
    (x y d : Rat) (hd : |x-y| ≤ d) :
    ZCDP.Holds (d^2/(2*scale^2))
      (Sampler.continuousRelease Numerics.release64 true x scale).law
      (Sampler.continuousRelease Numerics.release64 true y scale).law := by
  apply ZCDP.weaken _ _ _ _ (Sampler.continuousGaussian_zCDP Numerics.release64 x y scale (ne_of_gt hs))
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sq_le_sq.mpr
  rw [abs_of_nonneg ((abs_nonneg _).trans hd)]
  exact hd

/-- Continuous Gaussian has the exact zCDP map d²/(2σ²). -/
def makeContinuousGaussian (domain : RatDomain) (metric : RatAbsoluteDistance) (scale : Rat) (hs : 0 < scale) :
    VerifiedMeasurement RatDomain RatAbsoluteDistance Numerics.Binary64 where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := True.intro
  eval x := Sampler.continuousRelease Numerics.release64 true x scale
  map (d : Rat) := PrivacyGuarantee.zCDP (d^2/(2*scale^2))
  normalized x _ := Sampler.continuousRelease_normalized Numerics.release64 true x scale (ne_of_gt hs)
  private' (x : Rat) (y : Rat) (d : Rat) _ _ h := by
    change |x-y| ≤ d at h
    apply PrivacyGuarantee.zCDP_sound
    · exact continuousGaussian_bound scale hs x y d h
    · exact continuousGaussian_bound scale hs y x d (by rwa [abs_sub_comm])

def makeContinuousLaplaceFloat (domain : RatDomain) (metric : RatAbsoluteDistance) (scale : Float) :
    Option (VerifiedMeasurement RatDomain RatAbsoluteDistance Numerics.Binary64) :=
  match Model.toRat? (Numerics.ofFloat scale) with
  | none => none
  | some s =>
    if s = 0 then some (makeZeroRat domain metric)
    else if h : 0 < s then some (makeContinuousLaplace domain metric s h) else none

def makeContinuousGaussianFloat (domain : RatDomain) (metric : RatAbsoluteDistance) (scale : Float) :
    Option (VerifiedMeasurement RatDomain RatAbsoluteDistance Numerics.Binary64) :=
  match Model.toRat? (Numerics.ofFloat scale) with
  | none => none
  | some s =>
    if s = 0 then some (makeZeroRat domain metric)
    else if h : 0 < s then some (makeContinuousGaussian domain metric s h) else none

/-- The same scalar sampler serves rational and ordinary floating-point
    locations. Infinities remain fixed under additive noise. -/
def floatRelease [FloatCarrier A] (gaussian : Bool) (scale : Rat) (x : A) : Sampler (Model (FloatCarrier.format (A := A)).val) :=
  match decodeLocation x with
  | some a => Sampler.continuousRelease (FloatCarrier.format (A := A)) gaussian a scale
  | none => Sampler.pure (FloatCarrier.encode x)

theorem floatRelease_normalized [FloatCarrier A] (gaussian : Bool) (scale : Rat)
    (hs : 0 < scale) (x : A) : (floatRelease gaussian scale x).Normalized := by
  unfold floatRelease
  split
  · exact Sampler.continuousRelease_normalized (FloatCarrier.format (A := A)) _ _ _ (ne_of_gt hs)
  · exact Sampler.pure_normalized _

def continuousFloatMap [ExactRatCast Q] (gaussian : Bool) (scale : Rat) (d : Q) :
    PrivacyGuarantee :=
  match ExactRatCast.toRat? d with
  | none => .symmetric {}
  | some q =>
    if gaussian then .zCDP (q^2/(2*scale^2))
    else .pureDP (Numerics.roundUp (q/scale))

theorem same_pure_zCDP (a : B) (rho : Rat) (hr : 0 ≤ rho) :
    ZCDP.Holds rho (Sampler.pure a).law (Sampler.pure a).law := by
  classical
  refine ⟨hr,fun z => ⟨ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ _),
    ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ _)⟩,?_⟩
  intro alpha ha
  have he : (∑' z : B,
      (Sampler.pure a).law z ^ alpha * (Sampler.pure a).law z ^ (1-alpha)) = 1 := by
    rw [tsum_eq_single a]
    · simp [Sampler.law_pure]
    · intro b hb
      simp [Sampler.law_pure, hb, ENNReal.zero_rpow_of_pos (show 0 < alpha by linarith)]
  rw [he,← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  calc
    (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
    _ ≤ Real.exp ((rho : ℝ)*alpha*(alpha-1)) :=
      Real.exp_le_exp.mpr (mul_nonneg (mul_nonneg (by exact_mod_cast hr) (by linarith)) (by linarith))

theorem floatCoordinate_point [FloatCarrier A] (scale : Rat) (hs : 0 < scale)
    (a b : A) (h : (floatCoordinateRadius a b).isSome = true) (z : Model (FloatCarrier.format (A := A)).val) :
    (floatRelease false scale a).law z ≤
      ENNReal.ofReal (Real.exp ((floatCoordinateCost a b / scale : Rat) : ℝ)) *
        (floatRelease false scale b).law z := by
  unfold floatCoordinateRadius at h
  cases ha : decodeLocation a <;> cases hb : decodeLocation b
  · simp only [ha,hb] at h
    split at h
    next he =>
      simp [floatRelease,ha,hb,he,floatCoordinateCost,floatCoordinateRadius]
    next => contradiction
  · simp [ha,hb] at h
  · simp [ha,hb] at h
  · rename_i x y
    have hp := Sampler.continuousLaplace_point (FloatCarrier.format (A := A)) x y scale (ne_of_gt hs) z
    have hs' : 0 < (scale : ℝ) := by exact_mod_cast hs
    simp only [floatRelease,ha,hb,floatCoordinateCost,floatCoordinateRadius,Option.getD_some]
    push_cast
    rw [abs_div,abs_of_pos hs'] at hp
    exact hp

theorem floatCoordinate_zCDP [FloatCarrier A] (scale : Rat) (hs : 0 < scale)
    (a b : A) (h : (floatCoordinateRadius a b).isSome = true) :
    ZCDP.Holds (floatCoordinateCost a b ^ 2 / (2*scale^2))
      (floatRelease true scale a).law (floatRelease true scale b).law := by
  unfold floatCoordinateRadius at h
  cases ha : decodeLocation a <;> cases hb : decodeLocation b
  · simp only [ha,hb] at h
    split at h
    next he =>
      simp only [floatRelease,ha,hb,he,floatCoordinateCost,floatCoordinateRadius,ite_true,
        Option.getD_some]
      exact same_pure_zCDP _ _ (by positivity)
    next => contradiction
  · simp [ha,hb] at h
  · simp [ha,hb] at h
  · rename_i x y
    simp only [floatRelease,ha,hb,floatCoordinateCost,floatCoordinateRadius,Option.getD_some, sq_abs]
    exact Sampler.continuousGaussian_zCDP (FloatCarrier.format (A := A)) x y scale (ne_of_gt hs)

/-- Scalar and vector mechanisms use the same exact coordinate bounds. -/
theorem continuousFloatMap_sound [FloatCarrier A] [ExactRatCast Q] (gaussian : Bool) (scale : Rat)
    (hs : 0 < scale) (x y : A) (d : Q) (h : floatAbsoluteClose x y d) :
    (continuousFloatMap gaussian scale d).Holds
      (floatRelease gaussian scale x).law (floatRelease gaussian scale y).law := by
  cases hd : ExactRatCast.toRat? d with
  | none =>
    simp only [continuousFloatMap, hd]
    constructor <;> repeat' first | constructor | intro b hb; contradiction
  | some q =>
    rw [floatAbsoluteClose,hd] at h
    obtain ⟨hq,hc,hr⟩ := h
    have hcr : (floatCoordinateRadius y x).isSome = true := by
      rwa [floatCoordinateRadius_comm]
    have hrr : floatCoordinateCost y x ≤ q := by rwa [floatCoordinateCost_comm]
    cases gaussian
    · simp only [continuousFloatMap,hd,Bool.false_eq_true,ite_false]
      have bound (a b : A) (hc : (floatCoordinateRadius a b).isSome = true)
          (hr : floatCoordinateCost a b ≤ q) :
          MaxDivergence.Holds (Numerics.roundUp (q/scale))
            (floatRelease false scale a).law (floatRelease false scale b).law := by
        apply MaxDivergence.of_exp_bound (q/scale) (div_nonneg hq hs.le)
        intro event
        apply Law.mass_le_mul
        intro z
        apply (floatCoordinate_point scale hs a b hc z).trans
        apply mul_le_mul' _ le_rfl
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        exact_mod_cast div_le_div_of_nonneg_right hr hs.le
      exact PrivacyGuarantee.pureDP_sound _ _ _ (bound x y hc hr) (bound y x hcr hrr)
    · simp only [continuousFloatMap,hd,ite_true]
      have bound (a b : A) (hc : (floatCoordinateRadius a b).isSome = true)
          (hr : floatCoordinateCost a b ≤ q) :
          ZCDP.Holds (q^2/(2*scale^2))
            (floatRelease true scale a).law (floatRelease true scale b).law := by
        have hcost := floatCoordinate_zCDP scale hs a b hc
        apply ZCDP.weaken _ _ _ _ hcost
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hn : 0 ≤ floatCoordinateCost a b := by
          unfold floatCoordinateCost floatCoordinateRadius
          cases decodeLocation a <;> cases decodeLocation b <;> simp
          split <;> simp
        nlinarith
      exact PrivacyGuarantee.zCDP_sound _ _ _ (bound x y hc hr) (bound y x hcr hrr)

/-- The public carrier determines the release format. Only the
    arithmetic inside the privacy certificate decodes to rationals. -/
def makeFloatNoise [LE A] [FloatCarrier A] [ExactRatCast Q] (gaussian : Bool) (domain : FloatDomain A)
    (metric : AbsoluteDistance Q) (hc : domain.nan = false)
    (scale : Rat) (hs : 0 < scale) :
    VerifiedMeasurement (FloatDomain A) (AbsoluteDistance Q) A :=
  let m : VerifiedMeasurement (FloatDomain A) (AbsoluteDistance Q) (Model (FloatCarrier.format (A := A)).val) :=
    { inputDomain := domain
      inputMetric := metric
      inputCompatible := hc
      eval := floatRelease gaussian scale
      map := continuousFloatMap gaussian scale
      normalized x _ := floatRelease_normalized gaussian scale hs x
      private' x y d _ _ h := continuousFloatMap_sound gaussian scale hs x y d h }
  m.postprocess FloatCarrier.decode

def makeFloatNoiseFloat [LE A] [FloatCarrier A] [ExactRatCast Q] (gaussian : Bool) (domain : FloatDomain A)
    (metric : AbsoluteDistance Q) (scale : Float) :
    Option (VerifiedMeasurement (FloatDomain A) (AbsoluteDistance Q) A) :=
  match decodeFloat scale with
  | none => none
  | some s =>
    if hc : domain.nan = false then
      if s = 0 then some (makeZeroFloat domain metric hc)
      else if hs : 0 < s then some (makeFloatNoise gaussian domain metric hc s hs) else none
    else none

end OpenDP
