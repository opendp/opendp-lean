module

public import OpenDP.Measurements.ZeroScale
public import OpenDP.Measurements.Independent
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
  apply MaxDivergence.of_point_bound (d/scale) (div_nonneg hd0 hs.le)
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
    Measurement RatDomain RatAbsoluteDistance Numerics.Binary64 Id Compact.Sampler where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := True.intro
  eval x := Sampler.continuousRelease Numerics.release64 false x scale
  map (d : Rat) := PrivacyGuarantee.pureDP (Numerics.roundUp (d/scale))
  checked := fun _ _ => {
    normalized x _ := Sampler.continuousRelease_normalized Numerics.release64 false x scale (ne_of_gt hs)
    private' (x : Rat) (y : Rat) (d : Rat) _ _ h := by
      change |x-y| ≤ d at h
      apply PrivacyGuarantee.pureDP_sound
      · exact continuousLaplace_bound scale hs x y d h
      · exact continuousLaplace_bound scale hs y x d (by rwa [abs_sub_comm])
  }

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
    Measurement RatDomain RatAbsoluteDistance Numerics.Binary64 Id Compact.Sampler where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := True.intro
  eval x := Sampler.continuousRelease Numerics.release64 true x scale
  map (d : Rat) := PrivacyGuarantee.zCDP (d^2/(2*scale^2))
  checked := fun _ _ => {
    normalized x _ := Sampler.continuousRelease_normalized Numerics.release64 true x scale (ne_of_gt hs)
    private' (x : Rat) (y : Rat) (d : Rat) _ _ h := by
      change |x-y| ≤ d at h
      apply PrivacyGuarantee.zCDP_sound
      · exact continuousGaussian_bound scale hs x y d h
      · exact continuousGaussian_bound scale hs y x d (by rwa [abs_sub_comm])
  }

def makeContinuousLaplaceFloat (domain : RatDomain) (metric : RatAbsoluteDistance) (scale : Float) :
    Option (Measurement RatDomain RatAbsoluteDistance Numerics.Binary64 Id Compact.Sampler) :=
  match decodeFloat scale with
  | none => none
  | some s =>
    noiseAtScale s (fun _ => makeZeroRat domain metric) (makeContinuousLaplace domain metric s)

def makeContinuousGaussianFloat (domain : RatDomain) (metric : RatAbsoluteDistance) (scale : Float) :
    Option (Measurement RatDomain RatAbsoluteDistance Numerics.Binary64 Id Compact.Sampler) :=
  match decodeFloat scale with
  | none => none
  | some s =>
    noiseAtScale s (fun _ => makeZeroRat domain metric) (makeContinuousGaussian domain metric s)

/-- Additive noise acts on exact finite locations; nonfinite encodings stay fixed. -/
def floatLocationRelease (gaussian : Bool) (scale : Rat) (x : FloatLocation fmt) :
    Sampler (Model fmt.val) :=
  match x with
  | .inl a => Sampler.continuousRelease fmt gaussian a scale
  | .inr word => Sampler.pure word

theorem floatLocationRelease_normalized (gaussian : Bool) (scale : Rat)
    (hs : 0 < scale) (x : FloatLocation fmt) :
    (floatLocationRelease gaussian scale x).Normalized := by
  cases x with
  | inl a => exact Sampler.continuousRelease_normalized fmt gaussian a scale (ne_of_gt hs)
  | inr word => exact Sampler.pure_normalized _

def floatRelease [FloatCarrier A] (gaussian : Bool) (scale : Rat) (x : A) :
    Sampler (Model (FloatCarrier.format (A := A)).val) :=
  floatLocationRelease gaussian scale (floatLocation x)

theorem floatRelease_normalized [FloatCarrier A] (gaussian : Bool) (scale : Rat)
    (hs : 0 < scale) (x : A) : (floatRelease gaussian scale x).Normalized :=
  floatLocationRelease_normalized gaussian scale hs (floatLocation x)

def continuousFloatMap [ExactRatCast Q] (gaussian : Bool) (scale : Rat) (d : Q) :
    PrivacyGuarantee :=
  match ExactRatCast.toRat? d with
  | none => .symmetric {}
  | some q =>
    if gaussian then .zCDP (q^2/(2*scale^2))
    else .pureDP (Numerics.roundUp (q/scale))

theorem floatLocationRelease_point (scale : Rat) (hs : 0 < scale)
    (x y : FloatLocation fmt) (d : Rat) (h : floatLocationDistance x y = some d)
    (z : Model fmt.val) :
    (floatLocationRelease false scale x).law z ≤
      ENNReal.ofReal (Real.exp ((d / scale : Rat) : ℝ)) *
        (floatLocationRelease false scale y).law z := by
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      have he : |a-b| = d := Option.some.inj h
      subst d
      have hp := Sampler.continuousLaplace_point fmt a b scale (ne_of_gt hs) z
      rw [abs_div,abs_of_pos (by exact_mod_cast hs : 0 < (scale : ℝ))] at hp
      simpa [floatLocationRelease] using hp
    | inr b => simp [floatLocationDistance] at h
  | inr a =>
    cases y with
    | inl b => simp [floatLocationDistance] at h
    | inr b =>
      by_cases he : a = b
      · subst b
        simp [floatLocationDistance] at h
        subst d
        simp [floatLocationRelease]
      · simp [floatLocationDistance,he] at h

theorem floatLocationRelease_zCDP (scale : Rat) (hs : 0 < scale)
    (x y : FloatLocation fmt) (d : Rat) (h : floatLocationDistance x y = some d) :
    ZCDP.Holds (d ^ 2 / (2*scale^2))
      (floatLocationRelease true scale x).law (floatLocationRelease true scale y).law := by
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      have he : |a-b| = d := Option.some.inj h
      subst d
      simpa [floatLocationRelease,sq_abs] using
        Sampler.continuousGaussian_zCDP fmt a b scale (ne_of_gt hs)
    | inr b => simp [floatLocationDistance] at h
  | inr a =>
    cases y with
    | inl b => simp [floatLocationDistance] at h
    | inr b =>
      by_cases he : a = b
      · subst b
        simp [floatLocationDistance] at h
        subst d
        exact ZCDP.pure_self _ _ (by positivity)
      · simp [floatLocationDistance,he] at h

theorem floatCoordinate_point [FloatCarrier A] (scale : Rat) (hs : 0 < scale)
    (a b : A) (h : (floatCoordinateRadius a b).isSome = true)
    (z : Model (FloatCarrier.format (A := A)).val) :
    (floatRelease false scale a).law z ≤
      ENNReal.ofReal (Real.exp ((floatCoordinateCost a b / scale : Rat) : ℝ)) *
        (floatRelease false scale b).law z := by
  cases hd : floatCoordinateRadius a b with
  | none => simp [hd] at h
  | some d =>
    simpa only [floatCoordinateCost,hd,Option.getD_some,floatRelease] using
      floatLocationRelease_point scale hs (floatLocation a) (floatLocation b) d hd z

theorem floatCoordinate_zCDP [FloatCarrier A] (scale : Rat) (hs : 0 < scale)
    (a b : A) (h : (floatCoordinateRadius a b).isSome = true) :
    ZCDP.Holds (floatCoordinateCost a b ^ 2 / (2*scale^2))
      (floatRelease true scale a).law (floatRelease true scale b).law := by
  cases hd : floatCoordinateRadius a b with
  | none => simp [hd] at h
  | some d =>
    simpa only [floatCoordinateCost,hd,Option.getD_some,floatRelease] using
      floatLocationRelease_zCDP scale hs (floatLocation a) (floatLocation b) d hd

/-- Scalar and vector mechanisms use the same exact coordinate bounds. -/
theorem continuousFloatMap_sound [FloatCarrier A] [ExactRatCast Q] (gaussian : Bool) (scale : Rat)
    (hs : 0 < scale) (x y : A) (d : Q) (h : floatAbsoluteClose x y d) :
    (continuousFloatMap gaussian scale d).Holds
      (floatRelease gaussian scale x).law (floatRelease gaussian scale y).law := by
  cases hd : ExactRatCast.toRat? d with
  | none =>
    simp only [continuousFloatMap, hd]
    exact PrivacyGuarantee.empty_sound _ _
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
        apply MaxDivergence.of_point_bound (q/scale) (div_nonneg hq hs.le)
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
        have hn : 0 ≤ floatCoordinateCost a b := floatCoordinateRadius_nonneg a b
        nlinarith
      exact PrivacyGuarantee.zCDP_sound _ _ _ (bound x y hc hr) (bound y x hcr hrr)

/-- The public carrier determines the release format. Only the
    arithmetic inside the privacy certificate decodes to rationals. -/
def makeFloatNoise [LE A] [FloatCarrier A] [ExactRatCast Q] (gaussian : Bool) (domain : FloatDomain A)
    (metric : AbsoluteDistance Q) (hc : domain.nan = false)
    (scale : Rat) (hs : 0 < scale) :
    Measurement (FloatDomain A) (AbsoluteDistance Q) A Id Compact.Sampler :=
  let m : Measurement (FloatDomain A) (AbsoluteDistance Q) (Model (FloatCarrier.format (A := A)).val) Id Compact.Sampler :=
    { inputDomain := domain
      inputMetric := metric
      inputCompatible := hc
      eval := floatRelease gaussian scale
      map := continuousFloatMap gaussian scale
      checked := fun _ _ => {
        normalized x _ := floatRelease_normalized gaussian scale hs x
        private' x y d _ _ h := continuousFloatMap_sound gaussian scale hs x y d h
      }
      }
  m.postprocess FloatCarrier.decode

def makeFloatNoiseFloat [LE A] [FloatCarrier A] [ExactRatCast Q] (gaussian : Bool) (domain : FloatDomain A)
    (metric : AbsoluteDistance Q) (scale : Float) :
    Option (Measurement (FloatDomain A) (AbsoluteDistance Q) A Id Compact.Sampler) :=
  match decodeFloat scale with
  | none => none
  | some s =>
    if hc : domain.nan = false then
      noiseAtScale s (fun _ => makeZeroFloat domain metric hc)
        (makeFloatNoise gaussian domain metric hc s)
    else none

end OpenDP
