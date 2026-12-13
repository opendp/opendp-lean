module

public import OpenDP.Metrics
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
      (Sampler.continuousRelease false x scale).law
      (Sampler.continuousRelease false y scale).law := by
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hd
  apply MaxDivergence.of_exp_bound (d/scale) (div_nonneg hd0 hs.le)
  intro event
  apply Law.mass_le_mul
  intro r
  apply (Sampler.continuousLaplace_point x y scale (ne_of_gt hs) r).trans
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
    Measurement RatDomain RatAbsoluteDistance Numerics.Binary64 where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := True.intro
  eval x := Sampler.continuousRelease false x scale
  map (d : Rat) := PrivacyGuarantee.pureDP (Numerics.roundUp (d/scale))
  normalized x _ := Sampler.continuousRelease_normalized false x scale (ne_of_gt hs)
  private' (x : Rat) (y : Rat) (d : Rat) _ _ h := by
    change |x-y| ≤ d at h
    apply PrivacyGuarantee.pureDP_sound
    · exact continuousLaplace_bound scale hs x y d h
    · exact continuousLaplace_bound scale hs y x d (by rwa [abs_sub_comm])

private theorem continuousGaussian_bound (scale : Rat) (hs : 0 < scale)
    (x y d : Rat) (hd : |x-y| ≤ d) :
    ZCDP.Holds (d^2/(2*scale^2))
      (Sampler.continuousRelease true x scale).law
      (Sampler.continuousRelease true y scale).law := by
  apply ZCDP.weaken _ _ _ _ (Sampler.continuousGaussian_zCDP x y scale (ne_of_gt hs))
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sq_le_sq.mpr
  rw [abs_of_nonneg ((abs_nonneg _).trans hd)]
  exact hd

/-- Continuous Gaussian has the exact zCDP map d²/(2σ²). -/
def makeContinuousGaussian (domain : RatDomain) (metric : RatAbsoluteDistance) (scale : Rat) (hs : 0 < scale) :
    Measurement RatDomain RatAbsoluteDistance Numerics.Binary64 where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := True.intro
  eval x := Sampler.continuousRelease true x scale
  map (d : Rat) := PrivacyGuarantee.zCDP (d^2/(2*scale^2))
  normalized x _ := Sampler.continuousRelease_normalized true x scale (ne_of_gt hs)
  private' (x : Rat) (y : Rat) (d : Rat) _ _ h := by
    change |x-y| ≤ d at h
    apply PrivacyGuarantee.zCDP_sound
    · exact continuousGaussian_bound scale hs x y d h
    · exact continuousGaussian_bound scale hs y x d (by rwa [abs_sub_comm])

def makeContinuousLaplaceFloat (domain : RatDomain) (metric : RatAbsoluteDistance) (scale : Float) :
    Option (Measurement RatDomain RatAbsoluteDistance Numerics.Binary64) := do
  let s ← Model.toRat? (Numerics.ofFloat scale)
  if h : 0 < s then some (makeContinuousLaplace domain metric s h) else none

def makeContinuousGaussianFloat (domain : RatDomain) (metric : RatAbsoluteDistance) (scale : Float) :
    Option (Measurement RatDomain RatAbsoluteDistance Numerics.Binary64) := do
  let s ← Model.toRat? (Numerics.ofFloat scale)
  if h : 0 < s then some (makeContinuousGaussian domain metric s h) else none

end OpenDP
