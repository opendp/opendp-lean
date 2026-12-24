module

public import OpenDP.Dynamic.Noise

@[expose] public section

set_option warningAsError true

/-! # One Gaussian release with a fit after noise

A fit is postprocessing of one Gaussian on a compiled plan. The privacy map and
certificate are those of the Gaussian, whatever the fit does, including failing. -/

namespace OpenDP.Dynamic

local instance fitMeasurementDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance fitMeasurementMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance fitMeasurementSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst :=
  k.spaceInst

open FloatLib.Floats.Formats.BinaryInterchange

def fitGaussian? (p : Packed) (scale : UInt64) : Option PackedMeasurement := do
  let q ← decodeFloat (Float.ofBits scale)
  if q < 0 then none else
  (p.thenMeasurement (← ffiMakeGaussian p.outputSpace scale)).toOption

def makeFitMeasurement? (p : Packed) (scale : UInt64) (retain : UInt8)
    (postprocess : Bool → Value → Value) : Option PackedMeasurement := do
  if retain > 1 then none else
  let noisy ← fitGaussian? p scale
  (noisy.postprocess (postprocess (retain == 1))).toOption

private theorem fitOptionResult_ok {E A : Type} {r : Except E A} {a : A}
    (h : r.toOption = some a) : r = .ok a := by
  cases r <;> simp_all [Except.toOption]

/-- All fit postprocessing, including reconstruction failure, preserves the
    map and certificate of one Gaussian on the compiled plan. -/
theorem makeFitMeasurement_privacy (p : Packed) (scale : UInt64) (retain : UInt8)
    (postprocess : Bool → Value → Value) (fitted : PackedMeasurement)
    (h : makeFitMeasurement? p scale retain postprocess = some fitted) (d : Value) :
    ∃ gaussian noisy, ffiMakeGaussian p.outputSpace scale = some gaussian ∧
      p.thenMeasurement gaussian = .ok noisy ∧ fitted.map d = noisy.map d ∧
      (fitted.certified ↔ noisy.certified) := by
  unfold makeFitMeasurement? at h
  split at h
  · contradiction
  · obtain ⟨noisy,hn,hp⟩ := Option.bind_eq_some_iff.mp h
    have hp' := fitOptionResult_ok hp
    unfold fitGaussian? at hn
    obtain ⟨q,_,hn⟩ := Option.bind_eq_some_iff.mp hn
    split at hn
    · contradiction
    · obtain ⟨gaussian,hg,hr⟩ := Option.bind_eq_some_iff.mp hn
      exact ⟨gaussian,noisy,hg,fitOptionResult_ok hr,
        PackedMeasurement.postprocess_map _ _ _ hp' _,PackedMeasurement.postprocess_certified _ _ _ hp'⟩

end OpenDP.Dynamic
