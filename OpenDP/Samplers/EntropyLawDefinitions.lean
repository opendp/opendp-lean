module

public import OpenDP.Samplers.Entropy
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

@[expose] public section

set_option warningAsError true

open MeasureTheory

namespace OpenDP.Entropy

noncomputable def uniformByte : Measure Sampling.Byte := Measure.uniformOfFinset Finset.univ

instance : IsProbabilityMeasure uniformByte := by
  constructor
  simp [uniformByte, Measure.uniformOfFinset_apply, Sampling.Byte, ENNReal.div_self]

/-- The ideal distribution on the source stream, not on sampler outputs. -/
noncomputable def iid : Measure Stream := Measure.infinitePi fun _ : Nat => uniformByte

instance : IsProbabilityMeasure iid := by
  unfold iid
  infer_instance

/-- A finite observation of an entropy stream. -/
def cylinder (xs : List Sampling.Byte) : Set Stream := {ω | slice ω 0 xs.length = xs}

end OpenDP.Entropy
