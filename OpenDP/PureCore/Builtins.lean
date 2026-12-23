module

public import OpenDP.PureCore.Composition
public import OpenDP.PureCore.ZCDP
public import OpenDP.PureCore.Foreign
public import OpenDP.Measurements.Laplace
public import OpenDP.Measurements.Gaussian

@[expose] public section

namespace OpenDP.PureCore

set_option warningAsError true

abbrev IntegerDomain := IntDomain Int
abbrev IntegerMetric := AbsoluteDistance Nat

def integerDomain : IntegerDomain := {}
def integerMetric : IntegerMetric := .unit

def integerInput (x : Int) : ValidInput integerDomain :=
  ⟨x, ⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩⟩

/-- Every integer radius covers itself, so a compositor calibrated at `c`
    certifies distance `c`. -/
theorem integerCovers (c : Nat) :
    (MetricSpace.covers (D := IntegerDomain) (M := IntegerMetric) c c).val = true := by
  simp only [MetricSpace.covers, integralRadiusCovers]
  have h : integralRadius (Q := Nat) c = some c := integralRadius_nat c
  rw [h]; simp

/-- Discrete Laplace noise with scale `num/den` on one integer. -/
def laplace (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    Measurement IntegerDomain IntegerMetric Int :=
  .ofSampler (makeDiscreteLaplace integerDomain integerMetric num den hn hd)

/-- Discrete Gaussian noise with scale `num/den` on one integer. -/
def gaussian (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    Measurement IntegerDomain IntegerMetric Int :=
  .ofSampler (makeDiscreteGaussian integerDomain integerMetric num den hn hd)

/-- A host component declaring the discrete Laplace map with scale
    `num/den`. Its release is `none` if the host fails. -/
def hostLaplace (name : String) (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    Measurement IntegerDomain IntegerMetric (Option Int) :=
  .foreign name integerDomain integerMetric trivial (·.val)
    (fun d => some ((makeDiscreteLaplace integerDomain integerMetric num den hn hd).map d))

theorem integer_close_iff (domain : IntDomain Int) (metric : AbsoluteDistance Nat) (x y : Int)
    (d : Nat) : MetricSpace.close domain metric x y d ↔ x ≤ y + d ∧ y ≤ x + d := by
  change integralRadiusClose d (integerAbsoluteClose x y) ↔ _
  rw [integralRadiusClose_nat]
  rfl

/-- Integer distances are natural numbers, so no clamp is needed. -/
instance : DistanceClamp (IntDomain Int) (AbsoluteDistance Nat) where
  clamp := id
  close_self _ _ x d _ := (integer_close_iff _ _ x x d).mpr ⟨by omega, by omega⟩

end OpenDP.PureCore
