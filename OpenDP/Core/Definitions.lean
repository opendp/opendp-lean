module

public import OpenDP.Core.Space
public import OpenDP.Measures.Definitions
public import OpenDP.Samplers.Definitions

@[expose] public section

set_option warningAsError true

namespace OpenDP

open Compact (Sampler)

/-- The executable data of a transformation. Soundness is a separate
    proposition. Effects describe execution, not the provenance of a proof. -/
structure Transformation (DI MI DO MO : Type) (F : Type → Type)
    [Domain DI] [Metric MI] [MetricSpace DI MI]
    [Domain DO] [Metric MO] [MetricSpace DO MO] where
  inputDomain : DI
  inputMetric : MI
  outputDomain : DO
  outputMetric : MO
  eval : Domain.Carrier DI → F (Domain.Carrier DO)
  map : Metric.Distance MI → F (Metric.Distance MO)
  inputCompatible : MetricSpace.compatible inputDomain inputMetric
  outputCompatible : MetricSpace.compatible outputDomain outputMetric

/-- A proof-bearing view of the same pure computation. The extra fields
    are erased, and no trust assertion can construct this view. -/
structure VerifiedTransformation (DI MI DO MO : Type)
    [Domain DI] [Metric MI] [MetricSpace DI MI]
    [Domain DO] [Metric MO] [MetricSpace DO MO]
    extends Transformation DI MI DO MO Id where
  valid : ∀ x, Domain.member inputDomain x → Domain.member outputDomain (eval x)
  stable : ∀ x y d, Domain.member inputDomain x → Domain.member inputDomain y →
    MetricSpace.close inputDomain inputMetric x y d →
    MetricSpace.close outputDomain outputMetric (eval x) (eval y) (map d)

def Transformation.IsSound [Domain DI] [Metric MI] [MetricSpace DI MI]
    [Domain DO] [Metric MO] [MetricSpace DO MO]
    (t : Transformation DI MI DO MO Id) : Prop :=
  (∀ x, Domain.member t.inputDomain x → Domain.member t.outputDomain (t.eval x)) ∧
  (∀ x y d, Domain.member t.inputDomain x → Domain.member t.inputDomain y →
    MetricSpace.close t.inputDomain t.inputMetric x y d →
    MetricSpace.close t.outputDomain t.outputMetric (t.eval x) (t.eval y) (t.map d))

/-- An executable measurement. F is the map effect; S is the release
    effect. Neither determines whether the privacy contract has been proven. -/
structure Measurement (DI MI A : Type) (F : Type → Type) (S : Type → Type u)
    [Domain DI] [Metric MI] [MetricSpace DI MI] where
  inputDomain : DI
  inputMetric : MI
  eval : Domain.Carrier DI → S A
  map : Metric.Distance MI → F PrivacyGuarantee
  inputCompatible : MetricSpace.compatible inputDomain inputMetric

structure VerifiedMeasurement (DI MI A : Type)
    [Domain DI] [Metric MI] [MetricSpace DI MI]
    extends Measurement DI MI A Id Sampler where
  normalized : ∀ x, Domain.member inputDomain x → (eval x).Normalized
  private' : ∀ x y d, Domain.member inputDomain x → Domain.member inputDomain y →
    MetricSpace.close inputDomain inputMetric x y d →
    (map d).Holds (eval x).law (eval y).law

def Measurement.IsSound [Domain DI] [Metric MI] [MetricSpace DI MI]
    (m : Measurement DI MI A Id Sampler) : Prop :=
  (∀ x, Domain.member m.inputDomain x → (m.eval x).Normalized) ∧
  (∀ x y d, Domain.member m.inputDomain x → Domain.member m.inputDomain y →
    MetricSpace.close m.inputDomain m.inputMetric x y d →
    (m.map d).Holds (m.eval x).law (m.eval y).law)

end OpenDP
