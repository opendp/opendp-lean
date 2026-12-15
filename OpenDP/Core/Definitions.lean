module

public import OpenDP.Core.TransformationDefinitions
public import OpenDP.Measures.Definitions
public import OpenDP.Samplers.Definitions

@[expose] public section

set_option warningAsError true

namespace OpenDP

open Compact (Sampler)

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
