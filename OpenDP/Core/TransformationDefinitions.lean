module

public import OpenDP.Core.Space

@[expose] public section

set_option warningAsError true

namespace OpenDP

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

end OpenDP
