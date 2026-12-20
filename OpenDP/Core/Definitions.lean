module

public import OpenDP.Core.TransformationDefinitions
public import OpenDP.Measures.Definitions
public import OpenDP.Samplers.Definitions

@[expose] public section

set_option warningAsError true

namespace OpenDP

open Compact (Sampler)

namespace Internal

/-- Executable fields used to state and prove contracts. A program is not a
    certified measurement and cannot be installed as one without a proof. -/
structure MeasurementProgram (DI MI A : Type) (F : Type → Type) (S : Type → Type u)
    [Domain DI] [Metric MI] [MetricSpace DI MI] where
  inputDomain : DI
  inputMetric : MI
  eval : Domain.Carrier DI → S A
  map : Metric.Distance MI → F PrivacyGuarantee
  inputCompatible : MetricSpace.compatible inputDomain inputMetric

end Internal

open Internal (MeasurementProgram)

/-- The correctness contract and external execution context for a measurement
    backend. The contract concerns the exact program that is executed. -/
class MeasurementEffect (F : Type → Type) (S : Type → Type u) where
  Context : Type
  Premise : Prop → Prop
  Sound {D M A : Type} [Domain D] [Metric M] [MetricSpace D M] :
    Context → MeasurementProgram D M A F S → Prop

/-- Finite-tape evidence for the native sampler backend. -/
structure SamplerSound [Domain D] [Metric M] [MetricSpace D M]
    (m : MeasurementProgram D M A Id Sampler) : Prop where
  normalized : ∀ x, Domain.member m.inputDomain x → (m.eval x).Normalized
  private' : ∀ x y d, Domain.member m.inputDomain x → Domain.member m.inputDomain y →
    MetricSpace.close m.inputDomain m.inputMetric x y d →
    (m.map d).Holds (m.eval x).law (m.eval y).law

instance : MeasurementEffect Id Sampler where
  Context := Unit
  Premise _ := True
  Sound _ := SamplerSound

/-- A measurement owns the executed evaluator and map, and an erased theorem
    connecting them to its backend's correctness contract. -/
structure Measurement (DI MI A : Type) (F : Type → Type) (S : Type → Type u)
    [Domain DI] [Metric MI] [MetricSpace DI MI] [e : MeasurementEffect F S]
    extends toProgram : MeasurementProgram DI MI A F S where
  obligation : e.Context → Prop := fun _ => True
  checked : ∀ ctx, e.Premise (obligation ctx) → e.Sound ctx toProgram

namespace Measurement

variable [Domain D] [Metric M] [MetricSpace D M]

abbrev assumptions [e : MeasurementEffect F S] (m : Measurement D M A F S) (ctx : e.Context) : Prop :=
  e.Premise (m.obligation ctx)

abbrev IsSound [e : MeasurementEffect F S] (m : Measurement D M A F S) (ctx : e.Context) : Prop :=
  e.Sound ctx m.toProgram

theorem normalized (m : Measurement D M A Id Sampler) (x : Domain.Carrier D)
    (hx : Domain.member m.inputDomain x) : (m.eval x).Normalized :=
  (m.checked () trivial).normalized x hx

theorem private' (m : Measurement D M A Id Sampler) (x y : Domain.Carrier D) (d : Metric.Distance M)
    (hx : Domain.member m.inputDomain x) (hy : Domain.member m.inputDomain y)
    (h : MetricSpace.close m.inputDomain m.inputMetric x y d) : (m.map d).Holds (m.eval x).law (m.eval y).law :=
  (m.checked () trivial).private' x y d hx hy h

end Measurement
end OpenDP
