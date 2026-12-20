module

public import OpenDP.Core.Space

@[expose] public section

set_option warningAsError true

namespace OpenDP

/-- Success and proof obligations for a deterministic execution effect. Pure
    transformations must be proved outright; checked execution can carry an
    external premise without making it a runtime admission test. -/
class TransformationEffect (F : Type → Type) extends Monad F where
  Returns {A : Type} : F A → A → Prop
  returns_unique {A : Type} {x : F A} {a b : A} : Returns x a → Returns x b → a = b
  bind_returns {A B : Type} (x : F A) (f : A → F B) (b : B) :
    Returns (x >>= f) b ↔ ∃ a, Returns x a ∧ Returns (f a) b
  Premise : Prop → Prop

instance : TransformationEffect Id where
  Returns x a := x = a
  returns_unique ha hb := ha.symm.trans hb
  bind_returns x _ _ := ⟨fun h => ⟨x, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩
  Premise _ := True

instance : TransformationEffect (Except Err) where
  Returns x a := x = .ok a
  returns_unique ha hb := Except.ok.inj (ha.symm.trans hb)
  bind_returns x f b := by
    cases x with
    | error e => simp [Bind.bind, Except.bind]
    | ok a =>
      constructor
      · exact fun h => ⟨a, rfl, h⟩
      · rintro ⟨a', h, hf⟩
        cases h
        exact hf
  Premise p := p

open TransformationEffect (Returns Premise)

/-- Both output membership and stability concern the very evaluator and map
    run by callers. A rejected map makes no stability claim at that distance. -/
def TransformationStable [Domain DI] [Metric MI] [MetricSpace DI MI]
    [Domain DO] [Metric MO] [MetricSpace DO MO] [TransformationEffect F]
    (inputDomain : DI) (inputMetric : MI) (outputDomain : DO) (outputMetric : MO)
    (eval : Domain.Carrier DI → F (Domain.Carrier DO))
    (map : Metric.Distance MI → F (Metric.Distance MO)) : Prop :=
  (∀ x, Domain.member inputDomain x →
    ∃ a, Returns (eval x) a ∧ Domain.member outputDomain a) ∧
  (∀ x y d a b s, Domain.member inputDomain x → Domain.member inputDomain y →
    MetricSpace.close inputDomain inputMetric x y d →
    Returns (eval x) a → Returns (eval y) b → Returns (map d) s →
    MetricSpace.close outputDomain outputMetric a b s)

/-- A deterministic computation with proof-erased membership and stability.
    `Id` is the total native specialization, not a separate public object. -/
structure Transformation (DI MI DO MO : Type) (F : Type → Type := Id)
    [Domain DI] [Metric MI] [MetricSpace DI MI]
    [Domain DO] [Metric MO] [MetricSpace DO MO] [TransformationEffect F] where
  inputDomain : DI
  inputMetric : MI
  outputDomain : DO
  outputMetric : MO
  eval : Domain.Carrier DI → F (Domain.Carrier DO)
  map : Metric.Distance MI → F (Metric.Distance MO)
  inputCompatible : MetricSpace.compatible inputDomain inputMetric
  outputCompatible : MetricSpace.compatible outputDomain outputMetric
  obligation : Prop
  checked : Premise (F := F) obligation →
    TransformationStable inputDomain inputMetric outputDomain outputMetric eval map

namespace Transformation

variable [Domain DI] [Metric MI] [MetricSpace DI MI]
  [Domain DO] [Metric MO] [MetricSpace DO MO]

abbrev IsSound [TransformationEffect F] (t : Transformation DI MI DO MO F) : Prop :=
  TransformationStable t.inputDomain t.inputMetric t.outputDomain t.outputMetric t.eval t.map

abbrev assumptions [TransformationEffect F] (t : Transformation DI MI DO MO F) : Prop :=
  Premise (F := F) t.obligation

def ofPure (inputDomain : DI) (inputMetric : MI) (outputDomain : DO) (outputMetric : MO)
    (eval : Domain.Carrier DI → Domain.Carrier DO) (map : Metric.Distance MI → Metric.Distance MO)
    (inputCompatible : MetricSpace.compatible inputDomain inputMetric)
    (outputCompatible : MetricSpace.compatible outputDomain outputMetric)
    (valid : ∀ x, Domain.member inputDomain x → Domain.member outputDomain (eval x))
    (stable : ∀ x y d, Domain.member inputDomain x → Domain.member inputDomain y →
      MetricSpace.close inputDomain inputMetric x y d →
      MetricSpace.close outputDomain outputMetric (eval x) (eval y) (map d)) :
    Transformation DI MI DO MO :=
  ⟨inputDomain,inputMetric,outputDomain,outputMetric,eval,map,inputCompatible,outputCompatible,True,
    fun _ => ⟨fun x hx => ⟨eval x,rfl,valid x hx⟩, by
      intro x y d a b s hx hy hc ha hb hs
      cases ha; cases hb; cases hs
      exact stable x y d hx hy hc⟩⟩

/-- A constructor for checked code with a proof under the specified premise. -/
def ofChecked (inputDomain : DI) (inputMetric : MI) (outputDomain : DO) (outputMetric : MO)
    (eval : Domain.Carrier DI → Except Err (Domain.Carrier DO))
    (map : Metric.Distance MI → Except Err (Metric.Distance MO))
    (inputCompatible : MetricSpace.compatible inputDomain inputMetric)
    (outputCompatible : MetricSpace.compatible outputDomain outputMetric)
    (premise : Prop)
    (proof : premise → TransformationStable inputDomain inputMetric outputDomain outputMetric eval map) :
    Transformation DI MI DO MO (Except Err) :=
  ⟨inputDomain,inputMetric,outputDomain,outputMetric,eval,map,inputCompatible,outputCompatible,premise,proof⟩

/-- No evidence is inferred from installing the two callbacks. -/
def callback (inputDomain : DI) (inputMetric : MI) (outputDomain : DO) (outputMetric : MO)
    (eval : Domain.Carrier DI → Except Err (Domain.Carrier DO))
    (map : Metric.Distance MI → Except Err (Metric.Distance MO))
    (inputCompatible : MetricSpace.compatible inputDomain inputMetric)
    (outputCompatible : MetricSpace.compatible outputDomain outputMetric) :
    Transformation DI MI DO MO (Except Err) :=
  ofChecked inputDomain inputMetric outputDomain outputMetric eval map inputCompatible outputCompatible
    (TransformationStable inputDomain inputMetric outputDomain outputMetric eval map) id

theorem valid (t : Transformation DI MI DO MO) (x : Domain.Carrier DI)
    (hx : Domain.member t.inputDomain x) : Domain.member t.outputDomain (t.eval x) := by
  obtain ⟨_, h, hm⟩ := (t.checked trivial).1 x hx
  cases h
  exact hm

theorem stable (t : Transformation DI MI DO MO) (x y : Domain.Carrier DI) (d : Metric.Distance MI)
    (hx : Domain.member t.inputDomain x) (hy : Domain.member t.inputDomain y)
    (hc : MetricSpace.close t.inputDomain t.inputMetric x y d) :
    MetricSpace.close t.outputDomain t.outputMetric (t.eval x) (t.eval y) (t.map d) :=
  (t.checked trivial).2 x y d _ _ _ hx hy hc rfl rfl rfl

end Transformation
end OpenDP
