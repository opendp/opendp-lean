module

public import OpenDP.Dynamic.Core
public import OpenDP.Probability.Kernel

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option warningAsError true

namespace OpenDP.Dynamic

local instance contextualMeasureDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance contextualMeasureMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance contextualMeasureSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst :=
  k.spaceInst

/-- Mass of actual successful returns in a selected set of values. -/
noncomputable def contextualInvokeEvent (p : PackedMeasurement) (v : Value)
    (env : Entropy.Stream → Entropy.Session) (s : Set Value) : ℝ≥0∞ :=
  NativeSession.coins {z | ∃ a u, ffiMeasureInvoke p v ((env z.2).before z.1) = .ok a u ∧ a ∈ s}

/-- A live one-shot measurement defines a Markov kernel on its valid discrete
    inputs. The same law supports its directional privacy map and gives the
    mass of each measurable event at the actual invocation boundary. -/
theorem ffiMeasureInvoke_contextual_kernel (p : PackedMeasurement) {g : NativeSession.Guard}
    [MeasurableSpace (ValidInput p.inputSpace.domain)]
    [DiscreteMeasurableSpace (ValidInput p.inputSpace.domain)]
    (outSpace : MeasurableSpace Value) (hp : p.assumptions g) :
    letI : MeasurableSpace Value := outSpace
    ∃ (law : Contextual.InputLaw p.value) (κ : Kernel (ValidInput p.inputSpace.domain) Value),
      Contextual.Private p.value law ∧ IsMarkovKernel κ ∧
      (∀ x, κ x = (law x.val x.property).toMeasure) ∧
      ∀ x v, p.inputSpace.readMember v = .ok x.val →
        ∀ env, NativeSession.Opened g env → ∀ s, MeasurableSet s →
          contextualInvokeEvent p v env s = κ x s := by
  classical
  let _ : MeasurableSpace Value := outSpace
  obtain ⟨law,privateLaw,observed⟩ := ffiMeasureInvoke_contextual p hp
  let κ : Kernel (ValidInput p.inputSpace.domain) Value :=
    ⟨fun x => (law x.val x.property).toMeasure, Measurable.of_discrete⟩
  refine ⟨law,κ,privateLaw,⟨fun x => ?_⟩,fun _ => rfl,?_⟩
  · change IsProbabilityMeasure (law x.val x.property).toMeasure
    infer_instance
  · intro x v hx env opened s hs
    let test : Value → Bool := fun a => @decide (a ∈ s) (Classical.propDecidable _)
    have actual := observed env opened v x.val hx test
    change contextualInvokeEvent p v env s = (law x.val x.property).toMeasure s
    rw [← pmf_toMeasure_test _ hs, ← actual]
    simp only [contextualInvokeEvent, test, decide_eq_true_eq]

end OpenDP.Dynamic
