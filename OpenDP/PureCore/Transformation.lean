module

public import OpenDP.PureCore.Measurement

@[expose] public section

open scoped ENNReal

namespace OpenDP.PureCore

set_option warningAsError true

/-! # Transformations

A transformation, as in OpenDP: input and output descriptors, a function
and a stability map. The function is a `Random` program so that a host
component can compute it; its proof says that in every environment it is
deterministic and stable. Chaining a transformation into a measurement
gives a measurement, as `make_chain_mt` does. -/

variable [Domain D] [Metric K] [MetricSpace D K]
variable [Domain D'] [Metric K'] [MetricSpace D' K']
variable [Domain D''] [Metric K''] [MetricSpace D'' K'']

/-- Move a valid value to an equal domain. -/
def castValid {d₁ d₂ : D} (h : d₁ = d₂) (x : ValidInput d₁) : ValidInput d₂ :=
  ⟨x.val, h ▸ x.property⟩

theorem close_cast {d₁ d₂ : D} {k₁ k₂ : K} (hd : d₁ = d₂) (hk : k₁ = k₂)
    {a b : Domain.Carrier D} {d : Metric.Distance K}
    (h : MetricSpace.close d₁ k₁ a b d) : MetricSpace.close d₂ k₂ a b d := by
  subst hd; subst hk; exact h

/-- In environment `E`, `function` returns the value of a function with
    probability one, and that function is stable under `map`. -/
def StableIn (E : Env) (inputDomain : D) (inputMetric : K) (outputDomain : D') (outputMetric : K')
    (function : ValidInput inputDomain → Random (ValidInput outputDomain))
    (map : Metric.Distance K → Option (Metric.Distance K')) : Prop :=
  ∃ f : ValidInput inputDomain → ValidInput outputDomain,
    (∀ x, (function x).law E = Law.dirac (f x)) ∧
    ∀ (x y : ValidInput inputDomain) d d',
      MetricSpace.close inputDomain inputMetric x.val y.val d → map d = some d' →
      MetricSpace.close outputDomain outputMetric (f x).val (f y).val d'

structure Transformation (D K D' K' : Type) [Domain D] [Metric K] [MetricSpace D K]
    [Domain D'] [Metric K'] [MetricSpace D' K'] where
  inputDomain : D
  inputMetric : K
  outputDomain : D'
  outputMetric : K'
  inputCompatible : MetricSpace.compatible inputDomain inputMetric
  outputCompatible : MetricSpace.compatible outputDomain outputMetric
  function : ValidInput inputDomain → Random (ValidInput outputDomain)
  /-- `none` means the map does not certify this distance. -/
  map : Metric.Distance K → Option (Metric.Distance K')
  normalized : ∀ x, (function x).Normalized
  stable : ∀ E, StableIn E inputDomain inputMetric outputDomain outputMetric function map

namespace Transformation

def invoke (t : Transformation D K D' K') (x : ValidInput t.inputDomain) :
    Random (ValidInput t.outputDomain) :=
  t.function x

/-- A checked deterministic transformation of the existing library. -/
def ofPure (t : OpenDP.Transformation D K D' K') : Transformation D K D' K' where
  inputDomain := t.inputDomain
  inputMetric := t.inputMetric
  outputDomain := t.outputDomain
  outputMetric := t.outputMetric
  inputCompatible := t.inputCompatible
  outputCompatible := t.outputCompatible
  function x := .pure ⟨t.eval x.val, t.valid _ x.property⟩
  map d := some (t.map d)
  normalized _ := trivial
  stable _ := ⟨fun x => ⟨t.eval x.val, t.valid _ x.property⟩, fun _ => rfl,
    fun x y d d' close h => by
      cases Option.some.inj h
      exact t.stable _ _ _ x.property y.property close⟩

/-- Two transformations in sequence. The output space of `t1` must be the
    input space of `t2`. -/
def chain (t2 : Transformation D' K' D'' K'') (t1 : Transformation D K D' K')
    (hd : t1.outputDomain = t2.inputDomain) (hm : t1.outputMetric = t2.inputMetric) :
    Transformation D K D'' K'' where
  inputDomain := t1.inputDomain
  inputMetric := t1.inputMetric
  outputDomain := t2.outputDomain
  outputMetric := t2.outputMetric
  inputCompatible := t1.inputCompatible
  outputCompatible := t2.outputCompatible
  function x := (t1.function x).bind fun y => t2.function (castValid hd y)
  map d := (t1.map d).bind t2.map
  normalized x := Random.bind_normalized _ _ (t1.normalized x) fun _ => t2.normalized _
  stable E := by
    obtain ⟨f1, hf1, hs1⟩ := t1.stable E
    obtain ⟨f2, hf2, hs2⟩ := t2.stable E
    refine ⟨fun x => f2 (castValid hd (f1 x)), fun x => ?_, fun x y d d'' close h => ?_⟩
    · rw [Random.bind_law, hf1, Law.dirac_bind, hf2]
    · obtain ⟨d', h1, h2⟩ := Option.bind_eq_some_iff.mp h
      exact hs2 _ _ d' d'' (close_cast hd hm (hs1 x y d d' close h1)) h2

end Transformation

/-- The fallible form of `Transformation.chain`, as OpenDP's
    `make_chain_tt`: `none` when the spaces differ. -/
def makeChainTT [DecidableEq D'] [DecidableEq K'] (t2 : Transformation D' K' D'' K'')
    (t1 : Transformation D K D' K') : Option (Transformation D K D'' K'') :=
  if h : t1.outputDomain = t2.inputDomain ∧ t1.outputMetric = t2.inputMetric then
    some (t2.chain t1 h.1 h.2)
  else none

section Chain

variable {TO : Type u} [Observable.{u, v, w} TO]

/-- The executable part of `Measurement.chain`. -/
def chainProgram (m : Measurement D' K' TO) (t : Transformation D K D' K')
    (hd : t.outputDomain = m.inputDomain) : MeasurementProgram D K TO where
  inputDomain := t.inputDomain
  inputMetric := t.inputMetric
  inputCompatible := t.inputCompatible
  function x := (t.function x).bind fun y => m.function (castValid hd y)
  map d := (t.map d).bind m.map
  normalized x := Random.bind_normalized _ _ (t.normalized x) fun _ => m.normalized _

/-- At `x`, the chained release is the release of `m` at the value of `t`. -/
def chainProgram_refinement (m : Measurement D' K' TO) (t : Transformation D K D' K')
    (hd : t.outputDomain = m.inputDomain) (E : Env) (f : ValidInput t.inputDomain → ValidInput t.outputDomain)
    (hf : ∀ x, (t.function x).law E = Law.dirac (f x)) (x : ValidInput t.inputDomain) :
    Protocol.StateRefinement ((chainProgram m t hd).world E) (m.world E) x (castValid hd (f x)) where
  project := id
  init_eq := by
    change Law.push (Law.push (((t.function x).bind fun y => m.function (castValid hd y)).law E)
      Observable.start) id = Law.push ((m.function (castValid hd (f x))).law E) Observable.start
    rw [Law.push_id, Random.bind_law, hf, Law.dirac_bind]
  step_eq _ _ := Law.push_id _

/-- A transformation followed by a measurement, as OpenDP's `make_chain_mt`.
    The output space of `t` must be the input space of `m`. -/
def Measurement.chain (m : Measurement D' K' TO) (t : Transformation D K D' K')
    (hd : t.outputDomain = m.inputDomain) (hm : t.outputMetric = m.inputMetric) :
    Measurement D K TO :=
  { chainProgram m t hd with
    private' := fun E x y d g close hg => by
      obtain ⟨f, hf, hs⟩ := t.stable E
      obtain ⟨d', h1, h2⟩ := Option.bind_eq_some_iff.mp hg
      exact RosterLeafPrivacy.of_refinement
        (chainProgram_refinement m t hd E f hf x) (chainProgram_refinement m t hd E f hf y)
        (m.private' E _ _ d' g (close_cast hd hm (hs x y d d' close h1)) h2) }

/-- The fallible form of `Measurement.chain`: `none` when the spaces differ. -/
def makeChainMT [DecidableEq D'] [DecidableEq K'] (m : Measurement D' K' TO)
    (t : Transformation D K D' K') : Option (Measurement D K TO) :=
  if h : t.outputDomain = m.inputDomain ∧ t.outputMetric = m.inputMetric then
    some (m.chain t h.1 h.2)
  else none

end Chain

end OpenDP.PureCore
