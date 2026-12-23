module

public import OpenDP.PureCore.Queryable
public import OpenDP.PureCore.Privacy
public import OpenDP.InteractiveLeaves

@[expose] public section

open scoped ENNReal

namespace OpenDP.PureCore

open Compact (Sampler)

set_option warningAsError true

/-- The executable part of a measurement, as in OpenDP: input descriptors,
    a function and a privacy map. Nothing here has state. The function
    may return a queryable, which then owns whatever state it needs. -/
structure MeasurementProgram (D K : Type) [Domain D] [Metric K] [MetricSpace D K]
    (TO : Type u) where
  inputDomain : D
  inputMetric : K
  inputCompatible : MetricSpace.compatible inputDomain inputMetric
  function : ValidInput inputDomain → Random TO
  /-- `none` means the map does not certify this distance. -/
  map : Metric.Distance K → Option PrivacyGuarantee
  normalized : ∀ x, (function x).Normalized

/-- Everything an analyst can observe of the release, as a protocol over
    the private input, when host components reply as in `E`. -/
noncomputable def MeasurementProgram.world [Domain D] [Metric K] [MetricSpace D K]
    {TO : Type u} [Observable.{u, v, w} TO] (m : MeasurementProgram D K TO) (E : Env) :
    Protocol.{v, w} (ValidInput m.inputDomain) (Observable.Query TO) (Observable.Answer TO) where
  State := Observable.State TO
  init x := ((m.function x).law E).push Observable.start
  step _ s q := (Observable.step s q).law E
  init_probability x := Law.push_probability _ ((m.function x).law_probability E (m.normalized x)) _
  step_probability _ s q := (Observable.step s q).law_probability E (Observable.normalized s q)

/-- A measurement: the program, and a proof that its map bounds the privacy
    loss of everything an analyst can observe of the release. For a plain
    value that is its law; for a queryable it is every adaptive interaction
    with it and with the queryables it returns. It holds in every
    environment whose host components meet their claims. -/
structure Measurement (D K : Type) [Domain D] [Metric K] [MetricSpace D K]
    (TO : Type u) [Observable.{u, v, w} TO] extends MeasurementProgram D K TO where
  private' : ∀ (E : Env) (x y : ValidInput inputDomain) d g,
    MetricSpace.close inputDomain inputMetric x.val y.val d → map d = some g →
    RosterLeafPrivacy (toMeasurementProgram.world E) x y g

namespace Measurement

variable [Domain D] [Metric K] [MetricSpace D K]

def invoke {TO : Type u} [Observable.{u, v, w} TO] (m : Measurement D K TO)
    (x : ValidInput m.inputDomain) : Random TO :=
  m.function x

/-- A checked sampler measurement releases a plain value. -/
def ofSampler {A : Type} [Inhabited A] (m : OpenDP.Measurement D K A Id Sampler) :
    Measurement D K A where
  inputDomain := m.inputDomain
  inputMetric := m.inputMetric
  inputCompatible := m.inputCompatible
  function x := Random.ofSampler (m.eval x.val)
  map d := some (m.map d)
  normalized x := Random.ofSampler_normalized _ (m.normalized x.val x.property)
  private' E x y d g close hg := by
    cases Option.some.inj hg
    have refine (z : ValidInput m.inputDomain) :
        Protocol.StateRefinement (MeasurementProgram.world {
          inputDomain := m.inputDomain, inputMetric := m.inputMetric,
          inputCompatible := m.inputCompatible,
          function := fun x => Random.ofSampler (m.eval x.val),
          map := fun d => some (m.map d),
          normalized := fun x => Random.ofSampler_normalized _ (m.normalized x.val x.property) } E)
          (m.reveal Unit).protocol z z :=
      ⟨id, by
        change Law.push (Law.push ((Random.ofSampler (m.eval z.val)).law E) id) id = (m.eval z.val).law
        rw [Law.push_id, Law.push_id, Random.ofSampler_law],
       fun s _ => by
        change Law.push ((Random.pure (s, s)).law E) (fun a => (id a.1, a.2)) = Law.dirac (s, s)
        rw [Random.pure_law, Law.dirac_push]
        rfl⟩
    exact RosterLeafPrivacy.of_refinement (refine x) (refine y)
      (m.reveal_rosterLeafPrivacy Unit x y d close)

end Measurement

end OpenDP.PureCore
