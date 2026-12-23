module

public import OpenDP.PureCore.Measurement

@[expose] public section

open scoped ENNReal

namespace OpenDP.PureCore

set_option warningAsError true

/-! # Running an analyst

The analyst is passed in as a value and the library runs it against the
release. The analyst sees only its history; it never holds a queryable, a
`Random` or a state, so reuse and replay are not expressible. The
interpreter mirrors `Protocol.run` clause for clause, with `Random` in place
of `Law`, and its law is the world's view. -/

variable {TO : Type u} [Observable.{u, v, w} TO]

/-- `Protocol.run` on observation states, executably. -/
def interactFrom (analyst : Analyst (Observable.Query TO) (Observable.Answer TO)) :
    Nat → Observable.State TO → History (Observable.Query TO) (Observable.Answer TO) →
      Random (History (Observable.Query TO) (Observable.Answer TO))
  | 0, _, history => Random.pure history
  | n+1, s, history =>
    match analyst history with
    | none => Random.pure history
    | some q => (Observable.step s q).bind fun (next, a) =>
      interactFrom analyst n next ((q, a) :: history)

theorem interactFrom_normalized (analyst : Analyst (Observable.Query TO) (Observable.Answer TO)) :
    ∀ n s history, (interactFrom analyst n s history).Normalized
  | 0, _, history => Random.pure_normalized history
  | n+1, s, history => by
    unfold interactFrom
    cases analyst history with
    | none => exact Random.pure_normalized history
    | some q =>
      exact Random.bind_normalized _ _ (Observable.normalized s q)
        fun (next, a) => interactFrom_normalized analyst n next ((q, a) :: history)

namespace MeasurementProgram

variable [Domain D] [Metric K] [MetricSpace D K]

/-- Release on `x`, then let `analyst` ask up to `n` queries of the release
    and of everything it returns. The newest exchange is at the head. -/
def interact (m : MeasurementProgram D K TO) (x : ValidInput m.inputDomain)
    (analyst : Analyst (Observable.Query TO) (Observable.Answer TO)) (n : Nat) :
    Random (History (Observable.Query TO) (Observable.Answer TO)) :=
  (m.function x).bind fun o => interactFrom analyst n (Observable.start o) []

theorem interactFrom_law (m : MeasurementProgram D K TO) (E : Env) (x : ValidInput m.inputDomain)
    (analyst : Analyst (Observable.Query TO) (Observable.Answer TO)) :
    ∀ n (s : (m.world E).State) history,
      (interactFrom analyst n s history).law E = (m.world E).run x analyst n s history
  | 0, s, history => by
    rw [interactFrom.eq_1 analyst s history, Protocol.run.eq_1 (m.world E) x analyst s history]
    exact Random.pure_law E history
  | n+1, s, history => by
    rw [interactFrom.eq_2 analyst s history n, Protocol.run.eq_2 (m.world E) x analyst s history n]
    cases analyst history with
    | none => exact Random.pure_law E history
    | some q =>
      rw [Random.bind_law]
      change Law.bind ((Observable.step s q).law E) _ = Law.bind ((Observable.step s q).law E) _
      congr 1
      funext ⟨next, a⟩
      exact interactFrom_law m E x analyst n next ((q, a) :: history)

/-- The executed interaction has exactly the law of the world's view. -/
theorem interact_law (m : MeasurementProgram D K TO) (E : Env) (x : ValidInput m.inputDomain)
    (analyst : Analyst (Observable.Query TO) (Observable.Answer TO)) (n : Nat) :
    (m.interact x analyst n).law E = (m.world E).view x analyst n := by
  rw [interact, Random.bind_law]
  refine Eq.trans ?_ (Law.push_bind ((m.function x).law E) Observable.start
    (fun s : Observable.State TO => (m.world E).run x analyst n s [])).symm
  congr 1
  funext o
  exact interactFrom_law m E x analyst n _ []

theorem interact_normalized (m : MeasurementProgram D K TO) (x : ValidInput m.inputDomain)
    (analyst : Analyst (Observable.Query TO) (Observable.Answer TO)) (n : Nat) :
    (m.interact x analyst n).Normalized :=
  Random.bind_normalized _ _ (m.normalized x)
    fun o => interactFrom_normalized analyst n (Observable.start o) []

end MeasurementProgram

namespace Measurement

variable [Domain D] [Metric K] [MetricSpace D K]

/-- Run an analyst against a release; see `MeasurementProgram.interact`. -/
def interact (m : Measurement D K TO) (x : ValidInput m.inputDomain)
    (analyst : Analyst (Observable.Query TO) (Observable.Answer TO)) (n : Nat) :
    Random (History (Observable.Query TO) (Observable.Answer TO)) :=
  m.toMeasurementProgram.interact x analyst n

/-- Every analyst's transcript is private: on inputs close at `d`, the
    transcript laws satisfy the guarantee that the map gives for `d`, in
    every environment whose host components meet their claims. -/
theorem interact_private (m : Measurement D K TO) (E : Env) (x y : ValidInput m.inputDomain)
    {d : Metric.Distance K} {g : PrivacyGuarantee}
    (close : MetricSpace.close m.inputDomain m.inputMetric x.val y.val d) (hg : m.map d = some g)
    (analyst : Analyst (Observable.Query TO) (Observable.Answer TO)) (n : Nat) :
    g.Holds ((m.interact x analyst n).law E) ((m.interact y analyst n).law E) := by
  simp only [interact, MeasurementProgram.interact_law]
  exact (m.private' E x y d g close hg).views analyst n

end Measurement

end OpenDP.PureCore
