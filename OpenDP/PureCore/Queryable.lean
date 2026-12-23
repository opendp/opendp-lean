module

public import OpenDP.PureCore.Random
public import OpenDP.Concurrent

@[expose] public section

open scoped ENNReal

namespace OpenDP.PureCore

set_option warningAsError true

/-- The only object with hidden state. Like OpenDP's `Queryable<Q, A>`, it
    is a transition closed over whatever it needs, such as the private
    data. Evaluating a query yields the next queryable and, unless the
    query is refused, an answer. -/
structure Queryable (Q : Type u) (A : Type v) where
  State : Type
  state : State
  step : State → Q → Random (State × Option A)
  normalized : ∀ s q, (step s q).Normalized

namespace Queryable

/-- Answer one query. A refused query may still change the state. -/
def eval (qbl : Queryable Q A) (q : Q) : Random (Queryable Q A × Option A) :=
  (qbl.step qbl.state q).map fun (s, a) => ({ qbl with state := s }, a)

/-- Refuses every query. -/
def refuse : Queryable Q A where
  State := Unit
  state := ()
  step _ _ := Random.pure ((), none)
  normalized _ _ := Random.pure_normalized _

end Queryable

/-- What an analyst can observe of a released value, as a protocol on the
    value. Its transitions are the value's own executable transitions; the
    protocol over the private input is their law.

    Every release is given a public handle, and the value behind a handle
    is observed by queries to that handle. A plain value answers its
    single read with itself. A queryable answers its own queries, and the
    queryables it returns become new handles. The registry of handles is
    therefore the analyst's view of concurrently live queryables; no
    queryable stores another's state. -/
class Observable (T : Type u) where
  Query : Type v
  Answer : Type
  State : Type w
  start : T → State
  /-- Stands in for children that are never admitted. -/
  default : State
  step : State → Query → Random (State × Answer)
  normalized : ∀ s q, (step s q).Normalized

/-- A plain value is read in full. -/
instance (T : Type) [Inhabited T] : Observable.{0, 0, 0} T where
  Query := Unit
  Answer := T
  State := T
  start := id
  default := Inhabited.default
  step s _ := Random.pure (s, s)
  normalized _ _ := Random.pure_normalized _

instance (T : Type) [Inhabited T] : Inhabited (Observable.Answer T) :=
  inferInstanceAs (Inhabited T)

namespace Queryable

variable {Q : Type u} {A : Type v} [Observable.{v, va, wa} A]

/-- One transition of the observation of a queryable and its handles. A
    query to the queryable runs its executable step; an answer becomes the
    next handle. A query to a handle runs that handle's observation. -/
def observe (s : Queryable Q A × List (Observable.State A))
    (query : ConcurrentQuery Q (Observable.Query A)) :
    Random ((Queryable Q A × List (Observable.State A)) × ConcurrentAnswer (Observable.Answer A)) :=
  match query with
  | .inl q => (s.1.step s.1.state q).map fun (t, a) =>
    match a with
    | none => (({ s.1 with state := t }, s.2), none)
    | some a => (({ s.1 with state := t }, s.2 ++ [Observable.start a]), some (.inl s.2.length))
  | .inr (k, q) =>
    match s.2[k]? with
    | none => Random.pure (s, none)
    | some t => (Observable.step t q).map fun (u, b) => ((s.1, s.2.set k u), some (.inr b))

theorem observe_normalized (s : Queryable Q A × List (Observable.State A))
    (query : ConcurrentQuery Q (Observable.Query A)) : (observe s query).Normalized := by
  cases query with
  | inl q => exact Random.map_normalized _ _ (s.1.normalized _ _)
  | inr kq =>
    obtain ⟨k, q⟩ := kq
    cases h : s.2[k]? with
    | none => simpa only [observe, h] using Random.pure_normalized (s, none)
    | some t =>
      simpa only [observe, h] using Random.map_normalized
        (fun (u, b) => ((s.1, s.2.set k u), (some (.inr b) : ConcurrentAnswer (Observable.Answer A))))
        _ (Observable.normalized t q)

theorem observe_law_inl (E : Env) (s : Queryable Q A × List (Observable.State A)) (q : Q) :
    (observe s (.inl q)).law E = ((s.1.step s.1.state q).law E).push fun (t, a) =>
      match a with
      | none => (({ s.1 with state := t }, s.2), none)
      | some a => (({ s.1 with state := t }, s.2 ++ [Observable.start a]), some (.inl s.2.length)) :=
  Random.map_law _ _ _

theorem observe_law_inr (E : Env) (s : Queryable Q A × List (Observable.State A)) (k : Nat)
    (q : Observable.Query A) :
    (observe s (.inr (k, q))).law E = match s.2[k]? with
      | none => Law.dirac (s, none)
      | some t => ((Observable.step t q).law E).push fun (u, b) => ((s.1, s.2.set k u), some (.inr b)) := by
  cases h : s.2[k]? with
  | none => simp only [observe, h, Random.pure_law]
  | some t => simp only [observe, h, Random.map_law]

end Queryable

instance (Q : Type u) (A : Type v) [Observable.{v, va, wa} A] :
    Observable (Queryable Q A) where
  Query := ConcurrentQuery Q (Observable.Query A)
  Answer := ConcurrentAnswer (Observable.Answer A)
  State := Queryable Q A × List (Observable.State A)
  start qbl := (qbl, [])
  default := (Queryable.refuse, [])
  step := Queryable.observe
  normalized := Queryable.observe_normalized

instance (Q : Type u) (A : Type v) [Observable.{v, va, wa} A] :
    Inhabited (Observable.Answer (Queryable Q A)) :=
  ⟨(none : ConcurrentAnswer (Observable.Answer A))⟩

end OpenDP.PureCore
