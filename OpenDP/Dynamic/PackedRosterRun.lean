module

public import OpenDP.Dynamic.PackedStartupLaw
import OpenDP.Probability.Push

@[expose] public section

open scoped ENNReal
open MeasureTheory

namespace OpenDP.Dynamic

set_option warningAsError true

/-- A boundary of the flat serial execution. The raw slots have not been
    replaced by accounting state. The names and closures are those of
    the original startup, and the slots coexist in a native world. -/
def LiveRegistry.RosterReady {I H : Type} {Slot : I → Type}
    (cs : LiveRegistry H Slot) (xs : List Value) : Prop :=
  cs.AlignedRoster xs ∧ DistinctLiveHandles cs.names ∧ ∃ w, cs.atWorld w

/-- The conditional experiment of one selected live occurrence. This
    contract is local to the full raw boundary and prior history, not a
    specification of the composite step. Fixed and filter experiments
    can obtain its `localLaw` from `FramedCallExperiment`. -/
structure LiveRegistry.RosterCallPlan {I H X Q A : Type} {Slot : I → Type}
    (cs : LiveRegistry H Slot) (k : Nat) (i : I) (s : Slot i) (b : LiveBinding H (Slot i))
    (child : I → Protocol X Q A) (project : ∀ j, Slot j → (child j).State) (x : X) (q : Q) where
  request : PackedMeasurement
  answer : Option Value → A
  before : Entropy.Stream → Void IO.RealWorld
  entry : ∀ᵐ ω ∂Entropy.iid, b.mutex.atState s (before ω) ∧ (cs.forget k).atWorld (before ω)
  read : snapshotFrame b.cell (cs.forget k).atWorld
  write : transitionFrame b.cell (cs.forget k).atWorld
  localLaw : (submissionStepLaw (b.mutex.withFrame _ read write) (b.queryable.submit request) before).push
    (fun (t,a) => (project i t,answer a)) = (child i).step x (project i s) q

/-- Supply the primitive experiment once and use the constructor's
    framed slot law to discharge the selected-child projection. -/
def LiveRegistry.RosterCallPlan.ofExperiment {I H X Q A R : Type} {Slot : I → Type}
    {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    {child : I → Protocol X Q A} {project : ∀ j, Slot j → (child j).State} {x : X} {q : Q}
    {next : Option R} {pending : R → Slot i} {reserved : Void IO.RealWorld → Void IO.RealWorld}
    {release : Release Value} {ready : Entropy.Session → Entropy.Stream → Prop}
    (e : FramedCallExperiment b.mutex (cs.forget k).atWorld s next pending reserved release ready)
    (p : PackedMeasurement) (answer : Option Value → A)
    (localLaw : (submissionStepLaw (b.mutex.withFrame _ e.read e.write) (b.queryable.submit p) e.before).push
      (fun (t,a) => (project i t,answer a)) = (child i).step x (project i s) q) :
    cs.RosterCallPlan k i s b child project x q :=
  ⟨p,answer,e.before,e.entry,e.read,e.write,localLaw⟩

noncomputable def LiveRegistry.RosterCallPlan.raw {I H X Q A : Type} {Slot : I → Type}
    {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    {child : I → Protocol X Q A} {project : ∀ j, Slot j → (child j).State} {x : X} {q : Q}
    (plan : cs.RosterCallPlan k i s b child project x q) : Law (Slot i × Option Value) :=
  fun (t,a) => Entropy.iid {ω | ∃ u,
    LiveRegistry.atWorld (cs.set k ⟨i,⟨t,some b⟩⟩) u ∧
      (EIO.adapt Error.code (b.queryable.submit plan.request)) (plan.before ω) = nativeSubmissionResponse a u}

theorem LiveRegistry.RosterCallPlan.entryWorld {I H X Q A : Type} {Slot : I → Type}
    {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    {child : I → Protocol X Q A} {project : ∀ j, Slot j → (child j).State} {x : X} {q : Q}
    (plan : cs.RosterCallPlan k i s b child project x q) (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩) :
    ∀ᵐ ω ∂Entropy.iid, cs.atWorld (plan.before ω) := by
  have ⟨hk,get⟩ := List.getElem?_eq_some_iff.mp entry
  refine plan.entry.mono fun ω h => ?_
  have simultaneous := (cs.set_atWorld k i s s b entry (plan.before ω)).mpr h
  rwa [← get,List.set_getElem_self hk] at simultaneous

/-- The raw step measures the exported call on the original closure.
    The call expression in `raw` is identified with that ABI call
    through the occurrence alignment, not by decoding a host pointer. -/
theorem LiveRegistry.RosterCallPlan.raw_eq {I H X Q A : Type} {Slot : I → Type}
    {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    {child : I → Protocol X Q A} {project : ∀ j, Slot j → (child j).State} {x : X} {q : Q}
    (plan : cs.RosterCallPlan k i s b child project x q) (xs : List Value)
    (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩) (aligned : cs.AlignedRoster xs) :
    rosterCall xs k plan.request = some (EIO.adapt Error.code (b.queryable.submit plan.request)) ∧
    plan.raw = submissionStepLaw (b.mutex.withFrame _ plan.read plan.write) (b.queryable.submit plan.request) plan.before := by
  obtain ⟨hk,returned⟩ := aligned.returned entry
  refine ⟨rosterCall_at hk returned plan.request,?_⟩
  obtain ⟨native,route,law⟩ := cs.rosterCall_framedLaw xs k i s b entry aligned plan.request plan.before
    (fun _ => True) (fun f _ _ _ h e => ⟨plan.read f h.1 e,trivial⟩)
    (fun f _ _ _ h e => ⟨plan.write f h.1 e,trivial⟩)
  rw [rosterCall_at hk returned plan.request] at route
  cases route
  simp only [true_and] at law
  rw [show plan.raw = _ from law]
  unfold submissionStepLaw observedSubmissionStepLaw
  simp only [SerialMutex.withFrame,and_true]

/-- The budget constructors finalize a deterministic slot in both
    admission branches. The preserved mode invariant follows from those
    two possible slot updates; it does not require a new roster proof. -/
theorem LiveRegistry.RosterCallPlan.finalizes {I H X Q A R : Type} {Slot : I → Type}
    {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    {child : I → Protocol X Q A} {project : ∀ j, Slot j → (child j).State} {x : X} {q : Q}
    (plan : cs.RosterCallPlan k i s b child project x q) (xs : List Value)
    (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩) (aligned : cs.AlignedRoster xs)
    (grant : Option R) (release : Law Value) (finish : R → Slot i)
    (kernel : submissionStepLaw (b.mutex.withFrame _ plan.read plan.write) (b.queryable.submit plan.request) plan.before =
      match grant with
      | none => Law.dirac (s,none)
      | some n => release.push (fun a => (finish n,some a)))
    (good : Slot i → Prop) (old : good s) (new : ∀ n, grant = some n → good (finish n)) :
    ∀ t a, plan.raw (t,a) ≠ 0 → good t := by
  classical
  intro t a support
  rw [(plan.raw_eq xs entry aligned).2,kernel] at support
  cases hg : grant with
  | none =>
    have eq : (t,a) = (s,none) := by
      by_contra ne
      exact support (by simp [hg,Law.dirac,ne])
    have same : t = s := congrArg Prod.fst eq
    rwa [same]
  | some n =>
    rw [hg] at support
    obtain ⟨_,eq,_⟩ := release.exists_of_push_ne_zero (fun v => (finish n,some v)) (t,a) support
    have same : finish n = t := congrArg Prod.fst eq
    rw [← same]
    exact new n hg

theorem budgetProtocol_step_finalized {X R : Type} {Q : Type u}
    (reply : X → Q → Law Value) (prob : ∀ x q, Law.IsProbability (reply x q))
    (admit : R → Q → Option R) (initial r : R) (x : X) (q : Q) :
    (budgetProtocol reply prob admit initial).step x r q =
      budgetFinalizedLaw (admit r q) (reply x q) r id := by
  unfold budgetProtocol budgetFinalizedLaw
  dsimp only
  cases admit r q <;> rfl

/-- Shared adapter for fixed-budget and filter modes. The mode supplies
    its native finalized-slot law; the remaining-budget projection and
    the idle/closure invariant are transported generically. -/
noncomputable def LiveRegistry.RosterCallPlan.ofBudgetExperiment
    {I H X Q R : Type} {Slot : I → Type} {cs : LiveRegistry H Slot} {k : Nat} {i : I}
    {s : Slot i} {b : LiveBinding H (Slot i)}
    {child : I → Protocol X Q (Option Value)} {project : ∀ j, Slot j → (child j).State} {x : X} {q : Q}
    {grant : Option R} {pending : R → Slot i} {reserved : Void IO.RealWorld → Void IO.RealWorld}
    {eval : Release Value} {ready : Entropy.Session → Entropy.Stream → Prop}
    (e : FramedCallExperiment b.mutex (cs.forget k).atWorld s grant pending reserved eval ready)
    (p : PackedMeasurement) (draw : Law Value) (finish : R → Slot i) (xs : List Value)
    (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩) (aligned : cs.AlignedRoster xs)
    (law : submissionStepLaw (b.mutex.withFrame _ e.read e.write) (b.queryable.submit p) e.before =
      budgetFinalizedLaw grant draw s finish)
    (cost : R → (child i).State) (project_finish : ∀ n, project i (finish n) = cost n)
    (budget_step : (child i).step x (project i s) q =
      budgetFinalizedLaw grant draw (project i s) cost)
    (good : Slot i → Prop) (old : good s) (new : ∀ n, grant = some n → good (finish n)) :
    {plan : cs.RosterCallPlan k i s b child project x q // ∀ t a, plan.raw (t,a) ≠ 0 → good t} := by
  have projected : (submissionStepLaw (b.mutex.withFrame _ e.read e.write) (b.queryable.submit p) e.before).push
      (fun (t,a) => (project i t,a)) = (child i).step x (project i s) q := by
    rw [law,budget_step]
    cases grant <;> simp only [budgetFinalizedLaw,Law.dirac_push,Law.push_comp,Function.comp_def,project_finish]
  let plan := LiveRegistry.RosterCallPlan.ofExperiment e p id projected
  refine ⟨plan,plan.finalizes xs entry aligned grant draw finish ?_ good old new⟩
  cases grant <;> exact law

/-- A supported outcome has a witness at which both the entry and return
    registries are realized, and the original exported call connects the
    two worlds. Any additional almost-sure boundary fact can be retained
    in that witness (in particular, a future entropy coupling's anchor). -/
theorem LiveRegistry.RosterCallPlan.supportedCall {I H X Q A : Type} {Slot : I → Type}
    {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    {child : I → Protocol X Q A} {project : ∀ j, Slot j → (child j).State} {x : X} {q : Q}
    (plan : cs.RosterCallPlan k i s b child project x q) {xs : List Value}
    (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩) (aligned : cs.AlignedRoster xs)
    (t : Slot i) (a : Option Value) (support : plan.raw (t,a) ≠ 0)
    (boundary : Entropy.Stream → Prop) (valid : ∀ᵐ ω ∂Entropy.iid, boundary ω) :
    ∃ native : EIO UInt64 Value, rosterCall xs k plan.request = some native ∧
      ∃ ω u, boundary ω ∧ cs.atWorld (plan.before ω) ∧
        LiveRegistry.atWorld (cs.set k ⟨i,⟨t,some b⟩⟩) u ∧ native (plan.before ω) = nativeSubmissionResponse a u := by
  let native := EIO.adapt Error.code (b.queryable.submit plan.request)
  refine ⟨native,(plan.raw_eq xs entry aligned).1,?_⟩
  by_contra no
  apply support
  let event := {ω | ∃ u, LiveRegistry.atWorld (cs.set k ⟨i,⟨t,some b⟩⟩) u ∧ native (plan.before ω) = nativeSubmissionResponse a u}
  have empty : event =ᵐ[Entropy.iid] (∅ : Set Entropy.Stream) := by
    filter_upwards [valid,plan.entryWorld entry] with ω hvalid hworld
    change (∃ u, LiveRegistry.atWorld (cs.set k ⟨i,⟨t,some b⟩⟩) u ∧
      native (plan.before ω) = nativeSubmissionResponse a u) ↔ False
    exact ⟨fun ⟨u,hw,call⟩ => no ⟨ω,u,hvalid,hworld,hw,call⟩,False.elim⟩
  change Entropy.iid event = 0
  rw [measure_congr empty,measure_empty]

/-- The certified observation pairs an exact ABI return with the finalized
    registry. Neither the mutable registry nor the world token is observable
    as a raw ABI result. -/
def LiveRegistry.RosterCallPlan.Returns {I H X Q A : Type} {Slot : I → Type}
    {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    {child : I → Protocol X Q A} {project : ∀ j, Slot j → (child j).State} {x : X} {q : Q}
    (plan : cs.RosterCallPlan k i s b child project x q) (ω : Entropy.Stream)
    (z : Slot i × Option Value) (u : Void IO.RealWorld) : Prop :=
  LiveRegistry.atWorld (cs.set k ⟨i,⟨z.1,some b⟩⟩) u ∧
    EIO.adapt Error.code (b.queryable.submit plan.request) (plan.before ω) = nativeSubmissionResponse z.2 u

/-- Two observed outcomes of the same native invocation agree. Mutex
    snapshot uniqueness identifies the selected slot even if the proof
    of registry ownership was obtained in two different ways. -/
theorem LiveRegistry.RosterCallPlan.returns_unique {I H X Q A : Type} {Slot : I → Type}
    {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    {child : I → Protocol X Q A} {project : ∀ j, Slot j → (child j).State} {x : X} {q : Q}
    (plan : cs.RosterCallPlan k i s b child project x q) (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩)
    (ω : Entropy.Stream) (z z' : Slot i × Option Value) (u u' : Void IO.RealWorld)
    (first : plan.Returns ω z u) (second : plan.Returns ω z' u') : z = z' := by
  obtain ⟨hf,call⟩ := first
  obtain ⟨hs,call'⟩ := second
  have response := call.symm.trans call'
  have eq : z.2 = z'.2 ∧ u = u' := by
    generalize z.2 = a at response ⊢
    generalize z'.2 = a' at response ⊢
    cases a <;> cases a' <;> simp_all [nativeSubmissionResponse]
  rw [← eq.2] at hs
  exact Prod.ext (b.mutex.unique ((cs.set_atWorld k i s z.1 b entry u).mp hf).1
    ((cs.set_atWorld k i s z'.1 b entry u).mp hs).1) eq.1

/-- A rejected budget request has one raw outcome and consumes no
    release entropy. The observed world is still the ABI return. -/
theorem LiveRegistry.RosterCallPlan.discrete_denied {I H X Q A : Type} {Slot : I → Type}
    {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    {child : I → Protocol X Q A} {project : ∀ j, Slot j → (child j).State} {x : X} {q : Q}
    (plan : cs.RosterCallPlan k i s b child project x q) (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩)
    (denied : ∀ᵐ ω ∂Entropy.iid, ∃ u, plan.Returns ω (s,none) u) :
    Entropy.DiscreteObservation (fun ω z => ∃ u, plan.Returns ω z u) := by
  have uniq ω z z' (h : ∃ u, plan.Returns ω z u) (h' : ∃ u, plan.Returns ω z' u) : z = z' := by
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := h'
    exact plan.returns_unique entry ω z z' u v hu hv
  refine ⟨uniq,?_,⟨{(s,none)},Set.countable_singleton _,?_⟩⟩
  · intro z
    have value : MeasurableSet {ω : Entropy.Stream | z = (s,none)} := by
      by_cases he : z = (s,none) <;> simp [he]
    apply value.nullMeasurableSet.congr
    filter_upwards [denied] with ω h
    exact ⟨fun eq => (show z = _ from eq).symm ▸ h, fun h' => uniq ω _ _ h' h⟩
  · exact denied.mono (fun _ h => ⟨(s,none),rfl,h⟩)

/-- An admitted framed call inherits its countable fibers from the
    successful release, while keeping the exact finalized slot and world.
    The wrapper premise is an execution equation, not a law or a
    measurability assumption about the host objects. -/
theorem LiveRegistry.RosterCallPlan.discrete_ofReleasedObservation {I H X Q A : Type} {Slot : I → Type}
    {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    {child : I → Protocol X Q A} {project : ∀ j, Slot j → (child j).State} {x : X} {q : Q}
    (plan : cs.RosterCallPlan k i s b child project x q) (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩)
    (finish : Slot i) (action : Release Value) (session : Entropy.Session)
    (obs : Entropy.DiscreteObservation (fun ω a => ∃ u, runRelease action (session.before ω) = .ok a u))
    (wrapper : ∀ᵐ ω ∂Entropy.iid, ∀ a u, runRelease action (session.before ω) = .ok a u →
      ∃ v, plan.Returns ω (finish,some a) v) :
    Entropy.DiscreteObservation (fun ω z => ∃ u, plan.Returns ω z u) := by
  let observed ω a := ∃ u, runRelease action (session.before ω) = .ok a u
  have uniq ω z z' (h : ∃ u, plan.Returns ω z u) (h' : ∃ u, plan.Returns ω z' u) : z = z' := by
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := h'
    exact plan.returns_unique entry ω z z' u v hu hv
  apply obs.encode observed (fun a => (finish,some a)) (fun _ _ h => Option.some.inj (congrArg Prod.snd h)) _ uniq
  obtain ⟨_,_,total⟩ := obs.countablyTotal
  filter_upwards [wrapper,total] with ω h ⟨a,_,⟨u,ok⟩⟩ z
  constructor
  · intro native
    exact ⟨a,⟨u,ok⟩,uniq ω _ _ (h a u ok) native⟩
  · rintro ⟨a,⟨u,ok⟩,rfl⟩
    exact h a u ok

theorem LiveRegistry.RosterCallPlan.discrete_released {I H X Q A : Type} {Slot : I → Type}
    {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    {child : I → Protocol X Q A} {project : ∀ j, Slot j → (child j).State} {x : X} {q : Q}
    (plan : cs.RosterCallPlan k i s b child project x q) (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩)
    (finish : Slot i) (action : Release Value) (p : Compact.Sampler Value)
    (refines : action.Refines p) (normalized : p.Normalized) (session : Entropy.Session)
    (source : ∀ᵐ ω ∂Entropy.iid, Entropy.Opens ω (session.before ω) (session.handle ω) (session.after ω) (session.atOffset ω))
    (wrapper : ∀ᵐ ω ∂Entropy.iid, ∀ a u, runRelease action (session.before ω) = .ok a u →
      ∃ v, plan.Returns ω (finish,some a) v) :
    Entropy.DiscreteObservation (fun ω z => ∃ u, plan.Returns ω z u) :=
  plan.discrete_ofReleasedObservation entry finish action session
    (Entropy.runRelease_discrete refines normalized session source) wrapper

/-- Countable fibers are inherited from the same primitive experiment
    that proves the finalized-slot law. No ABI measurability premise is
    needed from a bounded constructor. -/
theorem LiveRegistry.RosterCallPlan.discrete_ofFrameObservation {I H X Q A R : Type} {Slot : I → Type}
    {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    {child : I → Protocol X Q A} {project : ∀ j, Slot j → (child j).State} {x : X} {q : Q}
    (plan : cs.RosterCallPlan k i s b child project x q) (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩)
    (grant : Option R) (finish : R → Slot i) (action : Release Value) (session : Entropy.Session)
    (obs : ∀ n, grant = some n → Entropy.DiscreteObservation
      (fun ω a => ∃ u, runRelease action (session.before ω) = .ok a u))
    (frame : SubmissionFrame (b.mutex.withFrame _ plan.read plan.write) (b.queryable.submit plan.request)
      plan.before s grant finish action session) : Entropy.DiscreteObservation (fun ω z => ∃ u, plan.Returns ω z u) := by
  have returned ω t a u (call : b.queryable.submit plan.request (plan.before ω) = submissionResponse a u)
      (world : (b.mutex.withFrame _ plan.read plan.write).atState t u) : plan.Returns ω (t,a) u :=
    ⟨(cs.set_atWorld k i s t b entry u).mpr world,(adapt_submission_iff _ _ _ _).mpr call⟩
  cases grant with
  | none =>
    apply plan.discrete_denied entry
    exact frame.mono (fun ω ⟨u,call,world⟩ => ⟨u,returned ω s none u call world⟩)
  | some n =>
    apply plan.discrete_ofReleasedObservation entry (finish n) action session (obs n rfl)
    filter_upwards [show ∀ᵐ ω ∂Entropy.iid, ∃ u, _ from frame] with ω ⟨u,call,world⟩ a v release
    rw [release] at call
    exact ⟨u,returned ω (finish n) (some a) u call world⟩

theorem LiveRegistry.RosterCallPlan.discrete_frame {I H X Q A R : Type} {Slot : I → Type}
    {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    {child : I → Protocol X Q A} {project : ∀ j, Slot j → (child j).State} {x : X} {q : Q}
    (plan : cs.RosterCallPlan k i s b child project x q) (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩)
    (grant : Option R) (finish : R → Slot i) (action : Release Value) (p : Compact.Sampler Value)
    (refines : action.Refines p) (normalized : p.Normalized) (session : Entropy.Session)
    (source : ∀ n, grant = some n → ∀ᵐ ω ∂Entropy.iid,
      Entropy.Opens ω (session.before ω) (session.handle ω) (session.after ω) (session.atOffset ω))
    (frame : SubmissionFrame (b.mutex.withFrame _ plan.read plan.write) (b.queryable.submit plan.request)
      plan.before s grant finish action session) : Entropy.DiscreteObservation (fun ω z => ∃ u, plan.Returns ω z u) :=
  plan.discrete_ofFrameObservation entry grant finish action session
    (fun n hn => Entropy.runRelease_discrete refines normalized session (source n hn)) frame

theorem LiveRegistry.RosterCallPlan.discrete_frameWithin {I H X Q A R : Type} {Slot : I → Type}
    {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    {child : I → Protocol X Q A} {project : ∀ j, Slot j → (child j).State} {x : X} {q : Q}
    (plan : cs.RosterCallPlan k i s b child project x q) (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩)
    (grant : Option R) (finish : R → Slot i) (action : Release Value) (p : Compact.Sampler Value)
    {cap : Nat} (follows : Entropy.FollowsWithin action p.logical cap) (normalized : p.Normalized)
    (session : Entropy.Session) (source : ∀ n, grant = some n → session.OpensFor p.logical cap)
    (frame : SubmissionFrame (b.mutex.withFrame _ plan.read plan.write) (b.queryable.submit plan.request)
      plan.before s grant finish action session) : Entropy.DiscreteObservation (fun ω z => ∃ u, plan.Returns ω z u) :=
  plan.discrete_ofFrameObservation entry grant finish action session
    (fun n hn => Entropy.runRelease_discreteWithin follows normalized session (source n hn)) frame

/-- A primitive budget experiment determines all proof-side evidence
    for its call: exact input closure, finalized-slot law, countable
    fibers and preservation of the idle/closure invariant. -/
noncomputable def LiveRegistry.RosterCallPlan.ofBudgetFrame
    {I H X Q R : Type} {Slot : I → Type} {cs : LiveRegistry H Slot} {k : Nat} {i : I}
    {s : Slot i} {b : LiveBinding H (Slot i)}
    {child : I → Protocol X Q (Option Value)} {project : ∀ j, Slot j → (child j).State} {x : X} {q : Q}
    {grant : Option R} {pending : R → Slot i} {reserved : Void IO.RealWorld → Void IO.RealWorld}
    {action : Release Value}
    (e : FramedCallExperiment b.mutex (cs.forget k).atWorld s grant pending reserved action)
    (p : PackedMeasurement) (sampler : Compact.Sampler Value) (norm : sampler.Normalized) (refines : action.Refines sampler)
    (finish : R → Slot i) (xs : List Value) (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩) (aligned : cs.AlignedRoster xs)
    (frame : SubmissionFrame (b.mutex.withFrame _ e.read e.write) (b.queryable.submit p) e.before s grant finish action e.entropy)
    (cost : R → (child i).State) (project_finish : ∀ n, project i (finish n) = cost n)
    (budget_step : (child i).step x (project i s) q = budgetFinalizedLaw grant sampler.law (project i s) cost)
    (good : Slot i → Prop) (old : good s) (new : ∀ n, grant = some n → good (finish n)) :
    {plan : cs.RosterCallPlan k i s b child project x q //
      (∀ t a, plan.raw (t,a) ≠ 0 → good t) ∧
      plan.request = p ∧ plan.answer = id ∧ plan.before = e.before ∧
      plan.raw = budgetFinalizedLaw grant sampler.law s finish ∧
      Entropy.DiscreteObservation (fun ω z => ∃ u, plan.Returns ω z u)} := by
  have source n hn := (e.source n hn).mono (fun _ h => h.2)
  have law := SubmissionFrame.law _ b.queryable p e.before s grant finish action e.entropy sampler norm refines source frame
  let built := LiveRegistry.RosterCallPlan.ofBudgetExperiment e p sampler.law finish xs entry aligned law
    cost project_finish budget_step good old new
  let plan := built.val
  refine ⟨plan,built.property,rfl,rfl,rfl,?_,?_⟩
  · exact (plan.raw_eq xs entry aligned).2.trans law
  · exact plan.discrete_frame entry grant finish action sampler refines norm e.entropy source frame

noncomputable def LiveRegistry.RosterCallPlan.ofBudgetFrameWithin
    {I H X Q R : Type} {Slot : I → Type} {cs : LiveRegistry H Slot} {k : Nat} {i : I}
    {s : Slot i} {b : LiveBinding H (Slot i)}
    {child : I → Protocol X Q (Option Value)} {project : ∀ j, Slot j → (child j).State} {x : X} {q : Q}
    {grant : Option R} {pending : R → Slot i} {reserved : Void IO.RealWorld → Void IO.RealWorld}
    {action : Release Value} {cap : Nat} (sampler : Compact.Sampler Value)
    (e : FramedCallExperiment b.mutex (cs.forget k).atWorld s grant pending reserved action
      (fun session ω => session.OpensForAt sampler.logical cap ω))
    (p : PackedMeasurement) (norm : sampler.Normalized) (follows : Entropy.FollowsWithin action sampler.logical cap)
    (finish : R → Slot i) (xs : List Value) (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩) (aligned : cs.AlignedRoster xs)
    (frame : SubmissionFrame (b.mutex.withFrame _ e.read e.write) (b.queryable.submit p) e.before s grant finish action e.entropy)
    (cost : R → (child i).State) (project_finish : ∀ n, project i (finish n) = cost n)
    (budget_step : (child i).step x (project i s) q = budgetFinalizedLaw grant sampler.law (project i s) cost)
    (good : Slot i → Prop) (old : good s) (new : ∀ n, grant = some n → good (finish n)) :
    {plan : cs.RosterCallPlan k i s b child project x q //
      (∀ t a, plan.raw (t,a) ≠ 0 → good t) ∧
      plan.request = p ∧ plan.answer = id ∧ plan.before = e.before ∧
      plan.raw = budgetFinalizedLaw grant sampler.law s finish ∧
      Entropy.DiscreteObservation (fun ω z => ∃ u, plan.Returns ω z u)} := by
  have source n hn : e.entropy.OpensFor sampler.logical cap := (e.source n hn).mono (fun _ h => h.2)
  have law := SubmissionFrame.lawWithin _ b.queryable p e.before s grant finish action e.entropy sampler norm follows source frame
  let built := LiveRegistry.RosterCallPlan.ofBudgetExperiment e p sampler.law finish xs entry aligned law
    cost project_finish budget_step good old new
  let plan := built.val
  exact ⟨plan,built.property,rfl,rfl,rfl,(plan.raw_eq xs entry aligned).2.trans law,
    plan.discrete_frameWithin entry grant finish action sampler follows norm e.entropy source frame⟩

/-- A coupling that fixes the *entire* entry token cannot account for
    two different answers: the ABI call is a function of the complete
    token. A nontrivial fresh-source model must distinguish the carried
    registry/world state from the new entropy realization. -/
theorem LiveRegistry.RosterCallPlan.answerUnique_atFixedWorld {I H X Q A : Type} {Slot : I → Type}
    {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    {child : I → Protocol X Q A} {project : ∀ j, Slot j → (child j).State} {x : X} {q : Q}
    (plan : cs.RosterCallPlan k i s b child project x q) {xs : List Value}
    (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩) (aligned : cs.AlignedRoster xs)
    (w : Void IO.RealWorld) (fixed : ∀ᵐ ω ∂Entropy.iid, plan.before ω = w)
    (t₁ t₂ : Slot i) (a₁ a₂ : Option Value) (h₁ : plan.raw (t₁,a₁) ≠ 0) (h₂ : plan.raw (t₂,a₂) ≠ 0) :
    a₁ = a₂ := by
  obtain ⟨native₁,route₁,ω₁,u₁,same₁,_,_,call₁⟩ :=
    plan.supportedCall entry aligned t₁ a₁ h₁ (fun ω => plan.before ω = w) fixed
  obtain ⟨native₂,route₂,ω₂,u₂,same₂,_,_,call₂⟩ :=
    plan.supportedCall entry aligned t₂ a₂ h₂ (fun ω => plan.before ω = w) fixed
  have nativeEq := Option.some.inj (route₁.symm.trans route₂)
  rw [nativeEq,same₁] at call₁
  rw [same₂] at call₂
  have response := call₁.symm.trans call₂
  cases a₁ <;> cases a₂ <;> simp_all [nativeSubmissionResponse]

/-- A supported exact ABI outcome extends the boundary with an updated
    slot at the same logical position. No frame for the whole roster is
    requested of the analyst or supplied as a separate step premise. -/
theorem LiveRegistry.RosterCallPlan.ready {I H X Q A : Type} {Slot : I → Type}
    {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    {child : I → Protocol X Q A} {project : ∀ j, Slot j → (child j).State} {x : X} {q : Q}
    (plan : cs.RosterCallPlan k i s b child project x q) {xs : List Value}
    (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩) (prior : cs.RosterReady xs)
    (t : Slot i) (a : Option Value) (support : plan.raw (t,a) ≠ 0) :
    LiveRegistry.RosterReady (cs.set k ⟨i,⟨t,some b⟩⟩) xs := by
  obtain ⟨_,_,_,u,_,_,atWorld,_⟩ := plan.supportedCall entry prior.1 t a support (fun _ => True) (by simp)
  exact ⟨prior.1.setSlot entry t,(cs.names_setSlot k i s t (some b) entry).symm ▸ prior.2.1,u,atWorld⟩

/-- A supported call leaves the roster ready for the reference-based
    backend again, with the same returned handles and reference names. -/
theorem LiveRegistry.RosterCallPlan.refNamed_ready {I H X Q A : Type} {Slot : I → Type}
    {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    {child : I → Protocol X Q A} {project : ∀ j, Slot j → (child j).State} {x : X} {q : Q}
    (plan : cs.RosterCallPlan k i s b child project x q) {xs : List Value}
    (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩) (prior : cs.RosterReady xs)
    (name : (U : Type) → IO.Ref U → H)
    (named : StartupRoster.LiveRegistrySlots (fun _ => LiveEntry.RefNamed name) cs)
    (t : Slot i) (a : Option Value) (support : plan.raw (t,a) ≠ 0) :
    LiveRegistry.RosterReady (cs.set k ⟨i,⟨t,some b⟩⟩) xs ∧
      StartupRoster.LiveRegistrySlots (fun _ => LiveEntry.RefNamed name) (cs.set k ⟨i,⟨t,some b⟩⟩) :=
  ⟨plan.ready entry prior t a support,cs.refNamed_setSlot name named entry⟩

/-- Local semantics for an already allocated flat roster. A call plan
    receives the entire public history and raw registry (including the
    exact returned closures). The entropy boundary is supplied there;
    no arbitrary composite transcript or router equality is supplied. -/
structure FlatRosterRuntime {I H X Q A : Type} {Slot : I → Type}
    (child : I → Protocol X Q A) (project : ∀ j, Slot j → (child j).State) where
  good : X → ∀ i, LiveEntry H (Slot i) → Prop
  live : ∀ (x : X) (_h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) xs (cs : LiveRegistry H Slot),
    cs.RosterReady xs → StartupRoster.LiveRegistrySlots (good x) cs →
    ∀ (k : Nat) (i : I) (s : Slot i) (b : LiveBinding H (Slot i)), cs[k]? = some ⟨i,⟨s,some b⟩⟩ →
    ∀ q : Q, {plan : cs.RosterCallPlan k i s b child project x q //
      ∀ t a, plan.raw (t,a) ≠ 0 → good x i ⟨t,some b⟩}
  replay : ∀ (x : X) xs (cs : LiveRegistry H Slot), cs.RosterReady xs →
    StartupRoster.LiveRegistrySlots (good x) cs → ∀ (k : Nat) (i : I) (s : Slot i),
    cs[k]? = some ⟨i,⟨s,none⟩⟩ → ∀ q : Q,
    ∃ a, (child i).step x (project i s) q = Law.dirac (project i s,a)

namespace FlatRosterRuntime

variable {I H X Q A : Type} {Slot : I → Type} [DecidableEq I]
variable {child : I → Protocol X Q A} {project : ∀ j, Slot j → (child j).State}

/-- Relates the preceding return world to an entry world in the next
    stream experiment. The relation is a backend obligation, not implied
    by two worlds realizing the same registry. -/
abbrev WorldLink := Void IO.RealWorld → Entropy.Stream → Void IO.RealWorld → Prop

/-- A proof-only execution edge. Non-submission branches leave the
    registry and world untouched. A submission uses the exported call
    on the original startup values, with the chosen stream witness. -/
inductive NativeEdge (child : I → Protocol X Q A) (project : ∀ j, Slot j → (child j).State)
    (x : X) (link : WorldLink) (xs : List Value) :
    LiveRegistry H Slot → Void IO.RealWorld → ConcurrentQuery I Q → ConcurrentAnswer A →
      LiveRegistry H Slot → Void IO.RealWorld → Prop where
  | denied {cs w i} : NativeEdge child project x link xs cs w (.inl i) none cs w
  | missing {cs w k q} (miss : cs[k]? = none) : NativeEdge child project x link xs cs w (.inr (k,q)) none cs w
  | replay {cs w k q i t a} (hit : cs[k]? = some ⟨i,⟨t,none⟩⟩)
      (read : (child i).step x (project i t) q = Law.dirac (project i t,a)) :
      NativeEdge child project x link xs cs w (.inr (k,q)) (some (.inr a)) cs w
  | submit {cs w k q i t b v} (hit : cs[k]? = some ⟨i,⟨t,some b⟩⟩)
      (plan : cs.RosterCallPlan k i t b child project x q) (native : EIO UInt64 Value)
      (route : rosterCall xs k plan.request = some native) (ω : Entropy.Stream) (after : Void IO.RealWorld)
      (anchor : link w ω (plan.before ω)) (entry : cs.atWorld (plan.before ω))
      (call : native (plan.before ω) = nativeSubmissionResponse v after) (u : Slot i) :
      NativeEdge child project x link xs cs w (.inr (k,q)) (some (.inr (plan.answer v))) (cs.set k ⟨i,⟨u,some b⟩⟩) after

/-- Only the live branch needs an entry-world coupling. This asks for an
    almost-sure link to the given return world, not a new law for the
    answer. For randomized calls, this should model fresh entropy in
    addition to continuity of the carried world, not equate two complete
    tokens (`RosterCallPlan.answerUnique_atFixedWorld`). -/
def Anchors (run : FlatRosterRuntime (H := H) child project) (link : WorldLink) : Prop :=
  ∀ x h xs cs (ready : cs.RosterReady xs) (owned : StartupRoster.LiveRegistrySlots (run.good x) cs)
    k i t b (hit : cs[k]? = some ⟨i,⟨t,some b⟩⟩) q w, cs.atWorld w →
    ∀ᵐ ω ∂Entropy.iid, link w ω ((run.live x h xs cs ready owned k i t b hit q).val.before ω)

/-- Every linked entry must finish with the plan's discrete observation,
    but the registry must be framed at that entry's own exact return world. -/
def WorldCall.LinkedFinalization {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i}
    {b : LiveBinding H (Slot i)} {x : X} {q : Q} (plan : cs.RosterCallPlan k i s b child project x q)
    (link : WorldLink) (w : Void IO.RealWorld) : Prop :=
  ∀ᵐ ω ∂Entropy.iid, ∀ v, link w ω v →
    ∃ (z : Slot i × Option Value), ∃ u, (∃ u₀, plan.Returns ω z u₀) ∧
      LiveRegistry.atWorld (cs.set k ⟨i,⟨z.1,some b⟩⟩) u ∧
      EIO.adapt Error.code (b.queryable.submit plan.request) v = nativeSubmissionResponse z.2 u

omit [DecidableEq I] in
/-- The chosen entry and every actual resumption follow the same logical
    trace. Finalization is checked separately at each entry, not transported
    across worlds. For a denied call, no trace or source is needed. -/
theorem WorldCall.linkedFinalization_of_frameWithin {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i}
    {b : LiveBinding H (Slot i)} {x : X} {q : Q} {R : Type}
    (plan : cs.RosterCallPlan k i s b child project x q) (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩)
    {link : WorldLink} {w : Void IO.RealWorld} {grant : Option R} {finish : R → Slot i}
    {action : Release Value} {sampler : Compact.Sampler Value} {cap : Nat}
    (follows : Entropy.FollowsWithin action sampler.logical cap) (norm : sampler.Normalized)
    (anchor : ∀ᵐ ω ∂Entropy.iid, link w ω (plan.before ω))
    (linked : ∀ᵐ ω ∂Entropy.iid, ∀ v, link w ω v →
      match grant with
      | none => SubmissionFrameAt (b.mutex.withFrame _ plan.read plan.write) (b.queryable.submit plan.request)
          v s none finish action v
      | some n => ∃ session : Entropy.Session, session.OpensForAt sampler.logical cap ω ∧
          SubmissionFrameAt (b.mutex.withFrame _ plan.read plan.write) (b.queryable.submit plan.request)
            v s (some n) finish action (session.before ω)) :
    WorldCall.LinkedFinalization plan link w := by
  let complete (v : Void IO.RealWorld) (z : Slot i × Option Value) (u : Void IO.RealWorld) :=
    LiveRegistry.atWorld (cs.set k ⟨i,⟨z.1,some b⟩⟩) u ∧
      EIO.adapt Error.code (b.queryable.submit plan.request) v = nativeSubmissionResponse z.2 u
  have assemble v t a u (state : b.mutex.atState t u ∧ (cs.forget k).atWorld u)
      (call : b.queryable.submit plan.request v = submissionResponse a u) : complete v (t,a) u :=
    ⟨(cs.set_atWorld k i s t b entry u).mpr state,(adapt_submission_iff _ _ _ _).mpr call⟩
  unfold WorldCall.LinkedFinalization
  cases grant with
  | none =>
    filter_upwards [anchor,linked] with ω selected all v resumed
    have returns (v' : Void IO.RealWorld) (hv : link w ω v') : ∃ u, complete v' (s,none) u := by
      obtain ⟨u,call,state⟩ := all v' hv
      exact ⟨u,assemble v' s none u state call⟩
    obtain ⟨u₀,h₀⟩ := returns (plan.before ω) selected
    obtain ⟨u,h⟩ := returns v resumed
    exact ⟨(s,none),u,⟨u₀,h₀⟩,h⟩
  | some n =>
    filter_upwards [anchor,linked,Entropy.ae_trace sampler.logical sampler.logical_causal norm] with
      ω selected all ⟨a,t,onTrace⟩ v resumed
    have returns (v' : Void IO.RealWorld) (hv : link w ω v') : ∃ u, complete v' (finish n,some a) u := by
      obtain ⟨session,source,frame⟩ := all v' hv
      obtain ⟨u₀,ran⟩ := runRelease_realizesWithin_at follows session source t onTrace
      obtain ⟨u,call,state⟩ := frame
      rw [ran] at call
      exact ⟨u,assemble v' (finish n) (some a) u state call⟩
    obtain ⟨u₀,h₀⟩ := returns (plan.before ω) selected
    obtain ⟨u,h⟩ := returns v resumed
    exact ⟨(finish n,some a),u,⟨u₀,h₀⟩,h⟩

omit [DecidableEq I] in
/-- Discharge linked finalization from scoped primitive frames and a
    finite-prefix source at each actual reservation. The call-specific
    equations identify the reservation and finalizer, not a draw law. -/
theorem WorldCall.linkedFinalization_of_heapWithin {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i}
    {b : LiveBinding H (Slot i)} {x : X} {q : Q} {R T : Type} {view : NativeHeapView}
    (plan : cs.RosterCallPlan k i s b child project x q) (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩)
    (io : NativeEntropyHeap Slot view)
    (owned : StartupRoster.LiveRegistrySlots (fun _ => LiveEntry.HeapObserved view) cs)
    {link : WorldLink} {w : Void IO.RealWorld} {grant : Option R} {finish : R → Slot i}
    (commit : R → Slot i → Slot i × T) (reserve : Void IO.RealWorld → Void IO.RealWorld)
    {action : Release Value} {sampler : Compact.Sampler Value} {cap : Nat}
    (follows : Entropy.FollowsWithin action sampler.logical cap) (norm : sampler.Normalized)
    (anchor : ∀ᵐ ω ∂Entropy.iid, link w ω (plan.before ω))
    (live : ∀ᵐ ω ∂Entropy.iid, ∀ v, link w ω v → b.mutex.atState s v ∧ (cs.forget k).atWorld v)
    (source : ∀ n, grant = some n → ∀ᵐ ω ∂Entropy.iid, ∀ v, link w ω v →
      (∃ u token, mutexSnapshot b.cell id v = .mk s u ∧
        mutexTransition b.cell (commit n) u = .mk token (reserve v)) →
      ∃ session : Entropy.Session, session.before ω = reserve v ∧ session.OpensForAt sampler.logical cap ω)
    (path : ∀ n, grant = some n → ∀ v, b.mutex.atState s v → ∃ u token,
      mutexSnapshot b.cell id v = .mk s u ∧ mutexTransition b.cell (commit n) u = .mk token (reserve v))
    (wrap : ∀ v releaseWorld, (b.mutex.withFrame _ plan.read plan.write).atState s v →
      (∀ n, grant = some n → releaseWorld = reserve v ∧
        (b.mutex.withFrame _ plan.read plan.write).atState (commit n s).1
          (resultWorld (runRelease action releaseWorld))) →
      SubmissionFrameAt (b.mutex.withFrame _ plan.read plan.write) (b.queryable.submit plan.request)
        v s grant finish action releaseWorld) :
    WorldCall.LinkedFinalization plan link w := by
  apply linkedFinalization_of_frameWithin plan entry (grant := grant) (finish := finish) follows norm anchor
  cases grant with
  | none =>
    filter_upwards [live] with ω hlive v resumed
    exact wrap v v (hlive v resumed) (fun _ he => by cases he)
  | some n =>
    filter_upwards [live,source n rfl,Entropy.ae_trace sampler.logical sampler.logical_causal norm] with
      ω hlive coupled ⟨a,t,onTrace⟩ v resumed
    have atEntry := hlive v resumed
    have reserved := path n rfl v atEntry.1
    obtain ⟨session,same,opened⟩ := coupled v resumed reserved
    have pending := LiveRegistry.heapReservedAt plan.read plan.write (commit n) atEntry reserved
    have frame := FramedCallEntry.releaseFrameWithinAt (rt := b.mutex) (cs.forget k).atWorld (commit n s).1
      follows session (same ▸ pending) opened t onTrace
      (fun h u call => cs.heapFrame_selected owned entry
        (fun j cell slot => io.openMutex j cell slot _ h u call) _)
      (fun req v bytes u call => cs.heapFrame_selected owned entry
        (fun j cell slot => io.readMutex j cell slot _ req v bytes u call) _)
    exact ⟨session,opened,wrap v _ atEntry (fun _ he => by cases he; exact ⟨same,frame⟩)⟩

/-- The actual-world experiment may depend on the whole return token.
    It uses the same request, decoder, and raw kernel as its reference
    plan, but its entry worlds are anchored to this particular return. -/
structure WorldCall {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    {x : X} {q : Q} (reference : cs.RosterCallPlan k i s b child project x q)
    (link : WorldLink) (w : Void IO.RealWorld) where
  plan : cs.RosterCallPlan k i s b child project x q
  request_eq : plan.request = reference.request
  answer_eq : plan.answer = reference.answer
  raw_eq : plan.raw = reference.raw
  observation : Entropy.DiscreteObservation (fun ω z => ∃ u, plan.Returns ω z u)
  anchor : ∀ᵐ ω ∂Entropy.iid, link w ω (plan.before ω)
  allLinked : WorldCall.LinkedFinalization plan link w

/-- All raw ABI results at linked entries, including errors and their exact
    return worlds. Membership does not require a finalized-slot witness. -/
def WorldCall.RawReturns {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    {x : X} {q : Q} {reference : cs.RosterCallPlan k i s b child project x q}
    {link : WorldLink} {w : Void IO.RealWorld} (call : WorldCall reference link w)
    (ω : Entropy.Stream) (out : EST.Out UInt64 IO.RealWorld Value) : Prop :=
  ∃ v, link w ω v ∧ EIO.adapt Error.code (b.queryable.submit call.plan.request) v = out

/-- The certified interpretation retains the actual return world, which may
    differ from the one in the observation used to assign the discrete mass. -/
def WorldCall.Finalizes {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    {x : X} {q : Q} {reference : cs.RosterCallPlan k i s b child project x q}
    {link : WorldLink} {w : Void IO.RealWorld} (call : WorldCall reference link w)
    (ω : Entropy.Stream) (z : Slot i × Option Value) (u : Void IO.RealWorld) : Prop :=
  (∃ u₀, call.plan.Returns ω z u₀) ∧ LiveRegistry.atWorld (cs.set k ⟨i,⟨z.1,some b⟩⟩) u ∧
    call.RawReturns ω (nativeSubmissionResponse z.2 u)

noncomputable def WorldCall.integrateReturn {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i}
    {b : LiveBinding H (Slot i)} {x : X} {q : Q} {reference : cs.RosterCallPlan k i s b child project x q}
    {link : WorldLink} {w : Void IO.RealWorld} (call : WorldCall reference link w)
    (tail : Slot i × Option Value → Void IO.RealWorld → ℝ≥0∞) : ℝ≥0∞ :=
  Entropy.integrateLiftedReturns call.RawReturns
    (fun ω (ret : (Slot i × Option Value) × Void IO.RealWorld) => call.Finalizes ω ret.1 ret.2)
    (fun ret => nativeSubmissionResponse ret.1.2 ret.2) (fun ret => tail ret.1 ret.2)

omit [DecidableEq I] in
theorem WorldCall.lintegral_return {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i}
    {b : LiveBinding H (Slot i)} {x : X} {q : Q} {reference : cs.RosterCallPlan k i s b child project x q}
    {link : WorldLink} {w : Void IO.RealWorld} (call : WorldCall reference link w)
    (tail : Slot i × Option Value → Void IO.RealWorld → ℝ≥0∞) (weight : Slot i × Option Value → ℝ≥0∞)
    (agrees : ∀ᵐ ω ∂Entropy.iid, ∀ z u, call.Finalizes ω z u → tail z u = weight z) :
    call.integrateReturn tail = ∑' z, call.plan.raw z * weight z := by
  unfold WorldCall.integrateReturn
  rw [call.observation.integrateLiftedReturns_eq _ _ _ _ Prod.fst ?_
    (fun _ _ h => h.1) _ weight (agrees.mono fun _ h r => h r.1 r.2)]
  · rfl
  · filter_upwards [call.anchor,call.allLinked] with ω anchor all
    refine ⟨⟨_,call.plan.before ω,anchor,rfl⟩,?_⟩
    rintro raw ⟨v,linked,ran⟩
    obtain ⟨z,u,observed,frame,abi⟩ := all v linked
    exact ⟨(z,u),⟨observed,frame,v,linked,abi⟩,abi.symm.trans ran⟩

/-- Two fresh experiments of the same constructor can be compared by
    their finalized-slot laws. In particular no equality of their world
    functions, fresh handles or low-level read lengths is required. -/
def WorldCall.ofFinalizedLaw {cs : LiveRegistry H Slot} {k : Nat} {i : I} {s : Slot i} {b : LiveBinding H (Slot i)}
    {x : X} {q : Q} (reference actual : cs.RosterCallPlan k i s b child project x q)
    {link : WorldLink} {w : Void IO.RealWorld} (xs : List Value)
    (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩) (aligned : cs.AlignedRoster xs)
    (request : actual.request = reference.request) (answer : actual.answer = reference.answer)
    (finalized : Law (Slot i × Option Value))
    (refLaw : submissionStepLaw (b.mutex.withFrame _ reference.read reference.write)
      (b.queryable.submit reference.request) reference.before = finalized)
    (actLaw : submissionStepLaw (b.mutex.withFrame _ actual.read actual.write)
      (b.queryable.submit actual.request) actual.before = finalized)
    (obs : Entropy.DiscreteObservation (fun ω z => ∃ u, actual.Returns ω z u))
    (anchor : ∀ᵐ ω ∂Entropy.iid, link w ω (actual.before ω))
    (allLinked : WorldCall.LinkedFinalization actual link w) :
    WorldCall reference link w where
  plan := actual
  request_eq := request
  answer_eq := answer
  raw_eq := ((actual.raw_eq xs entry aligned).2.trans actLaw).trans (((reference.raw_eq xs entry aligned).2.trans refLaw).symm)
  observation := obs
  anchor := anchor
  allLinked := allLinked

/-- Backend primitive for each selected live slot of the world-indexed
    runner. No new assumption is needed for no-call branches. -/
abbrev WorldCalls (run : FlatRosterRuntime (H := H) child project) (link : WorldLink) :=
  ∀ x h xs cs (ready : cs.RosterReady xs) (owned : StartupRoster.LiveRegistrySlots (run.good x) cs)
    k i t b (hit : cs[k]? = some ⟨i,⟨t,some b⟩⟩) q w, cs.atWorld w →
    WorldCall (run.live x h xs cs ready owned k i t b hit q).val link w

/-- A single kernel evaluated in either the raw roster semantics or at
    a specific world. The weighted forms coincide whenever the tail
    agrees on supported returns that realize the updated registry. -/
structure WorldKernel (run : FlatRosterRuntime (H := H) child project) (ids : List I) (xs : List Value)
    (x : X) (cs : LiveRegistry H Slot) (q : ConcurrentQuery I Q) where
  val : Law (LiveRegistry H Slot × ConcurrentAnswer A)
  property : val.push (fun (ds,a) => (([],ds.project project),a)) =
      (concurrentProtocol child fixedRosterCharge ids).step x ([],cs.project project) q ∧
    (∀ z, val z ≠ 0 → z.1.RosterReady xs ∧ StartupRoster.LiveRegistrySlots (run.good x) z.1) ∧
    ∀ link, run.Anchors link → ∀ w, cs.atWorld w → ∀ z, val z ≠ 0 →
      ∃ u, NativeEdge child project x link xs cs w q z.2 z.1 u ∧ z.1.atWorld u
  eval : ∀ {link : WorldLink}, run.WorldCalls link → ∀ w, cs.atWorld w →
    (LiveRegistry H Slot × ConcurrentAnswer A → Void IO.RealWorld → ℝ≥0∞) → ℝ≥0∞
  eval_eq : ∀ link (calls : run.WorldCalls link) w (world : cs.atWorld w)
    (tail : LiveRegistry H Slot × ConcurrentAnswer A → Void IO.RealWorld → ℝ≥0∞)
    (weight : LiveRegistry H Slot × ConcurrentAnswer A → ℝ≥0∞),
    (∀ z u, val z ≠ 0 → z.1.atWorld u → tail z u = weight z) →
    eval calls w world tail = ∑' z, val z * weight z

/-- Assemble the exact selected-cell step and its two invariant laws.
    Only the live branch measures an IO submission. -/
noncomputable def kernel (run : FlatRosterRuntime (H := H) child project) (ids : List I) (xs : List Value)
    (x : X) (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A))
    (cs : LiveRegistry H Slot) (prior : cs.RosterReady xs)
    (owned : StartupRoster.LiveRegistrySlots (run.good x) cs) (q : ConcurrentQuery I Q) :
    WorldKernel run ids xs x cs q := by
  classical
  have stay (a : ConcurrentAnswer A) : ∀ z, Law.dirac (cs,a) z ≠ 0 →
      z.1.RosterReady xs ∧ StartupRoster.LiveRegistrySlots (run.good x) z.1 := by
    intro z nz
    have eq : z = (cs,a) := by
      by_contra ne
      exact nz (by simp [Law.dirac,ne])
    exact eq.symm ▸ ⟨prior,owned⟩
  have stayEval (a : ConcurrentAnswer A) (w : Void IO.RealWorld) (world : cs.atWorld w)
      (tail : LiveRegistry H Slot × ConcurrentAnswer A → Void IO.RealWorld → ℝ≥0∞)
      (weight : LiveRegistry H Slot × ConcurrentAnswer A → ℝ≥0∞)
      (refines : ∀ z u, Law.dirac (cs,a) z ≠ 0 → z.1.atWorld u → tail z u = weight z) :
      tail (cs,a) w = ∑' z, Law.dirac (cs,a) z * weight z := by
    have eq := congrFun (Law.dirac_bind (cs,a) (fun z (_ : Unit) => weight z)) ()
    exact (refines (cs,a) w (by simp [Law.dirac]) world).trans eq.symm
  cases q with
  | inl i =>
    refine ⟨Law.dirac (cs,none), ⟨(Law.dirac_push _ _).trans (cs.rosterStep_startDenied ids child project x i).symm,
      stay none,?_⟩,fun _ w _ tail => tail (cs,none) w,fun _ _ => stayEval none⟩
    intro _ _ w world z nz
    have : z = (cs,none) := by by_contra ne; exact nz (by simp [Law.dirac,ne])
    subst z
    exact ⟨w,.denied,world⟩
  | inr kq =>
    obtain ⟨k,q⟩ := kq
    cases entry : cs[k]? with
    | none =>
      refine ⟨Law.dirac (cs,none),⟨(Law.dirac_push _ _).trans
        (cs.rosterStep_missing xs k q ids prior.1 entry child project x).2.symm,stay none,?_⟩,
        fun _ w _ tail => tail (cs,none) w,fun _ _ => stayEval none⟩
      intro _ _ w world z nz
      have : z = (cs,none) := by by_contra ne; exact nz (by simp [Law.dirac,ne])
      subst z
      exact ⟨w,.missing entry,world⟩
    | some e =>
      rcases e with ⟨i,s,b | b⟩
      · let replay := run.replay x xs cs prior owned k i s entry q
        let a := Classical.choose replay
        refine ⟨Law.dirac (cs,some (.inr a)), ⟨(Law.dirac_push _ _).trans
          (cs.rosterStep_replay xs k q ids i s prior.1 entry child project x a (Classical.choose_spec replay)).2.symm,
          stay (some (.inr a)),?_⟩,fun _ w _ tail => tail (cs,some (.inr a)) w,fun _ _ => stayEval _⟩
        intro _ _ w world z nz
        have : z = (cs,some (.inr a)) := by by_contra ne; exact nz (by simp [Law.dirac,ne])
        subst z
        exact ⟨w,.replay entry (Classical.choose_spec replay),world⟩
      · let choice := run.live x h xs cs prior owned k i s b entry q
        let plan := choice.val
        let update : Slot i × Option Value → LiveRegistry H Slot × ConcurrentAnswer A :=
          fun (t,a) => (cs.set k ⟨i,⟨t,some b⟩⟩,some (.inr (plan.answer a)))
        let eval {link} (calls : run.WorldCalls link) w (world : cs.atWorld w)
            (tail : LiveRegistry H Slot × ConcurrentAnswer A → Void IO.RealWorld → ℝ≥0∞) :=
          let actual := calls x h xs cs prior owned k i s b entry q w world
          actual.integrateReturn (fun (t,a) u =>
            tail (cs.set k ⟨i,⟨t,some b⟩⟩,some (.inr (actual.plan.answer a))) u)
        refine ⟨plan.raw.push update,?_,@eval,?_⟩
        swap
        · intro link calls w hw tail weight refines
          let actual := calls x h xs cs prior owned k i s b entry q w hw
          change actual.integrateReturn (fun (t,a) u =>
            tail (cs.set k ⟨i,⟨t,some b⟩⟩,some (.inr (actual.plan.answer a))) u) = _
          rw [actual.answer_eq]
          change actual.integrateReturn (fun z u => tail (update z) u) = _
          rw [actual.lintegral_return _ (weight ∘ update),actual.raw_eq]
          · exact (plan.raw.push_expectation update weight).symm
          · filter_upwards [actual.observation.ae_positive] with ω hp z u returned
            apply refines (update z) u _ returned.2.1
            have hz := hp z returned.1
            change actual.plan.raw z ≠ 0 at hz
            rw [actual.raw_eq] at hz
            have le : plan.raw z ≤ plan.raw.push update (update z) := by
              unfold Law.push
              refine le_trans ?_ (le_tsum _ z)
              simp
            exact fun no => hz (le_antisymm (le.trans_eq no) bot_le)
        constructor
        · have hit : (cs.project project)[k]? = some ⟨i,project i s⟩ := by
            simp [LiveRegistry.project,List.getElem?_map,entry]
          rw [(plan.raw_eq xs entry prior.1).2]
          simp only [concurrentProtocol,concurrentStep,hit,← plan.localLaw,Law.push_comp]
          simp only [update,LiveRegistry.project,List.map_set,Function.comp_def]
        · refine ⟨?_,?_⟩
          · intro z nz
            obtain ⟨⟨t,a⟩,rfl,mass⟩ := plan.raw.exists_of_push_ne_zero update z nz
            refine ⟨plan.ready entry prior t a mass,?_⟩
            intro e mem
            rcases List.mem_or_eq_of_mem_set mem with he | rfl
            · exact owned e he
            · exact choice.property t a mass
          · intro link anchors w hw z nz
            obtain ⟨⟨t,a⟩,rfl,mass⟩ := plan.raw.exists_of_push_ne_zero update z nz
            obtain ⟨native,route,ω,u,anchor,entryWorld,returnWorld,call⟩ :=
              plan.supportedCall entry prior.1 t a mass (fun ω => link w ω (plan.before ω))
                (anchors x h xs cs prior owned k i s b entry q w hw)
            exact ⟨u,.submit entry plan native route ω u anchor entryWorld call t,returnWorld⟩

abbrev State (I H Q A : Type) (Slot : I → Type) :=
  List Value × LiveRegistry H Slot × History (ConcurrentQuery I Q) (ConcurrentAnswer A)

/-- Interpret native call kernels with the existing protocol runner.
    The dummy initial state is never used for a started roster: `run`
    receives the actual results, registry and empty continuation log.
    The fallback at an invalid raw state is likewise unreachable. -/
noncomputable def protocol (run : FlatRosterRuntime (H := H) child project) (ids : List I) :
    Protocol X (ConcurrentQuery I Q) (ConcurrentAnswer A) where
  State := State I H Q A Slot
  init _ := Law.dirac ([],[],[])
  step x s q := by
    classical
    exact if ready : s.2.1.RosterReady s.1 ∧ StartupRoster.LiveRegistrySlots (run.good x) s.2.1 then
      (run.kernel ids s.1 x s.2.2 s.2.1 ready.1 ready.2 q).val.push (fun (cs,a) => ((s.1,cs,(q,a)::s.2.2),a))
    else Law.dirac (s,none)
  init_probability _ := Law.dirac_probability _
  step_probability x s q := by
    classical
    split
    next ready =>
      apply Law.push_probability
      let k := run.kernel ids s.1 x s.2.2 s.2.1 ready.1 ready.2 q
      have mass := k.property.1
      have normalized := (concurrentProtocol child fixedRosterCharge ids).step_probability x ([],s.2.1.project project) q
      rw [← mass] at normalized
      change (∑' z : ConcurrentState child (List I) × ConcurrentAnswer A,
        k.val.push (fun (cs,a) => (([],cs.project project),a)) z) = 1 at normalized
      have total := k.val.push_expectation (fun (cs,a) => ((([] : List I),cs.project project),a)) (fun _ => 1)
      simp only [mul_one] at total
      exact total.symm.trans normalized
    next => exact Law.dirac_probability _

/-- Reachable protocol steps use the exact framed ABI kernel and preserve
    both the native allocation boundary and the complete public log. -/
theorem step_on (run : FlatRosterRuntime (H := H) child project) (ids : List I) (x : X)
    (s : State I H Q A Slot) (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A))
    (ready : s.2.1.RosterReady s.1 ∧ StartupRoster.LiveRegistrySlots (run.good x) s.2.1) (same : s.2.2 = h) (q : ConcurrentQuery I Q) :
    ((run.protocol ids).step x s q).push (fun (t,a) => (([],t.2.1.project project),a)) =
      (concurrentProtocol child fixedRosterCharge ids).step x ([],s.2.1.project project) q ∧
    ∀ z, (run.protocol ids).step x s q z ≠ 0 →
      (z.1.2.1.RosterReady z.1.1 ∧ StartupRoster.LiveRegistrySlots (run.good x) z.1.2.1) ∧ z.1.2.2 = (q,z.2)::h := by
  classical
  let k := run.kernel ids s.1 x s.2.2 s.2.1 ready.1 ready.2 q
  let lift : LiveRegistry H Slot × ConcurrentAnswer A → State I H Q A Slot × ConcurrentAnswer A :=
    fun (cs,a) => ((s.1,cs,(q,a)::s.2.2),a)
  have eq : (run.protocol ids).step x s q = k.val.push lift := by simp only [protocol,dite_eq_left ready]; rfl
  rw [eq]
  change ((k.val.push lift).push (fun ((t,a) : State I H Q A Slot × ConcurrentAnswer A) =>
    (([],t.2.1.project project),a))) = _ ∧
    ∀ z : State I H Q A Slot × ConcurrentAnswer A, k.val.push lift z ≠ 0 → _
  rw [Law.push_comp]
  refine ⟨k.property.1,?_⟩
  intro z nz
  obtain ⟨⟨cs,a⟩,rfl,hv⟩ := k.val.exists_of_push_ne_zero lift z nz
  exact ⟨k.property.2.1 _ hv,by simp only [lift,same]⟩

/-- Any finite serial continuation refines the existing router, even
    when the local entropy experiments depend on the full prefix. -/
theorem run_eq (run : FlatRosterRuntime (H := H) child project) (ids : List I) (x : X)
    (xs : List Value) (cs : LiveRegistry H Slot)
    (ready : cs.RosterReady xs ∧ StartupRoster.LiveRegistrySlots (run.good x) cs)
    (next : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    (run.protocol ids).run x next n (xs,cs,[]) [] =
      (concurrentProtocol child fixedRosterCharge ids).run x next n ([],cs.project project) [] := by
  apply Protocol.run_refinement_on (run.protocol ids) (concurrentProtocol child fixedRosterCharge ids)
    (fun t => ([],t.2.1.project project)) x x
    (fun s h => (s.2.1.RosterReady s.1 ∧ StartupRoster.LiveRegistrySlots (run.good x) s.2.1) ∧ s.2.2 = h)
  · exact fun s h q hv => (run.step_on ids x s h hv.1 hv.2 q).1
  · exact fun s h q z hv => (run.step_on ids x s h hv.1 hv.2 q).2 z
  · exact ⟨ready,rfl⟩

/-- Interpret each selected ABI call at the exact prior return world,
    integrating a fresh stream before recursively evaluating the next
    adaptive observation. Neither state nor world is resampled from
    its observable projection. -/
noncomputable def worldRun (run : FlatRosterRuntime (H := H) child project) {link : WorldLink}
    (calls : run.WorldCalls link) (ids : List I) (x : X) (xs : List Value)
    (next : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) :
    Nat → LiveRegistry H Slot → Void IO.RealWorld → History (ConcurrentQuery I Q) (ConcurrentAnswer A) →
      Law (History (ConcurrentQuery I Q) (ConcurrentAnswer A)) := by
  classical
  exact fun n cs w h => Entropy.runTurnIntegrals (fun ds log q u tail =>
    if ready : (ds.RosterReady xs ∧ StartupRoster.LiveRegistrySlots (run.good x) ds) ∧ ds.atWorld u then
      (run.kernel ids xs x log ds ready.1.1 ready.1.2 q).eval calls u ready.2 tail
    else 0) next (fun _ log => Law.dirac log) n cs h w

/-- The next experiment can vary with the entire return token. Induction
    removes that token only after integrating the recursively evaluated
    continuation; it uses neither a transcript hypothesis nor a law on
    world tokens. -/
theorem worldRun_eq (run : FlatRosterRuntime (H := H) child project) {link : WorldLink}
    (calls : run.WorldCalls link) (ids : List I) (x : X) (xs : List Value)
    (next : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat)
    (cs : LiveRegistry H Slot) (w : Void IO.RealWorld) (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A))
    (ready : cs.RosterReady xs ∧ StartupRoster.LiveRegistrySlots (run.good x) cs) (world : cs.atWorld w) :
    run.worldRun calls ids x xs next n cs w h = (run.protocol ids).run x next n (xs,cs,h) h := by
  classical
  unfold worldRun
  let rosterReady (ds : LiveRegistry H Slot) := ds.RosterReady xs ∧ StartupRoster.LiveRegistrySlots (run.good x) ds
  let step (ds : LiveRegistry H Slot) log q := if hr : rosterReady ds then
    (run.kernel ids xs x log ds hr.1 hr.2 q).val else Law.dirac (ds,none)
  refine Entropy.runTurnIntegrals_eq _ next _ (fun ds _ u => rosterReady ds ∧ ds.atWorld u) step
    (fun m ds log => (run.protocol ids).run x next m (xs,ds,log) log)
    (fun _ _ => rfl) ?_ ?_ ?_ n cs h w ⟨ready,world⟩
  · intro m ds log ask
    simp only [Protocol.run,ask]
  · intro m ds log u q valid ask
    have readyAt : ds.RosterReady xs ∧ StartupRoster.LiveRegistrySlots (run.good x) ds := valid.1
    simp only [Protocol.run,ask,protocol,dite_eq_left readyAt,step,dite_eq_left valid.1]
    let k := run.kernel ids xs x log ds readyAt.1 readyAt.2 q
    let append : LiveRegistry H Slot × ConcurrentAnswer A → State I H Q A Slot × ConcurrentAnswer A :=
      fun (es,a) => ((xs,es,(q,a)::log),a)
    change (k.val.push append).bind _ = _
    rw [Law.push_bind]
    rfl
  · intro ds log u q valid _ tail weight agrees
    have readyAt : ds.RosterReady xs ∧ StartupRoster.LiveRegistrySlots (run.good x) ds := valid.1
    have validAt := And.intro readyAt valid.2
    simp only [dite_eq_left validAt,step,dite_eq_left valid.1]
    let k := run.kernel ids xs x log ds readyAt.1 readyAt.2 q
    apply k.eval_eq link calls u valid.2 tail weight
    intro z v nz atWorld
    exact agrees z v (by simpa only [step,dite_eq_left valid.1] using nz) ⟨k.property.2.1 z nz,atWorld⟩

/-- A finite analyst-directed execution, threading the precise return
    world through both native calls and logical (no-call) observations. -/
inductive NativeTrace (child : I → Protocol X Q A) (project : ∀ j, Slot j → (child j).State)
    (x : X) (link : WorldLink) (xs : List Value)
    (next : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) :
    Nat → LiveRegistry H Slot → Void IO.RealWorld → History (ConcurrentQuery I Q) (ConcurrentAnswer A) →
      LiveRegistry H Slot → Void IO.RealWorld → History (ConcurrentQuery I Q) (ConcurrentAnswer A) → Prop where
  | zero {cs w h} : NativeTrace child project x link xs next 0 cs w h cs w h
  | stop {n cs w h} (halt : next h = none) : NativeTrace child project x link xs next (n+1) cs w h cs w h
  | step {n cs w h ds u q a final ret log} (query : next h = some q)
      (edge : NativeEdge child project x link xs cs w q a ds u)
      (tail : NativeTrace child project x link xs next n ds u ((q,a)::h) final ret log) :
      NativeTrace child project x link xs next (n+1) cs w h final ret log

/-- Every supported continuation has a single chain of ABI witnesses
    starting at the specified return world, provided the backend anchors
    the conditional stream experiments. No choice of unrelated return
    worlds is made between consecutive steps. -/
theorem nativeTrace_of_support (run : FlatRosterRuntime (H := H) child project) (ids : List I) (x : X)
    (xs : List Value) (next : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A))
    (link : WorldLink) (anchors : run.Anchors link) (n : Nat)
    (cs : LiveRegistry H Slot) (w : Void IO.RealWorld) (h log : History (ConcurrentQuery I Q) (ConcurrentAnswer A))
    (ready : cs.RosterReady xs ∧ StartupRoster.LiveRegistrySlots (run.good x) cs) (world : cs.atWorld w)
    (support : (run.protocol ids).run x next n (xs,cs,h) h log ≠ 0) :
    ∃ ds u, NativeTrace child project x link xs next n cs w h ds u log ∧ ds.atWorld u := by
  classical
  have dirac (h' : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) (nz : Law.dirac h' log ≠ 0) : log = h' := by
    by_contra ne
    exact nz (by simp [Law.dirac,ne])
  induction n generalizing cs w h with
  | zero =>
    have eq := dirac h support
    subst log
    exact ⟨cs,w,.zero,world⟩
  | succ n ih =>
    cases ask : next h with
    | none =>
      have nz : Law.dirac h log ≠ 0 := by simpa only [Protocol.run,ask] using support
      have eq := dirac h nz
      subst log
      exact ⟨cs,w,.stop ask,world⟩
    | some q =>
      have nz : ((run.protocol ids).step x (xs,cs,h) q).bind
          (fun (ds,a) => (run.protocol ids).run x next n ds ((q,a)::h)) log ≠ 0 := by
        simpa only [Protocol.run,ask] using support
      obtain ⟨z,mass,rest⟩ := Law.exists_of_bind_ne_zero _ _ _ nz
      let k := run.kernel ids xs x h cs ready.1 ready.2 q
      let lift : LiveRegistry H Slot × ConcurrentAnswer A → State I H Q A Slot × ConcurrentAnswer A :=
        fun (ds,a) => ((xs,ds,(q,a)::h),a)
      have eq : (run.protocol ids).step x (xs,cs,h) q = k.val.push lift := by
        simp only [protocol,dite_eq_left ready]; rfl
      rw [eq] at mass
      obtain ⟨⟨ds,a⟩,rfl,positive⟩ := k.val.exists_of_push_ne_zero lift z mass
      obtain ⟨u,edge,returned⟩ := k.property.2.2 link anchors w world (ds,a) positive
      obtain ⟨final,ret,tail,owned⟩ := ih ds u ((q,a)::h) (k.property.2.1 _ positive) returned rest
      exact ⟨final,ret,.step ask edge tail,owned⟩

/-- A list invocation at its exact return world. The parameter is the
    executable effect, so verified preprocessing can change the entry
    point without rebuilding registry ownership or call plans. -/
def StartupAtInvoke (invoke : EIO UInt64 Value) (session : Entropy.Session)
    (visible : Value → Option A) (ids : List I) (slot : ∀ i, Option A → (child i).State)
    (good : ∀ i, LiveEntry H (Slot i) → Prop) (ω : Entropy.Stream) (xs : List Value) (cs : LiveRegistry H Slot)
    (u : Void IO.RealWorld) : Prop :=
  invoke (session.before ω) = .ok (.list xs.toArray) u ∧
    StartupRoster visible project slot ids xs cs ∧ cs.atWorld u ∧ DistinctLiveHandles cs.names ∧
    StartupRoster.LiveRegistrySlots good cs

/-- Startup at the original native entry point. -/
def StartupAt (r : PackedMeasurement) (v : Value) (session : Entropy.Session)
    (visible : Value → Option A) (ids : List I) (slot : ∀ i, Option A → (child i).State)
    (good : ∀ i, LiveEntry H (Slot i) → Prop) :=
  StartupAtInvoke (project := project) (ffiMeasureInvoke r v) session visible ids slot good

/-- The countable law hides the world; the startup witness retains it. -/
def StartupWitness (r : PackedMeasurement) (v : Value) (session : Entropy.Session)
    (visible : Value → Option A) (ids : List I) (slot : ∀ i, Option A → (child i).State)
    (good : ∀ i, LiveEntry H (Slot i) → Prop) (ω : Entropy.Stream) (xs : List Value) (cs : LiveRegistry H Slot) : Prop :=
  ∃ u, StartupAt (project := project) r v session visible ids slot good ω xs cs u

/-- The continuation kernel is well-defined on a startup fiber: it is
    the continuation from *any* raw witness in that fiber. Choice here
    is only to name the kernel; no resampling of startup state or its
    private values is performed. `startupView_refines` proves that choice
    of witness cannot change the law. -/
noncomputable def continueFrom (run : FlatRosterRuntime (H := H) child project)
    (x : X) (ids : List I) (visible : Value → Option A)
    (owns : Entropy.Stream → List Value → LiveRegistry H Slot → Prop)
    (later : List (Option A) → Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat)
    (z : List (Option A) × List ((i : I) × (child i).State)) :
    Law (List (Option A) × History (ConcurrentQuery I Q) (ConcurrentAnswer A)) := by
  classical
  exact if h : ∃ w : List Value × LiveRegistry H Slot,
      ∃ ω, owns ω w.1 w.2 ∧ w.1.map visible = z.1 ∧ w.2.project project = z.2 then
    let w := Classical.choose h
    ((run.protocol ids).run x (later z.1) n (w.1,w.2,[]) []).push (z.1, ·)
  else 0

theorem continueFrom_eq (run : FlatRosterRuntime (H := H) child project)
    (x : X) (ids : List I) (visible : Value → Option A)
    (owns : Entropy.Stream → List Value → LiveRegistry H Slot → Prop)
    (ready : ∀ ω xs cs, owns ω xs cs → cs.RosterReady xs ∧ StartupRoster.LiveRegistrySlots (run.good x) cs)
    (later : List (Option A) → Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat)
    (ω : Entropy.Stream) (xs : List Value) (cs : LiveRegistry H Slot) (owned : owns ω xs cs) :
    run.continueFrom x ids visible owns later n (xs.map visible,cs.project project) =
      ((run.protocol ids).run x (later (xs.map visible)) n (xs,cs,[]) []).push (xs.map visible, ·) := by
  classical
  have h : ∃ w : List Value × LiveRegistry H Slot,
      ∃ ω, owns ω w.1 w.2 ∧ w.1.map visible = xs.map visible ∧ w.2.project project = cs.project project :=
    ⟨(xs,cs),ω,owned,rfl,rfl⟩
  unfold continueFrom
  rw [dite_eq_left h]
  obtain ⟨t,ht,_,hs⟩ := Classical.choose_spec h
  change ((run.protocol ids).run x (later (xs.map visible)) n ((Classical.choose h).1,(Classical.choose h).2,[]) []).push _ = _
  exact congrArg (fun p => Law.push p (xs.map visible, ·))
    ((run.run_eq ids x _ _ (ready t _ _ ht) (later (xs.map visible)) n).trans
      ((congrArg (fun z => (concurrentProtocol child fixedRosterCharge ids).run x (later (xs.map visible)) n ([],z) []) hs).trans
        (run.run_eq ids x xs cs (ready ω xs cs owned) (later (xs.map visible)) n).symm))

/-- Integrate native startup and continuation on the joint startup
    fibers. The kernel on each supported fiber is the same as running
    from the exact results and slots of each execution in that fiber. -/
noncomputable def startupView (run : FlatRosterRuntime (H := H) child project)
    (x : X) (ids : List I) (visible : Value → Option A)
    (owns : Entropy.Stream → List Value → LiveRegistry H Slot → Prop)
    (later : List (Option A) → Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    Law (List (Option A) × History (ConcurrentQuery I Q) (ConcurrentAnswer A)) :=
  Law.bind (fun z : List (Option A) × List ((i : I) × (child i).State) =>
    Entropy.iid {ω | ∃ xs cs, owns ω xs cs ∧ xs.map visible = z.1 ∧ cs.project project = z.2})
    (run.continueFrom x ids visible owns later n)

/-- Integrate the unfiltered startup result before the finite sequence of
    world-indexed call integrals. A roster interpretation must match the exact
    ABI value and world; the first turn starts at that world. -/
noncomputable def worldStartupRaw (run : FlatRosterRuntime (H := H) child project) {link : WorldLink}
    (calls : run.WorldCalls link) (x : X) (ids : List I) (visible : Value → Option A)
    (invoke : EIO UInt64 Value) (session : Entropy.Session) (encode : List Value → Value)
    (owns : Entropy.Stream → List Value → LiveRegistry H Slot → Void IO.RealWorld → Prop)
    (later : List (Option A) → Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :=
  fun out => Entropy.integrateLiftedReturns
    (fun ω raw => invoke (session.before ω) = raw)
    (fun ω (ret : List Value × LiveRegistry H Slot × Void IO.RealWorld) => owns ω ret.1 ret.2.1 ret.2.2)
    (fun ret => .ok (encode ret.1) ret.2.2) (fun ret =>
      (run.worldRun calls ids x ret.1 (later (ret.1.map visible)) n ret.2.1 ret.2.2 []).push
        (ret.1.map visible, ·) out)

theorem worldStartupRaw_eq (run : FlatRosterRuntime (H := H) child project) {link : WorldLink}
    (calls : run.WorldCalls link) (x : X) (ids : List I) (visible : Value → Option A)
    (invoke : EIO UInt64 Value) (session : Entropy.Session) (encode : List Value → Value)
    (ownsAt : Entropy.Stream → List Value → LiveRegistry H Slot → Void IO.RealWorld → Prop)
    (actual : ∀ ω xs cs w, ownsAt ω xs cs w → invoke (session.before ω) = .ok (encode xs) w)
    (readyAt : ∀ ω xs cs w, ownsAt ω xs cs w →
      cs.RosterReady xs ∧ StartupRoster.LiveRegistrySlots (run.good x) cs ∧ cs.atWorld w)
    (later : List (Option A) → Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat)
    (obs : Entropy.DiscreteObservation (fun ω (z : List (Option A) × List ((i : I) × (child i).State)) =>
      ∃ xs cs, (∃ w, ownsAt ω xs cs w) ∧ xs.map visible = z.1 ∧ cs.project project = z.2)) :
    run.worldStartupRaw calls x ids visible invoke session encode ownsAt later n =
      run.startupView x ids visible (fun ω xs cs => ∃ w, ownsAt ω xs cs w) later n := by
  let owns ω xs cs := ∃ w, ownsAt ω xs cs w
  let cert ω (ret : List Value × LiveRegistry H Slot × Void IO.RealWorld) := ownsAt ω ret.1 ret.2.1 ret.2.2
  let raw ω (ret : EST.Out UInt64 IO.RealWorld Value) := invoke (session.before ω) = ret
  let returned (ret : List Value × LiveRegistry H Slot × Void IO.RealWorld) : EST.Out UInt64 IO.RealWorld Value :=
    .ok (encode ret.1) ret.2.2
  let observe (ret : List Value × LiveRegistry H Slot × Void IO.RealWorld) :=
    (ret.1.map visible,ret.2.1.project project)
  have ready ω xs cs (h : owns ω xs cs) : cs.RosterReady xs ∧ StartupRoster.LiveRegistrySlots (run.good x) cs := by
    obtain ⟨w,hw⟩ := h
    exact ⟨(readyAt ω xs cs w hw).1,(readyAt ω xs cs w hw).2.1⟩
  obtain ⟨_,_,total⟩ := obs.countablyTotal
  have covered : ∀ᵐ ω ∂Entropy.iid, (∃ v, raw ω v) ∧
      ∀ v, raw ω v → ∃ ret, cert ω ret ∧ returned ret = v := by
    filter_upwards [total] with ω ⟨_,_,xs,cs,⟨w,h⟩,_,_⟩
    exact ⟨⟨_,rfl⟩,fun _ hv => ⟨(xs,cs,w),h,(actual ω xs cs w h).symm.trans hv⟩⟩
  funext out
  unfold worldStartupRaw
  change Entropy.integrateLiftedReturns raw cert returned _ = _
  rw [obs.integrateLiftedReturns_eq _ raw cert returned observe covered
    (fun ω ret h => ⟨ret.1,ret.2.1,⟨ret.2.2,h⟩,rfl,rfl⟩) _
    (fun z => run.continueFrom x ids visible owns later n z out)]
  · rfl
  · filter_upwards with ω ret h
    have certHere : owns ω ret.1 ret.2.1 := ⟨ret.2.2,h⟩
    have eq := run.worldRun_eq calls ids x ret.1 (later (ret.1.map visible)) n ret.2.1 ret.2.2 []
      (ready _ _ _ certHere) (readyAt _ _ _ _ h).2.2
    rw [run.continueFrom_eq x ids visible owns ready later n ω ret.1 ret.2.1 certHere]
    rw [eq]

noncomputable def worldStartupViewInvoke (run : FlatRosterRuntime (H := H) child project) {link : WorldLink}
    (calls : run.WorldCalls link) (x : X) (ids : List I) (visible : Value → Option A)
    (invoke : EIO UInt64 Value) (session : Entropy.Session) (slot : ∀ i, Option A → (child i).State)
    (later : List (Option A) → Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :=
  run.worldStartupRaw calls x ids visible invoke session (fun xs => .list xs.toArray)
    (StartupAtInvoke (project := project) invoke session visible ids slot (run.good x)) later n

noncomputable def worldStartupView (run : FlatRosterRuntime (H := H) child project) {link : WorldLink}
    (calls : run.WorldCalls link) (x : X) (ids : List I) (visible : Value → Option A)
    (r : PackedMeasurement) (v : Value) (session : Entropy.Session) (slot : ∀ i, Option A → (child i).State)
    (later : List (Option A) → Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :=
  run.worldStartupViewInvoke calls x ids visible (ffiMeasureInvoke r v) session slot later n

theorem worldStartupView_eq (run : FlatRosterRuntime (H := H) child project) {link : WorldLink}
    (calls : run.WorldCalls link) (x : X) (ids : List I) (visible : Value → Option A)
    (r : PackedMeasurement) (v : Value) (session : Entropy.Session) (slot : ∀ i, Option A → (child i).State)
    (later : List (Option A) → Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat)
    (obs : Entropy.DiscreteObservation (fun ω (z : List (Option A) × List ((i : I) × (child i).State)) =>
      ∃ xs cs, StartupWitness (project := project) r v session visible ids slot (run.good x) ω xs cs ∧
        xs.map visible = z.1 ∧ cs.project project = z.2)) :
    run.worldStartupView calls x ids visible r v session slot later n =
      run.startupView x ids visible (StartupWitness (project := project) r v session visible ids slot (run.good x)) later n := by
  unfold worldStartupView worldStartupViewInvoke
  exact run.worldStartupRaw_eq calls x ids visible (ffiMeasureInvoke r v) session (fun xs => .list xs.toArray)
    (StartupAt (project := project) r v session visible ids slot (run.good x)) (fun _ _ _ _ h => h.1)
    (fun _ _ _ w h => ⟨⟨h.2.1.aligned,h.2.2.2.1,w,h.2.2.1⟩,h.2.2.2.2,h.2.2.1⟩) later n obs

omit [DecidableEq I] in
private theorem startupFiber_witness (visible : Value → Option A)
    (owns : Entropy.Stream → List Value → LiveRegistry H Slot → Prop)
    (z : List (Option A) × List ((i : I) × (child i).State))
    (mass : Entropy.iid {ω | ∃ xs cs, owns ω xs cs ∧ xs.map visible = z.1 ∧ cs.project project = z.2} ≠ 0) :
    ∃ ω xs cs, owns ω xs cs ∧ xs.map visible = z.1 ∧ cs.project project = z.2 := by
  by_contra no
  apply mass
  rw [show {ω | ∃ xs cs, owns ω xs cs ∧ xs.map visible = z.1 ∧ cs.project project = z.2} = ∅ from
    Set.eq_empty_iff_forall_notMem.mpr (fun ω hm => no ⟨ω,hm⟩),measure_empty]

/-- Every supported startup-plus-continuation observation has an actual
    startup invocation as its first witness. The trace starts at that
    invocation's return world, not at a chosen realization of its slots.
    This is a support theorem; the conditional stream laws and their
    anchors remain separate distributional/backend hypotheses. -/
theorem startupView_nativeTrace (run : FlatRosterRuntime (H := H) child project)
    (x : X) (ids : List I) (visible : Value → Option A) (slot : ∀ i, Option A → (child i).State)
    (r : PackedMeasurement) (v : Value) (session : Entropy.Session)
    (later : List (Option A) → Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A))
    (link : WorldLink) (anchors : run.Anchors link) (n : Nat)
    (out : List (Option A) × History (ConcurrentQuery I Q) (ConcurrentAnswer A))
    (support : run.startupView x ids visible
      (StartupWitness (project := project) r v session visible ids slot (run.good x)) later n out ≠ 0) :
    ∃ (ω : Entropy.Stream) (xs : List Value) (cs : LiveRegistry H Slot) (w : Void IO.RealWorld)
      (ds : LiveRegistry H Slot) (u : Void IO.RealWorld),
      ffiMeasureInvoke r v (session.before ω) = .ok (.list xs.toArray) w ∧
      StartupRoster visible project slot ids xs cs ∧ cs.atWorld w ∧ xs.map visible = out.1 ∧
      NativeTrace child project x link xs (later out.1) n cs w [] ds u out.2 ∧ ds.atWorld u := by
  let owns := StartupWitness (H := H) (project := project) r v session visible ids slot (run.good x)
  have ready ω xs cs (owned : owns ω xs cs) :
      cs.RosterReady xs ∧ StartupRoster.LiveRegistrySlots (run.good x) cs := by
    obtain ⟨w,_,roster,world,names,good⟩ := owned
    exact ⟨⟨roster.aligned,names,w,world⟩,good⟩
  unfold startupView at support
  obtain ⟨z,mass,nz⟩ := Law.exists_of_bind_ne_zero _ _ _ support
  obtain ⟨ω,xs,cs,owned,first,second⟩ := startupFiber_witness visible owns z mass
  obtain ⟨b,t⟩ := z
  dsimp only at first second
  subst b t
  rw [run.continueFrom_eq x ids visible owns ready later n ω xs cs owned] at nz
  obtain ⟨log,eq,supported⟩ := Law.exists_of_push_ne_zero _ _ _ nz
  have initial := ready ω xs cs owned
  obtain ⟨w,invoke,roster,world,_,_⟩ := owned
  rw [← eq]
  obtain ⟨ds,u,trace,finished⟩ := run.nativeTrace_of_support ids x xs (later (xs.map visible)) link anchors n
    cs w [] log initial world supported
  exact ⟨ω,xs,cs,w,ds,u,invoke,roster,world,rfl,trace,finished⟩

theorem startupView_refines (run : FlatRosterRuntime (H := H) child project)
    (x : X) (ids : List I) (visible : Value → Option A)
    (owns : Entropy.Stream → List Value → LiveRegistry H Slot → Prop)
    (ready : ∀ ω xs cs, owns ω xs cs → cs.RosterReady xs ∧ StartupRoster.LiveRegistrySlots (run.good x) cs)
    (read : I → Option Q)
    (joint : (fun z => Entropy.iid {ω | ∃ xs cs, owns ω xs cs ∧ xs.map visible = z.1 ∧ cs.project project = z.2}) =
      rosterStartupLaw child x read ids)
    (later : List (Option A) → Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    run.startupView x ids visible owns later n =
      (concurrentProtocol child fixedRosterCharge ids).startupView x (rosterStartupRequests read 0 ids)
        (rosterStartupVisible read ids) later n := by
  rw [startupView,Protocol.startupView_bind,rosterStartupStateLaw_visible,Law.push_bind]
  conv_rhs => rw [← joint]
  apply Law.bind_congr_support
  intro z hz
  obtain ⟨ω,xs,cs,owned,first,second⟩ := startupFiber_witness visible owns z hz
  obtain ⟨b,t⟩ := z
  dsimp only at first second ⊢
  subst b t
  exact (run.continueFrom_eq x ids visible owns ready later n ω xs cs owned).trans
    (congrArg (fun p => Law.push p (xs.map visible, ·)) (run.run_eq ids x xs cs (ready ω xs cs owned) (later (xs.map visible)) n))

end FlatRosterRuntime

local instance rosterRunDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance rosterRunMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance rosterRunSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

/-- The actual list invocation and its serial continuations refine the
    same abstract observation for any nonempty list. This is purely
    execution-side: it requires neither distinct logical indices nor a
    successful privacy map. Accounting imposes its own roster conditions. -/
theorem PackedMeasurement.flatRoster_views_eq_ofObservation {I H X Q A : Type} {Slot : I → Type}
    [DecidableEq I] [DecidableEq H] (i : I) (ids : List I) (r : PackedMeasurement)
    (child : I → Protocol X Q A)
    (project : ∀ k, Slot k → (child k).State) (run : FlatRosterRuntime (H := H) child project)
    (read : I → Option Q) (visible : Value → Option A) (slot : ∀ k, Option A → (child k).State)
    (sampler : I → Compact.Sampler (Option A)) (x : X)
    (localLaw : ∀ k ∈ i::ids, rosterStartupLeaf child x read k = Law.push (sampler k).law (fun b => (slot k b,b)))
    (input : Value) (session : Entropy.Session)
    (observation : ((∀ᵐ ω ∂Entropy.iid, ∃ xs : List Value, ∃ u,
      ffiMeasureInvoke r input (session.before ω) = .ok (.list xs.toArray) u ∧
        StartupRoster.Frame visible project slot (i::ids) [] xs.reverse u (run.good x)) ∧
      ∀ bs, Entropy.iid {ω | r.ListStartupObservation input session visible ω bs} =
        (Compact.Sampler.traverse sampler (i::ids)).law bs) ∧
      Entropy.DiscreteObservation (r.ListStartupObservation input session visible))
    (later : List (Option A) → Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    let model := (concurrentProtocol child fixedRosterCharge (i::ids)).startupView x (rosterStartupRequests read 0 (i::ids))
      (rosterStartupVisible read (i::ids)) later n
    run.startupView x (i::ids) visible
      (FlatRosterRuntime.StartupWitness (project := project) r input session visible (i::ids) slot (run.good x)) later n = model ∧
    ∀ link (calls : run.WorldCalls link),
      run.worldStartupView calls x (i::ids) visible r input session slot later n = model := by
  let owns := FlatRosterRuntime.StartupWitness (H := H) (project := project) r input session visible (i::ids) slot (run.good x)
  have ready : ∀ ω xs cs, owns ω xs cs → cs.RosterReady xs ∧ StartupRoster.LiveRegistrySlots (run.good x) cs := by
    rintro _ _ _ ⟨u,_,roster,atWorld,names,good⟩
    exact ⟨⟨roster.aligned,names,u,atWorld⟩,good⟩
  let event ω (z : List (Option A) × List ((k : I) × (child k).State)) :=
    ∃ xs cs, owns ω xs cs ∧ xs.map visible = z.1 ∧ cs.project project = z.2
  obtain ⟨_,law,discrete⟩ := r.listStartup_rosterLaw_ofObservation i ids input child x read
    visible sampler project slot localLaw session (run.good x) observation
  have same : event = (fun ω z => ∃ (xs : List Value) (u : Void IO.RealWorld) (cs : LiveRegistry H Slot),
      ffiMeasureInvoke r input (session.before ω) = .ok (.list xs.toArray) u ∧
      (StartupRoster visible project slot (i::ids) xs cs ∧ cs.atWorld u ∧ DistinctLiveHandles cs.names ∧
        StartupRoster.LiveRegistrySlots (run.good x) cs) ∧ xs.map visible = z.1 ∧ cs.project project = z.2) := by
    funext ω z
    apply propext
    constructor
    · rintro ⟨xs,cs,⟨u,call,owned⟩,bs,ss⟩
      exact ⟨xs,u,cs,call,owned,bs,ss⟩
    · rintro ⟨xs,u,cs,call,owned,bs,ss⟩
      exact ⟨xs,cs,⟨u,call,owned⟩,bs,ss⟩
  rw [← same] at law discrete
  have eq := run.startupView_refines x (i::ids) visible owns ready read law later n
  refine ⟨eq,fun _ calls => ?_⟩
  exact (run.worldStartupView_eq calls x (i::ids) visible r input session slot later n discrete).trans eq

theorem PackedMeasurement.flatRoster_views_eq {I H X Q A : Type} {Slot : I → Type}
    [DecidableEq I] [DecidableEq H] (key : SpaceKey)
    (leaf : I → {p : PackedMeasurement // p.input = key}) (i : I) (ids : List I)
    (r : PackedMeasurement) (made : PackedMeasurement.compose ((i::ids).map fun k => (leaf k).val) = .ok r)
    (child : I → Protocol X Q A)
    (project : ∀ k, Slot k → (child k).State) (run : FlatRosterRuntime (H := H) child project)
    (read : I → Option Q) (visible : Value → Option A) (slot : ∀ k, Option A → (child k).State)
    (sampler : I → Compact.Sampler (Option A)) (x : X) (a : key.domainInst.Carrier)
    (localLaw : ∀ k ∈ i::ids, rosterStartupLeaf child x read k = Law.push (sampler k).law (fun b => (slot k b,b)))
    (normalized : ∀ k ∈ i::ids, (sampler k).Normalized)
    (input : Value) (session : Entropy.Session)
    (decodedInput : ∀ eq : r.input = key, r.inputSpace.readMember input =
      .ok (show r.input.domainInst.Carrier from eq.symm ▸ a))
    (source : ∀ᵐ ω ∂Entropy.iid,
      Entropy.Opens ω (session.before ω) (session.handle ω) (session.after ω) (session.atOffset ω) ∧
      ∀ k ∈ i::ids, ∀ rest,
        (((leaf k).property ▸ (leaf k).val.value : key.Meas Value).eval a).StartupStepBetween visible
          (sampler k) (session.handle ω) ω (session.atOffset ω)
          (fun past w => StartupRoster.Frame (H := H) visible project slot (i::ids) (k::rest) past w (run.good x))
          (fun past w => StartupRoster.Frame (H := H) visible project slot (i::ids) rest past w (run.good x)))
    (later : List (Option A) → Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    let model := (concurrentProtocol child fixedRosterCharge (i::ids)).startupView x (rosterStartupRequests read 0 (i::ids))
      (rosterStartupVisible read (i::ids)) later n
    run.startupView x (i::ids) visible
      (FlatRosterRuntime.StartupWitness (project := project) r input session visible (i::ids) slot (run.good x)) later n = model ∧
    ∀ link (calls : run.WorldCalls link),
      run.worldStartupView calls x (i::ids) visible r input session slot later n = model :=
  r.flatRoster_views_eq_ofObservation i ids child project run read visible slot sampler x localLaw input session
    (r.listStartup_indexedObservation key i ids leaf made a input visible sampler normalized session
      (fun _ rest past w => StartupRoster.Frame visible project slot (i::ids) rest past w (run.good x)) decodedInput
      (source.mono fun ω h => ⟨h.1,StartupRoster.Frame.empty (i::ids) (session.after ω) (run.good x),h.2⟩)) later n

/-- The native singleton list keeps the original leaf map. Both
    observations satisfy every emitted field at arbitrary finite horizons,
    with or without a startup read, using only the leaf's own transcript bound. -/
theorem PackedMeasurement.singletonList_nativeStartupPrivacy {I H Q A : Type} {Slot : I → Type}
    [DecidableEq I] [DecidableEq H] (s : PackedSpace)
    (leaf : I → {p : PackedMeasurement // p.input = s.kind}) (i : I) (r : PackedMeasurement)
    (made : PackedMeasurement.compose [(leaf i).val] = .ok r) (space : r.inputSpace = s)
    (child : I → Protocol (ValidInput s.domain) Q A)
    (project : ∀ k, Slot k → (child k).State) (run : FlatRosterRuntime (H := H) child project)
    (read : I → Option Q) (visible : Value → Option A) (slot : ∀ k, Option A → (child k).State)
    (sampler : ValidInput s.domain → I → Compact.Sampler (Option A))
    (localLaw : ∀ z, rosterStartupLeaf child z read i = Law.push (sampler z i).law (fun b => (slot i b,b)))
    (normalized : ∀ z, (sampler z i).Normalized)
    (input : ValidInput s.domain → Value) (session : ValidInput s.domain → Entropy.Session)
    (decodedInput : ∀ z (eq : r.input = s.kind), r.inputSpace.readMember (input z) =
      .ok (show Domain.Carrier r.input.D from eq.symm ▸ z.val))
    (source : ∀ z, ∀ᵐ ω ∂Entropy.iid,
      Entropy.Opens ω ((session z).before ω) ((session z).handle ω) ((session z).after ω) ((session z).atOffset ω) ∧
      ∀ rest,
        (((leaf i).property ▸ (leaf i).val.value : s.kind.Meas Value).eval z.val).StartupStepBetween visible
          (sampler z i) ((session z).handle ω) ω ((session z).atOffset ω)
          (fun past w => StartupRoster.Frame (H := H) visible project slot [i] (i::rest) past w (run.good z))
          (fun past w => StartupRoster.Frame (H := H) visible project slot [i] rest past w (run.good z)))
    (d : Value) (raw : r.input.distance.denote) (decoded : d.readDistance r.input = .ok raw)
    (g : PrivacyGuarantee) (mapped : ffiMeasureMap r d = .ok (.mk .guarantee g))
    (x y : ValidInput s.domain)
    (leafPrivate : ∀ d', (show s.kind.Meas Value from (leaf i).property ▸ (leaf i).val.value).map d' = .ok g →
      MetricSpace.close s.domain s.metric x.val y.val d' → (child i).TranscriptPrivate x y g)
    (close : MetricSpace.close s.domain s.metric x.val y.val
      (cast (congrArg (fun s : PackedSpace => Metric.Distance s.kind.M) space) (cast r.input.distance_eq.symm raw)))
    (later : List (Option A) → Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    let view z := run.startupView z [i] visible
      (FlatRosterRuntime.StartupWitness (project := project) r (input z) (session z) visible [i] slot (run.good z)) later n
    g.Holds (view x) (view y) ∧ ∀ link (calls : run.WorldCalls link),
      let worldView z := run.worldStartupView calls z [i] visible r (input z) (session z) slot later n
      g.Holds (worldView x) (worldView y) := by
  have eq z := PackedMeasurement.flatRoster_views_eq s.kind leaf i [] r made child project run read visible slot
    (sampler z) z z.val
    (fun k hk => (List.mem_singleton.mp hk).symm ▸ localLaw z)
    (fun k hk => (List.mem_singleton.mp hk).symm ▸ normalized z)
    (input z) (session z) (decodedInput z) (by
      filter_upwards [source z] with ω h
      exact ⟨h.1,fun k hk => (List.mem_singleton.mp hk).symm ▸ h.2⟩) later n
  have privateView := leafPrivate _ ((PackedMeasurement.singletonList_nativeMap_iff s (leaf i).val r (leaf i).property
    made space d raw decoded g).mp mapped) close
  let model z := (concurrentProtocol child fixedRosterCharge [i]).startupView z
    (rosterStartupRequests read 0 [i]) (rosterStartupVisible read [i]) later n
  have bound : g.Holds (model x) (model y) :=
    concurrent_singleton_startup_holds child i x y g privateView read later n
  refine ⟨?_,fun link calls => ?_⟩
  · dsimp only
    rw [(eq x).1,(eq y).1]
    exact bound
  · dsimp only
    rw [(eq x).2 link calls,(eq y).2 link calls]
    exact bound

/-- Full privacy of a native list observation at the checked typed distance.
    The executable right fold accounts for each occurrence, even when several
    positions use the same leaf. No ABI encoding of the distance is needed. -/
theorem PackedMeasurement.flatRoster_checkedPrivacy {I H Q A : Type} {Slot : I → Type}
    [DecidableEq I] [DecidableEq H] (s : PackedSpace)
    (leaf : I → {p : PackedMeasurement // p.input = s.kind}) (i j : I) (ids : List I)
    (r : PackedMeasurement)
    (made : PackedMeasurement.compose ((i::j::ids).map fun k => (leaf k).val) = .ok r)
    (space : r.inputSpace = s)
    (child : I → Protocol (ValidInput s.domain) Q A)
    (leaves : ∀ k ∈ i::j::ids, ∀ d g (x y : ValidInput s.domain),
      (show s.kind.Meas Value from (leaf k).property ▸ (leaf k).val.value).map d = .ok g →
      MetricSpace.close s.domain s.metric x.val y.val d → RosterLeafPrivacy (child k) x y g)
    (project : ∀ k, Slot k → (child k).State) (run : FlatRosterRuntime (H := H) child project)
    (read : I → Option Q) (visible : Value → Option A) (slot : ∀ k, Option A → (child k).State)
    (sampler : ValidInput s.domain → I → Compact.Sampler (Option A))
    (localLaw : ∀ z k, k ∈ i::j::ids → rosterStartupLeaf child z read k =
      Law.push (sampler z k).law (fun b => (slot k b,b)))
    (normalized : ∀ z k, k ∈ i::j::ids → (sampler z k).Normalized)
    (input : ValidInput s.domain → Value) (session : ValidInput s.domain → Entropy.Session)
    (decodedInput : ∀ z (eq : r.input = s.kind), r.inputSpace.readMember (input z) =
      .ok (show Domain.Carrier r.input.D from eq.symm ▸ z.val))
    (source : ∀ z, ∀ᵐ ω ∂Entropy.iid,
      Entropy.Opens ω ((session z).before ω) ((session z).handle ω) ((session z).after ω) ((session z).atOffset ω) ∧
      ∀ k ∈ i::j::ids, ∀ rest,
        (((leaf k).property ▸ (leaf k).val.value : s.kind.Meas Value).eval z.val).StartupStepBetween visible
          (sampler z k) ((session z).handle ω) ω ((session z).atOffset ω)
          (fun past w => StartupRoster.Frame (H := H) visible project slot (i::j::ids) (k::rest) past w (run.good z))
          (fun past w => StartupRoster.Frame (H := H) visible project slot (i::j::ids) rest past w (run.good z)))
    (distance : Metric.Distance s.kind.M) (g : PrivacyGuarantee) (mapped : (r.onSpace s space).map distance = .ok g)
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val distance)
    (later : List (Option A) → Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    let view z := run.startupView z (i::j::ids) visible
      (FlatRosterRuntime.StartupWitness (project := project) r (input z) (session z) visible (i::j::ids) slot (run.good z)) later n
    g.Holds (view x) (view y) ∧ ∀ link (calls : run.WorldCalls link),
      let worldView z := run.worldStartupView calls z (i::j::ids) visible r (input z) (session z) slot later n
      g.Holds (worldView x) (worldView y) := by
  let cfg := concurrentProtocol child fixedRosterCharge (i::j::ids)
  let owns z := FlatRosterRuntime.StartupWitness (H := H) (project := project) r (input z) (session z) visible (i::j::ids) slot (run.good z)
  let model z := cfg.startupView z (rosterStartupRequests read 0 (i::j::ids))
    (rosterStartupVisible read (i::j::ids)) later n
  have eq z := PackedMeasurement.flatRoster_views_eq s.kind leaf i (j::ids) r made child project run read visible slot
    (sampler z) z z.val (localLaw z) (normalized z) (input z) (session z) (decodedInput z) (source z) later n
  have bound : g.Holds (model x) (model y) := by
    obtain ⟨costs,maps,mapEq⟩ := PackedMeasurement.listRoster_checkedMap s leaf i (j::ids) r made space distance g mapped
    rw [← mapEq]
    exact concurrent_composition_occurrences_startup_holds child x y costs i j ids
      (fun k hk => leaves k hk _ _ x y (maps k hk) close) read later n
  refine ⟨?_,fun link calls => ?_⟩
  · change g.Holds (run.startupView x (i::j::ids) visible (owns x) later n)
      (run.startupView y (i::j::ids) visible (owns y) later n)
    rw [(eq x).1,(eq y).1]
    exact bound
  · dsimp only
    rw [(eq x).2 link calls,(eq y).2 link calls]
    exact bound

/-- The native list map bounds every finite serialized world transcript
    when startup is witnessed by a trace-dependent finite source prefix.
    Each `WorldCalls` experiment may use its own prefix (or deny without
    opening a source). The transcript retains the actual returned worlds. -/
theorem PackedMeasurement.flatRoster_nativePrivacyWithin {I H Q A : Type} {Slot : I → Type}
    [DecidableEq I] [DecidableEq H] (s : PackedSpace)
    (leaf : I → {p : PackedMeasurement // p.input = s.kind}) (i j : I) (ids : List I)
    (r : PackedMeasurement)
    (made : PackedMeasurement.compose ((i::j::ids).map fun k => (leaf k).val) = .ok r)
    (space : r.inputSpace = s)
    (child : I → Protocol (ValidInput s.domain) Q A)
    (leaves : ∀ k ∈ i::j::ids, ∀ d g (x y : ValidInput s.domain),
      (show s.kind.Meas Value from (leaf k).property ▸ (leaf k).val.value).map d = .ok g →
      MetricSpace.close s.domain s.metric x.val y.val d → RosterLeafPrivacy (child k) x y g)
    (project : ∀ k, Slot k → (child k).State) (run : FlatRosterRuntime (H := H) child project)
    (read : I → Option Q) (visible : Value → Option A) (slot : ∀ k, Option A → (child k).State)
    (sampler : ValidInput s.domain → I → Compact.Sampler (Option A))
    (localLaw : ∀ z k, k ∈ i::j::ids → rosterStartupLeaf child z read k =
      Law.push (sampler z k).law (fun b => (slot k b,b)))
    (normalized : ∀ z k, k ∈ i::j::ids → (sampler z k).Normalized)
    (input : ValidInput s.domain → Value) (session : ValidInput s.domain → Entropy.Session)
    (decodedInput : ∀ z (eq : r.input = s.kind), r.inputSpace.readMember (input z) =
      .ok (show Domain.Carrier r.input.D from eq.symm ▸ z.val))
    (cap : Nat)
    (source : ∀ z, ∀ᵐ ω ∂Entropy.iid,
      Entropy.openSource ((session z).before ω) = .ok ((session z).handle ω) ((session z).after ω) ∧
      (session z).atOffset ω 0 ((session z).after ω) ∧
      ∀ bs (t : Sampling.Trace (Compact.Sampler.traverse (sampler z) (i::j::ids)).logical bs),
        ω ∈ Entropy.cylinder t.val → ∀ k ∈ i::j::ids, ∀ rest,
          (((leaf k).property ▸ (leaf k).val.value : s.kind.Meas Value).eval z.val).StartupStepWithin visible
            (sampler z k) ((session z).handle ω) ω ((session z).atOffset ω)
            (fun past w => StartupRoster.Frame visible project slot (i::j::ids) (k::rest) past w (run.good z))
            (fun past w => StartupRoster.Frame visible project slot (i::j::ids) rest past w (run.good z))
            cap (Entropy.readHorizon cap t.val.length 0))
    (d : Value) (raw : r.input.distance.denote) (decoded : d.readDistance r.input = .ok raw)
    (g : PrivacyGuarantee) (mapped : ffiMeasureMap r d = .ok (.mk .guarantee g))
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val
      (cast (congrArg (fun s : PackedSpace => Metric.Distance s.kind.M) space) (cast r.input.distance_eq.symm raw)))
    (later : List (Option A) → Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat)
    (link) (calls : run.WorldCalls link) :
    let view z := run.worldStartupView calls z (i::j::ids) visible r (input z) (session z) slot later n
    g.Holds (view x) (view y) := by
  have eq z := (r.flatRoster_views_eq_ofObservation i (j::ids) child project run read visible slot
    (sampler z) z (localLaw z) (input z) (session z)
    (r.listStartup_indexedObservationWithin s.kind i (j::ids) leaf made z.val (input z) visible
      (sampler z) (normalized z) (session z)
      (fun _ rest past w => StartupRoster.Frame visible project slot (i::j::ids) rest past w (run.good z))
      (decodedInput z) cap ((source z).mono fun ω h =>
        ⟨h.1,h.2.1,StartupRoster.Frame.empty (i::j::ids) ((session z).after ω) (run.good z),h.2.2⟩)) later n).2 link calls
  dsimp only
  rw [eq x,eq y]
  obtain ⟨costs,maps,mapEq⟩ := PackedMeasurement.listRoster_checkedMap s leaf i (j::ids) r made space _ g
    ((r.nativeMap_iff s space d raw decoded g).mp mapped)
  rw [← mapEq]
  exact concurrent_composition_occurrences_startup_holds child x y costs i j ids
    (fun k hk => leaves k hk _ _ x y (maps k hk) close) read later n

/-- Full privacy for the actual native list map and observation under local
    startup and conditional ABI contracts, with no composite view premise. -/
theorem PackedMeasurement.flatRoster_nativePrivacy {I H Q A : Type} {Slot : I → Type}
    [DecidableEq I] [DecidableEq H] (s : PackedSpace)
    (leaf : I → {p : PackedMeasurement // p.input = s.kind}) (i j : I) (ids : List I)
    (r : PackedMeasurement)
    (made : PackedMeasurement.compose ((i::j::ids).map fun k => (leaf k).val) = .ok r)
    (space : r.inputSpace = s)
    (child : I → Protocol (ValidInput s.domain) Q A)
    (leaves : ∀ k ∈ i::j::ids, ∀ d g (x y : ValidInput s.domain),
      (show s.kind.Meas Value from (leaf k).property ▸ (leaf k).val.value).map d = .ok g →
      MetricSpace.close s.domain s.metric x.val y.val d → RosterLeafPrivacy (child k) x y g)
    (project : ∀ k, Slot k → (child k).State) (run : FlatRosterRuntime (H := H) child project)
    (read : I → Option Q) (visible : Value → Option A) (slot : ∀ k, Option A → (child k).State)
    (sampler : ValidInput s.domain → I → Compact.Sampler (Option A))
    (localLaw : ∀ z k, k ∈ i::j::ids → rosterStartupLeaf child z read k =
      Law.push (sampler z k).law (fun b => (slot k b,b)))
    (normalized : ∀ z k, k ∈ i::j::ids → (sampler z k).Normalized)
    (input : ValidInput s.domain → Value) (session : ValidInput s.domain → Entropy.Session)
    (decodedInput : ∀ z (eq : r.input = s.kind), r.inputSpace.readMember (input z) =
      .ok (show Domain.Carrier r.input.D from eq.symm ▸ z.val))
    (source : ∀ z, ∀ᵐ ω ∂Entropy.iid,
      Entropy.Opens ω ((session z).before ω) ((session z).handle ω) ((session z).after ω) ((session z).atOffset ω) ∧
      ∀ k ∈ i::j::ids, ∀ rest,
        (((leaf k).property ▸ (leaf k).val.value : s.kind.Meas Value).eval z.val).StartupStepBetween visible
          (sampler z k) ((session z).handle ω) ω ((session z).atOffset ω)
          (fun past w => StartupRoster.Frame (H := H) visible project slot (i::j::ids) (k::rest) past w (run.good z))
          (fun past w => StartupRoster.Frame (H := H) visible project slot (i::j::ids) rest past w (run.good z)))
    (d : Value) (raw : r.input.distance.denote) (decoded : d.readDistance r.input = .ok raw)
    (g : PrivacyGuarantee) (mapped : ffiMeasureMap r d = .ok (.mk .guarantee g))
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val
      (cast (congrArg (fun s : PackedSpace => Metric.Distance s.kind.M) space) (cast r.input.distance_eq.symm raw)))
    (later : List (Option A) → Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    let view z := run.startupView z (i::j::ids) visible
      (FlatRosterRuntime.StartupWitness (project := project) r (input z) (session z) visible (i::j::ids) slot (run.good z)) later n
    g.Holds (view x) (view y) ∧ ∀ link (calls : run.WorldCalls link),
      let worldView z := run.worldStartupView calls z (i::j::ids) visible r (input z) (session z) slot later n
      g.Holds (worldView x) (worldView y) :=
  r.flatRoster_checkedPrivacy s leaf i j ids made space child leaves project run read visible slot
    sampler localLaw normalized input session decodedInput source _ g ((r.nativeMap_iff s space d raw decoded g).mp mapped)
    x y close later n

section PreprocessedRoster

local instance preprocessRosterMetric (k : SpaceKey) : Metric k.M := k.metricInst

/-- Prepend a certified deterministic transformation to a native list
    observation. The child contract is used at the verified stability
    distance. Startup uses the new entry point but its raw return and
    return world are exactly those seen by the same continuation. -/
theorem Packed.thenMeasurement_worldRoster {I H Q A : Type} {Slot : I → Type}
    [DecidableEq I] [DecidableEq H] (p : Packed) (q r : PackedMeasurement)
    (cert : p.certified) (made : ffiThenMeasurement p q = .ok r) (builtin : q.input.Builtin)
    {child : I → Protocol (ValidInput q.inputSpace.domain) Q A}
    {project : ∀ k, Slot k → (child k).State} (run : FlatRosterRuntime (H := H) child project)
    {link : FlatRosterRuntime.WorldLink} (calls : run.WorldCalls link)
    (ids : List I) (visible : Value → Option A) (slot : ∀ k, Option A → (child k).State)
    (input : ValidInput q.inputSpace.domain → Value) (session : ValidInput q.inputSpace.domain → Entropy.Session)
    (read : ∀ z, q.inputSpace.readMember (input z) = .ok z.val)
    (later : List (Option A) → Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat)
    (privateChild : ∀ d g (x y : ValidInput q.inputSpace.domain), q.value.map d = .ok g →
      @MetricSpace.close q.input.D q.input.M q.input.domainInst q.input.metricInst q.input.spaceInst
        q.value.inputDomain q.value.inputMetric x.val y.val d →
      g.Holds (run.worldStartupView calls x ids visible q (input x) (session x) slot later n)
        (run.worldStartupView calls y ids visible q (input y) (session y) slot later n)) :
    ∃ (f : ValidInput p.inputSpace.domain → ValidInput q.inputSpace.domain) (space : r.inputSpace = p.inputSpace),
      ∀ (d : Value) (raw : r.input.distance.denote) (g : PrivacyGuarantee)
        (x y : ValidInput p.inputSpace.domain) (v w : Value),
      d.readDistance r.input = .ok raw → ffiMeasureMap r d = .ok (.mk .guarantee g) →
      @MetricSpace.close p.input.D p.input.M p.input.domainInst p.input.metricInst p.input.spaceInst
        p.value.inputDomain p.value.inputMetric x.val y.val
        (cast (congrArg (fun s : PackedSpace => Metric.Distance s.kind.M) space) (cast r.input.distance_eq.symm raw)) →
      p.inputSpace.readMember v = .ok x.val → p.inputSpace.readMember w = .ok y.val →
      g.Holds (run.worldStartupView calls (f x) ids visible r v (session (f x)) slot later n)
        (run.worldStartupView calls (f y) ids visible r w (session (f y)) slot later n) := by
  exact p.thenMeasurement_nativeObservation q r cert made builtin
    (fun z invoke => run.worldStartupViewInvoke calls z ids visible invoke (session z) slot later n)
    input read privateChild

end PreprocessedRoster

/-- The original native binary return, aligned with its two actual
    positional allocations. The traversal witness supplies the raw
    components even for typed pair encodings. -/
def binaryStartupAtInvoke {I H X Q A : Type} {Slot : I → Type}
    {child : I → Protocol X Q A} (invoke : EIO UInt64 Value) (session : Entropy.Session)
    (left right : Release Value) (list : Bool) (i j : I) (visible : Value → Option A)
    (project : ∀ k, Slot k → (child k).State) (slot : ∀ k, Option A → (child k).State)
    (good : ∀ k, LiveEntry H (Slot k) → Prop) (ω : Entropy.Stream) (xs : List Value)
    (cs : LiveRegistry H Slot) (u : Void IO.RealWorld) : Prop :=
  binaryStartupReturnedInvoke invoke session left right list ω xs u ∧
    StartupRoster visible project slot [i,j] xs cs ∧ cs.atWorld u ∧ DistinctLiveHandles cs.names ∧
      StartupRoster.LiveRegistrySlots good cs

/-- Binary startup at the native measurement entry point. -/
def PackedMeasurement.BinaryStartupAt {I H X Q A : Type} {Slot : I → Type}
    {child : I → Protocol X Q A} (r : PackedMeasurement) (v : Value) (session : Entropy.Session)
    (left right : Release Value) (list : Bool) (i j : I) (visible : Value → Option A)
    (project : ∀ k, Slot k → (child k).State) (slot : ∀ k, Option A → (child k).State)
    (good : ∀ k, LiveEntry H (Slot k) → Prop) :=
  binaryStartupAtInvoke (ffiMeasureInvoke r v) session left right list i j visible project slot good

/-- Reassemble the exact ABI value from the two positional results. The
    fallback is unreachable for a certified binary startup. -/
def binaryRosterResult (list : Bool) : List Value → Value
  | [a,b] => binaryResult list a b
  | _ => .list #[]

theorem binaryStartupAtInvoke_result {I H X Q A : Type} {Slot : I → Type}
    {child : I → Protocol X Q A} {invoke : EIO UInt64 Value} {session : Entropy.Session}
    {left right : Release Value} {list : Bool} {i j : I} {visible : Value → Option A}
    {project : ∀ k, Slot k → (child k).State} {slot : ∀ k, Option A → (child k).State}
    {good : ∀ k, LiveEntry H (Slot k) → Prop} {ω xs cs u}
    (h : binaryStartupAtInvoke invoke session left right list i j visible project slot good ω xs cs u) :
    invoke (session.before ω) = .ok (binaryRosterResult list xs) u := by
  obtain ⟨a,b,c,rfl,_,ran⟩ := h.1
  exact ran

/-- Full privacy for the checked typed map of either native binary encoding.
    The typed distance need not be re-encoded as an ABI value, so the theorem
    also applies at a verified preprocessor's stability distance. -/
theorem PackedMeasurement.binaryRoster_checkedPrivacy {I H Q A : Type} {Slot : I → Type}
    [DecidableEq I] [DecidableEq H] (s : PackedSpace)
    (leaf : I → {p : PackedMeasurement // p.input = s.kind}) (i j : I) (r : PackedMeasurement) (list : Bool)
    (made : (if list then PackedMeasurement.compose [(leaf i).val,(leaf j).val] else (leaf i).val.pair (leaf j).val) = .ok r)
    (space : r.inputSpace = s) (child : I → Protocol (ValidInput s.domain) Q A)
    (leaves : ∀ k ∈ [i,j], ∀ d g (x y : ValidInput s.domain),
      (show s.kind.Meas Value from (leaf k).property ▸ (leaf k).val.value).map d = .ok g →
      MetricSpace.close s.domain s.metric x.val y.val d → RosterLeafPrivacy (child k) x y g)
    (project : ∀ k, Slot k → (child k).State) (run : FlatRosterRuntime (H := H) child project)
    (read : I → Option Q) (visible : Value → Option A) (slot : ∀ k, Option A → (child k).State)
    (sampler : ValidInput s.domain → I → Compact.Sampler (Option A))
    (localLaw : ∀ z k, k ∈ [i,j] → rosterStartupLeaf child z read k = Law.push (sampler z k).law (fun b => (slot k b,b)))
    (normalized : ∀ z k, k ∈ [i,j] → (sampler z k).Normalized)
    (input : ValidInput s.domain → Value) (session : ValidInput s.domain → Entropy.Session)
    (decodedInput : ∀ z (eq : r.input = s.kind), r.inputSpace.readMember (input z) =
      .ok (show Domain.Carrier r.input.D from eq.symm ▸ z.val))
    (source : ∀ z, ∀ᵐ ω ∂Entropy.iid,
      Entropy.Opens ω ((session z).before ω) ((session z).handle ω) ((session z).after ω) ((session z).atOffset ω) ∧
      ∀ k ∈ [i,j], ∀ rest,
        (((leaf k).property ▸ (leaf k).val.value : s.kind.Meas Value).eval z.val).StartupStepBetween visible
          (sampler z k) ((session z).handle ω) ω ((session z).atOffset ω)
          (fun past w => StartupRoster.Frame (H := H) visible project slot [i,j] (k::rest) past w (run.good z))
          (fun past w => StartupRoster.Frame (H := H) visible project slot [i,j] rest past w (run.good z)))
    (distance : Metric.Distance s.kind.M) (g : PrivacyGuarantee)
    (mapped : (show s.kind.Meas Value from (congrArg PackedSpace.kind space) ▸ r.value).map distance = .ok g)
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val distance)
    (later : List (Option A) → Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    let eval (z : ValidInput s.domain) k := ((leaf k).property ▸ (leaf k).val.value : s.kind.Meas Value).eval z.val
    let owns z := r.BinaryStartupAt (child := child) (input z) (session z) (eval z i) (eval z j)
      list i j visible project slot (run.good z)
    let view z := run.startupView z [i,j] visible (fun ω xs cs => ∃ u, owns z ω xs cs u) later n
    g.Holds (view x) (view y) ∧ ∀ link (calls : run.WorldCalls link),
      let worldView z := run.worldStartupRaw calls z [i,j] visible (ffiMeasureInvoke r (input z))
        (session z) (binaryRosterResult list) (owns z) later n
      g.Holds (worldView x) (worldView y) := by
  let eval (z : ValidInput s.domain) k := ((leaf k).property ▸ (leaf k).val.value : s.kind.Meas Value).eval z.val
  let owns z := r.BinaryStartupAt (child := child) (input z) (session z) (eval z i) (eval z j)
    list i j visible project slot (run.good z)
  let cfg := concurrentProtocol child fixedRosterCharge [i,j]
  let model z := cfg.startupView z (rosterStartupRequests read 0 [i,j]) (rosterStartupVisible read [i,j]) later n
  have views z : run.startupView z [i,j] visible (fun ω xs cs => ∃ u, owns z ω xs cs u) later n = model z ∧
      ∀ link (calls : run.WorldCalls link),
        run.worldStartupRaw calls z [i,j] visible (ffiMeasureInvoke r (input z))
          (session z) (binaryRosterResult list) (owns z) later n = model z := by
    let obs ω (a : List (Option A) × List ((k : I) × (child k).State)) :=
      ∃ xs cs, (∃ u, owns z ω xs cs u) ∧ xs.map visible = a.1 ∧ cs.project project = a.2
    have obsEq : obs = (fun ω (a : List (Option A) × List ((k : I) × (child k).State)) =>
        ∃ xs u cs, owns z ω xs cs u ∧ xs.map visible = a.1 ∧ cs.project project = a.2) := by
      funext ω a
      exact propext ⟨fun ⟨xs,cs,⟨u,h⟩,eq,pr⟩ => ⟨xs,u,cs,h,eq,pr⟩,
        fun ⟨xs,u,cs,h,eq,pr⟩ => ⟨xs,cs,⟨u,h⟩,eq,pr⟩⟩
    obtain ⟨law,discrete⟩ := r.binaryStartup_rosterLaw s.kind i j leaf list made z.val (input z) child z read visible
      (sampler z) project slot (localLaw z) (normalized z) (session z) (decodedInput z) (run.good z) (source z)
    change (fun a : List (Option A) × List ((k : I) × (child k).State) =>
      Entropy.iid {ω | ∃ xs u cs, owns z ω xs cs u ∧ xs.map visible = a.1 ∧ cs.project project = a.2}) = _ at law
    change Entropy.DiscreteObservation (fun ω (a : List (Option A) × List ((k : I) × (child k).State)) =>
      ∃ xs u cs, owns z ω xs cs u ∧ xs.map visible = a.1 ∧ cs.project project = a.2) at discrete
    rw [← obsEq] at discrete
    have obsLaw : (fun a => Entropy.iid {ω | obs ω a}) = rosterStartupLaw child z read [i,j] := by
      rw [obsEq]
      exact law
    have ready ω xs cs u (h : owns z ω xs cs u) :
        cs.RosterReady xs ∧ StartupRoster.LiveRegistrySlots (run.good z) cs ∧ cs.atWorld u :=
      ⟨⟨h.2.1.aligned,h.2.2.2.1,u,h.2.2.1⟩,h.2.2.2.2,h.2.2.1⟩
    have eq := run.startupView_refines z [i,j] visible (fun ω xs cs => ∃ u, owns z ω xs cs u)
      (fun ω xs cs ⟨u,h⟩ => ⟨(ready ω xs cs u h).1,(ready ω xs cs u h).2.1⟩) read obsLaw later n
    exact ⟨eq,fun _ calls => (run.worldStartupRaw_eq calls z [i,j] visible _ (session z) _ (owns z)
      (fun _ _ _ _ h => binaryStartupAtInvoke_result h) ready later n discrete).trans eq⟩
  let cost k := (show s.kind.Meas Value from (leaf k).property ▸ (leaf k).val.value).map distance
  obtain ⟨a,b,ha,hb,ab⟩ := PackedMeasurement.binary_checkedMap s (leaf i).val (leaf j).val r (leaf i).property
    (leaf j).property list made space distance g mapped
  change cost i = .ok a at ha
  change cost j = .ok b at hb
  let costs k := match cost k with | .ok c => c | .error _ => a
  have mapEq : compositionGuarantee costs [i,j] = g := by
    change (costs i).product (costs j) = g
    simpa only [costs,ha,hb] using ab
  have bound : g.Holds (model x) (model y) := by
    rw [← mapEq]
    apply concurrent_composition_occurrences_startup_holds child x y costs i j [] _ read later n
    intro k hk
    have hk' : k ∈ [i,j] := hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    apply leaves k hk' distance _ x y _ close
    rcases hk with eq | eq
    · rw [eq]
      change cost i = .ok (costs i)
      simp only [costs,ha]
    · rw [eq]
      change cost j = .ok (costs j)
      simp only [costs,hb]
  refine ⟨?_,fun link calls => ?_⟩
  · dsimp only
    rw [(views x).1,(views y).1]
    exact bound
  · dsimp only
    rw [(views x).2 link calls,(views y).2 link calls]
    exact bound

/-- Full map privacy for either native binary encoding, including two
    allocations of the same measurement. Continuation starts at the actual
    return of that invocation; there is no shadow list invocation. -/
theorem PackedMeasurement.binaryRoster_nativePrivacy {I H Q A : Type} {Slot : I → Type}
    [DecidableEq I] [DecidableEq H] (s : PackedSpace)
    (leaf : I → {p : PackedMeasurement // p.input = s.kind}) (i j : I) (r : PackedMeasurement) (list : Bool)
    (made : (if list then PackedMeasurement.compose [(leaf i).val,(leaf j).val] else (leaf i).val.pair (leaf j).val) = .ok r)
    (space : r.inputSpace = s) (child : I → Protocol (ValidInput s.domain) Q A)
    (leaves : ∀ k ∈ [i,j], ∀ d g (x y : ValidInput s.domain),
      (show s.kind.Meas Value from (leaf k).property ▸ (leaf k).val.value).map d = .ok g →
      MetricSpace.close s.domain s.metric x.val y.val d → RosterLeafPrivacy (child k) x y g)
    (project : ∀ k, Slot k → (child k).State) (run : FlatRosterRuntime (H := H) child project)
    (read : I → Option Q) (visible : Value → Option A) (slot : ∀ k, Option A → (child k).State)
    (sampler : ValidInput s.domain → I → Compact.Sampler (Option A))
    (localLaw : ∀ z k, k ∈ [i,j] → rosterStartupLeaf child z read k = Law.push (sampler z k).law (fun b => (slot k b,b)))
    (normalized : ∀ z k, k ∈ [i,j] → (sampler z k).Normalized)
    (input : ValidInput s.domain → Value) (session : ValidInput s.domain → Entropy.Session)
    (decodedInput : ∀ z (eq : r.input = s.kind), r.inputSpace.readMember (input z) =
      .ok (show Domain.Carrier r.input.D from eq.symm ▸ z.val))
    (source : ∀ z, ∀ᵐ ω ∂Entropy.iid,
      Entropy.Opens ω ((session z).before ω) ((session z).handle ω) ((session z).after ω) ((session z).atOffset ω) ∧
      ∀ k ∈ [i,j], ∀ rest,
        (((leaf k).property ▸ (leaf k).val.value : s.kind.Meas Value).eval z.val).StartupStepBetween visible
          (sampler z k) ((session z).handle ω) ω ((session z).atOffset ω)
          (fun past w => StartupRoster.Frame (H := H) visible project slot [i,j] (k::rest) past w (run.good z))
          (fun past w => StartupRoster.Frame (H := H) visible project slot [i,j] rest past w (run.good z)))
    (d : Value) (raw : r.input.distance.denote) (decoded : d.readDistance r.input = .ok raw)
    (g : PrivacyGuarantee) (mapped : ffiMeasureMap r d = .ok (.mk .guarantee g))
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val
      (cast (congrArg (fun s : PackedSpace => Metric.Distance s.kind.M) space) (cast r.input.distance_eq.symm raw)))
    (later : List (Option A) → Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    let eval (z : ValidInput s.domain) k := ((leaf k).property ▸ (leaf k).val.value : s.kind.Meas Value).eval z.val
    let owns z := r.BinaryStartupAt (child := child) (input z) (session z) (eval z i) (eval z j)
      list i j visible project slot (run.good z)
    let view z := run.startupView z [i,j] visible (fun ω xs cs => ∃ u, owns z ω xs cs u) later n
    g.Holds (view x) (view y) ∧ ∀ link (calls : run.WorldCalls link),
      let worldView z := run.worldStartupRaw calls z [i,j] visible (ffiMeasureInvoke r (input z))
        (session z) (binaryRosterResult list) (owns z) later n
      g.Holds (worldView x) (worldView y) :=
  r.binaryRoster_checkedPrivacy s leaf i j list made space child leaves project run read visible slot
    sampler localLaw normalized input session decodedInput source _ g ((r.nativeMap_iff s space d raw decoded g).mp mapped)
    x y close later n

section PreprocessedBinaryRoster

local instance preprocessBinaryMetric (k : SpaceKey) : Metric k.M := k.metricInst

/-- A certified deterministic preprocessor can precede either binary encoding.
    The startup witness tracks the two original releases and the continuation
    runs from the actual return of the preprocessed measurement. -/
theorem Packed.thenMeasurement_worldBinaryRoster {I H Q A : Type} {Slot : I → Type}
    [DecidableEq I] [DecidableEq H] (p : Packed) (q r : PackedMeasurement)
    (cert : p.certified) (made : ffiThenMeasurement p q = .ok r) (builtin : q.input.Builtin)
    {child : I → Protocol (ValidInput q.inputSpace.domain) Q A}
    {project : ∀ k, Slot k → (child k).State} (run : FlatRosterRuntime (H := H) child project)
    {link : FlatRosterRuntime.WorldLink} (calls : run.WorldCalls link)
    (i j : I) (list : Bool) (eval : ValidInput q.inputSpace.domain → I → Release Value)
    (visible : Value → Option A) (slot : ∀ k, Option A → (child k).State)
    (input : ValidInput q.inputSpace.domain → Value) (session : ValidInput q.inputSpace.domain → Entropy.Session)
    (read : ∀ z, q.inputSpace.readMember (input z) = .ok z.val)
    (later : List (Option A) → Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    let observe z invoke := run.worldStartupRaw calls z [i,j] visible invoke (session z) (binaryRosterResult list)
      (binaryStartupAtInvoke invoke (session z) (eval z i) (eval z j) list i j visible project slot (run.good z)) later n
    (∀ d g (x y : ValidInput q.inputSpace.domain), q.value.map d = .ok g →
      @MetricSpace.close q.input.D q.input.M q.input.domainInst q.input.metricInst q.input.spaceInst
        q.value.inputDomain q.value.inputMetric x.val y.val d →
      g.Holds (observe x (ffiMeasureInvoke q (input x))) (observe y (ffiMeasureInvoke q (input y)))) →
    ∃ (f : ValidInput p.inputSpace.domain → ValidInput q.inputSpace.domain) (space : r.inputSpace = p.inputSpace),
      ∀ (d : Value) (raw : r.input.distance.denote) (g : PrivacyGuarantee)
        (x y : ValidInput p.inputSpace.domain) (v w : Value),
      d.readDistance r.input = .ok raw → ffiMeasureMap r d = .ok (.mk .guarantee g) →
      @MetricSpace.close p.input.D p.input.M p.input.domainInst p.input.metricInst p.input.spaceInst
        p.value.inputDomain p.value.inputMetric x.val y.val
        (cast (congrArg (fun s : PackedSpace => Metric.Distance s.kind.M) space) (cast r.input.distance_eq.symm raw)) →
      p.inputSpace.readMember v = .ok x.val → p.inputSpace.readMember w = .ok y.val →
      g.Holds (observe (f x) (ffiMeasureInvoke r v)) (observe (f y) (ffiMeasureInvoke r w)) := by
  dsimp only
  exact p.thenMeasurement_nativeObservation q r cert made builtin
    (fun z invoke => run.worldStartupRaw calls z [i,j] visible invoke (session z) (binaryRosterResult list)
      (binaryStartupAtInvoke invoke (session z) (eval z i) (eval z j) list i j visible project slot (run.good z)) later n)
    input read

end PreprocessedBinaryRoster

end OpenDP.Dynamic
