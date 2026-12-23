module

public import OpenDP.Dynamic.RegistryModes

@[expose] public section

open MeasureTheory

namespace OpenDP.Dynamic

set_option warningAsError true

local instance executionDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance executionMetric (k : SpaceKey) : Metric k.M := k.metricInst

/-- The raw observation retains the parent generation and ledger and every
    heterogeneous child binding. A projection can erase the ownership
    metadata only after a joint observation has been obtained. -/
abbrev RegistrySnapshot (o : PackedOdometer) (R H : Type) (Slot : I → Type) :=
  BudgetSlot (R × List o.ChildMap) × LiveRegistry H Slot

def RegistrySnapshot.project {o : PackedOdometer} {R H : Type} {Slot S : I → Type}
    (f : ∀ i, Slot i → S i) (s : RegistrySnapshot o R H Slot) : R × List ((i : I) × S i) :=
  (s.1.budget.1,s.2.project f)

/-- A boundary experiment retains its raw state-and-answer law. Its
    support has concrete postcondition witnesses; normalization follows
    from the projected verified kernel and is not assumed separately. -/
structure RegistryObservation (project : N → S) (target : Law (S × A)) (returned : N → A → Prop) where
  law : Law (N × A)
  refines : law.push (fun (s,a) => (project s,a)) = target
  support : ∀ s a, law (s,a) ≠ 0 → returned s a

theorem RegistryObservation.probability {project : N → S} {target : Law (S × A)} {returned : N → A → Prop}
    (obs : RegistryObservation project target returned) (h : target.IsProbability) : obs.law.IsProbability := by
  have eq := obs.law.push_expectation (fun (s,a) => (project s,a)) (fun _ => 1)
  rw [obs.refines] at eq
  simpa only [Law.IsProbability,mul_one] using eq.symm.trans (show (∑' y,target y * 1) = 1 by
    simpa only [Law.IsProbability,mul_one] using h)

/-- Use a concrete outcome witness to establish a next-boundary invariant.
    This does not change the observed law or recondition on the invariant. -/
def RegistryObservation.weaken {project : N → S} {target : Law (S × A)}
    {returned next : N → A → Prop} (obs : RegistryObservation project target returned)
    (follow : ∀ s a, returned s a → next s a) : RegistryObservation project target next :=
  ⟨obs.law,obs.refines,fun s a nz => follow s a (obs.support s a nz)⟩

/-- A raw observation with a deterministic concrete successor. This is
    used for starts and for a client-side refusal to route a missing name. -/
noncomputable def RegistryObservation.deterministic (project : N → S) (target : Law (S × A))
    (returned : N → A → Prop) (t : N) (a : A)
    (kernel : target = Law.dirac (project t,a)) (post : returned t a) : RegistryObservation project target returned where
  law := Law.dirac (t,a)
  refines := (Law.dirac_push _ _).trans kernel.symm
  support s b h := by
    classical
    have same : (s,b) = (t,a) := by
      by_contra hn
      exact h (by simp [Law.dirac,hn])
    cases same
    exact post

/-- Recover a concrete source atom from a nonzero pushed observation. -/
theorem RegistryObservation.witness_of_push {p : Law A} {f : A → B} {b : B} (h : p.push f b ≠ 0) :
    ∃ a, f a = b ∧ p a ≠ 0 := by
  classical
  by_contra hn
  apply h
  unfold Law.push
  rw [tsum_eq_zero_iff]
  intro a
  by_cases ha : f a = b
  · have hz : p a = 0 := by
      by_contra hp
      exact hn ⟨a,ha,hp⟩
    simp [ha,hz]
  · simp [ha]

/-- An actual selected child submission, retaining the post-call parent
    and every physical child binding in the raw state. Its supported
    atoms have witnesses in the actual submission's return world. -/
noncomputable def RegistrySnapshot.observeQuery {I H R Q : Type} {o : PackedOdometer}
    {d : Metric.Distance o.input.kind.M} (modes : I → BudgetChildMode)
    (catalogue : Q → SerialRequest o (· d)) (charge : R → I → Option R) (initial : R)
    (x : ValidInput o.input.domain) (s : RegistrySnapshot o R H (fun j => (modes j).Slot))
    (parent : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (mutex : SerialMutex parent)
    (i : I) (k : Nat) (t : (modes i).Slot) (q : Q)
    (run : (modes i).Call H x t (catalogue q)) (entry : s.2[k]? = some ⟨i,⟨t,some run.binding⟩⟩)
    (frame : ∀ᵐ ω ∂Entropy.iid, ∀ a u,
      run.binding.queryable.submit (catalogue q).packed (run.before ω) = submissionResponse a u →
      (s.2.forget k).atWorld u ∧ mutex.atState s.1 u) :
    let p := concurrentProtocol (fun j => (modes j).protocol catalogue) charge initial
    let project : RegistrySnapshot o R H (fun j => (modes j).Slot) → p.State :=
      RegistrySnapshot.project (fun j => (modes j).project)
    RegistryObservation project (p.step x (project s) (.inr (k,q))) (fun out a =>
      ∃ v reply ω u, out.2 = s.2.set k (Sigma.mk i ⟨v,some run.binding⟩) ∧
        a = some (.inr reply) ∧ out.1 = s.1 ∧ out.2.atWorld u ∧ mutex.atState out.1 u ∧
        run.binding.queryable.submit (catalogue q).packed (run.before ω) = submissionResponse reply u) := by
  dsimp only
  let raw := observedSubmissionStepLaw
    (fun (v : (modes i).Slot) u => LiveRegistry.atWorld (s.2.set k (Sigma.mk i ⟨v,some run.binding⟩)) u ∧ mutex.atState s.1 u)
    (run.binding.queryable.submit (catalogue q).packed) run.before
  let record : (modes i).Slot × Option Value → RegistrySnapshot o R H (fun j => (modes j).Slot) × ConcurrentAnswer (Option Value) :=
    fun (v,a) => ((s.1,s.2.set k (Sigma.mk i ⟨v,some run.binding⟩)),some (.inr a))
  refine ⟨raw.push record,?_,?_⟩
  · rw [Law.push_comp]
    exact run.routed modes catalogue s.2 i k t q x entry charge initial s.1.budget.1 (mutex.atState s.1) frame
  · intro out a hn
    obtain ⟨⟨v,reply⟩,same,nonzero⟩ := RegistryObservation.witness_of_push hn
    change record (v,reply) = (out,a) at same
    cases same
    have existsWorld : ∃ ω u, (LiveRegistry.atWorld (s.2.set k (Sigma.mk i ⟨v,some run.binding⟩)) u ∧ mutex.atState s.1 u) ∧
        run.binding.queryable.submit (catalogue q).packed (run.before ω) = submissionResponse reply u := by
      by_contra hn
      apply nonzero
      change Entropy.iid {ω | ∃ u, _ ∧ _} = 0
      have empty : {ω | ∃ u, (LiveRegistry.atWorld (s.2.set k (Sigma.mk i ⟨v,some run.binding⟩)) u ∧ mutex.atState s.1 u) ∧
          run.binding.queryable.submit (catalogue q).packed (run.before ω) = submissionResponse reply u} = ∅ := by
        ext ω
        constructor
        · rintro ⟨u,he⟩
          exact (hn ⟨ω,u,he⟩).elim
        · simp
      rw [empty,measure_empty]
    obtain ⟨ω,u,⟨live,hparent⟩,call⟩ := existsWorld
    exact ⟨v,reply,ω,u,rfl,rfl,rfl,live,hparent,call⟩

/-- Primitive and ownership conditions for a single concrete start
    experiment. These fields say nothing about the outcome of submission. -/
structure RegistrySnapshot.StartPlan {I H R C : Type} [DecidableEq H] {Slot : I → Type} {o : PackedOdometer}
    (s : RegistrySnapshot o R H Slot) (i : I) (q : SerialChildRequest o (Slot i))
    (charge : R → C → Option R) (cost : C)
    (parent : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (mutex : SerialMutex parent) where
  before : Void IO.RealWorld
  idle : s.1.busy = false
  valid : DistinctLiveHandles s.2.names
  owns : mutex.atState s.1 before
  live : s.2.atWorld before
  alloc : ChildAllocation _ H s.2.names q.initial
  frame : RegistryStartFrame parent q.initial s.2.atWorld
  childFrame : ∀ v t cell, Std.Mutex.new q.initial v = .mk cell t → (alloc.mutex cell).frames parent
  opens : ∀ w : Void IO.RealWorld, ∃ h v, Entropy.openSource w = .ok h v
  parentFrame : ∀ next w v t h cell, charge s.1.budget.1 cost = some next →
    mutex.atState ⟨s.1.generation+1,true,(next,q.publicMap::s.1.budget.2)⟩ w →
    Entropy.openSource w = .ok h v → Std.Mutex.new q.initial v = .mk cell t →
    mutex.atState ⟨s.1.generation+1,true,(next,q.publicMap::s.1.budget.2)⟩ t

/-- The next registry boundary of a concrete start is witnessed by the
    actual exported result and simultaneous return-world observations. -/
def RegistrySnapshot.StartPlan.Returned {I H R C : Type} [DecidableEq H] {Slot : I → Type} {o : PackedOdometer}
    {s : RegistrySnapshot o R H Slot} {i : I} {q : SerialChildRequest o (Slot i)}
    {charge : R → C → Option R} {cost : C}
    {parent : Std.Mutex (BudgetSlot (R × List o.ChildMap))} {mutex : SerialMutex parent}
    (plan : s.StartPlan i q charge cost parent mutex) (x : ValidInput o.input.domain)
    (prepare : o.ChildMap → Except Error C) (out : RegistrySnapshot o R H Slot) (a : ConcurrentAnswer A) : Prop :=
  let call := ffiQueryableEval (.queryable (o.bindState x.val x.property prepare charge parent)) q.packed plan.before
  (charge s.1.budget.1 cost = none ∧ a = none ∧ out = s ∧
    ∃ u, call = .error Error.failedFunction.code u ∧ mutex.atState s.1 u ∧ s.2.atWorld u) ∨
  ∃ cell u next,
    let b : LiveBinding H (Slot i) := ⟨plan.alloc.name cell,q.bind x cell,cell,plan.alloc.mutex cell⟩
    charge s.1.budget.1 cost = some next ∧ a = some (.inl s.2.length) ∧
    out.1 = ⟨s.1.generation+1,false,(next,q.publicMap::s.1.budget.2)⟩ ∧
    out.2 = s.2 ++ [⟨i,⟨q.initial,some b⟩⟩] ∧ call = .ok (.queryable b.queryable) u ∧
    mutex.atState out.1 u ∧ out.2.atWorld u ∧ DistinctLiveHandles out.2.names ∧
    resolveLogicalHandle out.2.names b.name = some s.2.length

/-- Observe an exported registration attempt from its actual checked call
    boundary. `before` need not carry a private entropy experiment: on
    admission the initializer opens the source but reads no bytes. The
    concrete Dirac atom retains the actual fresh binding, not a fabricated
    representative of the logical index. -/
noncomputable def RegistrySnapshot.observeStart {I H R C Q : Type} [DecidableEq H] {o : PackedOdometer}
    {d : Metric.Distance o.input.kind.M} (modes : I → BudgetChildMode)
    (catalogue : Q → SerialRequest o (· d)) (prepare : o.ChildMap → Except Error C)
    (charge : R → C → Option R) (cost : I → C) (initial : R)
    (x : ValidInput o.input.domain) (s : RegistrySnapshot o R H (fun j => (modes j).Slot))
    (parent : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (mutex : SerialMutex parent)
    (i : I) (q : SerialChildRequest o (modes i).Slot)
    (initialized : q.initial = BudgetSlot.initial (modes i).initial)
    (prepared : prepare q.publicMap = .ok (cost i))
    (plan : s.StartPlan i q charge (cost i) parent mutex) :
    let p := concurrentProtocol (fun j => (modes j).protocol catalogue) (fun b j => charge b (cost j)) initial
    let project : RegistrySnapshot o R H (fun j => (modes j).Slot) → p.State :=
      RegistrySnapshot.project (fun j => (modes j).project)
    RegistryObservation project (p.step x (project s) (.inl i)) (plan.Returned x prepare) := by
  classical
  let proj := RegistrySnapshot.project (o := o) (R := R) (H := H) (fun j => (modes j).project)
  have step := o.ffi_start_step x (fun j => (modes j).protocol catalogue) (fun j => (modes j).project)
    prepare charge cost initial parent mutex s.1 plan.idle s.2 plan.valid i q prepared
    ((modes i).init_eq catalogue x q initialized) plan.before plan.owns plan.live plan.alloc
    plan.frame plan.childFrame plan.opens plan.parentFrame
  dsimp only [RegistrySnapshot.StartPlan.Returned] at step ⊢
  cases h : charge s.1.budget.1 (cost i) with
  | none =>
    rw [h] at step
    choose u hu hm hl hk using step
    exact RegistryObservation.deterministic proj _ _ s none hk (Or.inl ⟨h,rfl,rfl,u,hu,hm,hl⟩)
  | some next =>
    rw [h] at step
    let cell := Classical.choose step
    let u := Classical.choose (Classical.choose_spec step)
    have facts := Classical.choose_spec (Classical.choose_spec step)
    let b : LiveBinding H (modes i).Slot := ⟨plan.alloc.name cell,q.bind x cell,cell,plan.alloc.mutex cell⟩
    let out : RegistrySnapshot o R H (fun j => (modes j).Slot) :=
      (⟨s.1.generation+1,false,(next,q.publicMap::s.1.budget.2)⟩,s.2 ++ [⟨i,⟨q.initial,some b⟩⟩])
    exact RegistryObservation.deterministic proj _ _ out (some (.inl s.2.length)) facts.2.2.2.2.2
      (Or.inr ⟨cell,u,next,h,rfl,rfl,rfl,facts.1,facts.2.1,facts.2.2.1,facts.2.2.2.1,facts.2.2.2.2.1⟩)

/-- An out-of-range logical index can be denied by the client without an
    FFI call. This theorem is not about passing a stale pointer to Lean. -/
noncomputable def RegistrySnapshot.observeMissing {I H R Q : Type} {o : PackedOdometer}
    {d : Metric.Distance o.input.kind.M} (modes : I → BudgetChildMode)
    (catalogue : Q → SerialRequest o (· d)) (charge : R → I → Option R) (initial : R)
    (x : ValidInput o.input.domain) (s : RegistrySnapshot o R H (fun j => (modes j).Slot))
    (k : Nat) (q : Q) (missing : s.2[k]? = none) :
    let p := concurrentProtocol (fun j => (modes j).protocol catalogue) charge initial
    let project : RegistrySnapshot o R H (fun j => (modes j).Slot) → p.State :=
      RegistrySnapshot.project (fun j => (modes j).project)
    RegistryObservation project (p.step x (project s) (.inr (k,q))) (fun out a => out = s ∧ a = none) := by
  dsimp only
  apply RegistryObservation.deterministic _ _ _ s none _ ⟨rfl,rfl⟩
  simp only [RegistrySnapshot.project, concurrentProtocol, concurrentStep, LiveRegistry.project,
    List.getElem?_map,missing,Option.map_none]

/-- A live query must supply the plan for the existing binding and a
    conditional experiment that frames the entire rest of the registry. -/
structure RegistrySnapshot.QueryPlan {I H R : Type} {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (modes : I → BudgetChildMode) (s : RegistrySnapshot o R H (fun j => (modes j).Slot))
    (parent : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (mutex : SerialMutex parent)
    (x : ValidInput o.input.domain) (k : Nat) (q : SerialRequest o (· d)) where
  mode : I
  slot : (modes mode).Slot
  run : (modes mode).Call H x slot q
  hit : s.2[k]? = some ⟨mode,⟨slot,some run.binding⟩⟩
  valid : DistinctLiveHandles s.2.names
  frame : ∀ᵐ ω ∂Entropy.iid, ∀ a u, run.binding.queryable.submit q.packed (run.before ω) = submissionResponse a u →
    (s.2.forget k).atWorld u ∧ mutex.atState s.1 u

def RegistrySnapshot.QueryPlan.Returned {I H R : Type} {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {modes : I → BudgetChildMode} {s : RegistrySnapshot o R H (fun j => (modes j).Slot)}
    {parent : Std.Mutex (BudgetSlot (R × List o.ChildMap))} {mutex : SerialMutex parent}
    {x : ValidInput o.input.domain} {k : Nat} {q : SerialRequest o (· d)}
    (plan : s.QueryPlan modes parent mutex x k q) (out : RegistrySnapshot o R H (fun j => (modes j).Slot))
    (a : ConcurrentAnswer (Option Value)) : Prop :=
  ∃ v reply ω u, out.2 = s.2.set k (Sigma.mk plan.mode ⟨v,some plan.run.binding⟩) ∧
    a = some (.inr reply) ∧ out.1 = s.1 ∧ out.2.atWorld u ∧ mutex.atState out.1 u ∧
    plan.run.binding.queryable.submit q.packed (plan.run.before ω) = submissionResponse reply u

/-- Resolve the live allocation named by the plan to its actual exported
    call. The subsequent experiment observes the same bound submission. -/
theorem RegistrySnapshot.QueryPlan.route {I H R : Type} [DecidableEq H] {o : PackedOdometer}
    {d : Metric.Distance o.input.kind.M} {modes : I → BudgetChildMode}
    {s : RegistrySnapshot o R H (fun j => (modes j).Slot)}
    {parent : Std.Mutex (BudgetSlot (R × List o.ChildMap))} {mutex : SerialMutex parent}
    {x : ValidInput o.input.domain} {k : Nat} {q : SerialRequest o (· d)}
    (plan : s.QueryPlan modes parent mutex x k q) :
    ((resolveLogicalHandle s.2.names plan.run.binding.name).bind (fun j => s.2[j]?.bind fun e =>
      e.2.binding.map (fun live => ffiQueryableEval (.queryable live.queryable) q.packed))) =
    some (ffiQueryableEval (.queryable plan.run.binding.queryable) q.packed) :=
  s.2.route plan.valid _ k plan.mode plan.slot plan.run.binding plan.hit rfl q.packed

/-- Conditional experiments for one native registry execution. `ready`
    is indexed by the complete prior request/reply history and the raw
    boundary observation, not merely by the abstract projected budget.
    Each experiment must hand its actual supported successor to the next
    boundary. The runtime supplies this compatibility and the fresh
    conditional sessions; it need not supply a transcript probability. -/
structure RegistryExecution (p : Protocol X Q A) (project : N → p.State) where
  seed : X → N
  init_eq : ∀ x, p.init x = Law.dirac (project (seed x))
  ready : X → History Q A → N → Prop
  init_ready : ∀ x, ready x [] (seed x)
  call : ∀ x h s q, ready x h s → RegistryObservation project (p.step x (project s) q)
    (fun t a => ready x ((q,a)::h) t)

/-- Only proof-level observations are iterated. The fallback makes the
    law total on unreachable states; no native behavior is prescribed
    there. Every reachable boundary uses the supplied actual experiment. -/
noncomputable def RegistryExecution.protocol {p : Protocol X Q A} {project : N → p.State}
    (run : RegistryExecution p project) (unreachableReply : A) : Protocol X Q A where
  State := History Q A × N
  init x := Law.dirac ([],run.seed x)
  step x s q := by
    classical
    exact if h : run.ready x s.1 s.2 then
      (run.call x s.1 s.2 q h).law.push (fun (t,a) => (((q,a)::s.1,t),a))
    else Law.dirac (s,unreachableReply)
  init_probability _ := Law.dirac_probability _
  step_probability x s q := by
    classical
    dsimp only
    split
    · exact Law.push_probability _ ((run.call _ _ _ _ _).probability (p.step_probability _ _ _)) _
    · exact Law.dirac_probability _

/-- Local registry observations lift to every finite adaptive analyst
    without freezing the roster or choosing per-analyst entropy laws.
    The proof uses the existing invariant-aware protocol refinement. -/
theorem RegistryExecution.view_eq {p : Protocol X Q A} {project : N → p.State}
    (run : RegistryExecution p project) (unreachableReply : A) (x : X) (analyst : Analyst Q A) (n : Nat) :
    (run.protocol unreachableReply).view x analyst n = p.view x analyst n := by
  classical
  apply Protocol.view_refinement_on (run.protocol unreachableReply) p (fun s => project s.2)
    (fun s => run.ready x s.1 s.2) x x
  · change (Law.dirac (([] : History Q A),run.seed x)).push (fun s : History Q A × N => project s.2) = p.init x
    exact (Law.dirac_push _ _).trans (run.init_eq x).symm
  · intro s hs
    change History Q A × N at s
    change Law.dirac ([],run.seed x) s ≠ 0 at hs
    have eq : s = ([],run.seed x) := by
      by_contra hn
      exact hs (by simp [Law.dirac,hn])
    rw [eq]
    exact run.init_ready x
  · intro s q h
    change History Q A × N at s
    change run.ready x s.1 s.2 at h
    change (dite (run.ready x s.1 s.2) _ _ : Law ((History Q A × N) × A)).push
      (fun v : (History Q A × N) × A => (project v.1.2,v.2)) = _
    rw [dite_eq_left h,Law.push_comp]
    exact (run.call x s.1 s.2 q h).refines
  · intro s q t a h nonzero
    change History Q A × N at s t
    change run.ready x s.1 s.2 at h
    change (dite (run.ready x s.1 s.2) _ _ : Law ((History Q A × N) × A)) (t,a) ≠ 0 at nonzero
    rw [dite_eq_left h] at nonzero
    obtain ⟨⟨u,b⟩,same,nz⟩ := RegistryObservation.witness_of_push nonzero
    change (((q,b)::s.1,u),b) = (t,a) at same
    cases same
    exact (run.call x s.1 s.2 q h).support _ _ nz

/-- The same good protocol is preserved for all analysts and horizons.
    An uncapped root or a mode lacking a verified strong witness does
    not acquire one from this transport theorem. -/
theorem RegistryExecution.strongMixture.{uq} {X A : Type} {Q : Type uq} {N : Type uq}
    {delta : Rat} {core : Law (History Q A) → Law (History Q A) → Prop}
    {p : Protocol.{uq, uq} X Q A} {project : N → p.State}
    (run : RegistryExecution p project) (unreachableReply : A) (x y : X)
    (h : p.StrongMixture x y delta core) : (run.protocol unreachableReply).StrongMixture x y delta core := by
  obtain ⟨hn,hp,good,law⟩ := h
  refine ⟨hn,hp,good,fun analyst n => ?_⟩
  rw [run.view_eq unreachableReply x analyst n,run.view_eq unreachableReply y analyst n]
  exact law analyst n

end OpenDP.Dynamic
