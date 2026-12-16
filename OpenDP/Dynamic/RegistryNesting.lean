module

public import OpenDP.Dynamic.RegistryExecution

@[expose] public section

namespace OpenDP.Dynamic

set_option warningAsError true

local instance nestingDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance nestingMetric (k : SpaceKey) : Metric k.M := k.metricInst

/-- Frame ancestors and siblings through the descendant's actual snapshot,
    charge, source opening, allocation, and finalizer. The new cell's own
    finalizer frame is still a separate allocation obligation. -/
def RegistrySnapshot.StartPlan.withFrame {I H R C : Type} [DecidableEq H] {Slot : I → Type} {o : PackedOdometer}
    {s : RegistrySnapshot o R H Slot} {i : I} {q : SerialChildRequest o (Slot i)}
    {charge : R → C → Option R} {cost : C}
    {parent : Std.Mutex (BudgetSlot (R × List o.ChildMap))} {mutex : SerialMutex parent}
    (plan : s.StartPlan i q charge cost parent mutex) (ambient : Void IO.RealWorld → Prop)
    (frame : RegistryStartFrame parent q.initial ambient) (entry : ambient plan.before) :
    s.StartPlan i q charge cost parent (mutex.withFrame ambient frame.read frame.write) where
  before := plan.before
  idle := plan.idle
  valid := plan.valid
  owns := ⟨plan.owns,entry⟩
  live := plan.live
  alloc := plan.alloc
  frame := plan.frame
  childFrame := plan.childFrame
  opens := plan.opens
  parentFrame next w v t h cell admitted hs opened allocated :=
    ⟨plan.parentFrame next w v t h cell admitted hs.1 opened allocated, frame.allocate w v t h cell hs.2 opened allocated⟩

/-- A checked start has a concrete successor, before choosing any
    projection of the registry. No law over physical names is assumed. -/
theorem RegistrySnapshot.StartPlan.exists_returned {I H R C A : Type} [DecidableEq H] {Slot : I → Type}
    {o : PackedOdometer} {s : RegistrySnapshot o R H Slot} {i : I} {q : SerialChildRequest o (Slot i)}
    {charge : R → C → Option R} {cost : C}
    {parent : Std.Mutex (BudgetSlot (R × List o.ChildMap))} {mutex : SerialMutex parent}
    (plan : s.StartPlan i q charge cost parent mutex) (x : ValidInput o.input.domain)
    (prepare : o.ChildMap → Except Error C) (prepared : prepare q.publicMap = .ok cost) :
    ∃ (t : RegistrySnapshot o R H Slot) (a : ConcurrentAnswer A), plan.Returned x prepare t a := by
  cases h : charge s.1.budget.1 cost with
  | none =>
    obtain ⟨u,hcall,hu,hu'⟩ := o.ffi_deny_registered x prepare charge parent mutex s.1 plan.idle s.2 i q cost
      prepared h plan.before plan.owns plan.live plan.frame.read plan.frame.write
    exact ⟨s,none,Or.inl ⟨h,rfl,rfl,u,hcall,hu,hu'⟩⟩
  | some next =>
    obtain ⟨cell,u,hcall,hu,hu',hd,hn⟩ := o.ffi_start_registered x prepare charge parent mutex s.1 plan.idle
      s.2 plan.valid i q cost next prepared h plan.before plan.owns plan.live plan.alloc plan.frame plan.childFrame
      plan.opens (fun w v t h' cell => plan.parentFrame next w v t h' cell h)
    let b : LiveBinding H (Slot i) := ⟨plan.alloc.name cell,q.bind x cell,cell,plan.alloc.mutex cell⟩
    exact ⟨(⟨s.1.generation+1,false,(next,q.publicMap::s.1.budget.2)⟩, s.2 ++ [⟨i,⟨q.initial,some b⟩⟩]),
      some (.inl s.2.length), Or.inr ⟨cell,u,next,h,rfl,rfl,rfl,hcall,hu,hu',hd,hn⟩⟩

/-- A node pairs an actual handle and its local accounting slot with a
    separate descendant observation. There is no mutex over the ghost
    subtree; all observations refer to the same native world. -/
structure RegistryNode (H Root Below : Type) where
  binding : LiveBinding H Root
  state : Root × Below
  tokens : Nat := 1

abbrev RegistryLevel (H : Type) (Root Below : I → Type) := List ((i : I) × RegistryNode H (Root i) (Below i))

variable {I H : Type} {Root Below : I → Type}

def RegistryLevel.spine (cs : RegistryLevel H Root Below) : LiveRegistry H Root :=
  cs.map fun e => ⟨e.1,⟨e.2.state.1,some e.2.binding⟩⟩

def RegistryLevel.belowAt (cs : RegistryLevel H Root Below)
    (atBelow : ∀ i, Below i → Void IO.RealWorld → Prop) (w : Void IO.RealWorld) : Prop :=
  ∀ e ∈ cs, atBelow e.1 e.2.state.2 w

def RegistryLevel.atWorld (cs : RegistryLevel H Root Below)
    (atBelow : ∀ i, Below i → Void IO.RealWorld → Prop) (w : Void IO.RealWorld) : Prop :=
  cs.spine.atWorld w ∧ cs.belowAt atBelow w

def RegistryLevel.project {S : I → Type} (cs : RegistryLevel H Root Below)
    (f : ∀ i, Root i × Below i → S i) : List ((i : I) × S i) :=
  cs.map fun e => ⟨e.1,f e.1 e.2.state⟩

theorem RegistryLevel.atWorld_append (cs : RegistryLevel H Root Below)
    (atBelow : ∀ i, Below i → Void IO.RealWorld → Prop) (i : I) (node : RegistryNode H (Root i) (Below i))
    (w : Void IO.RealWorld) (roots : (cs.spine ++ [⟨i,⟨node.state.1,some node.binding⟩⟩] : LiveRegistry H Root).atWorld w)
    (prior : cs.belowAt atBelow w) (fresh : atBelow i node.state.2 w) :
    RegistryLevel.atWorld (cs ++ [⟨i,node⟩]) atBelow w := by
  refine ⟨?_,?_⟩
  · simpa only [RegistryLevel.spine,List.map_append,List.map_cons,List.map_nil] using roots
  · intro e he
    rcases List.mem_append.mp he with old | new
    · exact prior e old
    · obtain rfl := List.mem_singleton.mp new
      exact fresh

/-- Frame untouched outer nodes by index, not by comparing alias names
    or assuming a mutex over the complete subtree. -/
def RegistryLevel.othersAt (cs : RegistryLevel H Root Below)
    (atBelow : ∀ i, Below i → Void IO.RealWorld → Prop) (k : Nat) (w : Void IO.RealWorld) : Prop :=
  ∀ j, j ≠ k → ∀ e, cs[j]? = some e →
    e.2.binding.mutex.atState e.2.state.1 w ∧ atBelow e.1 e.2.state.2 w

theorem RegistryLevel.set_atWorld (cs : RegistryLevel H Root Below)
    (atBelow : ∀ i, Below i → Void IO.RealWorld → Prop) (k : Nat) (i : I)
    (node : RegistryNode H (Root i) (Below i)) (w : Void IO.RealWorld)
    (frame : cs.othersAt atBelow k w) (localRoot : node.binding.mutex.atState node.state.1 w)
    (localBelow : atBelow i node.state.2 w) : RegistryLevel.atWorld (cs.set k ⟨i,node⟩) atBelow w := by
  have both (e : (i : I) × RegistryNode H (Root i) (Below i)) (he : e ∈ cs.set k ⟨i,node⟩) :
      e.2.binding.mutex.atState e.2.state.1 w ∧ atBelow e.1 e.2.state.2 w := by
    obtain ⟨j,hj⟩ := List.getElem?_of_mem he
    by_cases eq : k = j
    · subst j
      rw [List.getElem?_set_self'] at hj
      cases hs : cs[k]? with
      | none => simp [hs] at hj
      | some e' =>
        have same : (⟨i,node⟩ : (i : I) × RegistryNode H (Root i) (Below i)) = e := by simpa [hs,Function.const] using hj
        cases same
        exact ⟨localRoot,localBelow⟩
    · exact frame j (Ne.symm eq) e (by rwa [List.getElem?_set_ne eq] at hj)
  refine ⟨?_,fun e he => (both e he).2⟩
  intro e mem b hb
  obtain ⟨old,ho,rfl⟩ := List.mem_map.mp mem
  cases hb
  exact (both old ho).1

theorem RegistryLevel.atWorld_route (cs : RegistryLevel H Root Below)
    (atBelow : ∀ i, Below i → Void IO.RealWorld → Prop) (k : Nat) (i : I)
    (node : RegistryNode H (Root i) (Below i)) (hit : cs[k]? = some ⟨i,node⟩) (w : Void IO.RealWorld) :
    cs.atWorld atBelow w ↔
      node.binding.mutex.atState node.state.1 w ∧ atBelow i node.state.2 w ∧ cs.othersAt atBelow k w := by
  constructor
  · intro live
    have observe (e : (i : I) × RegistryNode H (Root i) (Below i)) (mem : e ∈ cs) :
        e.2.binding.mutex.atState e.2.state.1 w ∧ atBelow e.1 e.2.state.2 w := by
      refine ⟨live.1 ⟨e.1,⟨e.2.state.1,some e.2.binding⟩⟩ ?_ e.2.binding rfl,live.2 e mem⟩
      exact List.mem_map.mpr ⟨e,mem,rfl⟩
    have selected := observe ⟨i,node⟩ (List.mem_of_getElem? hit)
    exact ⟨selected.1,selected.2,fun j _ e atIndex => observe e (List.mem_of_getElem? atIndex)⟩
  · rintro ⟨root,below,others⟩
    obtain ⟨bounded,eq⟩ := List.getElem?_eq_some_iff.mp hit
    have same : cs.set k ⟨i,node⟩ = cs := by
      rw [← eq]
      exact List.set_getElem_self bounded
    rw [← same]
    exact cs.set_atWorld atBelow k i node w others root below

theorem RegistryLevel.names_set_state (cs : RegistryLevel H Root Below) (k : Nat) (i : I)
    (node : RegistryNode H (Root i) (Below i)) (hit : cs[k]? = some ⟨i,node⟩) (t : Root i × Below i) :
    (RegistryLevel.spine (cs.set k ⟨i,{node with state := t}⟩)).names = cs.spine.names := by
  apply List.ext_getElem?
  intro j
  by_cases h : k = j
  · subst j
    simp [LiveRegistry.names,RegistryLevel.spine,List.getElem?_map,List.getElem?_set_self',hit,Function.const]
  · simp [LiveRegistry.names,RegistryLevel.spine,List.getElem?_map,List.getElem?_set_ne h]

/-- Lift a concrete child observation (including a child start) through
    the shared outer dispatcher. Only the selected node's snapshot is
    replaced, with its existing native handle kept verbatim. -/
noncomputable def RegistryLevel.observeRouted {X Q A R T : Type} (cs : RegistryLevel H Root Below)
    (child : I → Protocol X Q A) (project : ∀ i, Root i × Below i → (child i).State)
    (charge : R → I → Option R) (initial : R) (erase : T → R) (r : T) (x : X) (k : Nat) (i : I)
    (node : RegistryNode H (Root i) (Below i)) (hit : cs[k]? = some ⟨i,node⟩) (q : Q)
    {Returned : (Root i × Below i) → A → Prop}
    (obs : RegistryObservation (project i) ((child i).step x (project i node.state) q) Returned) :
    RegistryObservation (fun (s : T × RegistryLevel H Root Below) => (erase s.1,s.2.project project))
      ((concurrentProtocol child charge initial).step x (erase r,cs.project project) (.inr (k,q)))
      (fun s a => ∃ t reply, a = some (.inr reply) ∧ s = (r,cs.set k ⟨i,{node with state := t}⟩) ∧ Returned t reply) := by
  let record : (Root i × Below i) × A → (T × RegistryLevel H Root Below) × ConcurrentAnswer A :=
    fun (t,a) => ((r,cs.set k ⟨i,{node with state := t}⟩),some (.inr a))
  refine ⟨obs.law.push record,?_,?_⟩
  · have found : (cs.project project)[k]? = some ⟨i,project i node.state⟩ := by
      simp [RegistryLevel.project,List.getElem?_map,hit]
    simp only [concurrentProtocol,concurrentStep,found,← obs.refines,Law.push_comp]
    simp only [record,RegistryLevel.project,Function.comp_def,List.map_set]
  · intro s a nz
    obtain ⟨⟨t,reply⟩,same,nonzero⟩ := RegistryObservation.witness_of_push nz
    exact ⟨t,reply,congrArg Prod.snd same |>.symm,congrArg Prod.fst same |>.symm,obs.support t reply nonzero⟩

end OpenDP.Dynamic
