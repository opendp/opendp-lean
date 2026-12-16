module

public import OpenDP.Dynamic.RecursiveRegistry

@[expose] public section

namespace OpenDP.Dynamic

set_option warningAsError true

/-- An ownership operation on an existing client token. Neither operation
    calls the queryable or changes its slot. -/
inductive ReferenceAction where
  | retain
  | release
  deriving DecidableEq

def ReferenceAction.remaining (action : ReferenceAction) (aliases : Nat) : Nat :=
  match action with
  | .retain => aliases + 2
  | .release => aliases

/-- The actual modeled ABI event, including its entry and return world.
    `aliases` excludes the token on which the operation is performed. -/
structure ReferenceEvent (refs : NativeReferences H) (action : ReferenceAction) where
  name : H
  aliases : Nat
  before : Void IO.RealWorld
  after : Void IO.RealWorld
  owns : refs.references name (aliases+1) before
  acted : (match action with | .retain => refs.retain | .release => refs.release) name before after

theorem ReferenceEvent.owns_after {refs : NativeReferences H} {action : ReferenceAction}
    (event : ReferenceEvent refs action) : refs.references event.name (action.remaining event.aliases) event.after := by
  cases action
  · exact refs.retained _ _ _ _ event.owns event.acted
  · exact refs.released _ _ _ _ event.owns event.acted

/-- A realized ownership operation below a configured node changes one
    path's client count, without modifying the projected dispatcher.
    The caller's frame includes the root of the node, if live. -/
structure RecursiveOwnershipStep (node : RecursiveNode X Q A H) (handles : node.Below → List Nat → Option (H × Nat))
    (refs : NativeReferences H) (s : node.Below) (path : List Nat) (action : ReferenceAction)
    (ambient : Void IO.RealWorld → Prop) where
  event : ReferenceEvent refs action
  next : node.Below
  selected : handles s path = some (event.name,event.aliases+1)
  before : node.belowAt s event.before ∧ ambient event.before
  after : node.belowAt next event.after ∧ ambient event.after
  changes : ∀ route, handles next route =
    if route = path then some (event.name,action.remaining event.aliases) else handles s route
  projects : ∀ root, node.project (root,next) = node.project (root,s)
  aligned : ∀ x, node.aligned x s → node.aligned x next

/-- Recursive proof-side capability, independent of the native sampler
    and dispatcher. Leaves have no below-root ownership operations. -/
structure RecursiveOwnership (node : RecursiveNode X Q A H) where
  handles : node.Below → List Nat → Option (H × Nat)
  Plan : NativeReferences H → node.Below → List Nat → ReferenceAction → (Void IO.RealWorld → Prop) → Type
  step : ∀ {refs s path action ambient}, Plan refs s path action ambient →
    RecursiveOwnershipStep node handles refs s path action ambient

def RecursiveOwnership.leaf (node : RecursiveNode X Q A H) : RecursiveOwnership node where
  handles _ _ := none
  Plan _ _ _ _ _ := Empty
  step plan := plan.elim

local instance ownershipDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance ownershipMetric (k : SpaceKey) : Metric k.M := k.metricInst

namespace RecursiveBranch

variable {o : PackedOdometer} {I Q A H R : Type} (cfg : RecursiveBranch o I Q A H R)

/-- Read the scoped count using ghost slots. A vacant binding gives
    a zero count, unlike a path that has never been allocated. Names in
    vacant ghost slots are not usable as native addresses. -/
def handles (below : ∀ i, RecursiveOwnership (cfg.child i)) (cs : cfg.Level) : List Nat → Option (H × Nat)
  | [] => none
  | k::rest => cs[k]?.bind fun e =>
    match rest with
    | [] => some (e.2.binding.name,e.2.tokens)
    | j::tail => (below e.1).handles e.2.state.2 (j::tail)

abbrev ChildEntry (i : I) := RegistryNode H (cfg.child i).Slot (cfg.child i).Below

/-- The rest of the tree does not dereference the retiring handle. -/
def ownershipFrame (cs : cfg.Level) (k : Nat) (ambient : Void IO.RealWorld → Prop)
    (w : Void IO.RealWorld) : Prop := cs.ownedOthersAt (fun i => (cfg.child i).belowAt) k w ∧ ambient w

/-- For descent, the target's intermediate root is only observed if it
    still has a token. This frame permits descending below a vacancy. -/
def ownershipDownFrame (cs : cfg.Level) (k : Nat) (i : I) (e : cfg.ChildEntry i)
    (ambient : Void IO.RealWorld → Prop) (w : Void IO.RealWorld) : Prop :=
  (e.IsLive → e.binding.mutex.atState e.state.1 w) ∧ cfg.ownershipFrame cs k ambient w

/-- Select the actual event through a typed path. Downward steps carry
    the same event and world across the enclosing frame. -/
inductive OwnershipPlan (below : ∀ i, RecursiveOwnership (cfg.child i)) (refs : NativeReferences H)
    (cs : cfg.Level) (action : ReferenceAction) (ambient : Void IO.RealWorld → Prop) : List Nat → Type where
  | child (k : Nat) (i : I) (e : cfg.ChildEntry i) (hit : cs[k]? = some ⟨i,e⟩)
      (event : ReferenceEvent refs action) (named : event.name = e.binding.name) (count : e.tokens = event.aliases+1)
      (entry : cfg.belowAt cs event.before ∧ ambient event.before)
      (root : action.remaining event.aliases ≠ 0 → e.binding.mutex.atState e.state.1 event.after)
      (descendants : (cfg.child i).belowAt e.state.2 event.after)
      (others : cfg.ownershipFrame cs k ambient event.after) : OwnershipPlan below refs cs action ambient [k]
  | down (k j : Nat) (tail : List Nat) (i : I) (e : cfg.ChildEntry i) (hit : cs[k]? = some ⟨i,e⟩)
      (plan : (below i).Plan refs e.state.2 (j::tail) action (cfg.ownershipDownFrame cs k i e ambient)) :
      OwnershipPlan below refs cs action ambient (k::j::tail)

/-- Updating one entry with the same projection preserves the dispatcher state. -/
theorem project_set {cs : cfg.Level} {i : I} {e : cfg.ChildEntry i} {k : Nat} (hit : cs[k]? = some ⟨i,e⟩)
    (next : cfg.ChildEntry i) (same : (cfg.child i).project next.state = (cfg.child i).project e.state)
    (root : BudgetSlot (R × List o.ChildMap)) : cfg.project (root,cs.set k ⟨i,next⟩) = cfg.project (root,cs) := by
  obtain ⟨valid,eq⟩ := List.getElem?_eq_some_iff.mp hit
  let f (e : (i : I) × cfg.ChildEntry i) : (i : I) × (cfg.child i).spec.State := ⟨e.1,(cfg.child e.1).project e.2.state⟩
  suffices ((cs.set k ⟨i,next⟩).map f) = cs.map f by exact congrArg (fun entries => (root.budget.1,entries)) this
  rw [List.map_set]
  have proj : f ⟨i,next⟩ = f ⟨i,e⟩ := congrArg (Sigma.mk i) same
  have mapped : (cs.map f)[k]'(by simpa using valid) = f cs[k] := List.getElem_map f
  rw [proj,← eq,← mapped,List.set_getElem_self]

theorem counts_other {below : ∀ i, RecursiveOwnership (cfg.child i)} {cs : cfg.Level} {i : I}
    (next : cfg.ChildEntry i) {k l : Nat} (other : k ≠ l) (rest : List Nat) :
    cfg.handles below (cs.set k ⟨i,next⟩) (l::rest) = cfg.handles below cs (l::rest) := by
  simp only [handles,List.getElem?_set_ne other]

theorem counts_selected {below : ∀ i, RecursiveOwnership (cfg.child i)} {cs : cfg.Level} {i : I}
    {e : cfg.ChildEntry i} {k : Nat} (hit : cs[k]? = some ⟨i,e⟩) (next : cfg.ChildEntry i) (rest : List Nat) :
    cfg.handles below (cs.set k ⟨i,next⟩) (k::rest) =
      match rest with
      | [] => some (next.binding.name,next.tokens)
      | j::tail => (below i).handles next.state.2 (j::tail) := by
  simp [handles,List.getElem?_set_self',hit,Function.const]

theorem align_set {cs : cfg.Level} {i : I} {e : cfg.ChildEntry i} {k : Nat} {x : ValidInput o.input.domain}
    (hit : cs[k]? = some ⟨i,e⟩) (next : cfg.ChildEntry i) (same : next.binding = e.binding)
    (down : (cfg.child i).aligned x e.state.2 → (cfg.child i).aligned x next.state.2)
    (names : DistinctLiveHandles cs.ownedSpine.names →
      DistinctLiveHandles (RegistryLevel.ownedSpine (cs.set k ⟨i,next⟩)).names)
    (prior : cfg.aligned x cs) : cfg.aligned x (cs.set k ⟨i,next⟩) := by
  refine ⟨names prior.1,?_⟩
  intro got mem
  rcases List.mem_or_eq_of_mem_set mem with old | new
  · exact prior.2 got old
  · subst got
    obtain ⟨bound,below⟩ := prior.2 ⟨i,e⟩ (List.mem_of_getElem? hit)
    exact ⟨by simpa only [same] using bound,down below⟩

theorem names_set_tokens {cs : cfg.Level} {i : I} {e : cfg.ChildEntry i} {k : Nat}
    (hit : cs[k]? = some ⟨i,e⟩) (live : e.IsLive) (n : Nat) :
    (RegistryLevel.ownedSpine (cs.set k ⟨i,{e with tokens := n}⟩)).names =
      if n = 0 then cs.ownedSpine.names.set k none else cs.ownedSpine.names := by
  apply List.ext_getElem?
  intro j
  by_cases same : k = j
  · subst j
    have named : cs.ownedSpine.names[k]? = some (some e.binding.name) := by
      simp [LiveRegistry.names,RegistryLevel.ownedSpine,List.getElem?_map,hit,live]
    by_cases zero : n = 0
    · simp only [zero,ite_true,List.getElem?_set_self',named]
      simp [LiveRegistry.names,RegistryLevel.ownedSpine,List.getElem?_map,List.getElem?_set_self',hit,Function.const]
    · simp [zero,LiveRegistry.names,RegistryLevel.ownedSpine,List.getElem?_map,List.getElem?_set_self',hit,Function.const,live]
  · by_cases zero : n = 0 <;>
      simp only [zero,ite_true,ite_false,LiveRegistry.names,RegistryLevel.ownedSpine,List.getElem?_map,List.getElem?_set_ne same]

/-- Reuse the chosen event at every level of the path; no read of an
    intermediate retired slot and no change to the verified state. -/
def OwnershipPlan.step [DecidableEq H] {below : ∀ i, RecursiveOwnership (cfg.child i)} {refs : NativeReferences H}
    {cs : cfg.Level} {action : ReferenceAction} {ambient : Void IO.RealWorld → Prop} {path : List Nat}
    (plan : cfg.OwnershipPlan below refs cs action ambient path) :
    RecursiveOwnershipStep cfg.node (cfg.handles below) refs cs path action ambient := by
  cases plan with
  | child k i e hit event named count entry root descendants others =>
    let next : cfg.ChildEntry i := {e with tokens := action.remaining event.aliases}
    have selected : cfg.handles below cs [k] = some (event.name,event.aliases+1) := by simp [handles,hit,count,named]
    refine ⟨event,cs.set k ⟨i,next⟩,selected,entry,?_,?_,RecursiveBranch.project_set cfg hit next rfl,?_⟩
    · exact ⟨cs.ownedAt_set _ k i next _ others.1 root descendants,others.2⟩
    · intro route
      cases route with
      | nil => rfl
      | cons l rest =>
        by_cases eq : k = l
        · subst l
          rw [RecursiveBranch.counts_selected cfg hit next]
          cases rest with
          | nil => simp [next,named]
          | cons j tail => simp [handles,hit,next]
        · rw [RecursiveBranch.counts_other cfg next eq]
          simp [Ne.symm eq]
    · intro x prior
      apply RecursiveBranch.align_set cfg hit next rfl id _ prior
      intro valid
      rw [RecursiveBranch.names_set_tokens cfg hit (by simp [count])]
      split
      · exact distinctLiveHandles_drop _ valid k
      · exact valid
  | down k j tail i e hit plan =>
    let localStep := (below i).step plan
    let next : cfg.ChildEntry i := {e with state := (e.state.1,localStep.next)}
    have selected : cfg.handles below cs (k::j::tail) = some (localStep.event.name,localStep.event.aliases+1) := by
      simpa only [handles,hit,Option.bind_some] using localStep.selected
    refine ⟨localStep.event,cs.set k ⟨i,next⟩,selected,?_,?_,?_,RecursiveBranch.project_set cfg hit next (localStep.projects _),?_⟩
    · exact ⟨(cs.ownedAt_route _ k i e hit _).mpr
        ⟨localStep.before.2.1,localStep.before.1,localStep.before.2.2.1⟩,localStep.before.2.2.2⟩
    · exact ⟨cs.ownedAt_set _ k i next _ localStep.after.2.2.1 localStep.after.2.1 localStep.after.1,
        localStep.after.2.2.2⟩
    · intro route
      cases route with
      | nil => rfl
      | cons l rest =>
        by_cases eq : k = l
        · subst l
          rw [RecursiveBranch.counts_selected cfg hit next]
          cases rest with
          | nil => simp [handles,hit,next]
          | cons m rem => simpa [handles,hit,next] using localStep.changes (m::rem)
        · rw [RecursiveBranch.counts_other cfg next eq]
          simp [Ne.symm eq]
    · intro x prior
      apply RecursiveBranch.align_set cfg hit next rfl (localStep.aligned x) _ prior
      intro valid
      rw [cs.ownedNames_set_state k i e hit]
      exact valid

/-- Close framed physical token transitions under any finite configured
    layer of the same registry used by the recursive call plans. -/
def ownership [DecidableEq H] (below : ∀ i, RecursiveOwnership (cfg.child i)) : RecursiveOwnership cfg.node where
  handles := cfg.handles below
  Plan refs s path action ambient := cfg.OwnershipPlan below refs s action ambient path
  step := OwnershipPlan.step cfg

end RecursiveBranch

end OpenDP.Dynamic
