module

public import OpenDP.Dynamic.RegistryNesting
public import OpenDP.Dynamic.RegistryReplay

@[expose] public section

open MeasureTheory

namespace OpenDP.Dynamic

set_option warningAsError true

local instance twoLevelDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance twoLevelMetric (k : SpaceKey) : Metric k.M := k.metricInst

/-- A serial odometer-backed root starts filters. Those filters serve as
    the roots of serial registries of their own. Both dispatch levels use
    the existing concurrent protocol, not a second native interpreter. -/
structure TwoLevelConfig (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (I J Q R B C : Type) where
  branch : I → SerialRegistryConfig o d J Q B PrivacyGuarantee
  radius : I → Metric.Distance o.input.kind.M
  prepareAt : ∀ i, (branch i).prepare = (· (radius i))
  prepare : o.ChildMap → Except Error C
  charge : R → C → Option R
  initial : R
  cost : I → C
  start : I → SerialChildRequest o (BudgetSlot (B × List o.ChildMap))
  startsInitialized : ∀ i, (start i).initial = BudgetSlot.initial ((branch i).initial,[])
  startsPrepared : ∀ i, prepare (start i).publicMap = .ok (cost i)
  startsBound : ∀ i (x : ValidInput o.input.domain) cell,
    (start i).bind x cell = o.bindFilterState (radius i) x.val x.property (branch i).charge cell

abbrev TwoLevelQuery (I J Q : Type) := ConcurrentQuery I (ConcurrentQuery J Q)
abbrev TwoLevelAnswer := ConcurrentAnswer (ConcurrentAnswer (Option Value))

noncomputable def TwoLevelConfig.spec {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (cfg : TwoLevelConfig o d I J Q R B C) : Protocol (ValidInput o.input.domain) (TwoLevelQuery I J Q) TwoLevelAnswer :=
  concurrentProtocol (fun i => (cfg.branch i).spec) (fun r i => cfg.charge r (cfg.cost i)) cfg.initial

abbrev TwoLevelConfig.Level {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (cfg : TwoLevelConfig o d I J Q R B C) (H : Type) :=
  RegistryLevel H (fun _ => BudgetSlot (B × List o.ChildMap))
    (fun i => LiveRegistry H (fun j => ((cfg.branch i).modes j).Slot))

abbrev TwoLevelConfig.Snapshot {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (cfg : TwoLevelConfig o d I J Q R B C) (H : Type) := BudgetSlot (R × List o.ChildMap) × cfg.Level H

def TwoLevelConfig.project {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (cfg : TwoLevelConfig o d I J Q R B C) {H : Type} (s : cfg.Snapshot H) : cfg.spec.State :=
  (s.1.budget.1,s.2.project (fun i => (cfg.branch i).project))

def TwoLevelConfig.belowAt {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (cfg : TwoLevelConfig o d I J Q R B C) (H : Type) (i : I)
    (cs : LiveRegistry H (fun j => ((cfg.branch i).modes j).Slot)) := cs.atWorld

def TwoLevelConfig.seed {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (cfg : TwoLevelConfig o d I J Q R B C) {H : Type} : cfg.Snapshot H :=
  (BudgetSlot.initial (cfg.initial,[]),[])

/-- The physical route to a descendant filter reaches its captured submit
    closure. `bound` is established by the outer initializer; no equality
    of native pointers is used to infer equality of stored inputs. -/
theorem TwoLevelConfig.routeFilter {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (cfg : TwoLevelConfig o d I J Q R B C) {H : Type} [DecidableEq H]
    (cs : cfg.Level H) (valid : DistinctLiveHandles cs.spine.names) (k : Nat) (i : I)
    (node : RegistryNode H (BudgetSlot (B × List o.ChildMap))
      (LiveRegistry H (fun j => ((cfg.branch i).modes j).Slot)))
    (hit : cs[k]? = some ⟨i,node⟩) (x : ValidInput o.input.domain)
    (bound : node.binding.queryable = o.bindFilterState (cfg.radius i) x.val x.property (cfg.branch i).charge node.binding.cell)
    (p : PackedMeasurement) :
    ((resolveLogicalHandle cs.spine.names node.binding.name).bind (fun n => cs.spine[n]?.bind fun e =>
      e.2.binding.map (fun b => ffiQueryableEval (.queryable b.queryable) p))) =
    some (ffiQueryableEval (.queryable (o.bindState x.val x.property (cfg.branch i).prepare
      (cfg.branch i).charge node.binding.cell)) p) := by
  have selected : cs.spine[k]? = some ⟨i,⟨node.state.1,some node.binding⟩⟩ := by
    simp [RegistryLevel.spine,List.getElem?_map,hit]
  rw [cs.spine.route valid _ k i node.state.1 node.binding selected rfl p,bound,ffiQueryableEval_bound,
    ffiQueryableEval_bound,o.bindFilterState_submit,cfg.prepareAt]

/-- One actual outer start with all existing descendant registries framed.
    The old subtrees are separate heap observations, not fields of the
    immediate child mutex cells. -/
structure TwoLevelConfig.RootStart {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (cfg : TwoLevelConfig o d I J Q R B C) {H : Type} [DecidableEq H]
    (s : cfg.Snapshot H) (i : I) (root : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (mutex : SerialMutex root) where
  plan : (show RegistrySnapshot o R H (fun _ : I => BudgetSlot (B × List o.ChildMap)) from (s.1,s.2.spine)).StartPlan
    i (cfg.start i) cfg.charge (cfg.cost i) root mutex
  below : s.2.belowAt (cfg.belowAt H) plan.before
  frame : RegistryStartFrame root (cfg.start i).initial (s.2.belowAt (cfg.belowAt H))

/-- A possible outer-start result remembers the complete returned tree
    and the exact spawned closure (if any). -/
def TwoLevelConfig.RootStart.Returned {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : TwoLevelConfig o d I J Q R B C} {H : Type} [DecidableEq H] {s : cfg.Snapshot H} {i : I}
    {root : Std.Mutex (BudgetSlot (R × List o.ChildMap))} {mutex : SerialMutex root}
    (run : cfg.RootStart s i root mutex) (x : ValidInput o.input.domain) (t : cfg.Snapshot H) (a : TwoLevelAnswer) : Prop :=
  let call := ffiQueryableEval (.queryable (o.bindState x.val x.property cfg.prepare cfg.charge root))
    (cfg.start i).packed run.plan.before
  (a = none ∧ t = s ∧ ∃ u, call = .error Error.failedFunction.code u ∧ mutex.atState t.1 u ∧
    t.2.atWorld (cfg.belowAt H) u) ∨
  ∃ cell u,
    let b : LiveBinding H (BudgetSlot (B × List o.ChildMap)) :=
      ⟨run.plan.alloc.name cell,(cfg.start i).bind x cell,cell,run.plan.alloc.mutex cell⟩
    a = some (.inl s.2.length) ∧ t.2 = s.2 ++ [⟨i,⟨b,((cfg.start i).initial,[]),1⟩⟩] ∧
    call = .ok (.queryable b.queryable) u ∧ mutex.atState t.1 u ∧ t.2.atWorld (cfg.belowAt H) u ∧
    DistinctLiveHandles t.2.spine.names ∧ resolveLogicalHandle t.2.spine.names b.name = some s.2.length

noncomputable def TwoLevelConfig.RootStart.observe {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : TwoLevelConfig o d I J Q R B C} {H : Type} [DecidableEq H] {s : cfg.Snapshot H} {i : I}
    {root : Std.Mutex (BudgetSlot (R × List o.ChildMap))} {mutex : SerialMutex root}
    (run : cfg.RootStart s i root mutex) (x : ValidInput o.input.domain) :
    RegistryObservation cfg.project (cfg.spec.step x (cfg.project s) (.inl i)) (run.Returned x) := by
  classical
  let plan := run.plan.withFrame (s.2.belowAt (cfg.belowAt H)) run.frame run.below
  have result : ∃ (t : _) (a : TwoLevelAnswer), plan.Returned x cfg.prepare t a :=
    plan.exists_returned x cfg.prepare (cfg.startsPrepared i)
  -- Eliminate concrete call witnesses into the existence of one certified
  -- raw atom before making the proof-side choice of that atom.
  have atom : ∃ (u : cfg.Snapshot H) (b : TwoLevelAnswer),
      cfg.spec.step x (cfg.project s) (.inl i) = Law.dirac (cfg.project u,b) ∧ run.Returned x u b := by
    obtain ⟨t,a,post⟩ := result
    rcases post with ⟨denied,_,_,v,call,⟨rootAt,belowAt⟩,live⟩ |
      ⟨cell,v,next,h,_,slot,tree,call,⟨rootAt,belowAt⟩,live,valid,named⟩
    · refine ⟨s,none,?_,Or.inl ⟨rfl,rfl,v,call,rootAt,live,belowAt⟩⟩
      simp only [TwoLevelConfig.spec,concurrentProtocol,concurrentStep,TwoLevelConfig.project,denied]
    · let b : LiveBinding H (BudgetSlot (B × List o.ChildMap)) :=
        ⟨plan.alloc.name cell,(cfg.start i).bind x cell,cell,plan.alloc.mutex cell⟩
      refine ⟨(t.1,s.2 ++ [⟨i,⟨b,((cfg.start i).initial,[]),1⟩⟩]),some (.inl s.2.length),?_,Or.inr ?_⟩
      · simp only [TwoLevelConfig.spec,concurrentProtocol,concurrentStep,TwoLevelConfig.project,h,RegistryLevel.project,
          List.map_append,List.map_cons,List.map_nil,SerialRegistryConfig.spec,Law.dirac_push]
        simp only [SerialRegistryConfig.project,RegistrySnapshot.project,slot,cfg.startsInitialized,
          BudgetSlot.initial,LiveRegistry.project,List.map_nil,List.length_map]
      · refine ⟨cell,v,rfl,rfl,call,rootAt,?_,?_,?_⟩
        · exact RegistryLevel.atWorld_append _ _ i ⟨b,((cfg.start i).initial,[]),1⟩ v
            (by simpa only [tree] using live) belowAt (by intro e he; cases he)
        · rw [tree] at valid
          simpa only [RegistryLevel.spine,List.map_append,List.map_cons,List.map_nil] using valid
        · rw [tree] at named
          simp only [RegistryLevel.spine,List.length_map] at named
          simpa only [RegistryLevel.spine,List.map_append,List.map_cons,List.map_nil,b,plan,
            RegistrySnapshot.StartPlan.withFrame] using named
  let u := Classical.choose atom
  let b := Classical.choose (Classical.choose_spec atom)
  exact RegistryObservation.deterministic cfg.project _ _ u b (Classical.choose_spec (Classical.choose_spec atom)).1
    (Classical.choose_spec (Classical.choose_spec atom)).2

/-- A retained route is tied to its actual filter closure. Its ambient
    frame includes the outer root and every other outer node, including
    each of their descendant registries. -/
structure TwoLevelConfig.BranchRoute {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (cfg : TwoLevelConfig o d I J Q R B C) {H : Type} [DecidableEq H] (s : cfg.Snapshot H)
    (root : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (mutex : SerialMutex root)
    (x : ValidInput o.input.domain) (k : Nat) where
  index : I
  node : RegistryNode H (BudgetSlot (B × List o.ChildMap))
    (LiveRegistry H (fun j => ((cfg.branch index).modes j).Slot))
  hit : s.2[k]? = some ⟨index,node⟩
  valid : DistinctLiveHandles s.2.spine.names
  bound : node.binding.queryable = o.bindFilterState (cfg.radius index) x.val x.property
    (cfg.branch index).charge node.binding.cell

def TwoLevelConfig.BranchRoute.ambient {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : TwoLevelConfig o d I J Q R B C} {H : Type} [DecidableEq H] {s : cfg.Snapshot H}
    {root : Std.Mutex (BudgetSlot (R × List o.ChildMap))} {mutex : SerialMutex root}
    {x : ValidInput o.input.domain} {k : Nat} (_ : cfg.BranchRoute s root mutex x k) (w : Void IO.RealWorld) : Prop :=
  mutex.atState s.1 w ∧ s.2.othersAt (cfg.belowAt H) k w

/-- The certified submit kernel at this route is the FFI call on the
    actual filter handle, not an invocation of a new odometer handle. -/
theorem TwoLevelConfig.BranchRoute.ffi_eq {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : TwoLevelConfig o d I J Q R B C} {H : Type} [DecidableEq H] {s : cfg.Snapshot H}
    {root : Std.Mutex (BudgetSlot (R × List o.ChildMap))} {mutex : SerialMutex root}
    {x : ValidInput o.input.domain} {k : Nat} (route : cfg.BranchRoute s root mutex x k) (p : PackedMeasurement) :
    ffiQueryableEval (.queryable route.node.binding.queryable) p =
      ffiQueryableEval (.queryable (o.bindState x.val x.property (cfg.branch route.index).prepare
        (cfg.branch route.index).charge route.node.binding.cell)) p := by
  have eq := cfg.routeFilter s.2 route.valid k route.index route.node route.hit x route.bound p
  have hit : s.2.spine[k]? = some ⟨route.index,⟨route.node.state.1,some route.node.binding⟩⟩ := by
    simp [RegistryLevel.spine,List.getElem?_map,route.hit]
  rw [s.2.spine.route route.valid _ k route.index route.node.state.1 route.node.binding hit rfl p] at eq
  exact Option.some.inj eq

/-- Conditions for starting a grandchild through this live filter. -/
structure TwoLevelConfig.BranchRoute.Start {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : TwoLevelConfig o d I J Q R B C} {H : Type} [DecidableEq H] {s : cfg.Snapshot H}
    {root : Std.Mutex (BudgetSlot (R × List o.ChildMap))} {mutex : SerialMutex root}
    {x : ValidInput o.input.domain} {k : Nat} (route : cfg.BranchRoute s root mutex x k) (j : J) where
  plan : RegistrySnapshot.StartPlan route.node.state j ((cfg.branch route.index).start j) (cfg.branch route.index).charge
    ((cfg.branch route.index).cost j) route.node.binding.cell route.node.binding.mutex
  frame : RegistryStartFrame route.node.binding.cell ((cfg.branch route.index).start j).initial route.ambient
  present : route.ambient plan.before

def TwoLevelConfig.BranchRoute.Start.framed {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : TwoLevelConfig o d I J Q R B C} {H : Type} [DecidableEq H] {s : cfg.Snapshot H}
    {root : Std.Mutex (BudgetSlot (R × List o.ChildMap))} {mutex : SerialMutex root}
    {x : ValidInput o.input.domain} {k : Nat} {route : cfg.BranchRoute s root mutex x k} {j : J}
    (run : route.Start j) := run.plan.withFrame route.ambient run.frame run.present

/-- The observed descendant start atom is the actual exported filter
    result. A successful start grows only that filter's registry; a
    denied start returns the original selected snapshot. In either case
    the whole updated tree is live after the actual finalizer. -/
theorem TwoLevelConfig.BranchRoute.Start.return_world {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : TwoLevelConfig o d I J Q R B C} {H : Type} [DecidableEq H] {s : cfg.Snapshot H}
    {root : Std.Mutex (BudgetSlot (R × List o.ChildMap))} {mutex : SerialMutex root}
    {x : ValidInput o.input.domain} {k : Nat} {route : cfg.BranchRoute s root mutex x k} {j : J}
    (run : route.Start j) (t : (cfg.branch route.index).Snapshot H) (a : ConcurrentAnswer A)
    (post : run.framed.Returned x (cfg.branch route.index).prepare t a) :
    ∃ u, mutex.atState s.1 u ∧
      RegistryLevel.atWorld (s.2.set k ⟨route.index,{route.node with state := t}⟩) (cfg.belowAt H) u ∧
      (let call := ffiQueryableEval (.queryable route.node.binding.queryable) ((cfg.branch route.index).start j).packed run.plan.before
       (a = none ∧ t = route.node.state ∧ call = .error Error.failedFunction.code u) ∨
       ∃ cell, a = some (.inl route.node.state.2.length) ∧
         call = .ok (.queryable (((cfg.branch route.index).start j).bind x cell)) u) := by
  have eq := route.ffi_eq ((cfg.branch route.index).start j).packed
  rcases post with ⟨_,reply,same,u,call,⟨localRoot,top,others⟩,live⟩ |
    ⟨cell,u,_,_,reply,_,_,call,⟨localRoot,top,others⟩,live,_,_⟩
  · refine ⟨u,top,RegistryLevel.set_atWorld s.2 _ k route.index {route.node with state := t} u others ?_ ?_,Or.inl ⟨reply,same,?_⟩⟩
    · rw [same]
      exact localRoot
    · rw [same]
      exact live
    · rw [eq]
      exact call
  · refine ⟨u,top,RegistryLevel.set_atWorld s.2 _ k route.index {route.node with state := t} u others localRoot live,
      Or.inr ⟨cell,reply,?_⟩⟩
    rw [eq]
    exact call

/-- Conditions for a one-shot submission to an already-started grandchild. -/
structure TwoLevelConfig.BranchRoute.Leaf {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : TwoLevelConfig o d I J Q R B C} {H : Type} [DecidableEq H] {s : cfg.Snapshot H}
    {root : Std.Mutex (BudgetSlot (R × List o.ChildMap))} {mutex : SerialMutex root}
    {x : ValidInput o.input.domain} {k : Nat} (route : cfg.BranchRoute s root mutex x k) (j : Nat) (q : Q) where
  plan : RegistrySnapshot.QueryPlan (cfg.branch route.index).modes route.node.state route.node.binding.cell
    route.node.binding.mutex x j ((cfg.branch route.index).request q)
  read : snapshotFrame route.node.binding.cell route.ambient
  write : transitionFrame route.node.binding.cell route.ambient
  frame : ∀ᵐ ω ∂Entropy.iid, ∀ a u,
    plan.run.binding.queryable.submit ((cfg.branch route.index).request q).packed (plan.run.before ω) = submissionResponse a u →
    route.ambient u

def TwoLevelConfig.BranchRoute.Leaf.framed {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : TwoLevelConfig o d I J Q R B C} {H : Type} [DecidableEq H] {s : cfg.Snapshot H}
    {root : Std.Mutex (BudgetSlot (R × List o.ChildMap))} {mutex : SerialMutex root}
    {x : ValidInput o.input.domain} {k : Nat} {route : cfg.BranchRoute s root mutex x k} {j : Nat} {q : Q}
    (run : route.Leaf j q) : RegistrySnapshot.QueryPlan (cfg.branch route.index).modes route.node.state route.node.binding.cell
      (route.node.binding.mutex.withFrame route.ambient run.read run.write) x j ((cfg.branch route.index).request q) where
  mode := run.plan.mode
  slot := run.plan.slot
  run := run.plan.run
  hit := run.plan.hit
  valid := run.plan.valid
  frame := by
    filter_upwards [run.plan.frame,run.frame] with ω localFrame outerFrame
    intro a u call
    exact ⟨(localFrame a u call).1,(localFrame a u call).2,outerFrame a u call⟩

theorem TwoLevelConfig.BranchRoute.Leaf.return_world {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : TwoLevelConfig o d I J Q R B C} {H : Type} [DecidableEq H] {s : cfg.Snapshot H}
    {root : Std.Mutex (BudgetSlot (R × List o.ChildMap))} {mutex : SerialMutex root}
    {x : ValidInput o.input.domain} {k : Nat} {route : cfg.BranchRoute s root mutex x k} {j : Nat} {q : Q}
    (run : route.Leaf j q) (t : (cfg.branch route.index).Snapshot H) (a : ConcurrentAnswer (Option Value))
    (post : run.framed.Returned t a) : ∃ u, mutex.atState s.1 u ∧
      RegistryLevel.atWorld (s.2.set k ⟨route.index,{route.node with state := t}⟩) (cfg.belowAt H) u := by
  obtain ⟨_,_,_,u,_,_,_,live,⟨here,top,others⟩,_⟩ := post
  exact ⟨u,top,RegistryLevel.set_atWorld s.2 _ k route.index {route.node with state := t} u others here live⟩

/-- Proof-side plans select the appropriate actual call adapter. They
    do not run the dispatcher or carry an assumed outcome distribution. -/
inductive TwoLevelConfig.BranchRoute.Plan {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : TwoLevelConfig o d I J Q R B C} {H : Type} [DecidableEq H] {s : cfg.Snapshot H}
    {root : Std.Mutex (BudgetSlot (R × List o.ChildMap))} {mutex : SerialMutex root}
    {x : ValidInput o.input.domain} {k : Nat} (route : cfg.BranchRoute s root mutex x k) : ConcurrentQuery J Q → Type where
  | start (j : J) (call : route.Start j) : Plan route (.inl j)
  | leaf (j : Nat) (q : Q) (call : route.Leaf j q) : Plan route (.inr (j,q))
  | missing (j : Nat) (q : Q) (absent : route.node.state.2[j]? = none) : Plan route (.inr (j,q))

def TwoLevelConfig.BranchRoute.Plan.Returned {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : TwoLevelConfig o d I J Q R B C} {H : Type} [DecidableEq H] {s : cfg.Snapshot H}
    {root : Std.Mutex (BudgetSlot (R × List o.ChildMap))} {mutex : SerialMutex root}
    {x : ValidInput o.input.domain} {k : Nat} {route : cfg.BranchRoute s root mutex x k} {q : ConcurrentQuery J Q}
    (plan : route.Plan q) (t : (cfg.branch route.index).Snapshot H) (a : ConcurrentAnswer (Option Value)) : Prop :=
  match plan with
  | .start _ run => run.framed.Returned x (cfg.branch route.index).prepare t a
  | .leaf _ _ run => run.framed.Returned t a
  | .missing _ _ _ => t = route.node.state ∧ a = none

noncomputable def TwoLevelConfig.BranchRoute.Plan.observeLocal {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : TwoLevelConfig o d I J Q R B C} {H : Type} [DecidableEq H] {s : cfg.Snapshot H}
    {root : Std.Mutex (BudgetSlot (R × List o.ChildMap))} {mutex : SerialMutex root}
    {x : ValidInput o.input.domain} {k : Nat} {route : cfg.BranchRoute s root mutex x k} {q : ConcurrentQuery J Q}
    (plan : route.Plan q) : RegistryObservation (cfg.branch route.index).project
      ((cfg.branch route.index).spec.step x ((cfg.branch route.index).project route.node.state) q) plan.Returned := by
  let cfg' := cfg.branch route.index
  cases plan with
  | start j run =>
    exact RegistrySnapshot.observeStart cfg'.modes cfg'.request cfg'.prepare cfg'.charge cfg'.cost cfg'.initial x
      route.node.state route.node.binding.cell (route.node.binding.mutex.withFrame route.ambient run.frame.read run.frame.write)
      j (cfg'.start j) (cfg'.startsInitialized j) (cfg'.startsPrepared j) run.framed
  | leaf j q run =>
    let qp := run.framed
    exact RegistrySnapshot.observeQuery cfg'.modes cfg'.request (fun r i => cfg'.charge r (cfg'.cost i)) cfg'.initial x
      route.node.state route.node.binding.cell (route.node.binding.mutex.withFrame route.ambient run.read run.write)
      qp.mode j qp.slot q qp.run qp.hit qp.frame
  | missing j q absent =>
    exact RegistrySnapshot.observeMissing cfg'.modes cfg'.request (fun r i => cfg'.charge r (cfg'.cost i)) cfg'.initial x
      route.node.state j q absent

/-- A descendant transition replaces the selected subtree snapshot while
    retaining its actual root binding and the entire outer root slot. -/
noncomputable def TwoLevelConfig.BranchRoute.Plan.observe {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : TwoLevelConfig o d I J Q R B C} {H : Type} [DecidableEq H] {s : cfg.Snapshot H}
    {root : Std.Mutex (BudgetSlot (R × List o.ChildMap))} {mutex : SerialMutex root}
    {x : ValidInput o.input.domain} {k : Nat} {route : cfg.BranchRoute s root mutex x k} {q : ConcurrentQuery J Q}
    (plan : route.Plan q) : RegistryObservation cfg.project (cfg.spec.step x (cfg.project s) (.inr (k,q)))
      (fun t a => ∃ u reply, a = some (.inr reply) ∧
        t = (s.1,s.2.set k ⟨route.index,{route.node with state := u}⟩) ∧ plan.Returned u reply) := by
  exact s.2.observeRouted (fun i => (cfg.branch i).spec) (fun i => (cfg.branch i).project)
    (fun r i => cfg.charge r (cfg.cost i)) cfg.initial (fun z : BudgetSlot (R × List o.ChildMap) => z.budget.1)
    s.1 x k route.index route.node route.hit q plan.observeLocal

/-- Every supported outer action is either a checked start, an action
    through an actual live branch, or a client-side refusal of a missing
    index. There is deliberately no stale-address FFI action. -/
inductive TwoLevelConfig.Plan {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (cfg : TwoLevelConfig o d I J Q R B C) {H : Type} [DecidableEq H] (s : cfg.Snapshot H)
    (root : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (mutex : SerialMutex root) (x : ValidInput o.input.domain) :
    TwoLevelQuery I J Q → Type where
  | start (i : I) (call : cfg.RootStart s i root mutex) : Plan cfg s root mutex x (.inl i)
  | branch (k : Nat) (q : ConcurrentQuery J Q) (route : cfg.BranchRoute s root mutex x k) (call : route.Plan q) :
      Plan cfg s root mutex x (.inr (k,q))
  | missing (k : Nat) (q : ConcurrentQuery J Q) (absent : s.2[k]? = none) : Plan cfg s root mutex x (.inr (k,q))

def TwoLevelConfig.Plan.Returned {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : TwoLevelConfig o d I J Q R B C} {H : Type} [DecidableEq H] {s : cfg.Snapshot H}
    {root : Std.Mutex (BudgetSlot (R × List o.ChildMap))} {mutex : SerialMutex root}
    {x : ValidInput o.input.domain} {q : TwoLevelQuery I J Q}
    (plan : cfg.Plan s root mutex x q) (t : cfg.Snapshot H) (a : TwoLevelAnswer) : Prop :=
  match plan with
  | .start _ run => run.Returned x t a
  | .branch k _ route run => ∃ u reply, a = some (.inr reply) ∧
      t = (s.1,s.2.set k ⟨route.index,{route.node with state := u}⟩) ∧ run.Returned u reply
  | .missing _ _ _ => t = s ∧ a = none

noncomputable def TwoLevelConfig.Plan.observe {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : TwoLevelConfig o d I J Q R B C} {H : Type} [DecidableEq H] {s : cfg.Snapshot H}
    {root : Std.Mutex (BudgetSlot (R × List o.ChildMap))} {mutex : SerialMutex root}
    {x : ValidInput o.input.domain} {q : TwoLevelQuery I J Q}
    (plan : cfg.Plan s root mutex x q) : RegistryObservation cfg.project (cfg.spec.step x (cfg.project s) q) plan.Returned := by
  cases plan with
  | start i run => exact run.observe x
  | branch k q route run => exact run.observe
  | missing k q absent =>
    apply RegistryObservation.deterministic _ _ _ s none _ ⟨rfl,rfl⟩
    simp only [TwoLevelConfig.spec,concurrentProtocol,concurrentStep,TwoLevelConfig.project,RegistryLevel.project,
      List.getElem?_map,absent,Option.map_none]

/-- Every intermediate binding is the actual filter built at its
    declared radius on the root's checked input. -/
def TwoLevelConfig.BoundAt {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (cfg : TwoLevelConfig o d I J Q R B C) {H : Type} (x : ValidInput o.input.domain) (cs : cfg.Level H) : Prop :=
  ∀ e ∈ cs, e.2.binding.queryable = o.bindFilterState (cfg.radius e.1) x.val x.property
    (cfg.branch e.1).charge e.2.binding.cell

/-- Starting a branch supplies its binding equation from the packed
    constructor. An inner transition never changes that binding. -/
theorem TwoLevelConfig.Plan.bound_after {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : TwoLevelConfig o d I J Q R B C} {H : Type} [DecidableEq H] {s : cfg.Snapshot H}
    {root : Std.Mutex (BudgetSlot (R × List o.ChildMap))} {mutex : SerialMutex root}
    {x : ValidInput o.input.domain} {q : TwoLevelQuery I J Q}
    (plan : cfg.Plan s root mutex x q) (t : cfg.Snapshot H) (a : TwoLevelAnswer)
    (prior : cfg.BoundAt x s.2) (post : plan.Returned t a) : cfg.BoundAt x t.2 := by
  cases plan with
  | start i run =>
    rcases post with ⟨_,same,_⟩ | ⟨cell,u,_,tree,_⟩
    · rw [same]
      exact prior
    · rw [tree]
      intro e he
      rcases List.mem_append.mp he with old | new
      · exact prior e old
      · obtain rfl := List.mem_singleton.mp new
        exact cfg.startsBound i x cell
  | branch k q route run =>
    obtain ⟨u,_,_,tree,_⟩ := post
    rw [tree]
    intro e he
    rcases List.mem_or_eq_of_mem_set he with old | updated
    · exact prior e old
    · subst e
      exact prior ⟨route.index,route.node⟩ (List.mem_of_getElem? route.hit)
  | missing k q absent =>
    obtain ⟨rfl,_⟩ := post
    exact prior

/-- Conditional experiments at two nested levels. Each plan is chosen
    from the whole prior history and current concrete tree. The runtime
    supplies primitive frames and continuation compatibility, not a
    probability law or a privacy theorem. -/
structure TwoLevelRegistryRuntime {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (cfg : TwoLevelConfig o d I J Q R B C) (H : Type) [DecidableEq H] where
  root : ValidInput o.input.domain → Std.Mutex (BudgetSlot (R × List o.ChildMap))
  mutex : ∀ x, SerialMutex (root x)
  ready : ValidInput o.input.domain → History (TwoLevelQuery I J Q) TwoLevelAnswer → cfg.Snapshot H → Prop
  afterRoot : ∀ x, ready x [] cfg.seed
  plan : ∀ x h s q, ready x h s → cfg.Plan s (root x) (mutex x) x q
  after : ∀ x h s q (entry : ready x h s) t a, (plan x h s q entry).Returned t a → ready x ((q,a)::h) t

noncomputable def TwoLevelRegistryRuntime.execution {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : TwoLevelConfig o d I J Q R B C} [DecidableEq H] (run : TwoLevelRegistryRuntime cfg H) :
    RegistryExecution cfg.spec (cfg.project (H := H)) where
  seed _ := cfg.seed
  init_eq _ := rfl
  ready := run.ready
  init_ready := run.afterRoot
  call x h s q entry := (run.plan x h s q entry).observe.weaken (run.after x h s q entry)

/-- Checked intermediate input bindings are preserved on every
    positive-weight prefix of nested execution, not just on initialization. -/
theorem TwoLevelRegistryRuntime.prefix_bound {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : TwoLevelConfig o d I J Q R B C} [DecidableEq H] (run : TwoLevelRegistryRuntime cfg H)
    (x : ValidInput o.input.domain) (h stored : History (TwoLevelQuery I J Q) TwoLevelAnswer) (s : cfg.Snapshot H)
    (weight : (run.execution.protocol none).prefixState x h (stored,s) ≠ 0) : cfg.BoundAt x s.2 := by
  apply (run.execution.prefix_induction none x (fun _ t => cfg.BoundAt x t.2) ?_ ?_ h stored s weight).2.2
  · intro e he
    cases he
  · intro hist prior q entry out a inv nz
    let plan := run.plan x hist prior q entry
    exact plan.bound_after out a inv (plan.observe.support out a nz)

/-- Finite adaptive views of actual root and descendant starts and
    grandchild one-shot queries match the verified nested dispatcher.
    This is a serial boundary result, not a concurrent scheduler theorem. -/
theorem TwoLevelRegistryRuntime.view_eq {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : TwoLevelConfig o d I J Q R B C} [DecidableEq H] (run : TwoLevelRegistryRuntime cfg H)
    (x : ValidInput o.input.domain) (analyst : Analyst (TwoLevelQuery I J Q) TwoLevelAnswer) (n : Nat) :
    (run.execution.protocol none).view x analyst n = cfg.spec.view x analyst n :=
  run.execution.view_eq none x analyst n

theorem TwoLevelRegistryRuntime.transcriptPrivate {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : TwoLevelConfig o d I J Q R B C} [DecidableEq H] (run : TwoLevelRegistryRuntime cfg H)
    (x y : ValidInput o.input.domain) (g : PrivacyGuarantee) (h : cfg.spec.TranscriptPrivate x y g) :
    (run.execution.protocol none).TranscriptPrivate x y g := by
  intro analyst n
  rw [run.view_eq x analyst n,run.view_eq y analyst n]
  exact h analyst n

/-- Preserve the verified common good protocol across both levels. -/
theorem TwoLevelRegistryRuntime.strongMixture {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : TwoLevelConfig o d I J Q R B C} [DecidableEq H] (run : TwoLevelRegistryRuntime cfg H)
    (x y : ValidInput o.input.domain) (h : cfg.spec.StrongMixture x y delta core) :
    (run.execution.protocol none).StrongMixture x y delta core :=
  run.execution.strongMixture none x y h

end OpenDP.Dynamic
