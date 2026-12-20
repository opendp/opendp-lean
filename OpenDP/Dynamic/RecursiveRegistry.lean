module

public import OpenDP.Dynamic.RegistryAvailability
public import OpenDP.Dynamic.RegistryReplay

@[expose] public section

open MeasureTheory

namespace OpenDP.Dynamic

set_option warningAsError true

local instance recursiveDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance recursiveMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance recursiveSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

/-- A proof-side node interface. A subtree observation is separate from
    the actual cell containing `Slot`. `Returned` records the concrete
    action and its return world, including the enclosing frame. The
    constructors below derive the observed kernels from actual calls. -/
structure RecursiveNode (X Q A H : Type) where
  Slot : Type
  Below : Type
  initial : Slot
  empty : Below
  bind : X → Std.Mutex Slot → PackedQueryable
  belowAt : Below → Void IO.RealWorld → Prop
  emptyAt : ∀ u, belowAt empty u
  aligned : X → Below → Prop
  emptyAligned : ∀ x, aligned x empty
  spec : Protocol X Q A
  project : Slot × Below → spec.State
  init_eq : ∀ x, spec.init x = Law.dirac (project (initial,empty))
  Plan : ∀ (x : X) (b : LiveBinding H Slot), b.queryable = bind x b.cell →
    Prop → Slot × Below → Q → (Void IO.RealWorld → Prop) → Type
  Returned : ∀ {x b bound live s q frame}, Plan x b bound live s q frame → Slot × Below → A → Void IO.RealWorld → Prop
  frames : ∀ {x b bound live s q frame} (plan : Plan x b bound live s q frame) {t a u},
    Returned plan t a u → (live → b.mutex.atState t.1 u) ∧ belowAt t.2 u ∧ frame u
  freezes : ∀ {x b bound live s q frame} (plan : Plan x b bound live s q frame) {t a u},
    ¬live → Returned plan t a u → t.1 = s.1
  preserves : ∀ {x b bound live s q frame} (plan : Plan x b bound live s q frame) {t a u},
    aligned x s.2 → Returned plan t a u → aligned x t.2
  observe : ∀ {x b bound live s q frame} (plan : Plan x b bound live s q frame),
    RegistryObservation project (spec.step x (project s) q) (fun t a => ∃ u, Returned plan t a u)

/-- Inspect an actual observation atom without conditioning the law on
    finding a witness. A nonzero event cannot be empty. -/
theorem observedSubmissionStepLawOn.witness {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {atState : S → Void IO.RealWorld → Prop}
    {call : EIO Error Value} {before : Ω → Void IO.RealWorld} {t : S} {a : Option Value}
    (nonzero : observedSubmissionStepLawOn μ atState call before (t,a) ≠ 0) :
    ∃ ω u, atState t u ∧ call (before ω) = submissionResponse a u := by
  by_contra no
  apply nonzero
  change μ {ω | ∃ u, atState t u ∧ call (before ω) = submissionResponse a u} = 0
  have empty : {ω | ∃ u, atState t u ∧ call (before ω) = submissionResponse a u} = ∅ := by
    ext ω
    constructor
    · rintro ⟨u,he⟩
      exact (no ⟨ω,u,he⟩).elim
    · simp
  rw [empty,measure_empty]

/-- Requiring an untouched heap observation does not remove any mass
    when it is framed by the actual call. -/
theorem observedSubmissionStepLawOn.frame_eq {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) {cell : Std.Mutex S} (mutex : SerialMutex cell)
    (call : EIO Error Value) (before : Ω → Void IO.RealWorld) (ambient : Void IO.RealWorld → Prop)
    (frame : ∀ᵐ ω ∂μ, ∀ a u, call (before ω) = submissionResponse a u → ambient u) :
    observedSubmissionStepLawOn μ (fun t u => mutex.atState t u ∧ ambient u) call before =
      observedSubmissionStepLawOn μ mutex.atState call before := by
  funext z
  obtain ⟨t,a⟩ := z
  apply measure_congr
  filter_upwards [frame] with ω hf
  exact ⟨fun ⟨u,ht,he⟩ => ⟨u,ht.1,he⟩,fun ⟨u,ht,he⟩ => ⟨u,⟨ht,hf a u he⟩,he⟩⟩

/-- Inspect an actual observation atom without conditioning the law on
    finding a witness. A nonzero event cannot be empty. -/
theorem observedSubmissionStepLaw.witness {atState : S → Void IO.RealWorld → Prop}
    {call : EIO Error Value} {before : Entropy.Stream → Void IO.RealWorld} {t : S} {a : Option Value}
    (nonzero : observedSubmissionStepLaw atState call before (t,a) ≠ 0) :
    ∃ ω u, atState t u ∧ call (before ω) = submissionResponse a u :=
  observedSubmissionStepLawOn.witness nonzero

/-- Requiring an untouched heap observation does not remove any mass
    when it is framed by the actual call. -/
theorem observedSubmissionStepLaw.frame_eq {cell : Std.Mutex S} (mutex : SerialMutex cell)
    (call : EIO Error Value) (before : Entropy.Stream → Void IO.RealWorld) (ambient : Void IO.RealWorld → Prop)
    (frame : ∀ᵐ ω ∂Entropy.iid, ∀ a u, call (before ω) = submissionResponse a u → ambient u) :
    observedSubmissionStepLaw (fun t u => mutex.atState t u ∧ ambient u) call before = submissionStepLaw mutex call before :=
  observedSubmissionStepLawOn.frame_eq Entropy.iid mutex call before ambient frame

/-- For a leaf, either certified slot mode supplies the actual local
    kernel. The externally supplied enclosing frame is a heap condition
    on return worlds, not a probability law. -/
structure RecursiveLeafPlan {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (m : BudgetChildMode) (x : ValidInput o.input.domain) (b : LiveBinding H m.Slot)
    (live : Prop) (s : m.Slot) (q : SerialRequest o (· d)) (ambient : Void IO.RealWorld → Prop) where
  liveProof : live
  run : m.Call H x s q
  sameBinding : run.binding = b
  frame : ∀ᵐ ω ∂Entropy.iid, ∀ a u, b.queryable.submit q.packed (run.before ω) = submissionResponse a u → ambient u

/-- Build a routed leaf from a conditional source and the law of submitting
    to the actual registered child. The enclosing frame is checked in the
    same world as the reply and finalized slot. -/
noncomputable def RecursiveNode.leafOn {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (m : BudgetChildMode) (request : Q → PackedMeasurement)
    (spec : Protocol X Q (Option Value)) (project : m.Slot → spec.State)
    (init_eq : ∀ x, spec.init x = Law.dirac (project (BudgetSlot.initial m.initial)))
    (bind : X → Std.Mutex m.Slot → PackedQueryable)
    (Plan : X → LiveBinding H m.Slot → Prop → m.Slot → Q → (Void IO.RealWorld → Prop) → Type)
    (before : ∀ {x b live s q ambient}, Plan x b live s q ambient → Ω → Void IO.RealWorld)
    (liveProof : ∀ {x b live s q ambient}, Plan x b live s q ambient → live)
    (frameProof : ∀ {x b live s q ambient} (plan : Plan x b live s q ambient),
      ∀ᵐ ω ∂μ, ∀ a u, b.queryable.submit (request q) (before plan ω) = submissionResponse a u → ambient u)
    (localLaw : ∀ {x b live s q ambient} (plan : Plan x b live s q ambient),
      (observedSubmissionStepLawOn μ b.mutex.atState (b.queryable.submit (request q)) (before plan)).push
        (fun (t,a) => (project t,a)) = spec.step x (project s) q) :
    RecursiveNode X Q (Option Value) H where
  Slot := m.Slot
  Below := Unit
  initial := BudgetSlot.initial m.initial
  empty := ()
  bind := bind
  belowAt _ _ := True
  emptyAt _ := trivial
  aligned _ _ := True
  emptyAligned _ := trivial
  spec := spec
  project s := project s.1
  init_eq := init_eq
  Plan x b _ live s q frame := Plan x b live s.1 q frame
  Returned {_ b _ _ _ q frame} plan t a u :=
    b.mutex.atState t.1 u ∧ frame u ∧ ∃ ω, b.queryable.submit (request q) (before plan ω) = submissionResponse a u
  frames := by
    intro x b bound live s q frame plan t a u h
    exact ⟨fun _ => h.1,trivial,h.2.1⟩
  freezes := by
    intro x b bound live s q frame plan t a u dead _
    exact (dead (liveProof plan)).elim
  preserves := by intros; trivial
  observe {_ b _ _ _ q frame} plan := by
    let action := b.queryable.submit (request q)
    let entry := before plan
    let raw := observedSubmissionStepLawOn μ (fun t u => b.mutex.atState t u ∧ frame u) action entry
    have eq : raw = observedSubmissionStepLawOn μ b.mutex.atState action entry :=
      observedSubmissionStepLawOn.frame_eq μ b.mutex action entry frame (frameProof plan)
    refine ⟨raw.push (fun (t,a) => ((t,()),a)),?_,?_⟩
    · rw [Law.push_comp,eq]
      exact localLaw plan
    · intro t a hn
      obtain ⟨⟨v,b'⟩,same,nz⟩ := RegistryObservation.witness_of_push hn
      change ((v,()),b') = (t,a) at same
      cases same
      obtain ⟨ω,u,⟨here,around⟩,call⟩ := observedSubmissionStepLawOn.witness nz
      exact ⟨u,here,around,ω,call⟩

/-- A serial filter or fixed-slot leaf, with a checked one-shot catalogue.
    Both use the existing `BudgetChildMode` laws; the binding function
    must be the one captured by the parent's actual packed initializer. -/
noncomputable def RecursiveNode.leaf {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (m : BudgetChildMode) (catalogue : Q → SerialRequest o (· d))
    (bind : ValidInput o.input.domain → Std.Mutex m.Slot → PackedQueryable) :
    RecursiveNode (ValidInput o.input.domain) Q (Option Value) H :=
  .leafOn Entropy.iid m (fun q => (catalogue q).packed) (m.protocol catalogue) m.project
    (fun _ => rfl) bind (fun x b live s q frame => RecursiveLeafPlan m x b live s (catalogue q) frame)
    (fun plan => plan.run.before) (fun plan => plan.liveProof) (fun plan => plan.frame) (fun plan => by
      have h := plan.run.localLaw
      rw [plan.sameBinding] at h
      exact h)

/-- Serial filter leaf using the native bound-filter closure. -/
noncomputable def RecursiveNode.filterLeaf (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (initial : R) (charge : R → PrivacyGuarantee → Option R) (catalogue : Q → SerialRequest o (· d)) :
    RecursiveNode (ValidInput o.input.domain) Q (Option Value) H :=
  .leaf (.filter o initial charge) catalogue (fun x => o.bindFilterState d x.val x.property charge)

/-- Fixed-slot leaf using the native fixed-budget closure. No odometer
    ledger is introduced by recursive routing. -/
noncomputable def RecursiveNode.fixedLeaf (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (initial : R) (charge : R → PrivacyGuarantee → Option R) (catalogue : Q → SerialRequest o (· d)) :
    RecursiveNode (ValidInput o.input.domain) Q (Option Value) H :=
  .leaf (.fixed initial charge) catalogue (fun x => bindBudgetState o.input d charge x.val x.property)

/-- A uniform odometer-backed layer. Children have a common public
    query/answer interface but can have different slots and subtrees.
    Each start request is tied to the actual packed initializer and to
    the child node's binding and initial slot. -/
structure RecursiveBranch (o : PackedOdometer) (I Q A H R : Type) where
  radius : Metric.Distance o.input.kind.M
  initial : R
  charge : R → PrivacyGuarantee → Option R
  child : I → RecursiveNode (ValidInput o.input.domain) Q A H
  start : ∀ i, SerialChildRequest o (child i).Slot
  cost : I → PrivacyGuarantee
  prepared : ∀ i, (start i).publicMap radius = .ok (cost i)
  initialized : ∀ i, (start i).initial = (child i).initial
  stored : ∀ i x cell, (start i).bind x cell = (child i).bind x cell

abbrev RecursiveBranch.Level {o : PackedOdometer} (cfg : RecursiveBranch o I Q A H R) :=
  RegistryLevel H (fun i => (cfg.child i).Slot) (fun i => (cfg.child i).Below)

abbrev RecursiveBranch.Snapshot {o : PackedOdometer} (cfg : RecursiveBranch o I Q A H R) :=
  BudgetSlot (R × List o.ChildMap) × cfg.Level

noncomputable def RecursiveBranch.spec {o : PackedOdometer} (cfg : RecursiveBranch o I Q A H R) :=
  concurrentProtocol (fun i => (cfg.child i).spec) (fun r i => cfg.charge r (cfg.cost i)) cfg.initial

def RecursiveBranch.project {o : PackedOdometer} (cfg : RecursiveBranch o I Q A H R) (s : cfg.Snapshot) : cfg.spec.State :=
  (s.1.budget.1,s.2.project (fun i => (cfg.child i).project))

def RecursiveBranch.belowAt {o : PackedOdometer} (cfg : RecursiveBranch o I Q A H R) (s : cfg.Level) (u : Void IO.RealWorld) :=
  s.ownedAt (fun i => (cfg.child i).belowAt) u

/-- Every reachable name is distinct in its local scope. Every child
    carries the checked input binding and its own recursive invariant. -/
def RecursiveBranch.aligned {o : PackedOdometer} (cfg : RecursiveBranch o I Q A H R)
    (x : ValidInput o.input.domain) (s : cfg.Level) : Prop :=
  DistinctLiveHandles s.ownedSpine.names ∧ ∀ e ∈ s,
    e.2.binding.queryable = (cfg.child e.1).bind x e.2.binding.cell ∧ (cfg.child e.1).aligned x e.2.state.2

/-- The ambient observation is relative to the complete path from the
    original root, not just the sibling cells of the selected node. -/
structure RecursiveBranch.Context {o : PackedOdometer} (cfg : RecursiveBranch o I Q A H R) where
  x : ValidInput o.input.domain
  owner : LiveBinding H (BudgetSlot (R × List o.ChildMap))
  bound : owner.queryable = o.bindFilterState cfg.radius x.val x.property cfg.charge owner.cell
  state : cfg.Snapshot
  ambient : Void IO.RealWorld → Prop
  live : Prop

def RecursiveBranch.Context.atWorld {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R}
    (ctx : cfg.Context) (t : cfg.Snapshot) (u : Void IO.RealWorld) : Prop :=
  (ctx.live → ctx.owner.mutex.atState t.1 u) ∧ cfg.belowAt t.2 u ∧ ctx.ambient u

def RecursiveBranch.Context.startFrame {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R}
    (ctx : cfg.Context) (u : Void IO.RealWorld) : Prop :=
  ctx.state.2.belowAt (fun i => (cfg.child i).belowAt) u ∧ ctx.ambient u

def RecursiveBranch.Context.routedFrame {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R}
    (ctx : cfg.Context) (k : Nat) (u : Void IO.RealWorld) : Prop :=
  (ctx.live → ctx.owner.mutex.atState ctx.state.1 u) ∧
    ctx.state.2.ownedOthersAt (fun i => (cfg.child i).belowAt) k u ∧ ctx.ambient u

theorem RecursiveBranch.Context.ffi_eq {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R}
    (ctx : cfg.Context) (p : PackedMeasurement) :
    ffiQueryableEval (.queryable ctx.owner.queryable) p =
    ffiQueryableEval (.queryable (o.bindState ctx.x.val ctx.x.property (· cfg.radius) cfg.charge ctx.owner.cell)) p := by
  rw [ctx.bound,ffiQueryableEval_bound,ffiQueryableEval_bound,o.bindFilterState_submit]

structure RecursiveBranch.Context.Start {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R} [DecidableEq H]
    (ctx : cfg.Context) (i : I) where
  liveProof : ctx.live
  plan : RegistrySnapshot.StartPlan (ctx.state.1,ctx.state.2.ownedSpine) i (cfg.start i) cfg.charge (cfg.cost i)
    ctx.owner.cell ctx.owner.mutex
  entry : ctx.startFrame plan.before
  frame : RegistryStartFrame ctx.owner.cell (cfg.start i).initial ctx.startFrame

/-- One actual start result, before choosing a projection. In the
    admitted case the precise allocated closure and empty new subtree
    are registered; in the denied case the input snapshot is unchanged. -/
def RecursiveBranch.Context.Start.Returned {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R} [DecidableEq H]
    {ctx : cfg.Context} {i : I} (call : ctx.Start i) (t : cfg.Snapshot) (a : ConcurrentAnswer A)
    (u : Void IO.RealWorld) : Prop :=
  let eval := ffiQueryableEval (.queryable ctx.owner.queryable) (cfg.start i).packed call.plan.before
  ctx.atWorld t u ∧
  ((cfg.charge ctx.state.1.budget.1 (cfg.cost i) = none ∧ t = ctx.state ∧ a = none ∧
    eval = .error Error.failedFunction.code u) ∨
   ∃ cell next,
    let b : LiveBinding H (cfg.child i).Slot := ⟨call.plan.alloc.name cell,(cfg.start i).bind ctx.x cell,cell,call.plan.alloc.mutex cell⟩
    cfg.charge ctx.state.1.budget.1 (cfg.cost i) = some next ∧ a = some (.inl ctx.state.2.length) ∧
    t.1 = ⟨ctx.state.1.generation+1,false,(next,(cfg.start i).publicMap::ctx.state.1.budget.2)⟩ ∧
    t.2 = ctx.state.2 ++ [⟨i,⟨b,((cfg.start i).initial,(cfg.child i).empty),1⟩⟩] ∧
    eval = .ok (.queryable b.queryable) u ∧ DistinctLiveHandles t.2.ownedSpine.names ∧
    resolveLogicalHandle t.2.ownedSpine.names b.name = some ctx.state.2.length)

noncomputable def RecursiveBranch.Context.Start.observe {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R} [DecidableEq H]
    {ctx : cfg.Context} {i : I} (call : ctx.Start i) :
    RegistryObservation cfg.project (cfg.spec.step ctx.x (cfg.project ctx.state) (.inl i))
      (fun t a => ∃ u, call.Returned t a u) := by
  classical
  let plan := call.plan.withFrame ctx.startFrame call.frame call.entry
  have atom : ∃ (t : cfg.Snapshot) (a : ConcurrentAnswer A),
      cfg.spec.step ctx.x (cfg.project ctx.state) (.inl i) = Law.dirac (cfg.project t,a) ∧ ∃ u, call.Returned t a u := by
    obtain ⟨t,a,post⟩ := plan.exists_returned (A := A) ctx.x (· cfg.radius) (cfg.prepared i)
    rcases post with ⟨denied,_,_,u,actual,⟨here,below,ambient⟩,live⟩ |
      ⟨cell,u,next,admitted,_,slot,tree,actual,⟨here,below,ambient⟩,live,valid,named⟩
    · refine ⟨ctx.state,none,?_,u,⟨fun _ => here,⟨live,below⟩,ambient⟩,Or.inl ⟨denied,rfl,rfl,?_⟩⟩
      · simp only [RecursiveBranch.spec,concurrentProtocol,concurrentStep,RecursiveBranch.project,denied]
      · rw [ctx.ffi_eq]
        exact actual
    · let b : LiveBinding H (cfg.child i).Slot := ⟨plan.alloc.name cell,(cfg.start i).bind ctx.x cell,cell,plan.alloc.mutex cell⟩
      let fresh : RegistryNode H (cfg.child i).Slot (cfg.child i).Below := ⟨b,((cfg.start i).initial,(cfg.child i).empty),1⟩
      let cs := ctx.state.2 ++ [⟨i,fresh⟩]
      refine ⟨(t.1,cs),some (.inl ctx.state.2.length),?_,u,⟨fun _ => here,?_,ambient⟩,
        Or.inr ⟨cell,next,admitted,rfl,slot,rfl,?_,?_,?_⟩⟩
      · simp only [RecursiveBranch.spec,concurrentProtocol,concurrentStep,RecursiveBranch.project,admitted,cs,fresh,
          RegistryLevel.project,List.map_append,List.map_cons,List.map_nil,List.length_map,slot,(cfg.child i).init_eq,
          cfg.initialized,Law.dirac_push]
      · exact RegistryLevel.ownedAt_append _ _ i fresh u (Nat.succ_ne_zero 0)
          (by simpa only [tree] using live) below ((cfg.child i).emptyAt u)
      · rw [ctx.ffi_eq]
        exact actual
      · rw [tree] at valid
        simpa [cs,fresh,RegistryLevel.ownedSpine] using valid
      · rw [tree] at named
        simp only [RegistryLevel.ownedSpine,List.length_map] at named
        simpa [cs,fresh,RegistryLevel.ownedSpine,b,plan,RegistrySnapshot.StartPlan.withFrame] using named
  let t := Classical.choose atom
  let a := Classical.choose (Classical.choose_spec atom)
  exact RegistryObservation.deterministic cfg.project _ _ t a (Classical.choose_spec (Classical.choose_spec atom)).1
    (Classical.choose_spec (Classical.choose_spec atom)).2

/-- At a live route, the child's plan receives the ancestor root and
    every untouched sibling subtree as its ambient frame. Applying this
    rule recursively does not require a mutex over any subtree. -/
inductive RecursiveBranch.Context.Plan {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R} [DecidableEq H]
    (ctx : cfg.Context) : ConcurrentQuery I Q → Type where
  | start (i : I) (call : ctx.Start i) : Plan ctx (.inl i)
  | routed (k : Nat) (q : Q) (i : I) (node : RegistryNode H (cfg.child i).Slot (cfg.child i).Below)
      (hit : ctx.state.2[k]? = some ⟨i,node⟩) (valid : DistinctLiveHandles ctx.state.2.ownedSpine.names)
      (bound : node.binding.queryable = (cfg.child i).bind ctx.x node.binding.cell)
      (call : (cfg.child i).Plan ctx.x node.binding bound node.IsLive node.state q (ctx.routedFrame k)) : Plan ctx (.inr (k,q))
  | missing (k : Nat) (q : Q) (absent : ctx.state.2[k]? = none) (w : Void IO.RealWorld)
      (still : ctx.atWorld ctx.state w) : Plan ctx (.inr (k,q))

/-- The selected name reaches its actual captured closure. The child
    plan may continue routing or submit an actual packed request there. -/
theorem RecursiveBranch.Context.route {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R} [DecidableEq H]
    (ctx : cfg.Context) (k : Nat) (i : I) (node : RegistryNode H (cfg.child i).Slot (cfg.child i).Below)
    (hit : ctx.state.2[k]? = some ⟨i,node⟩) (valid : DistinctLiveHandles ctx.state.2.ownedSpine.names)
    (live : node.IsLive) (p : PackedMeasurement) :
    ((resolveLogicalHandle ctx.state.2.ownedSpine.names node.binding.name).bind (fun j => ctx.state.2.ownedSpine[j]?.bind fun e =>
      e.2.binding.map (fun b => ffiQueryableEval (.queryable b.queryable) p))) =
    some (ffiQueryableEval (.queryable node.binding.queryable) p) := by
  apply ctx.state.2.ownedSpine.route valid _ k i node.state.1 node.binding _ rfl p
  simp [RegistryLevel.ownedSpine,List.getElem?_map,hit,live]

def RecursiveBranch.Context.Plan.Returned {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R} [DecidableEq H]
    {ctx : cfg.Context} {q : ConcurrentQuery I Q} (plan : ctx.Plan q) (t : cfg.Snapshot) (a : ConcurrentAnswer A)
    (u : Void IO.RealWorld) : Prop :=
  match plan with
  | .start _ call => call.Returned t a u
  | .routed k _ _ node _ _ _ call => ∃ next reply, a = some (.inr reply) ∧
      t = (ctx.state.1,ctx.state.2.set k ⟨_,{node with state := next}⟩) ∧ (cfg.child _).Returned call next reply u
  | .missing _ _ _ w _ => t = ctx.state ∧ a = none ∧ u = w

theorem RecursiveBranch.Context.Plan.frames {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R} [DecidableEq H]
    {ctx : cfg.Context} {q : ConcurrentQuery I Q} (plan : ctx.Plan q) {t : cfg.Snapshot} {a : ConcurrentAnswer A}
    {u : Void IO.RealWorld} (h : plan.Returned t a u) : ctx.atWorld t u := by
  cases plan with
  | start i call => exact h.1
  | routed k q i node hit valid bound call =>
    obtain ⟨next,reply,_,rfl,localPost⟩ := h
    obtain ⟨localRoot,below,here,others,ambient⟩ := (cfg.child i).frames call localPost
    exact ⟨here,RegistryLevel.ownedAt_set ctx.state.2 _ k i {node with state := next} u others localRoot below,ambient⟩
  | missing k q absent w still =>
    obtain ⟨rfl,_,rfl⟩ := h
    exact still

/-- A route or client denial never updates the intermediate root slot.
    Starting there requires a live token. -/
theorem RecursiveBranch.Context.Plan.freezes {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R} [DecidableEq H]
    {ctx : cfg.Context} {q : ConcurrentQuery I Q} (plan : ctx.Plan q) {t : cfg.Snapshot} {a : ConcurrentAnswer A}
    {u : Void IO.RealWorld} (dead : ¬ctx.live) (post : plan.Returned t a u) : t.1 = ctx.state.1 := by
  cases plan with
  | start i call => exact (dead call.liveProof).elim
  | routed k q i node hit valid bound call =>
    obtain ⟨_,_,_,rfl,_⟩ := post
    rfl
  | missing k q absent w still => exact congrArg Prod.fst post.1

theorem RecursiveBranch.Context.Plan.preserves {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R} [DecidableEq H]
    {ctx : cfg.Context} {q : ConcurrentQuery I Q} (plan : ctx.Plan q) {t : cfg.Snapshot} {a : ConcurrentAnswer A}
    {u : Void IO.RealWorld} (prior : cfg.aligned ctx.x ctx.state.2) (post : plan.Returned t a u) :
    cfg.aligned ctx.x t.2 := by
  cases plan with
  | start i call =>
    rcases post.2 with ⟨_,rfl,_⟩ | ⟨cell,next,_,_,_,tree,_,valid,_⟩
    · exact prior
    · refine ⟨valid,?_⟩
      rw [tree]
      intro e he
      rcases List.mem_append.mp he with old | new
      · exact prior.2 e old
      · obtain rfl := List.mem_singleton.mp new
        exact ⟨cfg.stored i ctx.x cell,(cfg.child i).emptyAligned ctx.x⟩
  | routed k q i node hit valid bound call =>
    obtain ⟨t',reply,_,rfl,h⟩ := post
    refine ⟨?_,?_⟩
    · change DistinctLiveHandles (RegistryLevel.ownedSpine (ctx.state.2.set k ⟨i,{node with state := t'}⟩)).names
      rw [ctx.state.2.ownedNames_set_state k i node hit t']
      exact prior.1
    · intro e he
      rcases List.mem_or_eq_of_mem_set he with old | new
      · exact prior.2 e old
      · subst e
        have old := (prior.2 ⟨i,node⟩ (List.mem_of_getElem? hit)).2
        exact ⟨bound,(cfg.child i).preserves call old h⟩
  | missing k q absent w still =>
    obtain ⟨rfl,_,_⟩ := post
    exact prior

noncomputable def RecursiveBranch.Context.Plan.observe {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R} [DecidableEq H]
    {ctx : cfg.Context} {q : ConcurrentQuery I Q} (plan : ctx.Plan q) :
    RegistryObservation cfg.project (cfg.spec.step ctx.x (cfg.project ctx.state) q)
      (fun t a => ∃ u, plan.Returned t a u) := by
  cases plan with
  | start i call => exact call.observe
  | routed k q i node hit valid bound call =>
    refine (ctx.state.2.observeRouted (fun j => (cfg.child j).spec) (fun j => (cfg.child j).project)
      (fun r j => cfg.charge r (cfg.cost j)) cfg.initial (fun z : BudgetSlot (R × List o.ChildMap) => z.budget.1)
      ctx.state.1 ctx.x k i node hit q ((cfg.child i).observe call)).weaken ?_
    rintro t a ⟨next,reply,eq,up,world,actual⟩
    exact ⟨world,next,reply,eq,up,actual⟩
  | missing k q absent w still =>
    apply RegistryObservation.deterministic _ _ _ ctx.state none _ ⟨w,rfl,rfl,rfl⟩
    simp only [RecursiveBranch.spec,concurrentProtocol,concurrentStep,RecursiveBranch.project,RegistryLevel.project,
      List.getElem?_map,absent,Option.map_none]

/-- Close the native observation interface under a layer of checked
    filter starts and live routing. This may be applied any finite
    number of times, with no change to the native dispatcher. -/
noncomputable def RecursiveBranch.node {o : PackedOdometer} (cfg : RecursiveBranch o I Q A H R) [DecidableEq H] :
    RecursiveNode (ValidInput o.input.domain) (ConcurrentQuery I Q) (ConcurrentAnswer A) H where
  Slot := BudgetSlot (R × List o.ChildMap)
  Below := cfg.Level
  initial := BudgetSlot.initial (cfg.initial,[])
  empty := []
  bind x := o.bindFilterState cfg.radius x.val x.property cfg.charge
  belowAt := cfg.belowAt
  emptyAt _ := by
    constructor <;> intro e he <;> cases he
  aligned := cfg.aligned
  emptyAligned _ := by
    exact ⟨by
      intro i j name h
      simp [RegistryLevel.ownedSpine,LiveRegistry.names] at h,by
      intro e he
      cases he⟩
  spec := cfg.spec
  project := cfg.project
  init_eq _ := rfl
  Plan x b bound live s q frame := (⟨x,b,bound,s,frame,live⟩ : cfg.Context).Plan q
  Returned {_ _ _ _ _ _ _} call t a u := call.Returned t a u
  frames := by
    intro x b bound live s q frame call t a u h
    exact call.frames h
  freezes := by
    intro x b bound live s q frame call t a u dead post
    exact call.freezes dead post
  preserves := by
    intro x b bound live s q frame call t a u prior h
    exact call.preserves prior h
  observe := by
    intro x b bound live s q frame call
    exact call.observe

/-- Pack an intermediate branch using the existing bound-filter
    executable. These equalities supply the two child-initialization
    obligations for the enclosing layer. -/
def RecursiveBranch.startRequest {o : PackedOdometer} (cfg : RecursiveBranch o I Q A H R)
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee)
    (key : (packOdometerFilter o cfg.radius cfg.initial cfg.charge privacy).input = o.input.kind)
    (checked : let m : o.input.kind.Meas Value := key ▸ (packOdometerFilter o cfg.radius cfg.initial cfg.charge privacy).value
      o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ()) :
    SerialChildRequest o (BudgetSlot (R × List o.ChildMap)) :=
  .filter o cfg.radius cfg.initial cfg.charge privacy key checked

theorem RecursiveBranch.startRequest_initialized {o : PackedOdometer} (cfg : RecursiveBranch o I Q A H R) [DecidableEq H]
    {privacy key checked} : (cfg.startRequest privacy key checked).initial = cfg.node.initial := rfl

theorem RecursiveBranch.startRequest_stored {o : PackedOdometer} (cfg : RecursiveBranch o I Q A H R) [DecidableEq H]
    {privacy key checked} (x : ValidInput o.input.domain) (cell : Std.Mutex (BudgetSlot (R × List o.ChildMap))) :
    (cfg.startRequest privacy key checked).bind x cell = cfg.node.bind x cell := rfl

/-- The scheduler supplies conditional plans and compatibility of
    supported returned observations. The same physical root remains
    bound for the entire interaction. There is no assumed transcript law. -/
structure RecursiveRegistryRuntime (node : RecursiveNode X Q A H) where
  root : X → LiveBinding H node.Slot
  bound : ∀ x, (root x).queryable = node.bind x (root x).cell
  ready : X → History Q A → node.Slot × node.Below → Prop
  afterRoot : ∀ x, ready x [] (node.initial,node.empty)
  call : ∀ x h s q, ready x h s → node.Plan x (root x) (bound x) True s q (fun _ => True)
  after : ∀ x h s q (entry : ready x h s) t a u, node.Returned (call x h s q entry) t a u → ready x ((q,a)::h) t

noncomputable def RecursiveRegistryRuntime.execution {node : RecursiveNode X Q A H}
    (run : RecursiveRegistryRuntime node) : RegistryExecution node.spec node.project where
  seed _ := (node.initial,node.empty)
  init_eq := node.init_eq
  ready := run.ready
  init_ready := run.afterRoot
  call x h s q entry := (node.observe (run.call x h s q entry)).weaken (fun t a ⟨u,h⟩ => run.after x _ s q entry t a u h)

/-- Every nonzero prefix retains checked bindings and distinct live
    names at every depth of the observed tree. -/
theorem RecursiveRegistryRuntime.prefix_aligned {node : RecursiveNode X Q A H}
    (run : RecursiveRegistryRuntime node) (fallback : A) (x : X) (h stored : History Q A) (s : node.Slot × node.Below)
    (nz : (run.execution.protocol fallback).prefixState x h (stored,s) ≠ 0) : node.aligned x s.2 := by
  apply (run.execution.prefix_induction fallback x (fun _ s => node.aligned x s.2) (node.emptyAligned x) ?_ h stored s nz).2.2
  intro h prior q ready out a old nonzero
  let call := run.call x h prior q ready
  obtain ⟨u,post⟩ := (node.observe call).support out a nonzero
  exact node.preserves call old post

/-- Arbitrary finite adaptive views for iterated supported native
    registry layers, under the serial runtime and fresh entropy contract. -/
theorem RecursiveRegistryRuntime.view_eq {node : RecursiveNode X Q A H} (run : RecursiveRegistryRuntime node)
    (fallback : A) (x : X) (analyst : Analyst Q A) (n : Nat) :
    (run.execution.protocol fallback).view x analyst n = node.spec.view x analyst n :=
  run.execution.view_eq fallback x analyst n

theorem RecursiveRegistryRuntime.transcriptPrivate {node : RecursiveNode X Q A H} (run : RecursiveRegistryRuntime node)
    (fallback : A) (x y : X) (g : PrivacyGuarantee) (bound : node.spec.TranscriptPrivate x y g) :
    (run.execution.protocol fallback).TranscriptPrivate x y g := by
  intro analyst n
  rw [run.view_eq fallback x analyst n,run.view_eq fallback y analyst n]
  exact bound analyst n

/-- Preserve the same verified good protocol for all analysts and finite
    horizons; the constructor does not replace it with a per-view bound. -/
theorem RecursiveRegistryRuntime.strongMixture {node : RecursiveNode X Q A H} (run : RecursiveRegistryRuntime node)
    (fallback : A) (x y : X) (h : node.spec.StrongMixture x y delta core) :
    (run.execution.protocol fallback).StrongMixture x y delta core :=
  run.execution.strongMixture fallback x y h

end OpenDP.Dynamic
