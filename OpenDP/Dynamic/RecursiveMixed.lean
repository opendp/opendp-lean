module

public import OpenDP.Dynamic.RecursiveRegistry
import OpenDP.Dynamic.SerialTranscript

@[expose] public section

open MeasureTheory

namespace OpenDP.Dynamic

set_option warningAsError true

local instance mixedBranchDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance mixedBranchMetric (k : SpaceKey) : Metric k.M := k.metricInst

/-- Root submissions use the same checked request as a serial filter.
    The other branch uses the existing start/route dispatcher. -/
abbrev RecursiveBranch.MixedQuery (I Q P : Type) := ConcurrentQuery I Q ⊕ P

abbrev RecursiveBranch.MixedAnswer (A : Type) := ConcurrentAnswer A ⊕ Option Value

namespace RecursiveBranch

variable {o : PackedOdometer} (cfg : RecursiveBranch o I Q A H R)

/-- A direct release spends from the very same root budget as a child
    start, but leaves the whole subtree registry untouched. -/
noncomputable def mixedSpec {P : Type} (catalogue : P → SerialRequest o (· cfg.radius)) :
    Protocol (ValidInput o.input.domain) (MixedQuery I Q P) (MixedAnswer A) where
  State := cfg.spec.State
  init := cfg.spec.init
  step x s
    | .inl q => (cfg.spec.step x s q).push fun (t,a) => (t,.inl a)
    | .inr q => (((BudgetChildMode.filter o cfg.initial cfg.charge).protocol catalogue).step x s.1 q).push
        fun (r,a) => ((r,s.2),.inr a)
  init_probability := cfg.spec.init_probability
  step_probability x s
    | .inl q => Law.push_probability _ (cfg.spec.step_probability x s q) _
    | .inr q => Law.push_probability _ (((BudgetChildMode.filter o cfg.initial cfg.charge).protocol catalogue).step_probability x s.1 q) _

variable {cfg}

/-- The direct call uses the actual bound root, not a newly allocated
    filter. Its frame includes every existing subtree and the ambient heap. -/
structure Context.Direct (ctx : cfg.Context) (q : SerialRequest o (· cfg.radius)) where
  liveProof : ctx.live
  before : Entropy.Stream → Void IO.RealWorld
  localLaw : submissionStepLaw ctx.owner.mutex (ctx.owner.queryable.submit q.packed) before =
    budgetFinalizedLaw (cfg.charge ctx.state.1.budget.1 q.cost) (q.sampler ctx.x).law ctx.state.1
      (fun next => ⟨ctx.state.1.generation+1,false,(next,q.publicMap::ctx.state.1.budget.2)⟩)
  frame : ∀ᵐ ω ∂Entropy.iid, ∀ a u,
    ctx.owner.queryable.submit q.packed (before ω) = submissionResponse a u → cfg.belowAt ctx.state.2 u ∧ ctx.ambient u

/-- Build a direct plan from the existing serial filter call theorem.
    The supplied runtime must use the root's actual binding; the only
    additional frame is preservation of its already installed subtrees. -/
noncomputable def Context.Direct.ofFilter {ctx : cfg.Context} (q : SerialRequest o (· cfg.radius))
    (run : SerialOdometerRuntime o (· cfg.radius) cfg.charge) (s : SerialBudgetState o R)
    (sameSlot : serialSlot s = ctx.state.1) (live : ctx.live)
    (sameBinding : (BudgetChildMode.filterCall run cfg.initial ctx.x s q ctx.owner.name).binding = ctx.owner)
    (frame : ∀ᵐ ω ∂Entropy.iid, ∀ a u,
      ctx.owner.queryable.submit q.packed (run.before ctx.x s q ω) = submissionResponse a u →
      cfg.belowAt ctx.state.2 u ∧ ctx.ambient u) : ctx.Direct q where
  liveProof := live
  before := run.before ctx.x s q
  localLaw := by
    rw [← sameSlot,← sameBinding]
    change submissionStepLaw (run.mutex ctx.x)
      ((o.bindFilterState cfg.radius ctx.x.val ctx.x.property cfg.charge (run.cell ctx.x)).submit q.packed) _ = _
    rw [o.bindFilterState_submit,run.submission_step_eq]
    cases h : cfg.charge s.2.1 q.cost <;> simp [serialSlot,budgetFinalizedLaw,h]
  frame := frame

/-- Exact finalized root state for a supported direct submission. -/
def Context.directFinalized (ctx : cfg.Context) (q : SerialRequest o (· cfg.radius))
    (t : BudgetSlot (R × List o.ChildMap)) (a : Option Value) : Prop :=
  match cfg.charge ctx.state.1.budget.1 q.cost with
  | none => t = ctx.state.1 ∧ a = none
  | some next => t = ⟨ctx.state.1.generation+1,false,(next,q.publicMap::ctx.state.1.budget.2)⟩ ∧ a.isSome

def Context.Direct.Returned {ctx : cfg.Context} {q} (plan : ctx.Direct q)
    (t : cfg.Snapshot) (a : Option Value) (u : Void IO.RealWorld) : Prop :=
  t.2 = ctx.state.2 ∧ ctx.owner.mutex.atState t.1 u ∧ (cfg.belowAt ctx.state.2 u ∧ ctx.ambient u) ∧
    ctx.directFinalized q t.1 a ∧ ∃ ω, ctx.owner.queryable.submit q.packed (plan.before ω) = submissionResponse a u

/-- The supported direct return is from `ffiQueryableEval` on the
    actual root, including the native denial error code. -/
theorem Context.Direct.ffi_return {ctx : cfg.Context} {q} {plan : ctx.Direct q}
    {t : cfg.Snapshot} {a : Option Value} {u : Void IO.RealWorld} (ret : plan.Returned t a u) :
    ∃ ω, ffiQueryableEval (.queryable ctx.owner.queryable) q.packed (plan.before ω) = nativeSubmissionResponse a u := by
  obtain ⟨ω,call⟩ := ret.2.2.2.2
  refine ⟨ω,?_⟩
  rw [ffiQueryableEval_bound]
  exact (adapt_submission_iff _ _ _ _).mpr call

/-- Derive the direct call's observation without projecting away the
    finalized ledger or the original return witness. -/
noncomputable def Context.Direct.observe {P : Type} {ctx : cfg.Context}
    (catalogue : P → SerialRequest o (· cfg.radius)) (q : P) (plan : ctx.Direct (catalogue q)) :
    RegistryObservation cfg.project ((cfg.mixedSpec catalogue).step ctx.x (cfg.project ctx.state) (.inr q))
      (fun t a => ∃ u b, a = .inr b ∧ plan.Returned t b u) := by
  let action := ctx.owner.queryable.submit (catalogue q).packed
  let raw := observedSubmissionStepLaw (fun t u => ctx.owner.mutex.atState t u ∧ (cfg.belowAt ctx.state.2 u ∧ ctx.ambient u)) action plan.before
  let lift := fun (z : BudgetSlot (R × List o.ChildMap) × Option Value) =>
    ((z.1,ctx.state.2),(Sum.inr z.2 : MixedAnswer A))
  refine ⟨raw.push lift,?_,?_⟩
  · rw [Law.push_comp,show raw = submissionStepLaw ctx.owner.mutex action plan.before from
      observedSubmissionStepLaw.frame_eq ctx.owner.mutex action _ _ plan.frame]
    dsimp only [action]
    rw [plan.localLaw]
    change _ = (((BudgetChildMode.filter o cfg.initial cfg.charge).protocol catalogue).step ctx.x
      ctx.state.1.budget.1 q).push _
    simp only [budgetFinalizedLaw,BudgetChildMode.protocol,budgetProtocol,BudgetChildMode.filter]
    cases cfg.charge ctx.state.1.budget.1 (catalogue q).cost <;> simp only [Law.dirac_push,Law.push_comp] <;> rfl
  · intro t a nz
    obtain ⟨⟨s,b⟩,eq,mass⟩ := RegistryObservation.witness_of_push (p := raw) (f := lift) nz
    obtain ⟨ω,u,⟨atSlot,fr⟩,actual⟩ := observedSubmissionStepLaw.witness (show raw (s,b) ≠ 0 from mass)
    have final : ctx.directFinalized (catalogue q) s b := by
      rw [show raw = submissionStepLaw ctx.owner.mutex (ctx.owner.queryable.submit (catalogue q).packed) plan.before from
        observedSubmissionStepLaw.frame_eq ctx.owner.mutex action _ _ plan.frame,plan.localLaw] at mass
      cases h : cfg.charge ctx.state.1.budget.1 (catalogue q).cost with
      | none =>
        classical
        have same : (ctx.state.1,none) = (s,b) := by
          by_contra ne
          apply mass
          simp only [budgetFinalizedLaw,h,Law.dirac]
          exact ite_eq_right (fun eq => ne eq.symm)
        rw [Context.directFinalized,h]
        exact ⟨(Prod.mk.inj same).1.symm,(Prod.mk.inj same).2.symm⟩
      | some next =>
        simp only [budgetFinalizedLaw,h] at mass
        obtain ⟨_,same,_⟩ := RegistryObservation.witness_of_push mass
        rw [Context.directFinalized,h,← (Prod.mk.inj same).1,← (Prod.mk.inj same).2]
        exact ⟨rfl,rfl⟩
    change ((s,ctx.state.2),Sum.inr b) = (t,a) at eq
    rw [← (Prod.mk.inj eq).1,← (Prod.mk.inj eq).2]
    exact ⟨u,b,rfl,rfl,atSlot,fr,final,ω,actual⟩

variable (cfg) [DecidableEq H]

/-- Extend the proof-side recursive node, keeping the actual captured
    root closure, child routing, and heap representation unchanged. -/
noncomputable def mixedNode {P : Type} (catalogue : P → SerialRequest o (· cfg.radius)) :
    RecursiveNode (ValidInput o.input.domain) (MixedQuery I Q P) (MixedAnswer A) H where
  Slot := cfg.node.Slot
  Below := cfg.node.Below
  initial := cfg.node.initial
  empty := cfg.node.empty
  bind := cfg.node.bind
  belowAt := cfg.node.belowAt
  emptyAt := cfg.node.emptyAt
  aligned := cfg.node.aligned
  emptyAligned := cfg.node.emptyAligned
  spec := cfg.mixedSpec catalogue
  project := cfg.project
  init_eq := cfg.node.init_eq
  Plan x b bound live s q frame :=
    let ctx : cfg.Context := ⟨x,b,bound,s,frame,live⟩
    match q with
    | .inl q => ctx.Plan q
    | .inr q => ctx.Direct (catalogue q)
  Returned {_ _ _ _ _ q _} plan t a u :=
    match q with
    | .inl _ => ∃ b, a = .inl b ∧ Context.Plan.Returned plan t b u
    | .inr _ => ∃ b, a = .inr b ∧ Context.Direct.Returned plan t b u
  frames := by
    intro x b bound live s q frame plan t a u h
    cases q with
    | inl q =>
      obtain ⟨_,_,post⟩ := h
      exact Context.Plan.frames plan post
    | inr q =>
      obtain ⟨_,_,tree,here,⟨below,ambient⟩,_⟩ := h
      rw [tree]
      exact ⟨fun _ => here,below,ambient⟩
  freezes := by
    intro x b bound live s q frame plan t a u dead h
    cases q with
    | inl q =>
      obtain ⟨_,_,post⟩ := h
      exact Context.Plan.freezes plan dead post
    | inr q => exact (dead (Context.Direct.liveProof plan)).elim
  preserves := by
    intro x b bound live s q frame plan t a u prior h
    cases q with
    | inl q =>
      obtain ⟨_,_,post⟩ := h
      exact Context.Plan.preserves plan prior post
    | inr q =>
      obtain ⟨_,_,tree,_,_,_⟩ := h
      rw [tree]
      exact prior
  observe := by
    intro x b bound live s q frame plan
    cases q with
    | inl q =>
      let obs := Context.Plan.observe plan
      refine ⟨obs.law.push (fun (t,a) => (t,.inl a)),?_,?_⟩
      · change _ = (cfg.spec.step x (cfg.project s) q).push (fun (t,a) => (t,(.inl a : MixedAnswer A)))
        let keep := fun (z : cfg.Snapshot × ConcurrentAnswer A) => (cfg.project z.1,z.2)
        let tag := fun (z : cfg.spec.State × ConcurrentAnswer A) => (z.1,(.inl z.2 : MixedAnswer A))
        exact (Law.push_comp obs.law _ _).trans
          ((Law.push_comp obs.law keep tag).symm.trans (congrArg (fun p => p.push tag) obs.refines))
      · intro t a nz
        obtain ⟨⟨u,c⟩,eq,mass⟩ := RegistryObservation.witness_of_push (p := obs.law) nz
        obtain ⟨w,ret⟩ := obs.support u c mass
        change (u,Sum.inl c) = (t,a) at eq
        rw [← (Prod.mk.inj eq).1,← (Prod.mk.inj eq).2]
        exact ⟨w,c,rfl,ret⟩
    | inr q =>
      exact (Context.Direct.observe catalogue q plan).weaken (fun _ _ ⟨u,b,eq,ret⟩ => ⟨u,b,eq,ret⟩)

/-- Newest-first replay of all successful root charges. Direct releases
    add a map, but never allocate a child position. -/
def mixedRootLedger {P : Type} (catalogue : P → SerialRequest o (· cfg.radius)) :
    History (MixedQuery I Q P) (MixedAnswer A) → List o.ChildMap
  | [] => []
  | (.inl (.inl i),.inl (some (.inl _)))::h => (cfg.start i).publicMap :: mixedRootLedger catalogue h
  | (.inr q,.inr (some _))::h => (catalogue q).publicMap :: mixedRootLedger catalogue h
  | _::h => mixedRootLedger catalogue h

/-- Only admitted children occupy positions, regardless of how many
    ordinary submissions have charged the root. -/
def mixedStarts {P : Type} : History (MixedQuery I Q P) (MixedAnswer A) → Nat
  | [] => 0
  | (.inl (.inl _),.inl (some (.inl _)))::h => mixedStarts h + 1
  | _::h => mixedStarts h

def MixedRootReplayed {P : Type} (catalogue : P → SerialRequest o (· cfg.radius))
    (h : History (MixedQuery I Q P) (MixedAnswer A)) (s : cfg.Snapshot) : Prop :=
  s.1.busy = false ∧ s.1.budget.2 = cfg.mixedRootLedger catalogue h ∧
    s.1.generation = (cfg.mixedRootLedger catalogue h).length ∧ s.2.length = mixedStarts h

theorem mixed_root_replay_step {P : Type} (catalogue : P → SerialRequest o (· cfg.radius))
    {ctx : cfg.Context} {q : MixedQuery I Q P}
    (plan : (cfg.mixedNode catalogue).Plan ctx.x ctx.owner ctx.bound ctx.live ctx.state q ctx.ambient)
    {t : cfg.Snapshot} {a : MixedAnswer A} {u : Void IO.RealWorld}
    {h : History (MixedQuery I Q P) (MixedAnswer A)} (prior : cfg.MixedRootReplayed catalogue h ctx.state)
    (post : (cfg.mixedNode catalogue).Returned plan t a u) : cfg.MixedRootReplayed catalogue ((q,a)::h) t := by
  obtain ⟨idle,ledger,generation,count⟩ := prior
  cases q with
  | inl q =>
    obtain ⟨b,rfl,ret⟩ := post
    change ctx.Plan q at plan
    change plan.Returned t b u at ret
    cases plan with
    | start i call =>
      rcases ret.2 with ⟨_,rfl,rfl,_⟩ | ⟨cell,next,_,rfl,slot,tree,_⟩
      · exact ⟨idle,ledger,generation,count⟩
      · simp [MixedRootReplayed,mixedRootLedger,mixedStarts,slot,tree,ledger,generation,count]
    | routed k q i node hit valid bound call =>
      obtain ⟨next,reply,rfl,rfl,_⟩ := ret
      exact ⟨idle,ledger,generation,by simpa only [List.length_set,mixedStarts] using count⟩
    | missing k q absent w still =>
      obtain ⟨rfl,rfl,_⟩ := ret
      exact ⟨idle,ledger,generation,count⟩
  | inr q =>
    obtain ⟨b,rfl,tree,_,_,final,_⟩ := post
    change ctx.directFinalized (catalogue q) t.1 b at final
    unfold Context.directFinalized at final
    split at final
    · obtain ⟨slot,rfl⟩ := final
      exact ⟨slot.symm ▸ idle,slot.symm ▸ ledger,slot.symm ▸ generation,tree.symm ▸ count⟩
    · obtain ⟨slot,answer⟩ := final
      cases b with
      | none => cases answer
      | some b => simp [MixedRootReplayed,mixedRootLedger,mixedStarts,slot,tree,ledger,generation,count]

/-- Every supported boundary has the actual mixed root ledger. A release
    adds one entry and advances the generation, never the slot count. -/
theorem mixed_prefix_replayedRoot {P : Type} (catalogue : P → SerialRequest o (· cfg.radius))
    (run : RecursiveRegistryRuntime (cfg.mixedNode catalogue)) (x : ValidInput o.input.domain)
    (h stored : History (MixedQuery I Q P) (MixedAnswer A)) (s : cfg.Snapshot)
    (nz : (run.execution.protocol (.inr none)).prefixState x h (stored,s) ≠ 0) : cfg.MixedRootReplayed catalogue h s := by
  apply (run.execution.prefix_induction (.inr none) x (cfg.MixedRootReplayed catalogue) ?_ ?_ h stored s nz).2.2
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · intro hist prior q entry out a inv weight
    let plan := run.call x hist prior q entry
    obtain ⟨u,ret⟩ := ((cfg.mixedNode catalogue).observe plan).support out a weight
    exact cfg.mixed_root_replay_step catalogue (ctx := ⟨x,run.root x,run.bound x,prior,fun _ => True,True⟩)
      plan inv ret

/-- One arbitrary finite analyst can interleave direct submissions,
    admissions, and recursively routed calls. The runtime supplies only
    conditional local plans, not a separate mixed observation law. -/
theorem mixed_view_eq {P : Type} (catalogue : P → SerialRequest o (· cfg.radius))
    (run : RecursiveRegistryRuntime (cfg.mixedNode catalogue))
    (x : ValidInput o.input.domain) (analyst : Analyst (MixedQuery I Q P) (MixedAnswer A)) (n : Nat) :
    (run.execution.protocol (.inr none)).view x analyst n = (cfg.mixedSpec catalogue).view x analyst n :=
  run.view_eq (.inr none) x analyst n

end RecursiveBranch
end OpenDP.Dynamic
