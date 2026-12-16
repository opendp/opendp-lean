module

public import OpenDP.Dynamic.RegistryExecution

@[expose] public section

namespace OpenDP.Dynamic

set_option warningAsError true

local instance serialRegistryDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance serialRegistryMetric (k : SpaceKey) : Metric k.M := k.metricInst

/-- Public start catalogue and request adapter for an odometer-backed
    root with filter and fixed-budget children. Costs are those obtained
    by the checked native preparation, not by a second accountant. -/
structure SerialRegistryConfig (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (I Q R C : Type) where
  modes : I → BudgetChildMode
  request : Q → SerialRequest o (· d)
  prepare : o.ChildMap → Except Error C
  charge : R → C → Option R
  initial : R
  cost : I → C
  start : ∀ i, SerialChildRequest o (modes i).Slot
  startsInitialized : ∀ i, (start i).initial = BudgetSlot.initial (modes i).initial
  startsPrepared : ∀ i, prepare (start i).publicMap = .ok (cost i)

noncomputable def SerialRegistryConfig.spec {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (cfg : SerialRegistryConfig o d I Q R C) :
    Protocol (ValidInput o.input.domain) (ConcurrentQuery I Q) (ConcurrentAnswer (Option Value)) :=
  concurrentProtocol (fun i => (cfg.modes i).protocol cfg.request) (fun r i => cfg.charge r (cfg.cost i)) cfg.initial

abbrev SerialRegistryConfig.Snapshot {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (cfg : SerialRegistryConfig o d I Q R C) (H : Type) := RegistrySnapshot o R H (fun i => (cfg.modes i).Slot)

def SerialRegistryConfig.project {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (cfg : SerialRegistryConfig o d I Q R C) {H : Type} (s : cfg.Snapshot H) : cfg.spec.State :=
  s.project (fun i => (cfg.modes i).project)

def SerialRegistryConfig.seed {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (cfg : SerialRegistryConfig o d I Q R C) {H : Type} : cfg.Snapshot H :=
  (BudgetSlot.initial (cfg.initial,[]),[])

/-- Logical serial call boundaries after the checked root allocation.
    Plans are conditional on the full preceding transcript and the
    retained concrete cells. `after*` supplies compatibility with the
    next boundary for actual supported returned observations. No plan
    specifies a start probability, an output distribution, or a transcript
    guarantee. Out-of-range logical indices are handled by the client. -/
structure SerialRegistryRuntime {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (cfg : SerialRegistryConfig o d I Q R C) (H : Type) [DecidableEq H] where
  root : ValidInput o.input.domain → Std.Mutex (BudgetSlot (R × List o.ChildMap))
  mutex : ∀ x, SerialMutex (root x)
  ready : ValidInput o.input.domain → History (ConcurrentQuery I Q) (ConcurrentAnswer (Option Value)) →
    cfg.Snapshot H → Prop
  afterRoot : ∀ x, ready x [] cfg.seed
  start : ∀ x h (s : cfg.Snapshot H) i, ready x h s →
    s.StartPlan i (cfg.start i) cfg.charge (cfg.cost i) (root x) (mutex x)
  query : ∀ x h (s : cfg.Snapshot H) k q, ready x h s → s.2[k]? ≠ none →
    s.QueryPlan cfg.modes (root x) (mutex x) x k (cfg.request q)
  afterStart : ∀ x h s i (entry : ready x h s) t a,
    (start x h s i entry).Returned x cfg.prepare t a → ready x (((.inl i),a)::h) t
  afterQuery : ∀ x h s k q (entry : ready x h s) (present : s.2[k]? ≠ none) t a,
    (query x h s k q entry present).Returned t a → ready x (((.inr (k,q)),a)::h) t
  afterMissing : ∀ x h s k q, ready x h s → s.2[k]? = none → ready x (((.inr (k,q)),none)::h) s

/-- Build a finite observation process from the actual boundary kernels.
    No native scheduler, allocator, or release algorithm is executed by
    this proof construction. -/
noncomputable def SerialRegistryRuntime.execution {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : SerialRegistryConfig o d I Q R C} [DecidableEq H] (run : SerialRegistryRuntime cfg H) :
    RegistryExecution cfg.spec (cfg.project (H := H)) where
  seed _ := cfg.seed
  init_eq _ := rfl
  ready := run.ready
  init_ready := run.afterRoot
  call x h s ask entry := by
    cases ask with
    | inl i =>
      exact (RegistrySnapshot.observeStart cfg.modes cfg.request cfg.prepare cfg.charge cfg.cost cfg.initial
        x s (run.root x) (run.mutex x) i (cfg.start i) (cfg.startsInitialized i) (cfg.startsPrepared i)
        (run.start x h s i entry)).weaken (run.afterStart x h s i entry)
    | inr kq =>
      obtain ⟨k,q⟩ := kq
      cases hit : s.2[k]? with
      | none =>
        refine (RegistrySnapshot.observeMissing cfg.modes cfg.request (fun r i => cfg.charge r (cfg.cost i))
          cfg.initial x s k q hit).weaken ?_
        rintro t a ⟨rfl,rfl⟩
        exact run.afterMissing x h _ k q entry hit
      | some e =>
        have present : s.2[k]? ≠ none := by simp [hit]
        let plan := run.query x h s k q entry present
        exact (RegistrySnapshot.observeQuery cfg.modes cfg.request (fun r i => cfg.charge r (cfg.cost i))
          cfg.initial x s (run.root x) (run.mutex x) plan.mode k plan.slot q plan.run plan.hit plan.frame).weaken
          (run.afterQuery x h s k q entry present)

/-- For any finite adaptive analyst, the observed native starts and
    routed submissions have exactly the verified concurrent view. This
    holds for a growing roster, not for a native freeing operation,
    deeper interactive requests, arbitrary report scheduling, or races. -/
theorem SerialRegistryRuntime.view_eq {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : SerialRegistryConfig o d I Q R C} [DecidableEq H] (run : SerialRegistryRuntime cfg H)
    (x : ValidInput o.input.domain) (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer (Option Value)))
    (n : Nat) : (run.execution.protocol none).view x analyst n = cfg.spec.view x analyst n :=
  run.execution.view_eq none x analyst n

/-- Transfer a verified privacy guarantee for this configured root and
    family. Realized accounting for an uncapped root is not such a bound. -/
theorem SerialRegistryRuntime.transcriptPrivate {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : SerialRegistryConfig o d I Q R C} [DecidableEq H] (run : SerialRegistryRuntime cfg H)
    (x y : ValidInput o.input.domain) (g : PrivacyGuarantee) (h : cfg.spec.TranscriptPrivate x y g) :
    (run.execution.protocol none).TranscriptPrivate x y g := by
  intro analyst n
  rw [run.view_eq x analyst n,run.view_eq y analyst n]
  exact h analyst n

/-- Preserve the same good protocol witness, rather than manufacturing a
    strong certificate from a per-view approximate guarantee. -/
theorem SerialRegistryRuntime.strongMixture {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : SerialRegistryConfig o d I Q R C} [DecidableEq H] (run : SerialRegistryRuntime cfg H)
    (x y : ValidInput o.input.domain) (h : cfg.spec.StrongMixture x y delta core) :
    (run.execution.protocol none).StrongMixture x y delta core :=
  run.execution.strongMixture none x y h

end OpenDP.Dynamic
