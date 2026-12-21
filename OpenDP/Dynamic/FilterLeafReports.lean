module

public import OpenDP.Dynamic.DescendantReports

@[expose] public section

open MeasureTheory

namespace OpenDP.Dynamic

set_option warningAsError true

local instance leafReportDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance leafReportMetric (k : SpaceKey) : Metric k.M := k.metricInst

/-- Attach information proved on nonzero raw atoms without changing the
    observed law, its projection, or the execution of any native call. -/
noncomputable def RecursiveNode.withPostcondition (node : RecursiveNode X Q A H)
    (condition : ∀ {x b bound live s q frame}, node.Plan x b bound live s q frame → Prop)
    (post : ∀ {x b bound live s q frame}, node.Plan x b bound live s q frame → node.Slot × node.Below → A → Prop)
    (provePost : ∀ {x b bound live s q frame} (p : node.Plan x b bound live s q frame), condition p →
      ∀ t a, (node.observe p).law (t,a) ≠ 0 → post p t a) : RecursiveNode X Q A H where
  Slot := node.Slot
  Below := node.Below
  initial := node.initial
  empty := node.empty
  bind := node.bind
  belowAt := node.belowAt
  emptyAt := node.emptyAt
  aligned := node.aligned
  emptyAligned := node.emptyAligned
  spec := node.spec
  project := node.project
  init_eq := node.init_eq
  Plan x b bound live s q frame := {p : node.Plan x b bound live s q frame // condition p}
  Returned {_ _ _ _ _ _ _} p t a u := node.Returned p.val t a u ∧ post p.val t a
  frames := by
    intro x b bound live s q frame p t a u h
    exact node.frames p.val h.1
  freezes := by
    intro x b bound live s q frame p t a u dead h
    exact node.freezes p.val dead h.1
  preserves := by
    intro x b bound live s q frame p t a u prior h
    exact node.preserves p.val prior h.1
  observe := by
    intro x b bound live s q frame p
    let obs := node.observe p.val
    refine ⟨obs.law,obs.refines,?_⟩
    intro t a nz
    obtain ⟨u,h⟩ := obs.support t a nz
    exact ⟨u,h,provePost p.val p.property t a nz⟩

structure FilterLeafReportsConfig (o : PackedOdometer) (Q R : Type) where
  radius : Metric.Distance o.input.kind.M
  initial : R
  charge : R → PrivacyGuarantee → Option R
  request : Q → SerialRequest o (· radius)

noncomputable def FilterLeafReportsConfig.base {o : PackedOdometer} (cfg : FilterLeafReportsConfig o Q R) (H : Type) :=
  RecursiveNode.filterLeaf (H := H) o cfg.radius cfg.initial cfg.charge cfg.request

/-- This is the finalized *raw* slot law, retaining the actual ledger.
    The admission result still comes from the existing serial driver. -/
noncomputable def FilterLeafReportsConfig.rawStep {o : PackedOdometer} (cfg : FilterLeafReportsConfig o Q R)
    (x : ValidInput o.input.domain) (s : BudgetSlot (R × List o.ChildMap)) (q : Q) :
    Law (BudgetSlot (R × List o.ChildMap) × Option Value) :=
  match cfg.charge s.budget.1 (cfg.request q).cost with
  | none => Law.dirac (s,none)
  | some next => Law.push ((cfg.request q).sampler x).law (fun a =>
      (⟨s.generation+1,false,(next,(cfg.request q).publicMap::s.budget.2)⟩,some a))

def FilterLeafReportsConfig.Raw {o : PackedOdometer} (cfg : FilterLeafReportsConfig o Q R) {H : Type}
    {x b bound live s q frame} (plan : (cfg.base H).Plan x b bound live s q frame) : Prop :=
  submissionStepLaw b.mutex (b.queryable.submit (cfg.request q).packed) plan.run.before = cfg.rawStep x s.1 q

/-- A certified reply appends exactly one checked map; denial appends
    none. This property follows from raw support, not from the budget
    projection or from the FFI error tag alone. -/
def FilterLeafReportsConfig.LedgerPost {o : PackedOdometer} (cfg : FilterLeafReportsConfig o Q R) {H : Type}
    {x b bound live s q frame} (_ : (cfg.base H).Plan x b bound live s q frame)
    (t : (cfg.base H).Slot × (cfg.base H).Below) (a : Option Value) : Prop :=
  t.1.budget.2 = (a.map fun _ => (cfg.request q).publicMap :: s.1.budget.2).getD s.1.budget.2

theorem FilterLeafReportsConfig.ledger_support {o : PackedOdometer} (cfg : FilterLeafReportsConfig o Q R) {H : Type}
    {x b bound live s q frame} (plan : (cfg.base H).Plan x b bound live s q frame) (raw : cfg.Raw plan)
    (t : (cfg.base H).Slot × (cfg.base H).Below) (a : Option Value) (nz : ((cfg.base H).observe plan).law (t,a) ≠ 0) :
    cfg.LedgerPost plan t a := by
  let call := b.queryable.submit (cfg.request q).packed
  let before := plan.run.before
  change ((observedSubmissionStepLaw (fun v u => b.mutex.atState v u ∧ frame u) call before).push
    (fun (v,a) => ((v,()),a))) (t,a) ≠ 0 at nz
  rw [observedSubmissionStepLaw.frame_eq b.mutex call before frame plan.frame] at nz
  change submissionStepLaw b.mutex call before = cfg.rawStep x s.1 q at raw
  rw [raw] at nz
  obtain ⟨⟨v,reply⟩,same,hv⟩ := RegistryObservation.witness_of_push nz
  change ((v,()),reply) = (t,a) at same
  cases same
  unfold FilterLeafReportsConfig.rawStep at hv
  cases admission : cfg.charge s.1.budget.1 (cfg.request q).cost with
  | none =>
    rw [admission] at hv
    change Law.dirac (s.1,(none : Option Value)) (v,a) ≠ 0 at hv
    have yes : (v,a) = (s.1,none) := by
      classical
      by_contra no
      exact hv (by simp only [Law.dirac,ite_eq_right no])
    cases yes
    rfl
  | some next =>
    rw [admission] at hv
    obtain ⟨z,eq,_⟩ := RegistryObservation.witness_of_push hv
    cases eq
    rfl

/-- Report-capable one-shot filter leaf. The raw law is supplied by
    the existing finalized-slot theorem, not by any new sampler. -/
noncomputable def FilterLeafReportsConfig.node {o : PackedOdometer} (cfg : FilterLeafReportsConfig o Q R) (H : Type) :=
  (cfg.base H).withPostcondition cfg.Raw cfg.LedgerPost cfg.ledger_support

/-- Build the report-capable leaf plan from the ordinary conditional
    serial runtime. The binding is exactly the captured native filter. -/
noncomputable def FilterLeafReportsConfig.planOfRuntime {o : PackedOdometer} (cfg : FilterLeafReportsConfig o Q R)
    (run : SerialOdometerRuntime o (· cfg.radius) cfg.charge) (x : ValidInput o.input.domain)
    (s : SerialBudgetState o R) (q : Q) (name : H) (ambient : Void IO.RealWorld → Prop)
    {live : Prop} (liveProof : live) (frame : ∀ᵐ ω ∂Entropy.iid, ∀ a u,
      (o.bindFilterState cfg.radius x.val x.property cfg.charge (run.cell x)).submit (cfg.request q).packed
        (run.before x s (cfg.request q) ω) = submissionResponse a u → ambient u) :
    let b := (BudgetChildMode.filterCall run cfg.initial x s (cfg.request q) name).binding
    (cfg.node H).Plan x b rfl live (serialSlot s,()) q ambient := by
  dsimp only
  refine ⟨⟨liveProof,BudgetChildMode.filterCall run cfg.initial x s (cfg.request q) name,rfl,frame⟩,?_⟩
  change submissionStepLaw (run.mutex x)
    ((o.bindFilterState cfg.radius x.val x.property cfg.charge (run.cell x)).submit (cfg.request q).packed)
    (run.before x s (cfg.request q)) = cfg.rawStep x (serialSlot s) q
  rw [o.bindFilterState_submit]
  exact run.submission_step_eq x s (cfg.request q)

/-- Replay only admitted one-shot maps in the filter leaf's local
    transcript. The enclosing branch reconstructs this history using
    the verified dispatcher replay. -/
def FilterLeafReportsConfig.ledger {o : PackedOdometer} (cfg : FilterLeafReportsConfig o Q R)
    (h : History Q (Option Value)) : List o.ChildMap :=
  serialLedger (h.map fun (q,a) => (cfg.request q,a))

structure FilterLeafReportAccess {S : Type} (b : LiveBinding H S) (live : Prop)
    (ambient : Void IO.RealWorld → Prop) (path : List Nat) : Type where
  liveProof : live
  here : path = []
  frame : snapshotFrame b.cell ambient

/-- A filter leaf reports its accepted one-shot maps, not the declared
    starts recorded by a branch root. A fixed-budget leaf uses the
    separate unavailable interface and is never passed to this port. -/
def FilterLeafReportsConfig.reports {o : PackedOdometer} (cfg : FilterLeafReportsConfig o Q R) (H : Type) :
    RecursiveReports o (cfg.node H) where
  stored s path := if path = [] then some (cfg.radius,s.1.budget.2) else none
  replay h path := if path = [] then some (cfg.radius,cfg.ledger h) else none
  consistent h s := s.1.budget.2 = cfg.ledger h
  agree := by
    intro h s consistent
    funext path
    split
    · rw [consistent]
    · rfl
  initial := rfl
  preserves := by
    intro x b bound live s q frame call h t a u prior post
    have eq := post.2
    change t.1.budget.2 = (a.map fun _ => (cfg.request q).publicMap :: s.1.budget.2).getD s.1.budget.2 at eq
    change t.1.budget.2 = cfg.ledger ((q,a)::h)
    cases a <;> simpa [prior,FilterLeafReportsConfig.ledger,serialLedger] using eq
  Access _ b _ live _ ambient path := FilterLeafReportAccess b live ambient path
  port := by
    intro x b bound live s ambient path access
    obtain ⟨liveProof,rfl,frame⟩ := access
    refine ⟨(cfg.radius,s.1.budget.2),by simp,b.queryable,?_⟩
    intro distance w entry
    change b.queryable = o.bindFilterState cfg.radius x.val x.property cfg.charge b.cell at bound
    have call := o.ffiFilterReport_apply cfg.radius x.val x.property cfg.charge b.cell distance w
    rw [← bound] at call
    cases checked : o.filterReportDistance cfg.radius distance with
    | error e =>
      exact ⟨w,by simpa only [ReportDescriptor.reply,checked,Bind.bind,Except.bind,Except.map,Except.mapError] using call,
        entry,fun _ => rfl⟩
    | ok d =>
      obtain ⟨u,read,here⟩ := b.mutex.snapshot (fun t => t.budget.2) s.1 w (entry.1 liveProof)
      refine ⟨u,?_,⟨fun _ => here,trivial,frame _ entry.2.2 read⟩,?_⟩
      · rw [call,checked]
        erw [read]
        simp only [ReportDescriptor.reply,checked,Bind.bind,Except.bind]
      · intro impossible
        cases impossible

end OpenDP.Dynamic
