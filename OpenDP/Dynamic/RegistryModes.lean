module

public import OpenDP.Dynamic.RegistryGrowth
public import OpenDP.Dynamic.FixedTranscript

@[expose] public section

open MeasureTheory

namespace OpenDP.Dynamic

set_option warningAsError true

local instance modeDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance modeMetric (k : SpaceKey) : Metric k.M := k.metricInst

/-- Proof-side description of one serial child mode. The actual binding
    and conditional entropy experiment are supplied at the call boundary.
    A roster may use different stored types and public budgets by index. -/
structure BudgetChildMode where
  Stored : Type
  Budget : Type
  remaining : Stored → Budget
  initial : Stored
  charge : Budget → PrivacyGuarantee → Option Budget

abbrev BudgetChildMode.Slot (m : BudgetChildMode) := BudgetSlot m.Stored

def BudgetChildMode.filter (o : PackedOdometer) (initial : R) (charge : R → PrivacyGuarantee → Option R) :
    BudgetChildMode := ⟨R × List o.ChildMap,R,Prod.fst,(initial,[]),charge⟩

def BudgetChildMode.fixed (initial : R) (charge : R → PrivacyGuarantee → Option R) : BudgetChildMode :=
  ⟨R,R,id,initial,charge⟩

noncomputable def BudgetChildMode.protocol {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {Q : Type u} (m : BudgetChildMode) (catalogue : Q → SerialRequest o (· d)) :
    Protocol (ValidInput o.input.domain) Q (Option Value) :=
  budgetProtocol (fun x q => ((catalogue q).sampler x).law) (fun x q => (catalogue q).normalized x)
    (fun r q => m.charge r (catalogue q).cost) (m.remaining m.initial)

def BudgetChildMode.project (m : BudgetChildMode) (s : m.Slot) : m.Budget := m.remaining s.budget

/-- A filter or fixed child is initialized with exactly this point mass
    when the packed initializer allocates the declared starting slot. -/
theorem BudgetChildMode.init_eq {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (m : BudgetChildMode) (catalogue : Q → SerialRequest o (· d))
    (x : ValidInput o.input.domain) (q : SerialChildRequest o m.Slot)
    (initialized : q.initial = BudgetSlot.initial m.initial) :
    (m.protocol catalogue).init x = Law.dirac (m.project q.initial) := by
  rw [initialized]
  rfl

/-- Local theorem packaged with the actual registered binding and exact
    conditional experiment. It carries no scheduler or privacy witness. -/
structure BudgetChildMode.Call {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (H : Type) (m : BudgetChildMode) (x : ValidInput o.input.domain) (s : m.Slot) (q : SerialRequest o (· d)) where
  binding : LiveBinding H m.Slot
  before : Entropy.Stream → Void IO.RealWorld
  localLaw : (submissionStepLaw binding.mutex (binding.queryable.submit q.packed) before).push
    (fun (t,a) => (m.project t,a)) = (m.protocol id).step x (m.project s) q

/-- The filter retains the exact public ledger in its raw slot law. Only
    the protocol projection erases that ledger. -/
noncomputable def BudgetChildMode.filterCall {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {charge : R → PrivacyGuarantee → Option R} (run : SerialOdometerRuntime o (· d) charge)
    (initial : R) (x : ValidInput o.input.domain) (s : SerialBudgetState o R) (q : SerialRequest o (· d))
    (name : H) : (BudgetChildMode.filter o initial charge).Call H x (serialSlot s) q where
  binding := ⟨name,o.bindFilterState d x.val x.property charge (run.cell x),run.cell x,run.mutex x⟩
  before := run.before x s q
  localLaw := by
    change (submissionStepLaw (run.mutex x)
        ((o.bindFilterState d x.val x.property charge (run.cell x)).submit q.packed) (run.before x s q)).push _ = _
    rw [o.bindFilterState_submit d x.val x.property charge (run.cell x) q.packed]
    have h := run.step_project initial x s q
    simp only [SerialOdometerRuntime.step,Law.push_comp,Function.comp_def] at h
    exact h

/-- The fixed-budget child has no report ledger. A successful call uses
    the raw fixed-slot step rather than the odometer submission path. -/
noncomputable def BudgetChildMode.fixedCall {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {charge : R → PrivacyGuarantee → Option R} (run : FixedBudgetRuntime o d charge)
    (initial : R) (x : ValidInput o.input.domain) (s : Nat × R) (q : SerialRequest o (· d))
    (name : H) : (BudgetChildMode.fixed initial charge).Call H x ⟨s.1,false,s.2⟩ q where
  binding := ⟨name,run.handle x,run.cell x,run.mutex x⟩
  before := run.before x s q
  localLaw := by
    change (submissionStepLaw (run.mutex x) ((run.handle x).submit q.packed) (run.before x s q)).push _ = _
    have h := run.step_project initial x s q
    simp only [FixedBudgetRuntime.step,Law.push_comp,Function.comp_def] at h
    exact h

/-- Type-directed routing applies the certified local joint kernel while
    retaining the entire heterogeneous registry in the observation. Both
    native child modes use the same outer append-and-route dispatcher. -/
theorem BudgetChildMode.Call.routed {I H Q R : Type} {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (modes : I → BudgetChildMode) (catalogue : Q → SerialRequest o (· d))
    (cs : LiveRegistry H (fun j => (modes j).Slot))
    (i : I) (k : Nat) (s : (modes i).Slot) (q : Q) (x : ValidInput o.input.domain)
    (run : (modes i).Call H x s (catalogue q)) (entry : cs[k]? = some ⟨i,⟨s,some run.binding⟩⟩)
    (charge : R → I → Option R) (initial r : R) (ambient : Void IO.RealWorld → Prop)
    (frame : ∀ᵐ ω ∂Entropy.iid, ∀ a u,
      run.binding.queryable.submit (catalogue q).packed (run.before ω) = submissionResponse a u →
      (cs.forget k).atWorld u ∧ ambient u) :
    let child := fun j => (modes j).protocol catalogue
    let project : ∀ j, (modes j).Slot → (child j).State := fun j => (modes j).project
    (observedSubmissionStepLaw (fun t u => LiveRegistry.atWorld (cs.set k (Sigma.mk i ⟨t,some run.binding⟩)) u ∧ ambient u)
      (run.binding.queryable.submit (catalogue q).packed) run.before).push
        (fun (t,a) => (show ConcurrentState child R × ConcurrentAnswer (Option Value) from
          ((r,LiveRegistry.project (cs.set k (Sigma.mk i ⟨t,some run.binding⟩)) project),some (.inr a)))) =
    (concurrentProtocol child charge initial).step x (r,cs.project project) (.inr (k,q)) :=
  cs.routed_protocol_step k i s run.binding entry (catalogue q).packed (fun j => (modes j).protocol catalogue) x q
    (fun j => (modes j).project) id run.before charge initial r ambient frame run.localLaw

end OpenDP.Dynamic
