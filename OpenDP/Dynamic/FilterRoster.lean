module

public import OpenDP.Dynamic.LiveRegistry
public import OpenDP.Dynamic.SerialTranscript

@[expose] public section

open MeasureTheory

namespace OpenDP.Dynamic

set_option warningAsError true

local instance filterRosterDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance filterRosterMetric (k : SpaceKey) : Metric k.M := k.metricInst

/-- Observe one actual submission and erase only the per-cell busy bits
    at the logical call boundary. No routing scheduler is executed here. -/
noncomputable def filterRosterStep {I : Type} {o : PackedOdometer}
    {d : Metric.Distance o.input.kind.M} {charge : R → PrivacyGuarantee → Option R}
    (runs : I → SerialOdometerRuntime o (· d) charge) (x : ValidInput o.input.domain)
    (prior : I → SerialBudgetState o R) (i : I) (q : SerialRequest o (· d)) :
    Law ((I → SerialBudgetState o R) × Option Value) :=
  let call := (o.bindFilterState d x.val x.property charge ((runs i).cell x)).submit q.packed
  let observe := liveRegistryAt (fun j => ((runs j).mutex x).atState)
  (observedSubmissionStepLaw observe call ((runs i).before x (prior i) q)).push
    (fun (slots,a) => (fun j => ((slots j).generation,(slots j).budget),a))

/-- A real submission to one member of a live roster of bound filters.
    The frame is required at this conditional call boundary, not for all
    schedules. This can be instantiated with the cells from prior checked
    child initializations and the route from `resolve_boundFilter`.
    Only the addressed filter changes generation, budget or ledger. -/
theorem routedFilter_step {I : Type} [DecidableEq I] {o : PackedOdometer}
    {d : Metric.Distance o.input.kind.M} {charge : R → PrivacyGuarantee → Option R}
    (runs : I → SerialOdometerRuntime o (· d) charge)
    (x : ValidInput o.input.domain) (prior : I → SerialBudgetState o R)
    (i : I) (q : SerialRequest o (· d))
    (frame : ∀ᵐ ω ∂Entropy.iid, ∀ a u,
      (o.bindFilterState d x.val x.property charge ((runs i).cell x)).submit q.packed
          ((runs i).before x (prior i) q ω) = submissionResponse a u →
      ∀ j, j ≠ i → ((runs j).mutex x).atState (serialSlot (prior j)) u) :
    filterRosterStep runs x prior i q =
      match charge (prior i).2.1 q.cost with
      | none => Law.dirac (prior,none)
      | some next => Law.push (q.sampler x).law
          (fun a => (Function.update prior i ((prior i).1+1,next,q.publicMap::(prior i).2.2),some a)) := by
  let before := (runs i).before x (prior i) q
  let localCall := (o.bindState x.val x.property (· d) charge ((runs i).cell x)).submit q.packed
  have eq := o.bindFilterState_submit d x.val x.property charge ((runs i).cell x) q.packed
  change Law.push (observedSubmissionStepLaw _ ((o.bindFilterState d x.val x.property charge
    ((runs i).cell x)).submit q.packed) before) _ = _
  rw [eq]
  rw [eq] at frame
  rw [routedMutexSubmissionStepLaw (fun j => serialSlot (prior j))
    (fun j => (runs j).cell x) (fun j => (runs j).mutex x) i localCall before frame,Law.push_comp]
  let view := fun (slot : BudgetSlot (R × List o.ChildMap)) => (slot.generation,slot.budget)
  have push :
      Law.push (submissionStepLaw ((runs i).mutex x) localCall before)
        ((fun (slots,a) => (fun j => view (slots j),a)) ∘ fun (s,a) => (Function.update (fun j => serialSlot (prior j)) i s,a)) =
      ((runs i).step x (prior i) q).push (fun (s,a) => (Function.update prior i s,a)) := by
    change _ = (Law.push (submissionStepLaw ((runs i).mutex x) localCall before) (fun (s,a) => (view s,a))).push _
    rw [Law.push_comp]
    congr 1
    funext z
    obtain ⟨s,a⟩ := z
    change ((fun j => view (Function.update (fun j => serialSlot (prior j)) i s j)),a) =
      (Function.update prior i (view s),a)
    apply congrArg (fun state => (state,a))
    funext j
    by_cases h : j = i
    · subst j
      simp only [Function.update_self]
    · simp only [Function.update_of_ne h]
      rfl
  rw [push,(runs i).step_eq]
  cases h : charge (prior i).2.1 q.cost with
  | none =>
    rw [Law.dirac_push]
    have hp : Function.update prior i (prior i) = prior := Function.update_eq_self i prior
    simp only [hp]
  | some next =>
    rw [Law.push_comp]
    rfl

/-- Conditional execution of an already allocated roster. `runs` may
    implement a different conditional entropy experiment at each prior
    history, but all of them use the same cells for that roster. Freshness
    is relative to the whole history, including calls to other members. -/
structure FilterRosterRuntime (I : Type) (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (charge : R → PrivacyGuarantee → Option R) where
  cell : ValidInput o.input.domain → I → Std.Mutex (BudgetSlot (R × List o.ChildMap))
  runs : History (I × PackedMeasurement) (Option Value) → (I → SerialBudgetState o R) →
    I → SerialOdometerRuntime o (· d) charge
  owns : ∀ h prior x i, ((runs h prior) i).cell x = cell x i
  frame : ∀ h prior (x : ValidInput o.input.domain) i (q : SerialRequest o (· d)),
    let selected := (runs h prior) i
    ∀ᵐ ω ∂Entropy.iid, ∀ a u,
      (o.bindFilterState d x.val x.property charge (selected.cell x)).submit q.packed
          (selected.before x (prior i) q ω) = submissionResponse a u →
      ∀ j, j ≠ i → (((runs h prior) j).mutex x).atState (serialSlot (prior j)) u

/-- The existing budget protocol acts on the selected member of a fixed,
    already-live roster. This specification does not allocate children or
    assign driver behavior to an invalid or stale native name. -/
noncomputable def filterRosterProtocol {I : Type} [DecidableEq I] {o : PackedOdometer}
    {d : Metric.Distance o.input.kind.M} (charge : R → PrivacyGuarantee → Option R) (initial : I → R) :
    Protocol (ValidInput o.input.domain) (I × SerialRequest o (· d)) (Option Value) where
  State := I → R
  init _ := Law.dirac initial
  step x s iq := Law.push
    ((budgetProtocol (fun x (q : SerialRequest o (· d)) => (q.sampler x).law)
      (fun x q => q.normalized x) (fun r q => charge r q.cost) (initial iq.1)).step x (s iq.1) iq.2)
    (fun (r,a) => (Function.update s iq.1 r,a))
  init_probability _ := Law.dirac_probability _
  step_probability x s iq := by
    let p := budgetProtocol (fun x (q : SerialRequest o (· d)) => (q.sampler x).law)
      (fun x q => q.normalized x) (fun r q => charge r q.cost) (initial iq.1)
    exact Law.push_probability _ (p.step_probability x (s iq.1) iq.2) _

/-- Iterate the observed joint call kernels. The only additional state
    is the public prefix used to select the next conditional experiment.
    Initialization denotes the boundary after the roster is allocated. -/
noncomputable def FilterRosterRuntime.protocol {I : Type} [DecidableEq I] {o : PackedOdometer}
    {d : Metric.Distance o.input.kind.M} {charge : R → PrivacyGuarantee → Option R}
    (run : FilterRosterRuntime I o d charge) (initial : I → R) :
    Protocol (ValidInput o.input.domain) (I × SerialRequest o (· d)) (Option Value) where
  State := History (I × PackedMeasurement) (Option Value) × (I → SerialBudgetState o R)
  init _ := Law.dirac ([],fun i => (0,initial i,[]))
  step x s iq := (filterRosterStep (run.runs s.1 s.2) x s.2 iq.1 iq.2).push
    (fun (next,a) => ((((iq.1,iq.2.packed),a)::s.1,next),a))
  init_probability _ := Law.dirac_probability _
  step_probability x s iq := by
    apply Law.push_probability
    rw [routedFilter_step _ _ _ _ _ (run.frame s.1 s.2 x iq.1 iq.2)]
    split
    · exact Law.dirac_probability _
    · exact Law.push_probability _ (iq.2.normalized x) _

/-- The whole-roster observation refines the verified selected-member
    protocol, even when the entropy and runtime coupling are indexed by
    the complete prior transcript. The scope is an already-live roster,
    not allocation or freeing of handles during the analyst's execution. -/
noncomputable def FilterRosterRuntime.refinement {I : Type} [DecidableEq I] {o : PackedOdometer}
    {d : Metric.Distance o.input.kind.M} {charge : R → PrivacyGuarantee → Option R}
    (run : FilterRosterRuntime I o d charge) (initial : I → R) (x : ValidInput o.input.domain) :
    (run.protocol initial).StateRefinement (filterRosterProtocol (d := d) charge initial) x x := by
  let project : (run.protocol initial).State → (filterRosterProtocol (d := d) charge initial).State :=
    fun s j => (s.2 j).2.1
  refine ⟨project,Law.dirac_push _ _,?_⟩
  rintro ⟨h,prior⟩ ⟨i,q⟩
  change Law.push ((filterRosterStep (run.runs h prior) x prior i q).push _) _ = _
  rw [routedFilter_step _ _ _ _ _ (run.frame h prior x i q)]
  erw [Law.push_comp]
  let charges := fun j => (prior j).2.1
  cases outcome : charge (prior i).2.1 q.cost with
  | none =>
    change Law.push (Law.dirac (prior,none)) _ = _
    rw [Law.dirac_push]
    symm
    change Law.push ((budgetProtocol (fun x (q : SerialRequest o (· d)) => (q.sampler x).law)
      (fun x q => q.normalized x) (fun r q => charge r q.cost) (initial i)).step x (charges i) q) _ = _
    have eq : charge (charges i) q.cost = none := outcome
    simp only [budgetProtocol,eq]
    erw [Law.dirac_push]
    exact congrArg (fun t => Law.dirac (t,(none : Option Value))) (Function.update_eq_self i charges)
  | some next =>
    change Law.push (Law.push (q.sampler x).law _) _ = _
    rw [Law.push_comp]
    symm
    change Law.push ((budgetProtocol (fun x (q : SerialRequest o (· d)) => (q.sampler x).law)
      (fun x q => q.normalized x) (fun r q => charge r q.cost) (initial i)).step x (charges i) q) _ = _
    have eq : charge (charges i) q.cost = some next := outcome
    simp only [budgetProtocol,eq]
    erw [Law.push_comp]
    congr 1
    funext a
    change (Function.update charges i next,some a) =
      (fun j => (Function.update prior i ((prior i).1+1,next,q.publicMap::(prior i).2.2) j).2.1,some a)
    apply congrArg (fun s => (s,some a))
    funext j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]
      rfl

/-- Finite adaptive views of the observed native roster are exactly the
    selected-member budget views. Verified transcript certificates for
    the latter may be transferred without any extra entropy argument. -/
theorem FilterRosterRuntime.view_eq {I : Type} [DecidableEq I] {o : PackedOdometer}
    {d : Metric.Distance o.input.kind.M} {charge : R → PrivacyGuarantee → Option R}
    (run : FilterRosterRuntime I o d charge) (initial : I → R) (x : ValidInput o.input.domain)
    (analyst : Analyst (I × SerialRequest o (· d)) (Option Value)) (n : Nat) :
    (run.protocol initial).view x analyst n = (filterRosterProtocol (d := d) charge initial).view x analyst n :=
  (run.refinement initial x).view_eq analyst n

/-- A transcript guarantee for the verified roster applies to the
    observed native roster. This does not manufacture a fixed cap for an
    uncapped or otherwise uncertified admission rule. -/
theorem FilterRosterRuntime.transcriptPrivate {I : Type} [DecidableEq I] {o : PackedOdometer}
    {d : Metric.Distance o.input.kind.M} {charge : R → PrivacyGuarantee → Option R}
    (run : FilterRosterRuntime I o d charge) (initial : I → R) (x y : ValidInput o.input.domain)
    (g : PrivacyGuarantee) (h : (filterRosterProtocol (d := d) charge initial).TranscriptPrivate x y g) :
    (run.protocol initial).TranscriptPrivate x y g := by
  intro analyst n
  rw [run.view_eq initial x analyst n,run.view_eq initial y analyst n]
  exact h analyst n

end OpenDP.Dynamic
