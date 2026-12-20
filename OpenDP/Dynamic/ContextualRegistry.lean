module

public import OpenDP.Dynamic.ContextualTranscript
public import OpenDP.Dynamic.RecursiveRegistry

@[expose] public section

open MeasureTheory
open FloatLib.Floats.Formats.BinaryInterchange
open OpenDP.Dynamic.NativeSession (Guard Sources coins)

namespace OpenDP.Dynamic

set_option warningAsError true

local instance contextualRegistryDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance contextualRegistryMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance contextualRegistrySpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst :=
  k.spaceInst

noncomputable def BudgetChildMode.contextualProtocol {space : PackedSpace} {g : Guard}
    {d : Metric.Distance space.kind.M}
    (m : BudgetChildMode) (catalogue : Q → ContextualSerialRequest space g (· d)) :
    Protocol (ValidInput space.domain) Q (Option Value) :=
  budgetProtocol (fun x q => ((catalogue q).reply x : Law Value)) (fun x q => ((catalogue q).reply x).tsum_coe)
    (fun r q => m.charge r (catalogue q).cost) (m.remaining m.initial)

/-- The local experiment follows the actual registered handle. Its law comes
    from the serial runtime for the chosen budget mode. -/
structure BudgetChildMode.ContextualCall {space : PackedSpace} {g : Guard}
    {d : Metric.Distance space.kind.M}
    (H : Type) (m : BudgetChildMode) (x : ValidInput space.domain) (s : m.Slot)
    (q : ContextualSerialRequest space g (· d)) where
  binding : LiveBinding H m.Slot
  before : Sources → Void IO.RealWorld
  localLaw : (ffiQueryableEvalStepLaw coins binding.mutex.atState binding.queryable q.packed before).push
    (fun (t,a) => (m.project t,a)) = (m.contextualProtocol id).step x (m.project s) q

noncomputable def BudgetChildMode.contextualFixedCall {space : PackedSpace} {g : Guard}
    {d : Metric.Distance space.kind.M} {charge : R → PrivacyGuarantee → Option R}
    (run : ContextualFixedRuntime space g d charge)
    (initial : R) (x : ValidInput space.domain) (s : Nat × R)
    (q : ContextualSerialRequest space g (· d)) (name : H) :
    (BudgetChildMode.fixed initial charge).ContextualCall H x ⟨s.1,false,s.2⟩ q where
  binding := ⟨name,run.handle x,run.cell x,run.mutex x⟩
  before := run.before x s q
  localLaw := by
    change (run.rawStep x s q).push _ = _
    rw [run.rawStep_eq]
    change _ = match charge s.2 q.cost with
      | some next => Law.push (q.reply x) (fun a => (next,some a))
      | none => Law.dirac (s.2,none)
    unfold budgetFinalizedLaw
    cases charge s.2 q.cost
    · exact Law.dirac_push _ _
    · exact Law.push_comp _ _ _

noncomputable def BudgetChildMode.contextualFilterCall {o : PackedOdometer} {g : Guard}
    {d : Metric.Distance o.input.kind.M} {charge : R → PrivacyGuarantee → Option R}
    (run : ContextualOdometerRuntime o g (· d) charge)
    (initial : R) (x : ValidInput o.input.domain) (s : SerialBudgetState o R)
    (q : ContextualSerialRequest o.input g (· d)) (name : H) :
    (BudgetChildMode.filter o initial charge).ContextualCall H x (serialSlot s) q where
  binding := ⟨name,o.bindFilterState d x.val x.property charge (run.cell x),run.cell x,run.mutex x⟩
  before := run.before x s q
  localLaw := by
    change (ffiQueryableEvalStepLaw coins (run.mutex x).atState
      (o.bindFilterState d x.val x.property charge (run.cell x)) q.packed (run.before x s q)).push _ = _
    have eq : ffiQueryableEvalStepLaw coins (run.mutex x).atState
        (o.bindFilterState d x.val x.property charge (run.cell x)) q.packed (run.before x s q) =
        run.rawStep x s q := by
      unfold ContextualOdometerRuntime.rawStep ffiQueryableEvalStepLaw
      simp only [run.filter_submit]
    rw [eq,run.rawStep_eq]
    change _ = match charge s.2.1 q.cost with
      | some next => Law.push (q.reply x) (fun a => (next,some a))
      | none => Law.dirac (s.2.1,none)
    unfold budgetFinalizedLaw
    cases charge s.2.1 q.cost
    · exact Law.dirac_push _ _
    · exact Law.push_comp _ _ _

/-- The enclosing registry supplies the frame for the other owned cells
    across the child's actual exported call. -/
structure ContextualLeafPlan {space : PackedSpace} {g : Guard} {d : Metric.Distance space.kind.M}
    (m : BudgetChildMode) (x : ValidInput space.domain) (b : LiveBinding H m.Slot)
    (live : Prop) (s : m.Slot) (q : ContextualSerialRequest space g (· d))
    (ambient : Void IO.RealWorld → Prop) where
  liveProof : live
  run : m.ContextualCall H x s q
  sameBinding : run.binding = b
  frame : ∀ᵐ z ∂coins, ∀ a u,
    ffiQueryableEval (.queryable b.queryable) q.packed (run.before z) = nativeSubmissionResponse a u → ambient u

/-- Route live one-shot requests through the existing recursive registry. -/
noncomputable def RecursiveNode.contextualLeaf {space : PackedSpace} {g : Guard}
    {d : Metric.Distance space.kind.M}
    (m : BudgetChildMode) (catalogue : Q → ContextualSerialRequest space g (· d))
    (bind : ValidInput space.domain → Std.Mutex m.Slot → PackedQueryable) :
    RecursiveNode (ValidInput space.domain) Q (Option Value) H :=
  .leafOn coins m (fun q => (catalogue q).packed) (m.contextualProtocol catalogue) m.project
    (fun _ => rfl) bind (fun x b live s q frame => ContextualLeafPlan m x b live s (catalogue q) frame)
    (fun plan => plan.run.before) (fun plan => plan.liveProof) (fun {x b live s q ambient} plan => by
      filter_upwards [plan.frame] with z frame
      intro a u h
      apply frame a u
      rw [ffiQueryableEval_bound]
      exact (adapt_submission_iff _ _ _ _).mpr h)
    (fun plan => by
      have h := plan.run.localLaw
      rw [plan.sameBinding,ffiQueryableEvalStepLaw_eq] at h
      exact h)

noncomputable def RecursiveNode.contextualFilterLeaf (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    {g : Guard} (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (catalogue : Q → ContextualSerialRequest o.input g (· d)) :
    RecursiveNode (ValidInput o.input.domain) Q (Option Value) H :=
  .contextualLeaf (.filter o initial charge) catalogue (fun x => o.bindFilterState d x.val x.property charge)

noncomputable def RecursiveNode.contextualFixedLeaf (space : PackedSpace) (d : Metric.Distance space.kind.M)
    {g : Guard} (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (catalogue : Q → ContextualSerialRequest space g (· d)) :
    RecursiveNode (ValidInput space.domain) Q (Option Value) H :=
  .contextualLeaf (.fixed initial charge) catalogue (fun x => bindBudgetState space d charge x.val x.property)

/-- The fixed live child supplies the strong leaf premise of a recursive
    approximate-DP branch. -/
theorem RecursiveNode.contextualFixedLeaf_strongApproxDP {space : PackedSpace} {g : Guard}
    {d : Metric.Distance space.kind.M} (catalogue : Q → ContextualSerialRequest space g (· d))
    (slots : List (Rat × Rat)) (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (x y : ValidInput space.domain)
    (close : MetricSpace.close space.domain space.metric x.val y.val d) :
    ((contextualFixedLeaf space d slots (fixedSlotCharge fun b c => fixedScalarSlotAllows b c.approxDPCost)
      catalogue : RecursiveNode _ _ _ H).spec).StrongApproxDP x y (scalarMixtureTotal slots) := by
  have good := fixedDPBudget_strong (fun z q => ((catalogue q).reply z : Law Value))
    (fun z q => ((catalogue q).reply z).tsum_coe) (fun q => (catalogue q).cost) slots valid x y
    (fun q => (catalogue q).map_holds x y close)
  exact ⟨good false,good true⟩

/-- The live filter child supplies the same premise with its retained-mass
    admission rule and declared cap. -/
theorem RecursiveNode.contextualFilterLeaf_strongApproxDP {o : PackedOdometer} {g : Guard}
    {d : Metric.Distance o.input.kind.M} (catalogue : Q → ContextualSerialRequest o.input g (· d))
    (budget : Rat × Rat) (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (x y : ValidInput o.input.domain)
    (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d) :
    ((contextualFilterLeaf o d (budget.1,1)
      (fun r c => c.approxDPCost.bind (scalarMassCharge (1-budget.2) r))
      catalogue : RecursiveNode _ _ _ H).spec).StrongApproxDP x y budget := by
  have good := scalarDPBudget_strong (fun z q => ((catalogue q).reply z : Law Value))
    (fun z q => ((catalogue q).reply z).tsum_coe) (fun q => (catalogue q).cost)
    budget.1 budget.2 valid.1 valid.2.1 valid.2.2 x y
    (fun q => (catalogue q).map_holds x y close)
  exact ⟨good false,good true⟩

/-- Approximate zCDP accounting for routed children with a fixed slot schedule. -/
theorem RecursiveNode.contextualFixedLeaf_strongApproxZCDP {space : PackedSpace} {g : Guard}
    {d : Metric.Distance space.kind.M} (catalogue : Q → ContextualSerialRequest space g (· d))
    (slots : List (Rat × Rat)) (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (x y : ValidInput space.domain)
    (close : MetricSpace.close space.domain space.metric x.val y.val d) :
    ((contextualFixedLeaf space d slots (fixedSlotCharge fun b c => fixedScalarSlotAllows b c.approxZCDPScalarCost)
      catalogue : RecursiveNode _ _ _ H).spec).StrongApproxZCDP x y (scalarMixtureTotal slots) := by
  have good := fixedZCDPBudget_strong (fun z q => ((catalogue q).reply z : Law Value))
    (fun z q => ((catalogue q).reply z).tsum_coe) (fun q => (catalogue q).cost) slots valid x y
    (fun q => (catalogue q).map_holds x y close)
  exact ⟨good false,good true⟩

/-- Approximate zCDP accounting for a routed child with a retained-mass filter. -/
theorem RecursiveNode.contextualFilterLeaf_strongApproxZCDP {o : PackedOdometer} {g : Guard}
    {d : Metric.Distance o.input.kind.M} (catalogue : Q → ContextualSerialRequest o.input g (· d))
    (budget : Rat × Rat) (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (x y : ValidInput o.input.domain)
    (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d) :
    ((contextualFilterLeaf o d (budget.1,1)
      (fun r c => c.approxZCDPScalarCost.bind (scalarMassCharge (1-budget.2) r))
      catalogue : RecursiveNode _ _ _ H).spec).StrongApproxZCDP x y budget := by
  have good := scalarZCDPBudget_strong (fun z q => ((catalogue q).reply z : Law Value))
    (fun z q => ((catalogue q).reply z).tsum_coe) (fun q => (catalogue q).cost)
    budget valid x y (fun q => (catalogue q).map_holds x y close)
  exact ⟨good false,good true⟩

/-- The fixed single-order child uses the declared slot total, with one
    good protocol per direction for every analyst and horizon. -/
theorem RecursiveNode.contextualFixedLeaf_strongRenyi {space : PackedSpace} {g : Guard}
    {d : Metric.Distance space.kind.M} (catalogue : Q → ContextualSerialRequest space g (· d))
    (order : Numerics.Binary64) (slots : List (Rat × Rat))
    (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (x y : ValidInput space.domain)
    (close : MetricSpace.close space.domain space.metric x.val y.val d) (reverse : Bool) :
    let total := scalarMixtureTotal slots
    ((contextualFixedLeaf space d slots (fixedSlotCharge (fixedApproxRenyiAllows order))
      catalogue : RecursiveNode _ _ _ H).spec).StrongMixture (if reverse then y else x)
      (if reverse then x else y) total.2
      (RenyiCoreHolds (tableCurve #[order] (renyiCapTable #[order] ⟨#[total.1],rfl⟩).values)) :=
  fixedRDPBudget_strong (fun z q => ((catalogue q).reply z : Law Value))
    (fun z q => ((catalogue q).reply z).tsum_coe) (fun q => (catalogue q).cost)
    order slots valid x y (fun q => (catalogue q).map_holds x y close) reverse

/-- For a routed filter child, one good protocol in each direction works at
    every order of the checked public grid, before the analyst is selected. -/
theorem RecursiveNode.contextualFilterLeaf_strongRenyiGrid {o : PackedOdometer} {g : Guard}
    {d : Metric.Distance o.input.kind.M} {orders : Array Numerics.Binary64}
    (catalogue : Q → ContextualSerialRequest o.input g (· d))
    (caps : Vector Rat orders.size) (delta : Rat) (initial : RDPFilterState orders)
    (checked : exactRDPInitial orders caps delta = some initial)
    (x y : ValidInput o.input.domain)
    (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d) (reverse : Bool) :
    ((contextualFilterLeaf o d initial (fun s c => s.addRDPWithin c caps delta)
      catalogue : RecursiveNode _ _ _ H).spec).StrongMixture (if reverse then y else x)
      (if reverse then x else y) delta (GridRenyiBound orders (fun j => (caps[j.val] : ℝ))) :=
  exactRDPBudget_strongGrid (fun z q => ((catalogue q).reply z : Law Value))
    (fun z q => ((catalogue q).reply z).tsum_coe) (fun q => (catalogue q).cost)
    caps delta initial checked x y (fun q => (catalogue q).map_holds x y close) reverse

/-- A parent may price the child by any table that encloses its exact
    coordinate caps on the same grid and uses the child's configured slack.
    This weakening preserves the common good protocol. -/
theorem RecursiveNode.contextualFilterLeaf_strongRenyiTable {o : PackedOdometer} {g : Guard}
    {d : Metric.Distance o.input.kind.M} {orders : Array Numerics.Binary64}
    (catalogue : Q → ContextualSerialRequest o.input g (· d))
    (caps : Vector Rat orders.size) (t : RenyiTable orders) (initial : RDPFilterState orders)
    (checked : exactRDPInitial orders caps t.delta = some initial)
    (encloses : ∀ j : RenyiGridIndex orders,
      (caps[j.val.1.val] : ℝ) ≤ Model.toReal t.values[j.val.1.val])
    (x y : ValidInput o.input.domain)
    (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d) (reverse : Bool) :
    ((contextualFilterLeaf o d initial (fun s c => s.addRDPWithin c caps t.delta)
      catalogue : RecursiveNode _ _ _ H).spec).StrongMixture (if reverse then y else x)
      (if reverse then x else y) t.delta (GridRenyiBound orders (fun j => Model.toReal t.values[j.val])) := by
  have h := contextualFilterLeaf_strongRenyiGrid (H := H) catalogue caps t.delta initial checked x y close reverse
  exact Protocol.StrongMixture.imp _ _ _ _ _ _ h fun _ _ _ _ grid j =>
    (grid j).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (encloses j) (sub_nonneg.mpr j.order_gt_one.le))))

end OpenDP.Dynamic
