module

public import OpenDP.Dynamic.PackedMixed
public import OpenDP.Dynamic.ContextualRegistry
import all OpenDP.Dynamic.Core
import all OpenDP.Dynamic.Definitions
import all OpenDP.Dynamic.RegistryGrowth

@[expose] public section

open scoped ENNReal
open FloatLib.Floats.Formats.BinaryInterchange

namespace OpenDP.Dynamic

set_option warningAsError true

local instance budgetLeavesDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance budgetLeavesMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance budgetLeavesSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

theorem scalarDPFilter_strongDP {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (eps delta : Rat) (he : 0 ≤ eps) (hd : 0 ≤ delta) (strict : delta < 1)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d)
    (rev : Bool) :
    ((BudgetChildMode.filter o (eps,1) (scalarDPFilterCharge delta)).protocol
      (d := d) catalogue).StrongMixture (if rev then y else x) (if rev then x else y) delta (PureRatioBound (ENNReal.ofReal (Real.exp (eps : ℝ)))) :=
  scalarDPBudget_strong (fun z q => ((catalogue q).sampler z).law)
    (fun z q => (catalogue q).normalized z) (fun q => (catalogue q).cost) eps delta he hd strict x y
    (fun q => (catalogue q).map_holds d x y close) rev

theorem scalarZCDPFilter_strong {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (budget : Rat × Rat)
    (h : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d)
    (rev : Bool) :
    ((BudgetChildMode.filter o (budget.1,1) (zCDPFilterCharge budget.2)).protocol
      (d := d) catalogue).StrongMixture (if rev then y else x) (if rev then x else y) budget.2
      (ZCDP.Holds budget.1) :=
  scalarZCDPBudget_strong (fun z q => ((catalogue q).sampler z).law)
    (fun z q => (catalogue q).normalized z) (fun q => (catalogue q).cost) budget h x y
    (fun q => (catalogue q).map_holds d x y close) rev

theorem fixedDP_strongDP {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (slots : List (Rat × Rat)) (validSlots : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d)
    (rev : Bool) :
    ((BudgetChildMode.fixed slots fixedDPCharge).protocol (d := d) catalogue).StrongMixture
      (if rev then y else x) (if rev then x else y) (scalarMixtureTotal slots).2
      (PureRatioBound (ENNReal.ofReal (Real.exp ((scalarMixtureTotal slots).1 : ℝ)))) :=
  fixedDPBudget_strong (fun z q => ((catalogue q).sampler z).law)
    (fun z q => (catalogue q).normalized z) (fun q => (catalogue q).cost) slots validSlots x y
    (fun q => (catalogue q).map_holds d x y close) rev

theorem fixedZCDP_strong {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (slots : List (Rat × Rat))
    (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d)
    (rev : Bool) :
    ((BudgetChildMode.fixed slots fixedZCDPCharge).protocol (d := d) catalogue).StrongMixture
      (if rev then y else x) (if rev then x else y) (scalarMixtureTotal slots).2
      (ZCDP.Holds (scalarMixtureTotal slots).1) :=
  fixedZCDPBudget_strong (fun z q => ((catalogue q).sampler z).law)
    (fun z q => (catalogue q).normalized z) (fun q => (catalogue q).cost) slots valid x y
    (fun q => (catalogue q).map_holds d x y close) rev

/-- Turn exact scalar accounting into the contract for the actual
    rounded approximate-DP field. Pure promotion has zero slack, so it
    does not demand an additional mixture witness. -/
theorem rosterLeaf_of_scalarDP {X A : Type} {Q : Type u} (p : Protocol X Q A) (x y : X) (e d : Rat)
    (he : 0 ≤ e) (hd : 0 ≤ d) (strict : d < 1)
    (forward : p.StrongMixture x y d (PureRatioBound (ENNReal.ofReal (Real.exp (e : ℝ)))))
    (reverse : p.StrongMixture y x d (PureRatioBound (ENNReal.ofReal (Real.exp (e : ℝ))))) :
    RosterLeafPrivacy p x y (.symmetric {approxDP := some ⟨Numerics.roundUp e,d⟩}) := by
  let a : DirectionalGuarantee := {approxDP := some ⟨Numerics.roundUp e,d⟩}
  have fields (rev : Bool) : (renyiOperand (.symmetric a) rev).approxDP = a.approxDP ∧
      (renyiOperand (.symmetric a) rev).renyi = none ∧
      ∀ z, (renyiOperand (.symmetric a) rev).zcdp = some z → z.delta = 0 := by
    cases h : a.pureBound with
    | none => cases rev <;> simp [renyiOperand,PrivacyGuarantee.withPureZCDP,PrivacyGuarantee.symmetric,h,a]
    | some r => cases rev <;> simp [renyiOperand,PrivacyGuarantee.withPureZCDP,PrivacyGuarantee.symmetric,h,a]
  refine ⟨?_,?_,?_,?_⟩
  · intro analyst n
    have f := WithMixture.approxDP_of_pureRatio e d _ _ (forward.view p x y d _ analyst n) strict
    have r := WithMixture.approxDP_of_pureRatio e d _ _ (reverse.view p y x d _ analyst n) strict
    simpa [PrivacyGuarantee.Holds,DirectionalGuarantee.Holds,PrivacyGuarantee.symmetric,OptionalHolds] using
      And.intro (f.roundUp e d _ _ he hd strict.le) (r.roundUp e d _ _ he hd strict.le)
  · intro rev b t present decoded _ _
    rw [(fields rev).1] at present
    change some (⟨Numerics.roundUp e,d⟩ : ApproxDP) = some b at present
    cases Option.some.inj present
    have round : e ≤ t := by
      have ht := Model.Algebraic.toReal_of_toRat?_eq_some decoded
      have hf := Model.Algebraic.isFinite_of_toRat?_eq_some decoded
      have hh := Numerics.roundUp_sound e
      rw [Model.toEReal_eq_coe_toReal_of_isFinite _ hf,ht] at hh
      exact_mod_cast (EReal.coe_le_coe_iff.mp hh)
    have good : p.StrongMixture (if rev then y else x) (if rev then x else y) d
        (PureRatioBound (ENNReal.ofReal (Real.exp (e : ℝ)))) := by cases rev <;> assumption
    apply Protocol.StrongMixture.imp _ _ _ _ _ _ good
    intro u v _ _ hb out
    exact (hb out).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by exact_mod_cast round))) le_rfl)
  · intro rev b present
    rw [(fields rev).2.1] at present
    contradiction
  · intro rev b present pos
    rw [(fields rev).2.2 b present] at pos
    exact (lt_irrefl _ pos).elim

/-- Leaf contract for the capped scalar filter's successful native map. -/
theorem scalarDPFilterStart_rosterLeaf {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (budget : Rat × Rat) (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) (g : PrivacyGuarantee)
    (mapped : (scalarDPFilterStart o d budget checked).publicMap e = .ok g)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e) :
    RosterLeafPrivacy ((BudgetChildMode.filter o (budget.1,1) (scalarDPFilterCharge budget.2)).protocol (d := d) catalogue) x y g := by
  rw [scalarDPFilterStart_map] at mapped
  split at mapped
  next covered =>
    cases Except.ok.inj mapped
    have near := o.input.covers_sound builtin.1 builtin.2 e d covered x.val y.val close
    exact rosterLeaf_of_scalarDP _ x y _ _ valid.1 valid.2.1 valid.2.2
      (scalarDPFilter_strongDP catalogue _ _ valid.1 valid.2.1 valid.2.2 x y near false)
      (scalarDPFilter_strongDP catalogue _ _ valid.1 valid.2.1 valid.2.2 x y near true)
  next => contradiction

/-- A symmetric zCDP cap exposes the same good protocol for all orders
    in each direction. Pure promotion cannot replace the existing field. -/
theorem rosterLeaf_of_scalarZCDP {X A : Type} {Q : Type u} (p : Protocol X Q A)
    (x y : X) (budget : Rat × Rat) (nonneg : 0 ≤ budget.1)
    (forward : p.StrongMixture x y budget.2 (ZCDP.Holds budget.1))
    (reverse : p.StrongMixture y x budget.2 (ZCDP.Holds budget.1)) :
    RosterLeafPrivacy p x y (.symmetric {zcdp := some ⟨budget.1,budget.2⟩}) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro analyst n
    simpa [PrivacyGuarantee.Holds,PrivacyGuarantee.symmetric,DirectionalGuarantee.Holds,OptionalHolds,
      ZCDPRepresentation.Holds] using
      And.intro (And.intro nonneg (Protocol.StrongMixture.view _ _ _ _ _ forward analyst n))
        (And.intro nonneg (Protocol.StrongMixture.view _ _ _ _ _ reverse analyst n))
  · intro rev b e present
    cases rev <;> simp [renyiOperand,PrivacyGuarantee.withPureZCDP,PrivacyGuarantee.symmetric,
      DirectionalGuarantee.pureBound] at present
  · intro rev b present
    cases rev <;> simp [renyiOperand,PrivacyGuarantee.withPureZCDP,PrivacyGuarantee.symmetric,
      DirectionalGuarantee.pureBound] at present
  · intro rev b present _ _
    cases rev <;>
      simp [renyiOperand,PrivacyGuarantee.withPureZCDP,PrivacyGuarantee.symmetric,
        DirectionalGuarantee.pureBound] at present <;>
      subst b <;> first | exact forward | exact reverse

/-- Proof-side request for the existing native concentrated scalar filter. -/
def scalarZCDPFilterStart (o : PackedOdometer) (d : Metric.Distance o.input.kind.M) (budget : Rat × Rat)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ()) :
    SerialChildRequest o (BudgetSlot ((Rat × Rat) × List o.ChildMap)) :=
  let cap := approxZCDPBudgetMap (fun e => o.input.covers e d) budget
  let h := packOdometerFilter_inputSpace o d (budget.1,1) (zCDPFilterCharge budget.2) cap
  .filter o d (budget.1,1) (zCDPFilterCharge budget.2) cap (congrArg PackedSpace.kind h)
    (checked_rekey _ _ h _ checked)

theorem scalarZCDPFilterStart_inputSpace (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (budget : Rat × Rat) (checked) : (scalarZCDPFilterStart o d budget checked).packed.inputSpace = o.input :=
  packOdometerFilter_inputSpace _ _ _ _ _

theorem scalarZCDPFilterStart_observationSound {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (budget : Rat × Rat) (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (builtin : o.input.kind.Builtin) (checked :
      o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ()) :
    (scalarZCDPFilterStart o d budget checked).ObservationSound
      (BudgetChildMode.filter o (budget.1,1) (zCDPFilterCharge budget.2)) d :=
  .ofPolicy rfl (.filter _ _) (packOdometerFilter_map o d (budget.1,1) (zCDPFilterCharge budget.2)
    (approxZCDPBudgetMap (fun e => o.input.covers e d) budget) (scalarZCDPFilterStart o d budget checked).key)
    (o.input.scalarZCDPPolicy d budget valid builtin)

private abbrev checkedScalarDPStart (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (budget : Rat × Rat) (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1) (checked) :=
  (scalarDPFilterStart o d budget checked).withFilterObservation
    (packOdometerFilter_observation o d (budget.1,1) (scalarDPFilterCharge budget.2)
      (approxDPBudgetMap (fun e => o.input.covers e d) budget) (o.input.scalarDPPolicy d budget valid))

private abbrev checkedScalarZCDPStart (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (budget : Rat × Rat) (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1) (checked) :=
  (scalarZCDPFilterStart o d budget checked).withFilterObservation
    (packOdometerFilter_observation o d (budget.1,1) (zCDPFilterCharge budget.2)
      (approxZCDPBudgetMap (fun e => o.input.covers e d) budget) (o.input.scalarZCDPPolicy d budget valid))

theorem packScalarDPFilter_observationSound (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (budget : Rat × Rat) (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1) (builtin : o.input.kind.Builtin)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ()) :
    (packScalarDPFilter o d budget valid).SerialObservationSound o
      (BudgetChildMode.filter o (budget.1,1) (scalarDPFilterCharge budget.2)) d :=
  ⟨checkedScalarDPStart o d budget valid checked,rfl,
    (scalarDPFilterStart_observationSound budget valid builtin checked).withFilterObservation _⟩

theorem packScalarZCDPFilter_observationSound (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (budget : Rat × Rat) (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1) (builtin : o.input.kind.Builtin)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ()) :
    (packScalarZCDPFilter o d budget valid).SerialObservationSound o
      (BudgetChildMode.filter o (budget.1,1) (zCDPFilterCharge budget.2)) d :=
  ⟨checkedScalarZCDPStart o d budget valid checked,rfl,
    (scalarZCDPFilterStart_observationSound budget valid builtin checked).withFilterObservation _⟩

/-- Both scalar ABI modes use the same ledger and attach the policy
    justified by the decoded bounds. -/
theorem scalarFilterStart_builder (o : PackedOdometer) (distance : Value)
    (d : Metric.Distance o.input.kind.M) (decoded : o.filterDistance distance = .ok d)
    (bits deltaBits : UInt64) (budget : Rat × Rat)
    (cost : decodeFloat (Float.ofBits bits) = some budget.1)
    (slack : decodeFloat (Float.ofBits deltaBits) = some budget.2)
    (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1) (concentrated : UInt8) :
    ffiMakeScalarPrivacyFilter (.odometer o) distance bits deltaBits concentrated = .ok
      (if concentrated != 0 then packScalarZCDPFilter o d budget valid
        else packScalarDPFilter o d budget valid) := by
  simp [ffiMakeScalarPrivacyFilter,decoded,cost,slack,Bind.bind,Except.bind,Except.mapError,Except.pure,Pure.pure]
  rw [dite_eq_left valid]
  by_cases zero : concentrated = 0 <;> simp only [zero,ite_true,ite_false]

/-- Connect an actual approximate-DP ABI filter to one fixed protocol and
    to the allocation its serial execution model uses. The opening and
    allocation premise specifies primitive effects, not transcript privacy.
    `run` supplies the checked one-shot submission view, not a view of
    reports, nested calls, or overlapping executions. -/
theorem ffiMakeScalarPrivacyFilter_approxDP_view (o : PackedOdometer) (distance : Value)
    (d : Metric.Distance o.input.kind.M) (decoded : o.filterDistance distance = .ok d)
    (bits deltaBits : UInt64) (budget : Rat × Rat)
    (cost : decodeFloat (Float.ofBits bits) = some budget.1)
    (slack : decodeFloat (Float.ofBits deltaBits) = some budget.2)
    (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (builtin : o.input.kind.Builtin) (checked :
      o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (p : PackedMeasurement) (built : ffiMakeScalarPrivacyFilter (.odometer o) distance bits deltaBits 0 = .ok p)
    (run : SerialOdometerRuntime o (· d) (scalarDPFilterCharge budget.2))
    (before : ValidInput o.input.domain → Void IO.RealWorld)
    (allocate : ∀ x, ∃ h s u, Entropy.openSource (before x) = .ok h s ∧
      Std.Mutex.new (BudgetSlot.initial (((budget.1,1),[]) : (Rat × Rat) × List o.ChildMap)) s = .mk (run.cell x) u ∧
      (run.mutex x).atState (serialSlot (0,(budget.1,1),[])) u) :
    p.ViewRefines o.input ((BudgetChildMode.filter o (budget.1,1) (scalarDPFilterCharge budget.2)).protocol id)
      (run.protocol (budget.1,1) |>.view) ∧
    ∀ (x : ValidInput o.input.domain) (v : Value), o.input.readMember v = .ok x.val →
      ∃ u, ffiMeasureInvoke p v (before x) =
        .ok (.queryable (o.bindFilterState d x.val x.property (scalarDPFilterCharge budget.2) (run.cell x))) u ∧
        (run.mutex x).atState (serialSlot (0,(budget.1,1),[])) u := by
  have builtStart : ffiMakeScalarPrivacyFilter (.odometer o) distance bits deltaBits 0 =
      .ok (packScalarDPFilter o d budget valid) :=
    scalarFilterStart_builder o distance d decoded bits deltaBits budget cost slack valid 0
  have eq := Except.ok.inj (built.symm.trans builtStart)
  subst p
  let start := checkedScalarDPStart o d budget valid checked
  have space : start.packed.inputSpace = o.input := scalarDPFilterStart_inputSpace o d budget checked
  have sound : start.ObservationSound (BudgetChildMode.filter o (budget.1,1) (scalarDPFilterCharge budget.2)) d :=
    (scalarDPFilterStart_observationSound (d := d) budget valid builtin checked).withFilterObservation _
  refine ⟨⟨space,builtin,sound.protocolMap space,
    run.view_eq (budget.1,1)⟩,?_⟩
  intro x v read
  obtain ⟨h,s,u,opened,allocated,idle⟩ := allocate x
  refine ⟨u,?_,idle⟩
  exact start.invoke_allocated x v (readMember_rekey _ _ space start.key v x.val read)
    (before x) s u h opened (run.cell x) allocated

/-- The actual scalar approximate-DP constructor map also certifies the
    protocol with separate raw ABI report turns. The report's native
    snapshot is linked by `SerialChildRequest.ffiFilterReport_after_prefix`;
    this statement does not supply a deployment schedule. -/
theorem ffiMakeScalarPrivacyFilter_approxDP_reportMap (o : PackedOdometer) (distance : Value)
    (d : Metric.Distance o.input.kind.M) (decoded : o.filterDistance distance = .ok d)
    (bits deltaBits : UInt64) (budget : Rat × Rat)
    (cost : decodeFloat (Float.ofBits bits) = some budget.1)
    (slack : decodeFloat (Float.ofBits deltaBits) = some budget.2)
    (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (builtin : o.input.kind.Builtin) (checked :
      o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (p : PackedMeasurement) (built : ffiMakeScalarPrivacyFilter (.odometer o) distance bits deltaBits 0 = .ok p)
    {Q : Type} (catalogue : Q → SerialRequest o (· d)) :
    ∃ space : p.inputSpace = o.input,
      p.ProtocolMapSound o.input space
        (((BudgetChildMode.filter o (budget.1,1) (scalarDPFilterCharge budget.2)).protocol catalogue)
          |>.withPublicTurns (serialReportReply catalogue)) := by
  have eq := Except.ok.inj (built.symm.trans
    (scalarFilterStart_builder o distance d decoded bits deltaBits budget cost slack valid 0))
  change p = packScalarDPFilter o d budget valid at eq
  subst p
  let start := checkedScalarDPStart o d budget valid checked
  have space : start.packed.inputSpace = o.input := scalarDPFilterStart_inputSpace o d budget checked
  have sound : start.ObservationSound (BudgetChildMode.filter o (budget.1,1) (scalarDPFilterCharge budget.2)) d :=
    (scalarDPFilterStart_observationSound (d := d) budget valid builtin checked).withFilterObservation _
  exact ⟨space,sound.protocolMap_reports space catalogue⟩

/-- Nonzero modes carry checked approximate-zCDP accounting for the
    exact serialized allocation returned by the ABI. -/
theorem ffiMakeScalarPrivacyFilter_approxZCDP_view (o : PackedOdometer) (distance : Value)
    (d : Metric.Distance o.input.kind.M) (decoded : o.filterDistance distance = .ok d)
    (bits deltaBits : UInt64) (budget : Rat × Rat)
    (cost : decodeFloat (Float.ofBits bits) = some budget.1)
    (slack : decodeFloat (Float.ofBits deltaBits) = some budget.2)
    (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (builtin : o.input.kind.Builtin) (checked :
      o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (mode : UInt8) (nonzero : (mode != 0) = true) (p : PackedMeasurement)
    (built : ffiMakeScalarPrivacyFilter (.odometer o) distance bits deltaBits mode = .ok p)
    (run : SerialOdometerRuntime o (· d) (zCDPFilterCharge budget.2))
    (before : ValidInput o.input.domain → Void IO.RealWorld)
    (allocate : ∀ x, ∃ h s u, Entropy.openSource (before x) = .ok h s ∧
      Std.Mutex.new (BudgetSlot.initial (((budget.1,1),[]) : (Rat × Rat) × List o.ChildMap)) s = .mk (run.cell x) u ∧
      (run.mutex x).atState (serialSlot (0,(budget.1,1),[])) u) :
    p.ViewRefines o.input ((BudgetChildMode.filter o (budget.1,1) (zCDPFilterCharge budget.2)).protocol id)
      (run.protocol (budget.1,1) |>.view) ∧
    ∀ (x : ValidInput o.input.domain) (v : Value), o.input.readMember v = .ok x.val →
      ∃ u, ffiMeasureInvoke p v (before x) =
        .ok (.queryable (o.bindFilterState d x.val x.property (zCDPFilterCharge budget.2) (run.cell x))) u ∧
        (run.mutex x).atState (serialSlot (0,(budget.1,1),[])) u := by
  let start := checkedScalarZCDPStart o d budget valid checked
  have builtStart : ffiMakeScalarPrivacyFilter (.odometer o) distance bits deltaBits mode =
      .ok (packScalarZCDPFilter o d budget valid) := by
    simpa only [nonzero,ite_true] using
      scalarFilterStart_builder o distance d decoded bits deltaBits budget cost slack valid mode
  have eq := Except.ok.inj (built.symm.trans builtStart)
  subst p
  have space : start.packed.inputSpace = o.input := scalarZCDPFilterStart_inputSpace o d budget checked
  have sound : start.ObservationSound (BudgetChildMode.filter o (budget.1,1) (zCDPFilterCharge budget.2)) d :=
    (scalarZCDPFilterStart_observationSound (d := d) budget valid builtin checked).withFilterObservation _
  refine ⟨⟨space,builtin,sound.protocolMap space,
    run.view_eq (budget.1,1)⟩,?_⟩
  intro x v read
  obtain ⟨h,s,u,opened,allocated,idle⟩ := allocate x
  refine ⟨u,?_,idle⟩
  exact start.invoke_allocated x v (readMember_rekey _ _ space start.key v x.val read)
    (before x) s u h opened (run.cell x) allocated

/-- The actual scalar approximate-zCDP map also covers adaptive schedules
    that observe reports on raw ABI values. The reported ledger is public
    postprocessing, not a bound substituted for the constructor map. -/
theorem ffiMakeScalarPrivacyFilter_approxZCDP_reportMap (o : PackedOdometer) (distance : Value)
    (d : Metric.Distance o.input.kind.M) (decoded : o.filterDistance distance = .ok d)
    (bits deltaBits : UInt64) (budget : Rat × Rat)
    (cost : decodeFloat (Float.ofBits bits) = some budget.1)
    (slack : decodeFloat (Float.ofBits deltaBits) = some budget.2)
    (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (builtin : o.input.kind.Builtin) (checked :
      o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (mode : UInt8) (nonzero : (mode != 0) = true) (p : PackedMeasurement)
    (built : ffiMakeScalarPrivacyFilter (.odometer o) distance bits deltaBits mode = .ok p)
    {Q : Type} (catalogue : Q → SerialRequest o (· d)) :
    ∃ space : p.inputSpace = o.input,
      p.ProtocolMapSound o.input space
        (((BudgetChildMode.filter o (budget.1,1) (zCDPFilterCharge budget.2)).protocol catalogue)
          |>.withPublicTurns (serialReportReply catalogue)) := by
  have builtStart : ffiMakeScalarPrivacyFilter (.odometer o) distance bits deltaBits mode =
      .ok (packScalarZCDPFilter o d budget valid) := by
    simpa only [nonzero,ite_true] using
      scalarFilterStart_builder o distance d decoded bits deltaBits budget cost slack valid mode
  have eq := Except.ok.inj (built.symm.trans builtStart)
  subst p
  let start := checkedScalarZCDPStart o d budget valid checked
  have space : start.packed.inputSpace = o.input := scalarZCDPFilterStart_inputSpace o d budget checked
  have sound : start.ObservationSound (BudgetChildMode.filter o (budget.1,1) (zCDPFilterCharge budget.2)) d :=
    (scalarZCDPFilterStart_observationSound (d := d) budget valid builtin checked).withFilterObservation _
  exact ⟨space,sound.protocolMap_reports space catalogue⟩

private theorem scalarZCDPFilterStart_map (o : PackedOdometer) (d e : Metric.Distance o.input.kind.M)
    (budget : Rat × Rat) (checked) :
    (scalarZCDPFilterStart o d budget checked).publicMap e =
      if o.input.covers e d then .ok (.symmetric {zcdp := some ⟨budget.1,budget.2⟩})
      else .error .invalidDistance := by
  let privacy := approxZCDPBudgetMap (fun e => o.input.covers e d) budget
  calc
    _ = (match privacy e with | some g => .ok g | none => .error .invalidDistance) :=
      packOdometerFilter_map o d (budget.1,1) (zCDPFilterCharge budget.2) privacy
        (scalarZCDPFilterStart o d budget checked).key e
    _ = _ := by cases h : o.input.covers e d <;> simp [privacy,approxZCDPBudgetMap,h]

/-- Full leaf contract at the successful native scalar zCDP map. -/
theorem scalarZCDPFilterStart_rosterLeaf {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (budget : Rat × Rat)
    (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) (g : PrivacyGuarantee)
    (mapped : (scalarZCDPFilterStart o d budget checked).publicMap e = .ok g)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e) :
    RosterLeafPrivacy ((BudgetChildMode.filter o (budget.1,1) (zCDPFilterCharge budget.2)).protocol (d := d) catalogue) x y g := by
  rw [scalarZCDPFilterStart_map] at mapped
  split at mapped
  next cover =>
    cases Except.ok.inj mapped
    have near := o.input.covers_sound builtin.1 builtin.2 e d cover x.val y.val close
    exact rosterLeaf_of_scalarZCDP _ x y budget valid.1
      (scalarZCDPFilter_strong catalogue budget valid x y near false)
      (scalarZCDPFilter_strong catalogue budget valid x y near true)
  next => contradiction

/-- A parent scalar zCDP accountant charges the child's declared cap,
    not its observed spend. Both directions use the same selected cost. -/
theorem scalarZCDPFilterStart_asChild {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (budget : Rat × Rat)
    (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) (g : PrivacyGuarantee)
    (mapped : (scalarZCDPFilterStart o d budget checked).publicMap e = .ok g)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e) :
    g.approxZCDPScalarCost = some budget ∧
    let p := (BudgetChildMode.filter o (budget.1,1) (zCDPFilterCharge budget.2)).protocol (d := d) catalogue
    p.StrongMixture x y budget.2 (ZCDP.Holds budget.1) ∧ p.StrongMixture y x budget.2 (ZCDP.Holds budget.1) := by
  rw [scalarZCDPFilterStart_map] at mapped
  split at mapped
  next cover =>
    cases Except.ok.inj mapped
    have near := o.input.covers_sound builtin.1 builtin.2 e d cover x.val y.val close
    refine ⟨?_,scalarZCDPFilter_strong catalogue budget valid x y near false,
      scalarZCDPFilter_strong catalogue budget valid x y near true⟩
    simp [PrivacyGuarantee.approxZCDPScalarCost,PrivacyGuarantee.approxZCDPCost,
      PrivacyGuarantee.withPureZCDP,PrivacyGuarantee.symmetric,DirectionalGuarantee.pureBound]
  next => contradiction

/-- Read the scalar cost from the actual startup map, then use the live
    child protocol at that cost. No child request needs replay evidence. -/
theorem scalarZCDPFilterStart_contextualAsChild {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q H : Type} {g : NativeSession.Guard} (catalogue : Q → ContextualSerialRequest o.input g (· d))
    (budget : Rat × Rat) (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) {cost : PrivacyGuarantee}
    (mapped : (scalarZCDPFilterStart o d budget checked).publicMap e = .ok cost)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e)
    {c : Rat × Rat} (selected : cost.approxZCDPScalarCost = some c) :
    ((RecursiveNode.contextualFilterLeaf o d (budget.1,1) (zCDPFilterCharge budget.2)
      catalogue : RecursiveNode _ _ _ H).spec).StrongApproxZCDP x y c := by
  rw [scalarZCDPFilterStart_map] at mapped
  split at mapped
  next cover =>
    cases Except.ok.inj mapped
    have eq : budget = c := by
      simpa [PrivacyGuarantee.approxZCDPScalarCost,PrivacyGuarantee.approxZCDPCost,
        PrivacyGuarantee.withPureZCDP,PrivacyGuarantee.symmetric,DirectionalGuarantee.pureBound] using selected
    subst c
    exact RecursiveNode.contextualFilterLeaf_strongApproxZCDP catalogue budget valid x y
      (o.input.covers_sound builtin.1 builtin.2 e d cover x.val y.val close)
  next => contradiction

/-- Leaf contract for the fixed allocation's successful native map. -/
theorem fixedDPStart_rosterLeaf {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (slots : List (Rat × Rat)) (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) (g : PrivacyGuarantee)
    (mapped : (fixedDPStart o d slots checked).publicMap e = .ok g)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e) :
    RosterLeafPrivacy ((BudgetChildMode.fixed slots fixedDPCharge).protocol (d := d) catalogue) x y g := by
  rw [fixedDPStart_map] at mapped
  split at mapped
  next covered =>
    cases Except.ok.inj mapped
    have near := o.input.covers_sound builtin.1 builtin.2 e d covered x.val y.val close
    have h := scalarMixtureTotal_valid slots (fun b hb => ⟨(valid b hb).1,(valid b hb).2.1,(valid b hb).2.2.le⟩)
    exact rosterLeaf_of_scalarDP _ x y _ _ h.1 h.2.1 (scalarMixtureTotal_lt_one slots (fun b hb => (valid b hb).2.2))
      (fixedDP_strongDP catalogue slots valid x y near false) (fixedDP_strongDP catalogue slots valid x y near true)
  next => contradiction

/-- The parent gets the common-good protocol at the epsilon it actually
    decoded, not necessarily the exact rational epsilon of the child ledger. -/
theorem fixedDPStart_asChild {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (slots : List (Rat × Rat))
    (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) (g : PrivacyGuarantee)
    (mapped : (fixedDPStart o d slots checked).publicMap e = .ok g)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e)
    (c : Rat × Rat) (selected : g.approxDPCost = some c) :
    ((BudgetChildMode.fixed slots fixedDPCharge).protocol (d := d) catalogue).StrongApproxDP x y c := by
  rw [fixedDPStart_map] at mapped
  split at mapped
  next cover =>
    cases Except.ok.inj mapped
    have near := o.input.covers_sound builtin.1 builtin.2 e d cover x.val y.val close
    exact Protocol.StrongApproxDP.ofRoundedCost _ x y (scalarMixtureTotal slots) c
      ⟨fixedDP_strongDP catalogue slots valid x y near false,
        fixedDP_strongDP catalogue slots valid x y near true⟩ selected
  next => contradiction

/-- A scalar DP filter is reusable at the actual rounded native charge. -/
theorem scalarDPFilterStart_asChild {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (budget : Rat × Rat)
    (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) (g : PrivacyGuarantee)
    (mapped : (scalarDPFilterStart o d budget checked).publicMap e = .ok g)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e)
    (c : Rat × Rat) (selected : g.approxDPCost = some c) :
    ((BudgetChildMode.filter o (budget.1,1) (scalarDPFilterCharge budget.2)).protocol (d := d) catalogue).StrongApproxDP x y c := by
  rw [scalarDPFilterStart_map] at mapped
  split at mapped
  next cover =>
    cases Except.ok.inj mapped
    have near := o.input.covers_sound builtin.1 builtin.2 e d cover x.val y.val close
    exact Protocol.StrongApproxDP.ofRoundedCost _ x y budget c
      ⟨scalarDPFilter_strongDP catalogue budget.1 budget.2 valid.1 valid.2.1 valid.2.2 x y near false,
        scalarDPFilter_strongDP catalogue budget.1 budget.2 valid.1 valid.2.1 valid.2.2 x y near true⟩ selected
  next => contradiction

/-- Transport the live fixed-slot transcript bound to the parent's selected
    (possibly rounded) approximate-DP charge. -/
theorem fixedDPStart_contextualAsChild {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q H : Type} {g : NativeSession.Guard} (catalogue : Q → ContextualSerialRequest o.input g (· d))
    (slots : List (Rat × Rat)) (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) {cost : PrivacyGuarantee}
    (mapped : (fixedDPStart o d slots checked).publicMap e = .ok cost)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e)
    {c : Rat × Rat} (selected : cost.approxDPCost = some c) :
    ((RecursiveNode.contextualFixedLeaf o.input d slots fixedDPCharge
      catalogue : RecursiveNode _ _ _ H).spec).StrongApproxDP x y c := by
  rw [fixedDPStart_map] at mapped
  split at mapped
  next cover =>
    cases Except.ok.inj mapped
    have near := o.input.covers_sound builtin.1 builtin.2 e d cover x.val y.val close
    exact Protocol.StrongApproxDP.ofRoundedCost _ x y (scalarMixtureTotal slots) c
      (RecursiveNode.contextualFixedLeaf_strongApproxDP catalogue slots valid x y near) selected
  next => contradiction

/-- Transport the live scalar filter's bound to the parent's selected
    charge, using coverage from the same startup map. -/
theorem scalarDPFilterStart_contextualAsChild {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q H : Type} {g : NativeSession.Guard} (catalogue : Q → ContextualSerialRequest o.input g (· d))
    (budget : Rat × Rat) (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) {cost : PrivacyGuarantee}
    (mapped : (scalarDPFilterStart o d budget checked).publicMap e = .ok cost)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e)
    {c : Rat × Rat} (selected : cost.approxDPCost = some c) :
    ((RecursiveNode.contextualFilterLeaf o d (budget.1,1) (scalarDPFilterCharge budget.2)
      catalogue : RecursiveNode _ _ _ H).spec).StrongApproxDP x y c := by
  rw [scalarDPFilterStart_map] at mapped
  split at mapped
  next cover =>
    cases Except.ok.inj mapped
    have near := o.input.covers_sound builtin.1 builtin.2 e d cover x.val y.val close
    exact Protocol.StrongApproxDP.ofRoundedCost _ x y budget c
      (RecursiveNode.contextualFilterLeaf_strongApproxDP catalogue budget valid x y near) selected
  next => contradiction

/-- Proof-side request for the native fixed scalar zCDP allocation. -/
def fixedZCDPStart (o : PackedOdometer) (d : Metric.Distance o.input.kind.M) (slots : List (Rat × Rat))
    (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ()) :
    SerialChildRequest o (BudgetSlot (List (Rat × Rat))) :=
  let cap := fixedApproxZCDPMap (fun e => o.input.covers e d) slots
  let h := packBudgetComposition_inputSpace o.input d slots fixedZCDPCharge cap
  let start := SerialChildRequest.fixed o d slots fixedZCDPCharge cap
    (congrArg PackedSpace.kind h) (checked_rekey _ _ h _ checked)
  start.withFixedObservation (packBudgetComposition_observation o.input d slots fixedZCDPCharge cap
    (o.input.fixedZCDPPolicy d slots valid))

theorem fixedZCDPStart_packed (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (slots : List (Rat × Rat)) (valid) (checked) :
    (fixedZCDPStart o d slots valid checked).packed = packFixedZCDP o.input d slots valid :=
  (packFixedZCDP_eq o.input d slots valid).symm

theorem fixedZCDPStart_inputSpace (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (slots : List (Rat × Rat)) (valid) (checked) : (fixedZCDPStart o d slots valid checked).packed.inputSpace = o.input := by
  unfold fixedZCDPStart
  refine (SerialChildRequest.withFixedObservation_inputSpace _ _).trans ?_
  exact packBudgetComposition_inputSpace _ _ _ _ _

private theorem fixedZCDPStart_map_eq (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (slots : List (Rat × Rat)) (valid) (checked) (e : Metric.Distance o.input.kind.M) :
    (fixedZCDPStart o d slots valid checked).publicMap e =
      match fixedApproxZCDPMap (fun a => o.input.covers a d) slots e with
      | some g => .ok g | none => .error .invalidDistance := by
  let cap := fixedApproxZCDPMap (fun a => o.input.covers a d) slots
  unfold fixedZCDPStart
  refine (congrFun (SerialChildRequest.withFixedObservation_map _ _) e).trans ?_
  exact packBudgetComposition_map o.input d slots fixedZCDPCharge cap
    (congrArg PackedSpace.kind (packBudgetComposition_inputSpace o.input d slots fixedZCDPCharge cap)) e

theorem fixedZCDPStart_observationSound {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (slots : List (Rat × Rat)) (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (builtin : o.input.kind.Builtin) (checked :
      o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ()) :
    (fixedZCDPStart o d slots valid checked).ObservationSound (BudgetChildMode.fixed slots fixedZCDPCharge) d :=
  .ofPolicy rfl (.fixed _ _) (fixedZCDPStart_map_eq o d slots valid checked)
    (o.input.fixedZCDPPolicy d slots valid builtin)

/-- The two fixed scalar ABI modes produce the packed requests at the
    very same checked arrays (including their order and length). -/
theorem fixedScalarStart_builder (o : PackedOdometer) (distance : Value)
    (raw : o.input.kind.distance.denote) (decoded : distance.readDistance o.input.kind = .ok raw)
    (xs ys : Array Float) (costs slacks : List Rat)
    (cost : xs.toList.mapM decodeFloat = some costs) (slack : ys.toList.mapM decodeFloat = some slacks)
    (len : costs.length = slacks.length)
    (valid : ∀ b ∈ costs.zip slacks, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (concentrated : UInt8) :
    let d := cast o.input.kind.distance_eq.symm raw
    ffiMakeAdaptiveComposition o.input distance (.mk .f64Array ⟨xs⟩) (.mk .f64Array ⟨ys⟩) concentrated = .ok
      (if concentrated != 0 then (fixedZCDPStart o d (costs.zip slacks) valid checked).packed
        else (fixedDPStart o d (costs.zip slacks) checked).packed) := by
  simp [ffiMakeAdaptiveComposition,decoded,Value.read,Value.as,cost,slack,len,
    fixedZCDPStart_packed,fixedDPStart_packed o _ _ checked valid,
    Bind.bind,Except.bind,Except.mapError,Except.pure,Pure.pure]
  rw [dite_eq_left valid]
  by_cases zero : concentrated = 0 <;> simp only [zero,ite_true,ite_false]

/-- Mode zero returns the certified fixed approximate-DP allocation. Its
    serial observer uses the cell allocated by the actual ABI invocation. -/
theorem ffiMakeAdaptiveComposition_approxDP_view (o : PackedOdometer) (distance : Value)
    (raw : o.input.kind.distance.denote) (decoded : distance.readDistance o.input.kind = .ok raw)
    (xs ys : Array Float) (costs slacks : List Rat)
    (cost : xs.toList.mapM decodeFloat = some costs) (slack : ys.toList.mapM decodeFloat = some slacks)
    (len : costs.length = slacks.length)
    (valid : ∀ b ∈ costs.zip slacks, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (builtin : o.input.kind.Builtin) (checked :
      o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (p : PackedMeasurement)
    (built : ffiMakeAdaptiveComposition o.input distance (.mk .f64Array ⟨xs⟩) (.mk .f64Array ⟨ys⟩) 0 = .ok p)
    (run : FixedBudgetRuntime o (cast o.input.kind.distance_eq.symm raw) fixedDPCharge)
    (before : ValidInput o.input.domain → Void IO.RealWorld)
    (allocate : ∀ x, ∃ h s u, Entropy.openSource (before x) = .ok h s ∧
      Std.Mutex.new (BudgetSlot.initial (costs.zip slacks)) s = .mk (run.cell x) u ∧
      (run.mutex x).atState (BudgetSlot.initial (costs.zip slacks)) u) :
    let d := cast o.input.kind.distance_eq.symm raw
    let slots := costs.zip slacks
    p.ViewRefines o.input ((BudgetChildMode.fixed slots fixedDPCharge).protocol (d := d) id)
      (run.protocol slots |>.view) ∧
    ∀ (x : ValidInput o.input.domain) (v : Value), o.input.readMember v = .ok x.val →
      ∃ u, ffiMeasureInvoke p v (before x) =
        .ok (.queryable (bindBudgetState o.input d fixedDPCharge x.val x.property (run.cell x))) u ∧
        (run.mutex x).atState (BudgetSlot.initial slots) u := by
  dsimp only
  let d := cast o.input.kind.distance_eq.symm raw
  let slots := costs.zip slacks
  have builtStart : ffiMakeAdaptiveComposition o.input distance (.mk .f64Array ⟨xs⟩) (.mk .f64Array ⟨ys⟩) 0 =
      .ok (fixedDPStart o d slots checked).packed :=
    fixedScalarStart_builder o distance raw decoded xs ys costs slacks cost slack len valid checked 0
  have eq := Except.ok.inj (built.symm.trans builtStart)
  subst p
  refine ⟨run.packed_approxDP slots valid builtin checked,?_⟩
  let start := fixedDPStart o d slots checked
  have space : start.packed.inputSpace = o.input := fixedDPStart_inputSpace o d slots checked
  intro x v read
  obtain ⟨h,s,u,opened,allocated,idle⟩ := allocate x
  refine ⟨u,?_,idle⟩
  exact start.invoke_allocated x v (readMember_rekey _ _ space start.key v x.val read)
    (before x) s u h opened (run.cell x) allocated

/-- Every nonzero mode returns the certified fixed approximate-zCDP
    allocation, and startup uses the very cell of the serial observer. -/
theorem ffiMakeAdaptiveComposition_approxZCDP_view (o : PackedOdometer) (distance : Value)
    (raw : o.input.kind.distance.denote) (decoded : distance.readDistance o.input.kind = .ok raw)
    (xs ys : Array Float) (costs slacks : List Rat)
    (cost : xs.toList.mapM decodeFloat = some costs) (slack : ys.toList.mapM decodeFloat = some slacks)
    (len : costs.length = slacks.length)
    (valid : ∀ b ∈ costs.zip slacks, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (builtin : o.input.kind.Builtin) (checked :
      o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (mode : UInt8) (nonzero : (mode != 0) = true) (p : PackedMeasurement)
    (built : ffiMakeAdaptiveComposition o.input distance (.mk .f64Array ⟨xs⟩) (.mk .f64Array ⟨ys⟩) mode = .ok p)
    (run : FixedBudgetRuntime o (cast o.input.kind.distance_eq.symm raw) fixedZCDPCharge)
    (before : ValidInput o.input.domain → Void IO.RealWorld)
    (allocate : ∀ x, ∃ h s u, Entropy.openSource (before x) = .ok h s ∧
      Std.Mutex.new (BudgetSlot.initial (costs.zip slacks)) s = .mk (run.cell x) u ∧
      (run.mutex x).atState (BudgetSlot.initial (costs.zip slacks)) u) :
    let d := cast o.input.kind.distance_eq.symm raw
    let slots := costs.zip slacks
    p.ViewRefines o.input ((BudgetChildMode.fixed slots fixedZCDPCharge).protocol (d := d) id)
      (run.protocol slots |>.view) ∧
    ∀ (x : ValidInput o.input.domain) (v : Value), o.input.readMember v = .ok x.val →
      ∃ u, ffiMeasureInvoke p v (before x) =
        .ok (.queryable (bindBudgetState o.input d fixedZCDPCharge x.val x.property (run.cell x))) u ∧
        (run.mutex x).atState (BudgetSlot.initial slots) u := by
  dsimp only
  let d := cast o.input.kind.distance_eq.symm raw
  let slots := costs.zip slacks
  let start := fixedZCDPStart o d slots valid checked
  have builtStart : ffiMakeAdaptiveComposition o.input distance (.mk .f64Array ⟨xs⟩) (.mk .f64Array ⟨ys⟩) mode =
      .ok start.packed := by
    simpa only [nonzero,ite_true] using
      fixedScalarStart_builder o distance raw decoded xs ys costs slacks cost slack len valid checked mode
  have eq := Except.ok.inj (built.symm.trans builtStart)
  subst p
  have space : start.packed.inputSpace = o.input := fixedZCDPStart_inputSpace o d slots valid checked
  refine ⟨⟨space,builtin,(fixedZCDPStart_observationSound slots valid builtin checked).protocolMap space,run.view_eq slots⟩,?_⟩
  intro x v read
  obtain ⟨h,s,u,opened,allocated,idle⟩ := allocate x
  refine ⟨u,?_,idle⟩
  exact start.invoke_allocated x v (readMember_rekey _ _ space start.key v x.val read)
    (before x) s u h opened (run.cell x) allocated

private theorem fixedZCDPStart_map (o : PackedOdometer) (d e : Metric.Distance o.input.kind.M)
    (slots : List (Rat × Rat)) (valid) (checked) :
    (fixedZCDPStart o d slots valid checked).publicMap e =
      if o.input.covers e d then
        .ok (.symmetric {zcdp := some ⟨(scalarMixtureTotal slots).1,(scalarMixtureTotal slots).2⟩})
      else .error .invalidDistance := by
  rw [fixedZCDPStart_map_eq]
  cases h : o.input.covers e d <;> simp [fixedApproxZCDPMap,approxZCDPBudgetMap,h]

/-- A fixed zCDP child supplies the same common-good evidence for a
    parent's scalar selector as a scalar filter. -/
theorem fixedZCDPStart_asChild {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (slots : List (Rat × Rat))
    (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) (g : PrivacyGuarantee)
    (mapped : (fixedZCDPStart o d slots valid checked).publicMap e = .ok g)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e) :
    g = .symmetric {zcdp := some ⟨(scalarMixtureTotal slots).1,(scalarMixtureTotal slots).2⟩} ∧
    g.approxZCDPScalarCost = some (scalarMixtureTotal slots) ∧
    ((BudgetChildMode.fixed slots fixedZCDPCharge).protocol (d := d) catalogue).StrongApproxZCDP x y
      (scalarMixtureTotal slots) := by
  rw [fixedZCDPStart_map] at mapped
  split at mapped
  next cover =>
    cases Except.ok.inj mapped
    have near := o.input.covers_sound builtin.1 builtin.2 e d cover x.val y.val close
    refine ⟨rfl,?_,fixedZCDP_strong catalogue slots valid x y near false,
      fixedZCDP_strong catalogue slots valid x y near true⟩
    simp [PrivacyGuarantee.approxZCDPScalarCost,PrivacyGuarantee.approxZCDPCost,
      PrivacyGuarantee.withPureZCDP,PrivacyGuarantee.symmetric,DirectionalGuarantee.pureBound]
  next => contradiction

/-- A live fixed-slot child is charged at the total selected from its
    actual packed startup map, irrespective of which slots it later uses. -/
theorem fixedZCDPStart_contextualAsChild {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q H : Type} {g : NativeSession.Guard} (catalogue : Q → ContextualSerialRequest o.input g (· d))
    (slots : List (Rat × Rat)) (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) {cost : PrivacyGuarantee}
    (mapped : (fixedZCDPStart o d slots valid checked).publicMap e = .ok cost)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e)
    {c : Rat × Rat} (selected : cost.approxZCDPScalarCost = some c) :
    ((RecursiveNode.contextualFixedLeaf o.input d slots fixedZCDPCharge
      catalogue : RecursiveNode _ _ _ H).spec).StrongApproxZCDP x y c := by
  rw [fixedZCDPStart_map] at mapped
  split at mapped
  next cover =>
    cases Except.ok.inj mapped
    have eq : scalarMixtureTotal slots = c := by
      simpa [PrivacyGuarantee.approxZCDPScalarCost,PrivacyGuarantee.approxZCDPCost,
        PrivacyGuarantee.withPureZCDP,PrivacyGuarantee.symmetric,DirectionalGuarantee.pureBound] using selected
    subst c
    exact RecursiveNode.contextualFixedLeaf_strongApproxZCDP catalogue slots valid x y
      (o.input.covers_sound builtin.1 builtin.2 e d cover x.val y.val close)
  next => contradiction

/-- Full leaf contract at the successful native fixed zCDP map. -/
theorem fixedZCDPStart_rosterLeaf {o : PackedOdometer} {d e : Metric.Distance o.input.kind.M}
    {Q : Type u} (catalogue : Q → SerialRequest o (· d)) (slots : List (Rat × Rat))
    (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (builtin : o.input.kind.Builtin) (g : PrivacyGuarantee)
    (mapped : (fixedZCDPStart o d slots valid checked).publicMap e = .ok g)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val e) :
    RosterLeafPrivacy ((BudgetChildMode.fixed slots fixedZCDPCharge).protocol (d := d) catalogue) x y g := by
  obtain ⟨rfl,_,f,r⟩ := fixedZCDPStart_asChild catalogue slots valid checked builtin g mapped x y close
  exact rosterLeaf_of_scalarZCDP _ x y _ (fixedScalarTotal_valid _ valid).1 f r

end OpenDP.Dynamic
