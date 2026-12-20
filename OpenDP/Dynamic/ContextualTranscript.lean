module

public import OpenDP.Dynamic.FixedTranscript
public import OpenDP.Dynamic.StrongBudget
import all OpenDP.Dynamic.Core
import all OpenDP.Dynamic.Release

@[expose] public section

open MeasureTheory
open OpenDP.Dynamic.NativeSession (Guard Opened Sources coins)
open FloatLib.Floats.Formats.BinaryInterchange

namespace OpenDP.Dynamic

set_option warningAsError true

local instance contextualTranscriptDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance contextualTranscriptMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance contextualTranscriptSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst :=
  k.spaceInst

/-- A checked request uses the packed live law. The space equalities connect
    its privacy premise to the data and distance stored by the parent. -/
structure ContextualSerialRequest (space : PackedSpace) (g : Guard)
    (prepare : (Metric.Distance space.kind.M → Except Error PrivacyGuarantee) → Except Error C) where
  packed : PackedMeasurement
  key : packed.input = space.kind
  live : packed.assumptions g
  domain : (key ▸ packed.value : space.kind.Meas Value).inputDomain = space.domain
  metric : (key ▸ packed.value : space.kind.Meas Value).inputMetric = space.metric
  checked : let m : space.kind.Meas Value := key ▸ packed.value
    space.kind.checkDescriptors m.inputDomain space.domain m.inputMetric space.metric = .ok ()
  cost : C
  prepared : prepare (key ▸ packed.value : space.kind.Meas Value).map = .ok cost

namespace ContextualSerialRequest

def program {space : PackedSpace} {g : Guard} {prepare : _ → Except Error C}
    (q : ContextualSerialRequest space g prepare) : space.kind.Meas Value :=
  q.key ▸ q.packed.value

/-- Built-in checks already establish the space equalities required for accounting. -/
def ofBuiltin {space : PackedSpace} {g : Guard} {prepare : _ → Except Error C}
    (p : PackedMeasurement) (live : p.assumptions g) (key : p.input = space.kind)
    (builtin : space.kind.Builtin)
    (checked : let m : space.kind.Meas Value := key ▸ p.value
      space.kind.checkDescriptors m.inputDomain space.domain m.inputMetric space.metric = .ok ())
    (cost : C) (prepared : prepare (key ▸ p.value : space.kind.Meas Value).map = .ok cost) :
    ContextualSerialRequest space g prepare :=
  let same := space.kind.checkDescriptors_sound builtin.1 builtin.2 _ _ _ _ checked
  ⟨p,key,live,same.1,same.2,checked,cost,prepared⟩

theorem sound {space : PackedSpace} {g : Guard} {prepare : _ → Except Error C}
    (q : ContextualSerialRequest space g prepare) : Contextual.Sound g q.program := by
  have rekey (k : SpaceKey) (h : q.packed.input = k) :
      Contextual.Sound g (h ▸ q.packed.value : k.Meas Value) := by
    subst k
    exact (q.packed.valid g q.live).2
  exact rekey _ q.key

noncomputable def reply {space : PackedSpace} {g : Guard} {prepare : _ → Except Error C}
    (q : ContextualSerialRequest space g prepare) (x : ValidInput space.domain) : PMF Value :=
  q.sound.choose x.val (q.domain.symm ▸ x.property)

theorem realizes {space : PackedSpace} {g : Guard} {prepare : _ → Except Error C}
    (q : ContextualSerialRequest space g prepare) (x : ValidInput space.domain) :
    NativeSession.Realizes (NativeSession.observe coins g) (q.program.eval x.val) (q.reply x) :=
  q.sound.choose_spec.1 _ _

theorem map_holds_at {space : PackedSpace} {g : Guard} {prepare : _ → Except Error C}
    (q : ContextualSerialRequest space g prepare) {d : Metric.Distance space.kind.M}
    (x y : ValidInput space.domain) (close : MetricSpace.close space.domain space.metric x.val y.val d)
    {bound : PrivacyGuarantee} (mapped : q.program.map d = .ok bound) :
    bound.Holds (q.reply x) (q.reply y) := by
  apply q.sound.choose_spec.2 x.val y.val d bound _ _ _ mapped
  change MetricSpace.close (q.key ▸ q.packed.value : space.kind.Meas Value).inputDomain
    (q.key ▸ q.packed.value : space.kind.Meas Value).inputMetric x.val y.val d
  rw [q.domain,q.metric]
  exact close

theorem map_holds {space : PackedSpace} {g : Guard} {d : Metric.Distance space.kind.M}
    (q : ContextualSerialRequest space g (· d)) (x y : ValidInput space.domain)
    (close : MetricSpace.close space.domain space.metric x.val y.val d) :
    q.cost.Holds (q.reply x) (q.reply y) :=
  q.map_holds_at x y close q.prepared

theorem release_law {space : PackedSpace} {g : Guard} {prepare : _ → Except Error C}
    (q : ContextualSerialRequest space g prepare) (x : ValidInput space.domain)
    (env : Entropy.Stream → Entropy.Session) (opened : Opened g env) :
    (∀ᵐ z ∂coins, ∃ a u, runRelease (q.program.eval x.val) ((env z.2).before z.1) = .ok a u) ∧
    ∀ a, coins {z | ∃ u, runRelease (q.program.eval x.val) ((env z.2).before z.1) = .ok a u} = q.reply x a := by
  classical
  refine ⟨NativeSession.successful opened (q.realizes x), fun a => ?_⟩
  have h := NativeSession.actual_law opened (q.realizes x) (fun b => decide (b = a))
  simp only [NativeSession.event, decide_eq_true_eq] at h
  have eventEq : {z : Sources | ∃ b u,
      runRelease (q.program.eval x.val) ((env z.2).before z.1) = .ok b u ∧ b = a} =
      {z : Sources | ∃ u, runRelease (q.program.eval x.val) ((env z.2).before z.1) = .ok a u} := by
    ext z
    exact ⟨fun ⟨b,u,he,hb⟩ => ⟨u,hb ▸ he⟩, fun ⟨u,he⟩ => ⟨a,u,he,rfl⟩⟩
  rw [eventEq,PMF.map_apply,tsum_eq_single a] at h
  · simpa using h
  · intro b hb
    simp [hb]

end ContextualSerialRequest

/-- Primitive assumptions for observing a real fixed-budget handle at idle
    call boundaries. Each conditional experiment starts with fresh streams.
    After admission, the source opens in the reservation's return world and
    the release preserves the charged parent cell until its finalizer. -/
structure ContextualFixedRuntime (space : PackedSpace) (g : Guard)
    (d : Metric.Distance space.kind.M) (charge : R → PrivacyGuarantee → Option R) where
  cell : ValidInput space.domain → Std.Mutex (BudgetSlot R)
  mutex : ∀ x, SerialMutex (cell x)
  before : ValidInput space.domain → Nat × R → ContextualSerialRequest space g (· d) →
    Sources → Void IO.RealWorld
  entropy : ValidInput space.domain → Nat × R → ContextualSerialRequest space g (· d) →
    Entropy.Stream → Entropy.Session
  entry : ∀ x s q, ∀ᵐ z ∂coins, (mutex x).atState ⟨s.1,false,s.2⟩ (before x s q z)
  source : ∀ x s q next, charge s.2 q.cost = some next → ∀ᵐ z ∂coins,
    ((entropy x s q) z.2).before z.1 = (reserveBudgetQuery (cell x) charge q.cost (before x s q z)).state
  opened : ∀ x s q next, charge s.2 q.cost = some next → Opened g (entropy x s q)
  frame : ∀ x s q next, charge s.2 q.cost = some next → ∀ᵐ z ∂coins,
    (mutex x).atState ⟨s.1+1,true,next⟩
      (resultWorld (runRelease (q.program.eval x.val) (((entropy x s q) z.2).before z.1)))

namespace ContextualFixedRuntime

variable {space : PackedSpace} {g : Guard} {d : Metric.Distance space.kind.M}
variable {charge : R → PrivacyGuarantee → Option R}

@[no_expose] def handle (run : ContextualFixedRuntime space g d charge)
    (x : ValidInput space.domain) : PackedQueryable :=
  bindBudgetState space d charge x.val x.property (run.cell x)

/-- The exported initializer produces the bound handle for this runtime
    when its allocation is the cell in the call-boundary contract. -/
theorem startup (run : ContextualFixedRuntime space g d charge)
    (x : ValidInput space.domain) (initial : R)
    (privacy : Metric.Distance space.kind.M → Option PrivacyGuarantee)
    (w v u : Void IO.RealWorld) (h : IO.FS.Handle) (opened : Entropy.openSource w = .ok h v)
    (allocated : Std.Mutex.new (BudgetSlot.initial initial) v = .mk (run.cell x) u) :
    ffiMeasureInvoke (packBudgetComposition space d initial charge privacy)
      (.mk space.kind.code (cast space.kind.carrier_eq x.val)) w =
        .ok (.queryable (run.handle x)) u :=
  ffiMeasureInvoke_budgetComposition space d initial charge privacy x.val x.property w v u h opened _ allocated

/-- Observe the actual exported outcome and the finalized slot in the same world. -/
noncomputable def rawStep (run : ContextualFixedRuntime space g d charge)
    (x : ValidInput space.domain) (s : Nat × R) (q : ContextualSerialRequest space g (· d)) :
    Law (BudgetSlot R × Option Value) :=
  ffiQueryableEvalStepLaw coins (run.mutex x).atState (run.handle x) q.packed (run.before x s q)

theorem rawStep_eq (run : ContextualFixedRuntime space g d charge)
    (x : ValidInput space.domain) (s : Nat × R) (q : ContextualSerialRequest space g (· d)) :
    run.rawStep x s q =
      budgetFinalizedLaw (charge s.2 q.cost) (q.reply x) ⟨s.1,false,s.2⟩ (fun n => ⟨s.1+1,false,n⟩) := by
  rw [rawStep,ffiQueryableEvalStepLaw_eq]
  exact SubmissionFrameOn.law coins (run.mutex x) _ _ _ _ _ _ _ _
    (fun n hn => q.release_law x _ (run.opened x s q n hn))
    (fixed_submission_frameOn coins charge x s q.packed q.key q.checked q.cost q.prepared _ _
      _ _ (run.entry x s q) (run.source x s q) (run.frame x s q))

noncomputable def step (run : ContextualFixedRuntime space g d charge)
    (x : ValidInput space.domain) (s : Nat × R) (q : ContextualSerialRequest space g (· d)) :
    Law ((Nat × R) × Option Value) :=
  (run.rawStep x s q).push (fun (slot,a) => ((slot.generation,slot.budget),a))

theorem step_eq (run : ContextualFixedRuntime space g d charge)
    (x : ValidInput space.domain) (s : Nat × R) (q : ContextualSerialRequest space g (· d)) :
    run.step x s q =
      match charge s.2 q.cost with
      | none => Law.dirac (s,none)
      | some next => Law.push (q.reply x) (fun a => ((s.1+1,next),some a)) := by
  unfold step
  rw [run.rawStep_eq]
  cases charge s.2 q.cost
  · simp only [budgetFinalizedLaw,Law.dirac_push]
  · simp only [budgetFinalizedLaw,Law.push_comp]
    rfl

noncomputable def protocol (run : ContextualFixedRuntime space g d charge) (initial : R) :
    Protocol (ValidInput space.domain) (ContextualSerialRequest space g (· d)) (Option Value) where
  State := Nat × R
  init _ := Law.dirac (0,initial)
  step := run.step
  init_probability _ := Law.dirac_probability _
  step_probability x s q := by
    rw [run.step_eq]
    split
    · exact Law.dirac_probability _
    · exact Law.push_probability _ (q.reply x).tsum_coe _

private noncomputable def refinement (run : ContextualFixedRuntime space g d charge) (initial : R)
    (x : ValidInput space.domain) :
    (run.protocol initial).StateRefinement
      (budgetProtocol (fun x q => (q.reply x : Law Value)) (fun x q => (q.reply x).tsum_coe)
        (fun r (q : ContextualSerialRequest space g (· d)) => charge r q.cost) initial) x x := by
  refine ⟨Prod.snd,Law.dirac_push _ _,fun s q => ?_⟩
  change Nat × R at s
  change (run.step x s q).push (fun (t,a) => (t.2,a)) = _
  rw [run.step_eq]
  cases hc : charge s.2 q.cost
  · simp only [hc,Law.dirac_push,budgetProtocol]
  · simp only [hc,Law.push_comp,budgetProtocol]
    rfl

/-- The executable and accounting views agree for every finite adaptive transcript. -/
theorem view_eq (run : ContextualFixedRuntime space g d charge) (initial : R)
    (x : ValidInput space.domain) (analyst : Analyst (ContextualSerialRequest space g (· d)) (Option Value)) (n : Nat) :
    (run.protocol initial).view x analyst n =
      (budgetProtocol (fun x q => (q.reply x : Law Value)) (fun x q => (q.reply x).tsum_coe)
        (fun r (q : ContextualSerialRequest space g (· d)) => charge r q.cost) initial).view x analyst n :=
  (run.refinement initial x).view_eq analyst n

/-- A single witness per direction works for every analyst and horizon. -/
theorem strongApproxDP
    (run : ContextualFixedRuntime space g d (fixedSlotCharge fun b c => fixedScalarSlotAllows b c.approxDPCost))
    (slots : List (Rat × Rat)) (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (x y : ValidInput space.domain)
    (close : MetricSpace.close space.domain space.metric x.val y.val d) :
    (run.protocol slots).StrongApproxDP x y (scalarMixtureTotal slots) := by
  have good := fixedDPBudget_strong
    (fun z (q : ContextualSerialRequest space g (· d)) => (q.reply z : Law Value))
    (fun z q => (q.reply z).tsum_coe) ContextualSerialRequest.cost slots valid x y
    (fun q => q.map_holds x y close)
  exact ⟨(run.refinement slots x).strongMixture (run.refinement slots y) (good false),
    (run.refinement slots y).strongMixture (run.refinement slots x) (good true)⟩

/-- A single witness per direction works for every analyst and horizon. -/
theorem strongApproxZCDP
    (run : ContextualFixedRuntime space g d (fixedSlotCharge fun b c => fixedScalarSlotAllows b c.approxZCDPScalarCost))
    (slots : List (Rat × Rat)) (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (x y : ValidInput space.domain)
    (close : MetricSpace.close space.domain space.metric x.val y.val d) :
    (run.protocol slots).StrongApproxZCDP x y (scalarMixtureTotal slots) := by
  have good := fixedZCDPBudget_strong
    (fun z (q : ContextualSerialRequest space g (· d)) => (q.reply z : Law Value))
    (fun z q => (q.reply z).tsum_coe) ContextualSerialRequest.cost slots valid x y
    (fun q => q.map_holds x y close)
  exact ⟨(run.refinement slots x).strongMixture (run.refinement slots y) (good false),
    (run.refinement slots y).strongMixture (run.refinement slots x) (good true)⟩

/-- The native approximate-DP slot cap applies to live requests for every
    finite adaptive analyst, including denials from the exported handle. -/
theorem approxDP
    (run : ContextualFixedRuntime space g d (fixedSlotCharge fun b c => fixedScalarSlotAllows b c.approxDPCost))
    (slots : List (Rat × Rat)) (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (x y : ValidInput space.domain) (close : MetricSpace.close space.domain space.metric x.val y.val d)
    (analyst : Analyst (ContextualSerialRequest space g (· d)) (Option Value)) (n : Nat) :
    let total := scalarMixtureTotal slots
    (PrivacyGuarantee.symmetric {approxDP := some ⟨Numerics.roundUp total.1,total.2⟩}).Holds
      ((run.protocol slots).view x analyst n) ((run.protocol slots).view y analyst n) := by
  rw [run.view_eq,run.view_eq]
  exact fixedScalarBudget_approxDP _ _ ContextualSerialRequest.cost slots valid x y
    (fun q => q.map_holds x y close) analyst n

theorem approxZCDP
    (run : ContextualFixedRuntime space g d (fixedSlotCharge fun b c => fixedScalarSlotAllows b c.approxZCDPScalarCost))
    (slots : List (Rat × Rat)) (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (x y : ValidInput space.domain) (close : MetricSpace.close space.domain space.metric x.val y.val d)
    (analyst : Analyst (ContextualSerialRequest space g (· d)) (Option Value)) (n : Nat) :
    let total := scalarMixtureTotal slots
    (PrivacyGuarantee.symmetric {zcdp := some ⟨total.1,total.2⟩}).Holds
      ((run.protocol slots).view x analyst n) ((run.protocol slots).view y analyst n) := by
  rw [run.view_eq,run.view_eq]
  exact fixedScalarBudget_approxZCDP _ _ ContextualSerialRequest.cost slots valid x y
    (fun q => q.map_holds x y close) analyst n

/-- The fixed single-order budget uses a common witness across analysts and horizons. -/
theorem strongRenyi (order : Numerics.Binary64)
    (run : ContextualFixedRuntime space g d (fixedSlotCharge (fixedApproxRenyiAllows order)))
    (slots : List (Rat × Rat)) (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (x y : ValidInput space.domain)
    (close : MetricSpace.close space.domain space.metric x.val y.val d) :
    let total := scalarMixtureTotal slots
    let core := RenyiCoreHolds (tableCurve #[order] (renyiCapTable #[order] ⟨#[total.1],rfl⟩).values)
    (run.protocol slots).StrongMixture x y total.2 core ∧
      (run.protocol slots).StrongMixture y x total.2 core := by
  dsimp only
  have good := fixedRDPBudget_strong
    (fun z (q : ContextualSerialRequest space g (· d)) => (q.reply z : Law Value))
    (fun z q => (q.reply z).tsum_coe) ContextualSerialRequest.cost order slots valid x y
    (fun q => q.map_holds x y close)
  exact ⟨(run.refinement slots x).strongMixture (run.refinement slots y) (good false),
    (run.refinement slots y).strongMixture (run.refinement slots x) (good true)⟩

theorem renyi (order : Numerics.Binary64) (alpha : Rat)
    (ha : Model.toRat? order = some alpha) (ha1 : 1 < alpha)
    (run : ContextualFixedRuntime space g d (fixedSlotCharge (fixedApproxRenyiAllows order)))
    (slots : List (Rat × Rat)) (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1)
    (x y : ValidInput space.domain) (close : MetricSpace.close space.domain space.metric x.val y.val d)
    (analyst : Analyst (ContextualSerialRequest space g (· d)) (Option Value)) (n : Nat) :
    let total := scalarMixtureTotal slots
    let t := { renyiCapTable #[order] ⟨#[total.1],rfl⟩ with delta := total.2 }
    (PrivacyGuarantee.symmetric {renyi := some t.representation}).Holds
      ((run.protocol slots).view x analyst n) ((run.protocol slots).view y analyst n) := by
  rw [run.view_eq,run.view_eq]
  exact fixedApproxRenyi_view (fun x q => (q.reply x : Law Value)) (fun x q => (q.reply x).tsum_coe)
    ContextualSerialRequest.cost order alpha ha ha1 slots valid x y (fun q => q.map_holds x y close) analyst n

end ContextualFixedRuntime

/-- At each idle boundary the actual odometer owns the budget and ledger.
    Each admitted contextual request opens its source after reservation and
    preserves the charged slot, including the newly appended public map. -/
structure ContextualOdometerRuntime (o : PackedOdometer) (g : Guard)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R) where
  cell : ValidInput o.input.domain → Std.Mutex (BudgetSlot (R × List o.ChildMap))
  mutex : ∀ x, SerialMutex (cell x)
  before : ValidInput o.input.domain → SerialBudgetState o R →
    ContextualSerialRequest o.input g prepare → Sources → Void IO.RealWorld
  entropy : ValidInput o.input.domain → SerialBudgetState o R →
    ContextualSerialRequest o.input g prepare → Entropy.Stream → Entropy.Session
  entry : ∀ x s q, ∀ᵐ z ∂coins, (mutex x).atState (serialSlot s) (before x s q z)
  source : ∀ x s q next, charge s.2.1 q.cost = some next → ∀ᵐ z ∂coins,
    ((entropy x s q) z.2).before z.1 =
      resultWorld (o.reserve prepare charge (cell x) q.program.map (before x s q z))
  opened : ∀ x s q next, charge s.2.1 q.cost = some next → Opened g (entropy x s q)
  frame : ∀ x s q next, charge s.2.1 q.cost = some next → ∀ᵐ z ∂coins,
    (mutex x).atState ⟨s.1+1,true,(next,q.program.map::s.2.2)⟩
      (resultWorld (runRelease (q.program.eval x.val) (((entropy x s q) z.2).before z.1)))

namespace ContextualOdometerRuntime

variable {o : PackedOdometer} {g : Guard} {prepare : o.ChildMap → Except Error C}
variable {charge : R → C → Option R}

@[no_expose] def handle (run : ContextualOdometerRuntime o g prepare charge)
    (x : ValidInput o.input.domain) : PackedQueryable :=
  o.bindState x.val x.property prepare charge (run.cell x)

/-- The uncapped ABI creates this handle and initializes its ledger to empty. -/
theorem odometer_startup
    (run : ContextualOdometerRuntime o g (fun _ => .ok ()) (fun (_ : Unit) _ => some ()))
    (x : ValidInput o.input.domain) (w u : Void IO.RealWorld)
    (allocated : Std.Mutex.new (BudgetSlot.initial ((),([] : List o.ChildMap))) w = .mk (run.cell x) u) :
    ffiOdometerInvoke (.odometer o) (.mk o.input.kind.code (cast o.input.kind.carrier_eq x.val)) w =
      .ok (.queryable (run.handle x)) u := by
  rw [ffiOdometerInvoke_bound]
  let v := Value.mk o.input.kind.code (cast o.input.kind.carrier_eq x.val)
  have decoded : o.input.readMember v = .ok x.val :=
    PackedSpace.readMember_encoded o.input x.val x.property
  have invoke : o.invoke v = (do
      let q ← o.spawn x.val x.property () (fun _ => .ok ()) (fun _ _ => some ())
      return .queryable q) := by
    unfold PackedOdometer.invoke
    split
    · rename_i e he
      rw [decoded] at he
      contradiction
    · rename_i y hy
      have eq := Except.ok.inj (hy.symm.trans decoded)
      subst y
      rfl
  change EIO.adapt Error.code (o.invoke v) w = _
  rw [invoke]
  unfold EIO.adapt
  rw [eioBind_apply]
  unfold PackedOdometer.spawn
  rw [eioBind_apply]
  simp only [liftM,baseIOLift_apply,allocated,eioPure_apply]
  rfl

/-- The capped ABI creates the restricted-report handle for the very cell
    observed by the serial runtime. -/
theorem filter_startup {d : Metric.Distance o.input.kind.M}
    {charge : R → PrivacyGuarantee → Option R} (run : ContextualOdometerRuntime o g (· d) charge)
    (x : ValidInput o.input.domain) (initial : R)
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee)
    (w v u : Void IO.RealWorld) (h : IO.FS.Handle) (opened : Entropy.openSource w = .ok h v)
    (allocated : Std.Mutex.new (BudgetSlot.initial (initial,([] : List o.ChildMap))) v =
      .mk (run.cell x) u) :
    ffiMeasureInvoke (packOdometerFilter o d initial charge privacy)
      (.mk o.input.kind.code (cast o.input.kind.carrier_eq x.val)) w =
      .ok (.queryable (o.bindFilterState d x.val x.property charge (run.cell x))) u := by
  let p := packOdometerFilter o d initial charge privacy
  have inputEq : p.inputSpace = o.input := packOdometerFilter_inputSpace o d initial charge privacy
  have decoded : p.inputSpace.readMember (.mk o.input.kind.code (cast o.input.kind.carrier_eq x.val)) =
      .ok ((congrArg (fun s : PackedSpace => Domain.Carrier s.kind.D) inputEq).symm ▸ x.val) := by
    cases inputEq.symm
    exact PackedSpace.readMember_encoded _ _ x.property
  obtain ⟨key,release⟩ := packOdometerFilter_runRelease o d initial charge privacy
    x.val x.property w v h opened
  rw [allocated] at release
  apply (ffiMeasureInvoke_ok p _ _ decoded w u _).mpr
  convert release using 2

/-- The restricted-report handle submits through the same budget transition. -/
theorem filter_submit {d : Metric.Distance o.input.kind.M} {charge : R → PrivacyGuarantee → Option R}
    (run : ContextualOdometerRuntime o g (· d) charge) (x : ValidInput o.input.domain)
    (p : PackedMeasurement) :
    ffiQueryableEval (.queryable (o.bindFilterState d x.val x.property charge (run.cell x))) p =
      ffiQueryableEval (.queryable (run.handle x)) p := by
  rw [ffiQueryableEval_bound,ffiQueryableEval_bound,o.bindFilterState_submit]
  rfl

noncomputable def rawStep (run : ContextualOdometerRuntime o g prepare charge)
    (x : ValidInput o.input.domain) (s : SerialBudgetState o R) (q : ContextualSerialRequest o.input g prepare) :
    Law (BudgetSlot (R × List o.ChildMap) × Option Value) :=
  ffiQueryableEvalStepLaw coins (run.mutex x).atState (run.handle x) q.packed (run.before x s q)

theorem rawStep_eq (run : ContextualOdometerRuntime o g prepare charge)
    (x : ValidInput o.input.domain) (s : SerialBudgetState o R) (q : ContextualSerialRequest o.input g prepare) :
    run.rawStep x s q = budgetFinalizedLaw (charge s.2.1 q.cost) (q.reply x) (serialSlot s)
      (fun next => serialSlot (s.1+1,next,q.program.map::s.2.2)) := by
  rw [rawStep,ffiQueryableEvalStepLaw_eq]
  apply SubmissionFrameOn.law coins (run.mutex x) _ _ _ _ _ (q.program.eval x.val)
    (fun z => ((run.entropy x s q) z.2).before z.1) _
    (fun n hn => q.release_law x _ (run.opened x s q n hn))
  cases hc : charge s.2.1 q.cost with
  | none =>
    exact (run.entry x s q).mono (fun z h => o.serial_deny x.val x.property prepare charge
      (run.cell x) (run.mutex x) q.packed q.key q.checked (serialSlot s) rfl q.cost q.prepared hc _ h)
  | some next =>
    change ∀ᵐ z ∂coins, ∃ u,
      (run.handle x).submit q.packed (run.before x s q z) =
        submissionResult (runRelease (q.program.eval x.val) (((run.entropy x s q) z.2).before z.1)) u ∧
      (run.mutex x).atState (serialSlot (s.1+1,next,q.program.map::s.2.2)) u
    filter_upwards [run.entry x s q,run.source x s q next hc,run.frame x s q next hc]
      with z entry fresh frame
    obtain ⟨v,reserve,_,finish⟩ := o.serial_admit x.val x.property prepare charge (run.cell x) (run.mutex x)
      q.packed q.key q.checked (serialSlot s) rfl q.cost next q.prepared hc _ entry
    rw [fresh.trans (congrArg resultWorld reserve)] at frame ⊢
    obtain ⟨u,he,hu⟩ := finish frame
    exact ⟨u,he,hu.1⟩

noncomputable def step (run : ContextualOdometerRuntime o g prepare charge)
    (x : ValidInput o.input.domain) (s : SerialBudgetState o R) (q : ContextualSerialRequest o.input g prepare) :
    Law (SerialBudgetState o R × Option Value) :=
  (run.rawStep x s q).push (fun (slot,a) => ((slot.generation,slot.budget),a))

theorem step_eq (run : ContextualOdometerRuntime o g prepare charge)
    (x : ValidInput o.input.domain) (s : SerialBudgetState o R) (q : ContextualSerialRequest o.input g prepare) :
    run.step x s q = match charge s.2.1 q.cost with
      | none => Law.dirac (s,none)
      | some next => Law.push (q.reply x) (fun a => ((s.1+1,next,q.program.map::s.2.2),some a)) := by
  unfold step
  rw [run.rawStep_eq]
  cases charge s.2.1 q.cost
  · simp only [budgetFinalizedLaw,Law.dirac_push]
    rfl
  · simp only [budgetFinalizedLaw,Law.push_comp]
    rfl

noncomputable def protocol (run : ContextualOdometerRuntime o g prepare charge) (initial : R) :
    Protocol (ValidInput o.input.domain) (ContextualSerialRequest o.input g prepare) (Option Value) where
  State := SerialBudgetState o R
  init _ := Law.dirac (0,initial,[])
  step := run.step
  init_probability _ := Law.dirac_probability _
  step_probability x s q := by
    rw [run.step_eq]
    split
    · exact Law.dirac_probability _
    · exact Law.push_probability _ (q.reply x).tsum_coe _

private noncomputable def refinement (run : ContextualOdometerRuntime o g prepare charge) (initial : R)
    (x : ValidInput o.input.domain) :
    (run.protocol initial).StateRefinement
      (budgetProtocol (fun x q => (q.reply x : Law Value)) (fun x q => (q.reply x).tsum_coe)
        (fun r (q : ContextualSerialRequest o.input g prepare) => charge r q.cost) initial) x x := by
  refine ⟨fun s => s.2.1,Law.dirac_push _ _,fun s q => ?_⟩
  change SerialBudgetState o R at s
  change (run.step x s q).push (fun (t,a) => (t.2.1,a)) = _
  rw [run.step_eq]
  cases hc : charge s.2.1 q.cost
  · simp only [hc,Law.dirac_push,budgetProtocol]
  · simp only [hc,Law.push_comp,budgetProtocol]
    rfl

/-- The executable and accounting views agree for every finite adaptive transcript. -/
theorem view_eq (run : ContextualOdometerRuntime o g prepare charge) (initial : R)
    (x : ValidInput o.input.domain) (analyst : Analyst (ContextualSerialRequest o.input g prepare) (Option Value)) (n : Nat) :
    (run.protocol initial).view x analyst n =
      (budgetProtocol (fun x q => (q.reply x : Law Value)) (fun x q => (q.reply x).tsum_coe)
        (fun r (q : ContextualSerialRequest o.input g prepare) => charge r q.cost) initial).view x analyst n :=
  (run.refinement initial x).view_eq analyst n

def ledger (history : History (ContextualSerialRequest o.input g prepare) (Option Value)) :
    List o.ChildMap :=
  history.filterMap fun (q,a) => a.map fun _ => q.program.map

private theorem ledger_of_reachable (run : ContextualOdometerRuntime o g prepare charge)
    (initial : R) (x : ValidInput o.input.domain)
    (history : History (ContextualSerialRequest o.input g prepare) (Option Value))
    (s : SerialBudgetState o R) (reachable : (run.protocol initial).prefixState x history s ≠ 0) :
    s.2.2 = ledger history := by
  by_contra bad
  apply reachable
  refine serialPrefix_badLedger (run.protocol initial) (fun t => t.2.2)
    (fun q => q.program.map) x (0,initial,[]) rfl rfl (fun t u q a hm => ?_) history s bad
  change SerialBudgetState o R at t u
  change run.step x t q (u,a) = 0
  rw [run.step_eq]
  exact serialLedger_step_zero q.program.map (q.reply x) _ t u a hm

/-- Every reachable idle slot contains the public replay, so reporting
    projects the same actual map ledger for native and host-backed requests. -/
theorem report_after_prefix (run : ContextualOdometerRuntime o g prepare charge)
    (initial : R) (x : ValidInput o.input.domain)
    (history : History (ContextualSerialRequest o.input g prepare) (Option Value))
    (s : SerialBudgetState o R) (reachable : (run.protocol initial).prefixState x history s ≠ 0)
    (d : Metric.Distance o.input.kind.M) (covered : o.covers d = true)
    (w : Void IO.RealWorld) (entry : (run.mutex x).atState (serialSlot s) w)
    (ambient : Void IO.RealWorld → Prop) (frame : snapshotFrame (run.cell x) ambient) (preserved : ambient w) :
    ∃ u, o.report (run.cell x) d w = EIO.ofExcept (reportBudgetLedger (ledger history) (· d)) u ∧
      (run.mutex x).atState (serialSlot s) u ∧ ambient u := by
  obtain ⟨u,he,hu,hambient⟩ := o.serial_report_frame (run.cell x) (run.mutex x) d covered _ w entry
    ambient frame preserved
  change o.report (run.cell x) d w = EIO.ofExcept (reportBudgetLedger s.2.2 (· d)) u at he
  rw [run.ledger_of_reachable initial x history s reachable] at he
  exact ⟨u,he,hu,hambient⟩

/-- The actual odometer report tags the replayed calculation and preserves
    the bound slot, including when the public map returns an error. -/
theorem ffiReport_after_prefix (run : ContextualOdometerRuntime o g prepare charge)
    (initial : R) (x : ValidInput o.input.domain)
    (history : History (ContextualSerialRequest o.input g prepare) (Option Value))
    (s : SerialBudgetState o R) (reachable : (run.protocol initial).prefixState x history s ≠ 0)
    (d : Value) (raw : o.input.kind.distance.denote) (decoded : d.readDistance o.input.kind = .ok raw)
    (covered : o.covers (cast o.input.kind.distance_eq.symm raw) = true)
    (w : Void IO.RealWorld) (entry : (run.mutex x).atState (serialSlot s) w) :
    ∃ u, ffiOdometerPrivacyLoss (.queryable (run.handle x)) d w =
      EIO.ofExcept (((reportBudgetLedger (ledger history)
        (· (cast o.input.kind.distance_eq.symm raw))).map Value.realizedLoss).mapError Error.code) u ∧
      (run.mutex x).atState (serialSlot s) u := by
  obtain ⟨u,read,retained⟩ := (run.mutex x).snapshot (fun slot => slot.budget.2) (serialSlot s) w entry
  refine ⟨u,?_,retained⟩
  unfold handle
  rw [o.ffiReport_snapshot x.val x.property prepare charge (run.cell x) d raw decoded covered w,read]
  exact congrArg (fun maps => EIO.ofExcept (((reportBudgetLedger maps
    (· (cast o.input.kind.distance_eq.symm raw))).map Value.realizedLoss).mapError Error.code) u)
    (run.ledger_of_reachable initial x history s reachable)

/-- For an uncapped odometer, the pure-DP factor on a specific transcript
    uses exactly the costs of the requests accepted along that transcript. -/
theorem pureDP {d : Metric.Distance o.input.kind.M}
    (run : ContextualOdometerRuntime o g (fun _ => .ok ()) (fun (_ : Unit) _ => some ()))
    (cost : ContextualSerialRequest o.input g (fun _ => .ok ()) → Rat)
    (priced : ∀ q, ∃ bound, q.program.map d = .ok bound ∧ bound.finitePureCost = some (cost q))
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d)
    (analyst : Analyst (ContextualSerialRequest o.input g (fun _ => .ok ())) (Option Value)) (n : Nat)
    (out : History (ContextualSerialRequest o.input g (fun _ => .ok ())) (Option Value)) :
    let p := run.protocol ()
    let factor := ENNReal.ofReal (Real.exp (transcriptCost cost out : ℝ))
    p.view x analyst n out ≤ factor * p.view y analyst n out ∧
      p.view y analyst n out ≤ factor * p.view x analyst n out := by
  dsimp only
  rw [run.view_eq,run.view_eq]
  have price (q : ContextualSerialRequest o.input g (fun _ => .ok ())) :
      (∀ a, q.reply x a ≤ ENNReal.ofReal (Real.exp (cost q : ℝ)) * q.reply y a) ∧
      (∀ a, q.reply y a ≤ ENNReal.ofReal (Real.exp (cost q : ℝ)) * q.reply x a) := by
    obtain ⟨bound,mapped,finite⟩ := priced q
    exact (bound.finitePureCost_sound _ _ (q.map_holds_at x y close mapped) (cost q) finite).2
  have left := pureDPOdometer_run_bound (fun x q => (q.reply x : Law Value))
    (fun x q => (q.reply x).tsum_coe) cost x y (fun q => (price q).1) analyst n [] out
  have right := pureDPOdometer_run_bound (fun x q => (q.reply x : Law Value))
    (fun x q => (q.reply x).tsum_coe) cost y x (fun q => (price q).2) analyst n [] out
  simpa [Protocol.view,odometerProtocol,budgetProtocol,Law.dirac_bind,transcriptCost] using And.intro left right

/-- The pure-DP factor in the uncapped bound uses the same scalar returned by
    the ledger report on a transcript of admitted calls. -/
theorem report_pureDP {d : Metric.Distance o.input.kind.M}
    (cost : ContextualSerialRequest o.input g (fun _ => .ok ()) → Rat)
    (priced : ∀ q, ∃ bound, q.program.map d = .ok bound ∧ bound.finitePureCost = some (cost q))
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d)
    (out : History (ContextualSerialRequest o.input g (fun _ => .ok ())) (Option Value))
    (admitted : ∀ qa ∈ out, qa.2.isSome = true) :
    (reportBudgetLedger (ledger out) (· d)).map RealizedPrivacyLoss.pureDP =
      .ok (some (transcriptCost cost out)) := by
  classical
  let bound := fun q => (priced q).choose
  have mapped (q : ContextualSerialRequest o.input g (fun _ => .ok ())) :
      q.program.map d = .ok (bound q) := (priced q).choose_spec.1
  have finite (q) : (bound q).finitePureCost = some (cost q) := (priced q).choose_spec.2
  have nonneg (q) : 0 ≤ cost q :=
    ((bound q).finitePureCost_sound _ _ (q.map_holds_at x y close (mapped q)) _ (finite q)).1
  have allMaps : ledger out = out.map (fun qa => qa.1.program.map) := by
    induction out with
    | nil => rfl
    | cons qa rest ih =>
      obtain ⟨q,a⟩ := qa
      cases a with
      | none => cases admitted (q,none) (by simp)
      | some a =>
        have tail := ih (fun e he => admitted e (by simp [he]))
        change q.program.map :: ledger rest = q.program.map :: rest.map (fun e => e.1.program.map)
        rw [tail]
  have values : (out.reverse.map fun qa => qa.1.program.map).mapM (· d) =
      .ok (out.reverse.map fun qa => bound qa.1) := by
    simp only [List.mapM_map,Function.comp_def,mapped]
    exact List.mapM_pure (m := Except Error) (l := out.reverse) (f := fun qa => bound qa.1)
  unfold reportBudgetLedger
  rw [allMaps, ← List.map_reverse,values]
  change Except.ok (realizedCosts (out.reverse.map fun qa => bound qa.1)).pureDP = _
  rw [realizedCosts_pureDP _ (fun b => b.finitePureCost.getD 0)]
  · simp only [transcriptCost,List.map_map,Function.comp_def,finite,Option.getD_some,
      List.map_reverse,List.sum_reverse]
  · intro b hb
    obtain ⟨qa,_,rfl⟩ := List.mem_map.mp hb
    simpa [finite] using nonneg qa.1

/-- A single witness per direction works for every analyst and horizon. -/
theorem strongApproxDP {d : Metric.Distance o.input.kind.M}
    (budget : Rat × Rat) (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (run : ContextualOdometerRuntime o g (· d)
      (fun r c => c.approxDPCost.bind (scalarMassCharge (1-budget.2) r)))
    (x y : ValidInput o.input.domain)
    (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d) :
    (run.protocol (budget.1,1)).StrongApproxDP x y budget := by
  have good := scalarDPBudget_strong
    (fun z (q : ContextualSerialRequest o.input g (· d)) => (q.reply z : Law Value))
    (fun z q => (q.reply z).tsum_coe) ContextualSerialRequest.cost budget.1 budget.2 hb.1 hb.2.1 hb.2.2 x y
    (fun q => q.map_holds x y close)
  exact ⟨(run.refinement (budget.1,1) x).strongMixture (run.refinement (budget.1,1) y) (good false),
    (run.refinement (budget.1,1) y).strongMixture (run.refinement (budget.1,1) x) (good true)⟩

/-- A single witness per direction works for every analyst and horizon. -/
theorem strongApproxZCDP {d : Metric.Distance o.input.kind.M}
    (budget : Rat × Rat) (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (run : ContextualOdometerRuntime o g (· d)
      (fun r c => c.approxZCDPScalarCost.bind (scalarMassCharge (1-budget.2) r)))
    (x y : ValidInput o.input.domain)
    (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d) :
    (run.protocol (budget.1,1)).StrongApproxZCDP x y budget := by
  have good := scalarZCDPBudget_strong
    (fun z (q : ContextualSerialRequest o.input g (· d)) => (q.reply z : Law Value))
    (fun z q => (q.reply z).tsum_coe) ContextualSerialRequest.cost budget hb x y
    (fun q => q.map_holds x y close)
  exact ⟨(run.refinement (budget.1,1) x).strongMixture (run.refinement (budget.1,1) y) (good false),
    (run.refinement (budget.1,1) y).strongMixture (run.refinement (budget.1,1) x) (good true)⟩

theorem approxDP {d : Metric.Distance o.input.kind.M} (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (run : ContextualOdometerRuntime o g (· d)
      (fun r c => c.approxDPCost.bind (scalarMassCharge (1-budget.2) r)))
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d)
    (analyst : Analyst (ContextualSerialRequest o.input g (· d)) (Option Value)) (n : Nat) :
    (PrivacyGuarantee.symmetric {approxDP := some ⟨Numerics.roundUp budget.1,budget.2⟩}).Holds
      ((run.protocol (budget.1,1)).view x analyst n) ((run.protocol (budget.1,1)).view y analyst n) := by
  rw [run.view_eq,run.view_eq]
  exact serialScalarFilter_approxDP _ _ ContextualSerialRequest.cost budget hb x y
    (fun q => q.map_holds x y close) analyst n

theorem approxZCDP {d : Metric.Distance o.input.kind.M} (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (run : ContextualOdometerRuntime o g (· d)
      (fun r c => c.approxZCDPScalarCost.bind (scalarMassCharge (1-budget.2) r)))
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d)
    (analyst : Analyst (ContextualSerialRequest o.input g (· d)) (Option Value)) (n : Nat) :
    (PrivacyGuarantee.symmetric {zcdp := some ⟨budget.1,budget.2⟩}).Holds
      ((run.protocol (budget.1,1)).view x analyst n) ((run.protocol (budget.1,1)).view y analyst n) := by
  rw [run.view_eq,run.view_eq]
  exact serialScalarFilter_approxZCDP _ _ ContextualSerialRequest.cost budget hb x y
    (fun q => q.map_holds x y close) analyst n

/-- Every order on the validated grid uses the same good protocol in each direction. -/
theorem strongRenyiTable {d : Metric.Distance o.input.kind.M} {orders : Array Numerics.Binary64}
    (caps : Vector Rat orders.size) (delta : Rat) (initial : RDPFilterState orders)
    (checked : exactRDPInitial orders caps delta = some initial)
    (run : ContextualOdometerRuntime o g (· d) (fun s c => RDPFilterState.addRDPWithin s c caps delta))
    (x y : ValidInput o.input.domain)
    (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d) :
    let core := RenyiCoreHolds (tableCurve orders (renyiCapTable orders caps).values)
    (run.protocol initial).StrongMixture x y delta core ∧
      (run.protocol initial).StrongMixture y x delta core := by
  dsimp only
  have good := exactRDPBudget_strong
    (fun z (q : ContextualSerialRequest o.input g (· d)) => (q.reply z : Law Value))
    (fun z q => (q.reply z).tsum_coe) ContextualSerialRequest.cost caps delta initial checked x y
    (fun q => q.map_holds x y close)
  exact ⟨(run.refinement initial x).strongMixture (run.refinement initial y) (good false),
    (run.refinement initial y).strongMixture (run.refinement initial x) (good true)⟩

theorem renyiTable {d : Metric.Distance o.input.kind.M} (orders : Array Numerics.Binary64)
    (caps : Vector Rat orders.size) (delta : Rat) (hd : delta < 1)
    (hinit : (RenyiTable.zero orders).fits caps delta = true)
    (run : ContextualOdometerRuntime o g (· d) (fun s c => RDPFilterState.addRDPWithin s c caps delta))
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d)
    (analyst : Analyst (ContextualSerialRequest o.input g (· d)) (Option Value)) (n : Nat) :
    (PrivacyGuarantee.symmetric {renyi := some ({renyiCapTable orders caps with delta := delta}).representation}).Holds
      ((run.protocol (RDPFilterState.zero orders)).view x analyst n)
      ((run.protocol (RDPFilterState.zero orders)).view y analyst n) := by
  rw [run.view_eq,run.view_eq]
  exact serialRenyiFilter_view _ _ ContextualSerialRequest.cost orders caps delta hd hinit x y
    (fun q => q.map_holds x y close) analyst n

end ContextualOdometerRuntime
end OpenDP.Dynamic
