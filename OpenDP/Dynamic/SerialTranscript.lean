module

public import OpenDP.Dynamic.InteractiveRefinement
public import OpenDP.Dynamic.SerialDefinitions
public import OpenDP.AdaptiveRenyi

@[expose] public section

open MeasureTheory

namespace OpenDP.Dynamic

set_option warningAsError true

local instance serialTranscriptDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance serialTranscriptMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance serialTranscriptSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

theorem SerialRequest.normalized {o : PackedOdometer} {prepare : o.ChildMap → Except Error C}
    (q : SerialRequest o prepare) (x : ValidInput o.input.domain) : (q.sampler x).Normalized :=
  q.typed.normalized x.val (q.domain.symm ▸ x.property)

/-- A request checked by the runtime descriptors can use any certified
    one-shot measurement, including a recursively composed one. -/
theorem SerialRequest.of_certified (o : PackedOdometer) (prepare : o.ChildMap → Except Error C)
    (p : PackedMeasurement) (cert : p.certified) (hk : p.input = o.input.kind)
    (checked : let m : o.input.kind.Meas Value := hk ▸ p.value
      o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ())
    (c : C) (prepared : prepare (show o.input.kind.Meas Value from hk ▸ p.value).map = .ok c) :
    ∃ q : SerialRequest o prepare, q.packed = p := by
  obtain ⟨hb,_,t,ht⟩ := p.sound cert
  have hb' : o.input.kind.Builtin := hk ▸ hb
  have hr := ht.rekey hk
  obtain ⟨hd,hm⟩ := o.input.kind.checkDescriptors_sound hb'.1 hb'.2 _ _ _ _ checked
  exact ⟨⟨p,hk,hk ▸ t,hr,hr.domain.symm.trans hd,hr.metric.symm.trans hm,checked,c,prepared⟩,rfl⟩

noncomputable def SerialOdometerRuntime.step {o : PackedOdometer}
    {prepare : o.ChildMap → Except Error C} {charge : R → C → Option R}
    (run : SerialOdometerRuntime o prepare charge) (x : ValidInput o.input.domain)
    (s : SerialBudgetState o R) (q : SerialRequest o prepare) : Law (SerialBudgetState o R × Option Value) :=
  let handle := o.bindState x.val x.property prepare charge (run.cell x)
  (submissionStepLaw (run.mutex x) (handle.submit q.packed) (run.before x s q)).push
    (fun (slot,a) => ((slot.generation,slot.budget),a))

/-- The actual joint law retains the full finalized slot, including the
    generation and exact ledger. A routed caller can use it before choosing
    a projection of the child's state. -/
theorem serial_submission_frame {o : PackedOdometer} {ready : Entropy.Stream → Prop}
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (x : ValidInput o.input.domain) (s : SerialBudgetState o R) (q : SerialRequest o prepare)
    (cell : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (rt : SerialMutex cell)
    (before : Entropy.Stream → Void IO.RealWorld) (entropy : Entropy.Session)
    (entry : ∀ᵐ ω ∂Entropy.iid, rt.atState (serialSlot s) (before ω))
    (source : ∀ next, charge s.2.1 q.cost = some next → ∀ᵐ ω ∂Entropy.iid,
      entropy.before ω = resultWorld (o.reserve prepare charge cell q.publicMap (before ω)) ∧ ready ω)
    (frame : ∀ next, charge s.2.1 q.cost = some next → ∀ᵐ ω ∂Entropy.iid,
      let m : o.input.kind.Meas Value := q.key ▸ q.packed.value
      rt.atState ⟨s.1+1,true,(next,m.map::s.2.2)⟩ (resultWorld (runRelease (m.eval x.val) (entropy.before ω)))) :
    let handle := o.bindState x.val x.property prepare charge cell
    SubmissionFrame rt (handle.submit q.packed) before (serialSlot s) (charge s.2.1 q.cost)
      (fun n => serialSlot (s.1+1,n,q.publicMap::s.2.2))
      ((q.key ▸ q.packed.value : o.input.kind.Meas Value).eval x.val) entropy := by
  let handle := o.bindState x.val x.property prepare charge cell
  cases hc : charge s.2.1 q.cost with
  | none =>
    exact entry.mono (fun ω h => o.serial_deny x.val x.property prepare charge
      cell rt q.packed q.key q.checked (serialSlot s) rfl q.cost q.prepared hc (before ω) h)
  | some next =>
    exact o.serial_release_frame x.val x.property prepare charge cell rt q.packed q.key q.checked
      (serialSlot s) rfl q.cost next q.prepared hc before entropy entry ((source next hc).mono fun _ h => h.1) (frame next hc)

theorem serial_submission_step_eq {o : PackedOdometer}
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (x : ValidInput o.input.domain) (s : SerialBudgetState o R) (q : SerialRequest o prepare)
    (cell : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (rt : SerialMutex cell)
    (before : Entropy.Stream → Void IO.RealWorld) (entropy : Entropy.Session)
    (entry : ∀ᵐ ω ∂Entropy.iid, rt.atState (serialSlot s) (before ω))
    (source : ∀ next, charge s.2.1 q.cost = some next → ∀ᵐ ω ∂Entropy.iid,
      entropy.before ω = resultWorld (o.reserve prepare charge cell q.publicMap (before ω)) ∧
      Entropy.Opens ω (entropy.before ω) (entropy.handle ω) (entropy.after ω) (entropy.atOffset ω))
    (frame : ∀ next, charge s.2.1 q.cost = some next → ∀ᵐ ω ∂Entropy.iid,
      let m : o.input.kind.Meas Value := q.key ▸ q.packed.value
      rt.atState ⟨s.1+1,true,(next,m.map::s.2.2)⟩ (resultWorld (runRelease (m.eval x.val) (entropy.before ω)))) :
    let handle := o.bindState x.val x.property prepare charge cell
    submissionStepLaw rt (handle.submit q.packed) before =
      match charge s.2.1 q.cost with
      | none => Law.dirac (serialSlot s,none)
      | some next => Law.push (q.sampler x).law (fun a => (serialSlot (s.1+1,next,q.publicMap::s.2.2),some a)) :=
  SubmissionFrame.law rt _ q.packed before _ _ _ _ entropy _ (q.normalized x) (q.refines.eval x.val)
    (fun n hn => (source n hn).mono fun _ h => h.2)
    (serial_submission_frame prepare charge x s q cell rt before entropy entry source frame)

theorem SerialOdometerRuntime.submission_step_eq {o : PackedOdometer}
    {prepare : o.ChildMap → Except Error C} {charge : R → C → Option R}
    (run : SerialOdometerRuntime o prepare charge) (x : ValidInput o.input.domain)
    (s : SerialBudgetState o R) (q : SerialRequest o prepare) :
    let handle := o.bindState x.val x.property prepare charge (run.cell x)
    submissionStepLaw (run.mutex x) (handle.submit q.packed) (run.before x s q) =
      match charge s.2.1 q.cost with
      | none => Law.dirac (serialSlot s,none)
      | some next => Law.push (q.sampler x).law (fun a => (serialSlot (s.1+1,next,q.publicMap::s.2.2),some a)) :=
  serial_submission_step_eq prepare charge x s q (run.cell x) (run.mutex x) (run.before x s q)
    (run.entropy x s q) (run.entry x s q) (run.source x s q) (run.frame x s q)

theorem SerialOdometerRuntime.step_eq {o : PackedOdometer}
    {prepare : o.ChildMap → Except Error C} {charge : R → C → Option R}
    (run : SerialOdometerRuntime o prepare charge) (x : ValidInput o.input.domain)
    (s : SerialBudgetState o R) (q : SerialRequest o prepare) :
    run.step x s q = match charge s.2.1 q.cost with
      | none => Law.dirac (s,none)
      | some next => Law.push (q.sampler x).law (fun a => ((s.1+1,next,q.publicMap::s.2.2),some a)) := by
  dsimp only [SerialOdometerRuntime.step]
  rw [run.submission_step_eq]
  split
  · rw [Law.dirac_push]
    rfl
  · rw [Law.push_comp]
    rfl

/-- Iterating the actual joint call kernel, with the usual dependent
    analyst. This is an interpretation of IO observations, not a second
    executable sampler or scheduler. -/
noncomputable def SerialOdometerRuntime.protocol {o : PackedOdometer}
    {prepare : o.ChildMap → Except Error C} {charge : R → C → Option R}
    (run : SerialOdometerRuntime o prepare charge) (initial : R) :
    Protocol (ValidInput o.input.domain) (SerialRequest o prepare) (Option Value) where
  State := SerialBudgetState o R
  init _ := Law.dirac (0,initial,[])
  step := run.step
  init_probability _ := Law.dirac_probability _
  step_probability x s q := by
    rw [run.step_eq]
    split
    · exact Law.dirac_probability _
    · exact Law.push_probability _ (q.normalized x) _

/-- Replay only the admitted public maps, newest first, matching the
    actual ledger. No released private values are recorded by the replay. -/
def serialLedger {o : PackedOdometer} {prepare : o.ChildMap → Except Error C}
    (h : History (SerialRequest o prepare) (Option Value)) : List o.ChildMap :=
  h.filterMap fun (q,a) => a.map fun _ => q.publicMap

theorem serialLedger_step_zero {o : PackedOdometer} {R : Type}
    (publicMap : o.ChildMap) (reply : Law Value) (grant : Option R)
    (t s : SerialBudgetState o R) (a : Option Value)
    (bad : s.2.2 ≠ (a.map (fun _ => publicMap::t.2.2)).getD t.2.2) :
    (match grant with
      | none => Law.dirac (t,none)
      | some next => Law.push reply (fun b => ((t.1+1,next,publicMap::t.2.2),some b))) (s,a) = 0 := by
  classical
  cases grant with
  | none =>
    simp only [Law.dirac]
    split
    next he => cases he; exact False.elim (bad rfl)
    next => rfl
  | some next =>
    simp only [Law.push,tsum_eq_zero_iff]
    intro b
    split
    next he => cases he; exact False.elim (bad rfl)
    next => rfl

/-- The ledger of a nonzero-weight prefix is determined by its accepted maps.
    The argument uses only the joint idle transition and works for either
    the finite-tape or the contextual release law. -/
theorem serialPrefix_badLedger {o : PackedOdometer}
    (p : Protocol X Q (Option Value)) (project : p.State → List o.ChildMap)
    (publicMap : Q → o.ChildMap)
    (x : X) (initial : p.State) (init : p.init x = Law.dirac initial) (empty : project initial = [])
    (step_bad : ∀ t s q a, project s ≠ (a.map (fun _ => publicMap q::project t)).getD (project t) →
      p.step x t q (s,a) = 0)
    (h : History Q (Option Value)) (s : p.State)
    (bad : project s ≠ h.filterMap (fun (q,a) => a.map fun _ => publicMap q)) :
    p.prefixState x h s = 0 := by
  classical
  induction h generalizing s with
  | nil =>
    rw [Protocol.prefixState,init]
    unfold Law.dirac
    split
    next he => cases he; exact False.elim (bad empty)
    next => rfl
  | cons qa h ih =>
    obtain ⟨q,a⟩ := qa
    rw [Protocol.prefixState,tsum_eq_zero_iff]
    intro t
    by_cases ht : project t = h.filterMap (fun (q,a) => a.map fun _ => publicMap q)
    · have hbad : project s ≠ (a.map (fun _ => publicMap q::project t)).getD (project t) := by
        rw [ht]
        cases a <;> exact bad
      rw [step_bad t s q a hbad,mul_zero]
    · rw [ih _ ht,zero_mul]

theorem SerialOdometerRuntime.prefix_badLedger {o : PackedOdometer}
    {prepare : o.ChildMap → Except Error C} {charge : R → C → Option R}
    (run : SerialOdometerRuntime o prepare charge) (initial : R) (x : ValidInput o.input.domain)
    (h : History (SerialRequest o prepare) (Option Value)) (s : SerialBudgetState o R)
    (bad : s.2.2 ≠ serialLedger h) : (run.protocol initial).prefixState x h s = 0 := by
  refine serialPrefix_badLedger (run.protocol initial) (fun t => t.2.2)
    SerialRequest.publicMap x (0,initial,[]) rfl rfl (fun t u q a hm => ?_) h s bad
  change SerialBudgetState o R at t u
  change run.step x t q (u,a) = 0
  rw [run.step_eq]
  exact serialLedger_step_zero q.publicMap (q.sampler x).law _ t u a hm

/-- At a reachable serialized boundary, a real report returns exactly
    the public replay of the accepted maps at the requested distance.
    A public map error is replayed too; the report does not observe a
    private draw and preserves the supplied observation of other cells. -/
theorem SerialOdometerRuntime.report_after_prefix {o : PackedOdometer}
    {prepare : o.ChildMap → Except Error C} {charge : R → C → Option R}
    (run : SerialOdometerRuntime o prepare charge) (initial : R) (x : ValidInput o.input.domain)
    (h : History (SerialRequest o prepare) (Option Value)) (s : SerialBudgetState o R)
    (reachable : (run.protocol initial).prefixState x h s ≠ 0)
    (d : Metric.Distance o.input.kind.M) (covered : o.covers d = true)
    (w : Void IO.RealWorld) (entry : (run.mutex x).atState (serialSlot s) w)
    (ambient : Void IO.RealWorld → Prop) (frame : snapshotFrame (run.cell x) ambient) (preserved : ambient w) :
    ∃ u, o.report (run.cell x) d w = EIO.ofExcept (reportBudgetLedger (serialLedger h) (· d)) u ∧
      (run.mutex x).atState (serialSlot s) u ∧ ambient u := by
  have ledger : s.2.2 = serialLedger h := by
    by_contra bad
    exact reachable (run.prefix_badLedger initial x h s bad)
  obtain ⟨u,he,hu,hambient⟩ := o.serial_report_frame (run.cell x) (run.mutex x) d covered _ w entry
    ambient frame preserved
  change o.report (run.cell x) d w = EIO.ofExcept (reportBudgetLedger s.2.2 (· d)) u at he
  rw [ledger] at he
  exact ⟨u,he,hu,hambient⟩

/-- Erasing the native generation and ledger preserves the joint
    transition, not just the distribution of the reply. -/
theorem SerialOdometerRuntime.step_project {o : PackedOdometer}
    {prepare : o.ChildMap → Except Error C} {charge : R → C → Option R}
    (run : SerialOdometerRuntime o prepare charge) (initial : R)
    (x : ValidInput o.input.domain) (s : SerialBudgetState o R) (q : SerialRequest o prepare) :
    Law.push (run.step x s q) (fun a => (a.1.2.1,a.2)) =
      (budgetProtocol (fun x q : _ => (q.sampler x).law) (fun x q => q.normalized x)
        (fun r q => charge r q.cost) initial).step x s.2.1 q := by
  rw [run.step_eq x s q]
  cases hc : charge s.2.1 q.cost with
  | none =>
    simp only [budgetProtocol,hc]
    exact Law.dirac_push _ _
  | some next =>
    simp only [budgetProtocol,hc]
    exact Law.push_comp _ _ _

/-- Joint initialization and submission refinement, for use as a child
    of a logically interleaved dispatcher. Initialization is at the
    freshly allocated empty slot, not an observation of a reused handle. -/
noncomputable def SerialOdometerRuntime.refinement {o : PackedOdometer}
    {prepare : o.ChildMap → Except Error C} {charge : R → C → Option R}
    (run : SerialOdometerRuntime o prepare charge) (initial : R) (x : ValidInput o.input.domain) :
    (run.protocol initial).StateRefinement
      (budgetProtocol (fun x (q : SerialRequest o prepare) => (q.sampler x).law) (fun x q => q.normalized x)
        (fun r q => charge r q.cost) initial) x x :=
  ⟨fun s => s.2.1,Law.dirac_push _ _,run.step_project initial x⟩

/-- Arbitrary finite adaptive transcripts on the serial one-shot interface
    equal the verified budget protocol. -/
theorem SerialOdometerRuntime.view_eq {o : PackedOdometer}
    {prepare : o.ChildMap → Except Error C} {charge : R → C → Option R}
    (run : SerialOdometerRuntime o prepare charge) (initial : R)
    (x : ValidInput o.input.domain) (analyst : Analyst (SerialRequest o prepare) (Option Value)) (n : Nat) :
    (run.protocol initial).view x analyst n =
      (budgetProtocol (fun x q : _ => (q.sampler x).law) (fun x q => q.normalized x)
        (fun r q => charge r q.cost) initial).view x analyst n :=
  (run.refinement initial x).view_eq analyst n

/-- The native retained-mass and mathematical residual-slack policies
    give the same public transcript. -/
theorem serialScalarFilter_view_eq (reply : X → Q → Law A) (normalized : ∀ x q, (reply x q).IsProbability)
    (cost : Q → Option (Rat × Rat)) (budget : Rat × Rat) (hb : 0 ≤ budget.2 ∧ budget.2 < 1)
    (x : X) (analyst : Analyst Q (Option A)) (n : Nat) :
    (budgetProtocol reply normalized
      (fun r q => (cost q).bind (scalarMassCharge (1-budget.2) r)) (budget.1,1)).view x analyst n =
    (budgetProtocol reply normalized
      (fun r q => (cost q).bind (scalarBudgetCharge r)) budget).view x analyst n := by
  simpa only [Protocol.view,budgetProtocol,Law.dirac_bind] using
    scalarMassFilter_run reply normalized cost budget hb x analyst n

/-- Changing from the native product-of-good-masses representation to
    residual slack changes neither admission nor transcripts. This equality
    is independent of whether the cost records DP or zCDP. -/
theorem SerialOdometerRuntime.scalar_view_eq (o : PackedOdometer)
    (d : Metric.Distance o.input.kind.M) (budget : Rat × Rat) (hb : 0 ≤ budget.2 ∧ budget.2 < 1)
    (cost : PrivacyGuarantee → Option (Rat × Rat))
    (run : SerialOdometerRuntime o (· d) (fun r g => (cost g).bind (scalarMassCharge (1-budget.2) r)))
    (x : ValidInput o.input.domain) (analyst : Analyst (SerialRequest o (· d)) (Option Value)) (n : Nat) :
    (run.protocol (budget.1,1)).view x analyst n =
      (budgetProtocol (fun x q : _ => (q.sampler x).law) (fun x q => q.normalized x)
        (fun r q => (cost q.cost).bind (scalarBudgetCharge r)) budget).view x analyst n := by
  rw [run.view_eq]
  exact serialScalarFilter_view_eq _ _ (fun q => cost q.cost) budget hb x analyst n

theorem SerialRequest.map_holds {o : PackedOdometer} (d : Metric.Distance o.input.kind.M)
    (q : SerialRequest o (· d)) (x y : ValidInput o.input.domain)
    (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d) :
    q.cost.Holds (q.sampler x).law (q.sampler y).law := by
  have equ : q.cost = q.typed.map d := Except.ok.inj (q.prepared.symm.trans (q.refines.map d))
  rw [equ]
  exact q.typed.private' x.val y.val d (q.domain.symm ▸ x.property) (q.domain.symm ▸ y.property)
    (q.domain.symm ▸ q.metric.symm ▸ close)

/-- The approximate DP cap for the actual scalar retained-mass admission rule. -/
theorem serialScalarFilter_approxDP (reply : X → Q → Law A) (normalized : ∀ x q, (reply x q).IsProbability)
    (cost : Q → PrivacyGuarantee) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1) (x y : X)
    (private' : ∀ q, (cost q).Holds (reply x q) (reply y q))
    (analyst : Analyst Q (Option A)) (n : Nat) :
    let p := budgetProtocol reply normalized
      (fun r q => (cost q).approxDPCost.bind (scalarMassCharge (1-budget.2) r)) (budget.1,1)
    (PrivacyGuarantee.symmetric {approxDP := some ⟨Numerics.roundUp budget.1,budget.2⟩}).Holds (p.view x analyst n) (p.view y analyst n) := by
  dsimp only
  rw [serialScalarFilter_view_eq reply normalized (fun q => (cost q).approxDPCost) budget hb.2 x analyst n,
    serialScalarFilter_view_eq reply normalized (fun q => (cost q).approxDPCost) budget hb.2 y analyst n]
  have costs (q : Q) (c : Rat × Rat) (hc : (cost q).approxDPCost = some c) :=
    (cost q).approxDPCost_sound _ _ (private' q) c hc
  have hb' : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 ≤ 1 := ⟨hb.1,hb.2.1,hb.2.2.le⟩
  have h := approxDPFilter_run reply normalized (fun q => (cost q).approxDPCost) budget x y
    (fun q c hc => ⟨(costs q c hc).1.2,(costs q c hc).2.1⟩) analyst n budget hb' []
  have hr := approxDPFilter_run reply normalized (fun q => (cost q).approxDPCost) budget y x
    (fun q c hc => ⟨(costs q c hc).1.2,(costs q c hc).2.2⟩) analyst n budget hb' []
  simpa [Protocol.view,budgetProtocol,Law.dirac_bind,PrivacyGuarantee.symmetric,
    PrivacyGuarantee.Holds,DirectionalGuarantee.Holds,OptionalHolds] using
      And.intro (ApproxDPBound.roundUp _ _ _ _ hb.1 hb.2.1 hb.2.2.le h)
        (ApproxDPBound.roundUp _ _ _ _ hb.1 hb.2.1 hb.2.2.le hr)

/-- The actual one-shot serial scalar DP filter has its declared (rounded)
    cap on the whole transcript, not only a bound on a realized ledger. -/
theorem SerialOdometerRuntime.approxDP (o : PackedOdometer)
    (d : Metric.Distance o.input.kind.M) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (run : SerialOdometerRuntime o (· d)
      (fun r g => g.approxDPCost.bind (scalarMassCharge (1-budget.2) r)))
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d)
    (analyst : Analyst (SerialRequest o (· d)) (Option Value)) (n : Nat) :
    (PrivacyGuarantee.symmetric {approxDP := some ⟨Numerics.roundUp budget.1,budget.2⟩}).Holds
      ((run.protocol (budget.1,1)).view x analyst n) ((run.protocol (budget.1,1)).view y analyst n) := by
  rw [run.view_eq,run.view_eq]
  exact serialScalarFilter_approxDP _ _ SerialRequest.cost budget hb x y
    (fun q => q.map_holds d x y close) analyst n

/-- The approximate zCDP cap for the actual scalar retained-mass admission rule. -/
theorem serialScalarFilter_approxZCDP (reply : X → Q → Law A) (normalized : ∀ x q, (reply x q).IsProbability)
    (cost : Q → PrivacyGuarantee) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1) (x y : X)
    (private' : ∀ q, (cost q).Holds (reply x q) (reply y q))
    (analyst : Analyst Q (Option A)) (n : Nat) :
    let p := budgetProtocol reply normalized
      (fun r q => (cost q).approxZCDPScalarCost.bind (scalarMassCharge (1-budget.2) r)) (budget.1,1)
    (PrivacyGuarantee.symmetric {zcdp := some ⟨budget.1,budget.2⟩}).Holds (p.view x analyst n) (p.view y analyst n) := by
  dsimp only
  rw [serialScalarFilter_view_eq reply normalized (fun q => (cost q).approxZCDPScalarCost) budget hb.2 x analyst n,
    serialScalarFilter_view_eq reply normalized (fun q => (cost q).approxZCDPScalarCost) budget hb.2 y analyst n]
  have costs (q : Q) (c : Rat × Rat) (hc : (cost q).approxZCDPScalarCost = some c) :=
    (cost q).approxZCDPScalarCost_sound _ _ (private' q) (normalized x q) (normalized y q) c hc
  have hb' : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 ≤ 1 := ⟨hb.1,hb.2.1,hb.2.2.le⟩
  have h := approxZCDPFilter_run reply normalized (fun q => (cost q).approxZCDPScalarCost) budget x y
    (fun q c hc => (costs q c hc).1) analyst n budget hb' []
  have hr := approxZCDPFilter_run reply normalized (fun q => (cost q).approxZCDPScalarCost) budget y x
    (fun q c hc => (costs q c hc).2) analyst n budget hb' []
  simpa [Protocol.view,budgetProtocol,Law.dirac_bind,PrivacyGuarantee.symmetric,
    PrivacyGuarantee.Holds,DirectionalGuarantee.Holds,OptionalHolds] using And.intro h hr

/-- The same native call and scalar admission refinement preserves the
    approximate zCDP representation, rather than converting it to DP. -/
theorem SerialOdometerRuntime.approxZCDP (o : PackedOdometer)
    (d : Metric.Distance o.input.kind.M) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (run : SerialOdometerRuntime o (· d)
      (fun r g => g.approxZCDPScalarCost.bind (scalarMassCharge (1-budget.2) r)))
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d)
    (analyst : Analyst (SerialRequest o (· d)) (Option Value)) (n : Nat) :
    (PrivacyGuarantee.symmetric {zcdp := some ⟨budget.1,budget.2⟩}).Holds
      ((run.protocol (budget.1,1)).view x analyst n) ((run.protocol (budget.1,1)).view y analyst n) := by
  rw [run.view_eq,run.view_eq]
  exact serialScalarFilter_approxZCDP _ _ SerialRequest.cost budget hb x y
    (fun q => q.map_holds d x y close) analyst n

/-- The cap on the common finite Rényi grid for the actual admission rule. -/
theorem serialRenyiFilter_view (reply : X → Q → Law A) (normalized : ∀ x q, (reply x q).IsProbability)
    (cost : Q → PrivacyGuarantee) (orders : Array Numerics.Binary64) (caps : Vector Rat orders.size)
    (delta : Rat) (hd : delta < 1) (hinit : (RenyiTable.zero orders).fits caps delta = true)
    (x y : X) (private' : ∀ q, (cost q).Holds (reply x q) (reply y q))
    (analyst : Analyst Q (Option A)) (n : Nat) :
    let p := budgetProtocol reply normalized (fun s q => RDPFilterState.addRDPWithin s (cost q) caps delta)
      (RDPFilterState.zero orders)
    (PrivacyGuarantee.symmetric {renyi := some ({renyiCapTable orders caps with delta := delta}).representation}).Holds
      (p.view x analyst n) (p.view y analyst n) := by
  dsimp only
  have h := approxRDPFilter_view caps delta hd reply normalized cost x y false
    (fun q => (private' q).1) (fun q => (private' q).2) hinit analyst n
  have hr := approxRDPFilter_view caps delta hd reply normalized cost y x true
    (fun q => (private' q).2) (fun q => (private' q).1) hinit analyst n
  simpa [PrivacyGuarantee.symmetric,PrivacyGuarantee.Holds,DirectionalGuarantee.Holds,
    OptionalHolds,RenyiTable.Holds] using And.intro h hr

/-- Finite-grid filtering preserves the joint Rényi-table certificate of
    the existing accountant; no per-coordinate choice of good law is used. -/
theorem SerialOdometerRuntime.renyiTable (o : PackedOdometer)
    (d : Metric.Distance o.input.kind.M) (orders : Array Numerics.Binary64)
    (caps : Vector Rat orders.size) (delta : Rat) (hd : delta < 1)
    (hinit : (RenyiTable.zero orders).fits caps delta = true)
    (run : SerialOdometerRuntime o (· d) (fun s g => RDPFilterState.addRDPWithin s g caps delta))
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d)
    (analyst : Analyst (SerialRequest o (· d)) (Option Value)) (n : Nat) :
    (PrivacyGuarantee.symmetric {renyi := some ({renyiCapTable orders caps with delta := delta}).representation}).Holds
      ((run.protocol (RDPFilterState.zero orders)).view x analyst n)
      ((run.protocol (RDPFilterState.zero orders)).view y analyst n) := by
  rw [run.view_eq,run.view_eq]
  exact serialRenyiFilter_view _ _ SerialRequest.cost orders caps delta hd hinit x y
    (fun q => q.map_holds d x y close) analyst n

end OpenDP.Dynamic
