module

public import OpenDP.Dynamic.InteractiveRefinement
public import OpenDP.AdaptiveRenyi

@[expose] public section

open MeasureTheory

namespace OpenDP.Dynamic

set_option warningAsError true

local instance serialTranscriptDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance serialTranscriptMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance serialTranscriptSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

/-- Logical request catalogue for a serial interaction with one odometer
    or cap-backed handle. A typed witness is used only in the proof model.
    Requests with malformed descriptors or unavailable public maps are
    outside this catalogue; they are not inferred from private failures. -/
structure SerialRequest (o : PackedOdometer) (prepare : o.ChildMap → Except Error C) where
  packed : PackedMeasurement
  key : packed.input = o.input.kind
  typed : o.input.kind.VerifiedMeas Value
  refines : o.input.kind.MeasurementRefines (key ▸ packed.value) typed
  domain : typed.inputDomain = o.input.domain
  metric : typed.inputMetric = o.input.metric
  checked : let m : o.input.kind.Meas Value := key ▸ packed.value
    o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ()
  cost : C
  prepared : prepare (show o.input.kind.Meas Value from key ▸ packed.value).map = .ok cost

def SerialRequest.publicMap {o : PackedOdometer} {prepare : o.ChildMap → Except Error C}
    (q : SerialRequest o prepare) : o.ChildMap :=
  (show o.input.kind.Meas Value from q.key ▸ q.packed.value).map

def SerialRequest.sampler {o : PackedOdometer} {prepare : o.ChildMap → Except Error C}
    (q : SerialRequest o prepare) (x : ValidInput o.input.domain) : Compact.Sampler Value :=
  q.typed.eval x.val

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

/-- End-of-call logical state; an in-flight reservation is not an analyst
    scheduling point on this handle. The generation and ledger are retained. -/
abbrev SerialBudgetState (o : PackedOdometer) (R : Type) := Nat × (R × List o.ChildMap)

def serialSlot {o : PackedOdometer} (s : SerialBudgetState o R) : BudgetSlot (R × List o.ChildMap) :=
  ⟨s.1,false,s.2⟩

/-- Runtime coupling for a serial interface. A session for an admitted
    call is fresh ideal entropy conditional on the prior observation and
    current hidden state. The frame fact is about the owned parent cell,
    not the output. No transition or transcript probability is assumed. -/
structure SerialOdometerRuntime (o : PackedOdometer) (prepare : o.ChildMap → Except Error C)
    (charge : R → C → Option R) where
  cell : ValidInput o.input.domain → Std.Mutex (BudgetSlot (R × List o.ChildMap))
  mutex : ∀ x, SerialMutex (cell x)
  before : ValidInput o.input.domain → SerialBudgetState o R → SerialRequest o prepare →
    Entropy.Stream → Void IO.RealWorld
  entropy : ValidInput o.input.domain → SerialBudgetState o R → SerialRequest o prepare → Entropy.Session
  entry : ∀ x s q, ∀ᵐ ω ∂Entropy.iid, (mutex x).atState (serialSlot s) (before x s q ω)
  source : ∀ x s (q : SerialRequest o prepare) next, charge s.2.1 q.cost = some next → ∀ᵐ ω ∂Entropy.iid,
    let e := entropy x s q
    e.before ω = resultWorld (o.reserve prepare charge (cell x) q.publicMap (before x s q ω)) ∧
      Entropy.Opens ω (e.before ω) (e.handle ω) (e.after ω) (e.atOffset ω)
  frame : ∀ x s (q : SerialRequest o prepare) next, charge s.2.1 q.cost = some next → ∀ᵐ ω ∂Entropy.iid,
    let m : o.input.kind.Meas Value := q.key ▸ q.packed.value
    (mutex x).atState ⟨s.1+1,true,(next,m.map::s.2.2)⟩
      (resultWorld (runRelease (m.eval x.val) ((entropy x s q).before ω)))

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
theorem SerialOdometerRuntime.submission_step_eq {o : PackedOdometer}
    {prepare : o.ChildMap → Except Error C} {charge : R → C → Option R}
    (run : SerialOdometerRuntime o prepare charge) (x : ValidInput o.input.domain)
    (s : SerialBudgetState o R) (q : SerialRequest o prepare) :
    let handle := o.bindState x.val x.property prepare charge (run.cell x)
    submissionStepLaw (run.mutex x) (handle.submit q.packed) (run.before x s q) =
      match charge s.2.1 q.cost with
      | none => Law.dirac (serialSlot s,none)
      | some next => Law.push (q.sampler x).law (fun a => (serialSlot (s.1+1,next,q.publicMap::s.2.2),some a)) := by
  let handle := o.bindState x.val x.property prepare charge (run.cell x)
  change submissionStepLaw (run.mutex x) (handle.submit q.packed) (run.before x s q) = _
  cases hc : charge s.2.1 q.cost with
  | none =>
    have denied : ∀ᵐ ω ∂Entropy.iid, ∃ u,
        handle.submit q.packed (run.before x s q ω) = .error .failedFunction u ∧
        (run.mutex x).atState (serialSlot s) u :=
      (run.entry x s q).mono (fun ω h => o.serial_deny x.val x.property prepare charge
        (run.cell x) (run.mutex x) q.packed q.key q.checked (serialSlot s) rfl
        q.cost q.prepared hc (run.before x s q ω) h)
    exact submissionStepLaw_denied _ _ _ _ denied
  | some next =>
    obtain ⟨_,he⟩ := o.serial_submit_law x.val x.property prepare charge (run.cell x) (run.mutex x)
      q.packed q.key q.checked (serialSlot s) rfl q.cost next q.prepared hc (q.sampler x)
      (q.normalized x) (q.refines.eval x.val) (run.before x s q) (run.entropy x s q)
      (run.entry x s q) (run.source x s q next hc) (run.frame x s q next hc)
    exact he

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

private theorem SerialOdometerRuntime.step_badLedger {o : PackedOdometer}
    {prepare : o.ChildMap → Except Error C} {charge : R → C → Option R}
    (run : SerialOdometerRuntime o prepare charge) (x : ValidInput o.input.domain)
    (s t : SerialBudgetState o R) (q : SerialRequest o prepare) (a : Option Value)
    (bad : t.2.2 ≠ (a.map (fun _ => q.publicMap::s.2.2)).getD s.2.2) :
    run.step x s q (t,a) = 0 := by
  classical
  rw [run.step_eq]
  cases hc : charge s.2.1 q.cost with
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

/-- Every nonzero-weight prefix has the ledger reconstructed from its
    admissions. Together with `serial_report`, this makes the value (or
    public map error) of a boundary report a function of public history. -/
theorem SerialOdometerRuntime.prefix_badLedger {o : PackedOdometer}
    {prepare : o.ChildMap → Except Error C} {charge : R → C → Option R}
    (run : SerialOdometerRuntime o prepare charge) (initial : R) (x : ValidInput o.input.domain)
    (h : History (SerialRequest o prepare) (Option Value)) (s : SerialBudgetState o R)
    (bad : s.2.2 ≠ serialLedger h) : (run.protocol initial).prefixState x h s = 0 := by
  induction h generalizing s with
  | nil =>
    classical
    change Law.dirac ((0,initial,[]) : SerialBudgetState o R) s = 0
    unfold Law.dirac
    split
    next he => cases he; exact False.elim (bad rfl)
    next => rfl
  | cons qa h ih =>
    obtain ⟨q,a⟩ := qa
    rw [Protocol.prefixState,tsum_eq_zero_iff]
    intro t
    by_cases ht : t.2.2 = serialLedger h
    · have hbad : s.2.2 ≠ (a.map (fun _ => q.publicMap::t.2.2)).getD t.2.2 := by
        rw [ht]
        cases a <;> exact bad
      rw [show (run.protocol initial).step x t q (s,a) = 0 from run.step_badLedger x t s q a hbad, mul_zero]
    · rw [ih _ ht,zero_mul]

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
  simpa only [Protocol.view,budgetProtocol,Law.dirac_bind] using
    scalarMassFilter_run (fun x (q : SerialRequest o (· d)) => (q.sampler x).law)
      (fun x q => q.normalized x) (fun q => cost q.cost) budget hb x analyst n

theorem SerialRequest.map_holds {o : PackedOdometer} (d : Metric.Distance o.input.kind.M)
    (q : SerialRequest o (· d)) (x y : ValidInput o.input.domain)
    (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d) :
    q.cost.Holds (q.sampler x).law (q.sampler y).law := by
  have equ : q.cost = q.typed.map d := Except.ok.inj (q.prepared.symm.trans (q.refines.map d))
  rw [equ]
  exact q.typed.private' x.val y.val d (q.domain.symm ▸ x.property) (q.domain.symm ▸ y.property)
    (q.domain.symm ▸ q.metric.symm ▸ close)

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
  rw [run.scalar_view_eq o d budget hb.2 _ x analyst n,run.scalar_view_eq o d budget hb.2 _ y analyst n]
  have costs (q : SerialRequest o (· d)) (c : Rat × Rat) (hc : q.cost.approxDPCost = some c) :=
    q.cost.approxDPCost_sound _ _ (q.map_holds d x y close) c hc
  have hb' : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 ≤ 1 := ⟨hb.1,hb.2.1,hb.2.2.le⟩
  have h := approxDPFilter_run (fun x (q : SerialRequest o (· d)) => (q.sampler x).law)
    (fun x q => q.normalized x) (fun q => q.cost.approxDPCost) budget x y
    (fun q c hc => ⟨(costs q c hc).1.2,(costs q c hc).2.1⟩) analyst n budget hb' []
  have hr := approxDPFilter_run (fun x (q : SerialRequest o (· d)) => (q.sampler x).law)
    (fun x q => q.normalized x) (fun q => q.cost.approxDPCost) budget y x
    (fun q c hc => ⟨(costs q c hc).1.2,(costs q c hc).2.2⟩) analyst n budget hb' []
  simpa [Protocol.view,budgetProtocol,Law.dirac_bind,PrivacyGuarantee.symmetric,
    PrivacyGuarantee.Holds,DirectionalGuarantee.Holds,OptionalHolds] using
      And.intro (ApproxDPBound.roundUp _ _ _ _ hb.1 hb.2.1 hb.2.2.le h)
        (ApproxDPBound.roundUp _ _ _ _ hb.1 hb.2.1 hb.2.2.le hr)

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
  rw [run.scalar_view_eq o d budget hb.2 _ x analyst n,run.scalar_view_eq o d budget hb.2 _ y analyst n]
  have costs (q : SerialRequest o (· d)) (c : Rat × Rat) (hc : q.cost.approxZCDPScalarCost = some c) :=
    q.cost.approxZCDPScalarCost_sound _ _ (q.map_holds d x y close) (q.normalized x) (q.normalized y) c hc
  have hb' : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 ≤ 1 := ⟨hb.1,hb.2.1,hb.2.2.le⟩
  have h := approxZCDPFilter_run (fun x (q : SerialRequest o (· d)) => (q.sampler x).law)
    (fun x q => q.normalized x) (fun q => q.cost.approxZCDPScalarCost) budget x y
    (fun q c hc => (costs q c hc).1) analyst n budget hb' []
  have hr := approxZCDPFilter_run (fun x (q : SerialRequest o (· d)) => (q.sampler x).law)
    (fun x q => q.normalized x) (fun q => q.cost.approxZCDPScalarCost) budget y x
    (fun q c hc => (costs q c hc).2) analyst n budget hb' []
  simpa [Protocol.view,budgetProtocol,Law.dirac_bind,PrivacyGuarantee.symmetric,
    PrivacyGuarantee.Holds,DirectionalGuarantee.Holds,OptionalHolds] using And.intro h hr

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
  rw [run.view_eq, run.view_eq]
  have h := approxRDPFilter_view caps delta hd (fun x (q : SerialRequest o (· d)) => (q.sampler x).law)
    (fun x q => q.normalized x) SerialRequest.cost x y false
    (fun q => (q.map_holds d x y close).1) (fun q => (q.map_holds d x y close).2) hinit analyst n
  have hr := approxRDPFilter_view caps delta hd (fun x (q : SerialRequest o (· d)) => (q.sampler x).law)
    (fun x q => q.normalized x) SerialRequest.cost y x true
    (fun q => (q.map_holds d x y close).2) (fun q => (q.map_holds d x y close).1) hinit analyst n
  simpa [PrivacyGuarantee.symmetric,PrivacyGuarantee.Holds,DirectionalGuarantee.Holds,
    OptionalHolds,RenyiTable.Holds] using And.intro h hr

end OpenDP.Dynamic
