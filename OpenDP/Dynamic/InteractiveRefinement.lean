module

public import OpenDP.Dynamic.QueryableRefinement
public import OpenDP.Dynamic.SerialMutex
public import OpenDP.Dynamic.EntropyLaw
public import OpenDP.Dynamic.ObservationDefinitions

@[expose] public section

open MeasureTheory

namespace OpenDP.Dynamic

set_option warningAsError true

local instance interactiveRefinementDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance interactiveRefinementMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance interactiveRefinementSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

/-- On an idle odometer-backed handle, admission uses the actual map and
    adds that map to the live ledger. A finalizer closes over that same cell.
    `frame` only rules out writes to the parent cell during the private action;
    the latter may initialize separate child allocations or consume entropy. -/
theorem PackedOdometer.serial_admitWithWrites (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap)))
    {writes : BudgetSlot (R × List o.ChildMap) → BudgetSlot (R × List o.ChildMap) → Prop}
    (rt : SerialMutexWithWrites state writes)
    (p : PackedMeasurement) (hk : p.input = o.input.kind)
    (compatible : let m : o.input.kind.Meas Value := hk ▸ p.value
      o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ())
    (slot : BudgetSlot (R × List o.ChildMap)) (idle : slot.busy = false)
    (c : C) (next : R)
    (prepared : prepare (show o.input.kind.Meas Value from hk ▸ p.value).map = .ok c)
    (admitted : charge slot.budget.1 c = some next)
    (w : Void IO.RealWorld) (entry : rt.atState slot w)
    (commitAllowed : writes slot ⟨slot.generation+1,true,(next,(hk ▸ p.value : o.input.kind.Meas Value).map::slot.budget.2)⟩)
    (finishAllowed : writes
      ⟨slot.generation+1,true,(next,(hk ▸ p.value : o.input.kind.Meas Value).map::slot.budget.2)⟩
      ⟨slot.generation+1,false,(next,(hk ▸ p.value : o.input.kind.Meas Value).map::slot.budget.2)⟩) :
    let m : o.input.kind.Meas Value := hk ▸ p.value
    let charged : BudgetSlot (R × List o.ChildMap) := ⟨slot.generation+1,true,(next,m.map::slot.budget.2)⟩
    let call := (o.bindState x hx prepare charge state).submit p
    ∃ v, o.reserve prepare charge state m.map w = .ok (some (mutexTransition state
        (fun s => (finishBudgetSlot s charged.generation,())))) v ∧ rt.atState charged v ∧
      (let result := runRelease (m.eval x) v
       rt.atState charged (resultWorld result) →
       ∃ u, call w = submissionResult result u ∧ rt.atState {charged with busy := false} u ∧
         mutexTransition state (fun s => (finishBudgetSlot s charged.generation,()))
           (resultWorld result) = .mk () u) := by
  let m : o.input.kind.Meas Value := hk ▸ p.value
  obtain ⟨v,hr⟩ := rt.reserve (recordBudgetCharge charge) (c,m.map) slot idle w entry (by
    intro n h
    simp only [recordBudgetCharge,admitted,Option.map_some,Option.some.injEq] at h
    rw [← h]
    exact commitAllowed)
  simp only [recordBudgetCharge,admitted,Option.map_some] at hr
  obtain ⟨hreserve,hv⟩ := hr
  have reserve : o.reserve prepare charge state m.map w = .ok (some (mutexTransition state
      (fun s => (finishBudgetSlot s (slot.generation+1),())))) v := by
    rw [o.reserve_apply,prepared]
    exact congrArg (fun result => EST.Out.ok result.val result.state) hreserve
  refine ⟨v,reserve,hv,?_⟩
  dsimp only
  intro frame
  obtain ⟨u,finish,hu⟩ := rt.finish (slot.generation+1) (next,m.map::slot.budget.2) _ frame finishAllowed
  refine ⟨u,?_,hu,finish⟩
  rw [o.submit_apply x hx prepare charge state p hk w]
  dsimp only [m] at reserve
  rw [compatible,reserve]
  cases he : runRelease ((hk ▸ p.value : o.input.kind.Meas Value).eval x) v <;>
    simp_all only [submissionResult,resultWorld]

theorem PackedOdometer.serial_admit (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (rt : SerialMutex state)
    (p : PackedMeasurement) (hk : p.input = o.input.kind)
    (compatible : let m : o.input.kind.Meas Value := hk ▸ p.value
      o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ())
    (slot : BudgetSlot (R × List o.ChildMap)) (idle : slot.busy = false)
    (c : C) (next : R)
    (prepared : prepare (show o.input.kind.Meas Value from hk ▸ p.value).map = .ok c)
    (admitted : charge slot.budget.1 c = some next)
    (w : Void IO.RealWorld) (entry : rt.atState slot w) :
    let m : o.input.kind.Meas Value := hk ▸ p.value
    let charged : BudgetSlot (R × List o.ChildMap) := ⟨slot.generation+1,true,(next,m.map::slot.budget.2)⟩
    let call := (o.bindState x hx prepare charge state).submit p
    ∃ v, o.reserve prepare charge state m.map w = .ok (some (mutexTransition state
        (fun s => (finishBudgetSlot s charged.generation,())))) v ∧ rt.atState charged v ∧
      (let result := runRelease (m.eval x) v
       rt.atState charged (resultWorld result) →
       ∃ u, call w = submissionResult result u ∧ rt.atState {charged with busy := false} u ∧
         mutexTransition state (fun s => (finishBudgetSlot s charged.generation,()))
           (resultWorld result) = .mk () u) :=
  o.serial_admitWithWrites x hx prepare charge state (rt.restrictWrites
    (BudgetWrite (recordBudgetCharge charge))) p hk compatible slot idle c next prepared admitted w entry
    (.commit idle (c,(hk ▸ p.value : o.input.kind.Meas Value).map) (by simp [recordBudgetCharge,admitted]))
    (.finish _ _)

/-- A valid request with an unaffordable public cost has an observable
    denial and no release or charge. Same-handle busy or stale rejection
    is deliberately not identified with this case. -/
theorem PackedOdometer.serial_denyWithWrites (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap)))
    {writes : BudgetSlot (R × List o.ChildMap) → BudgetSlot (R × List o.ChildMap) → Prop}
    (rt : SerialMutexWithWrites state writes)
    (p : PackedMeasurement) (hk : p.input = o.input.kind)
    (compatible : let m : o.input.kind.Meas Value := hk ▸ p.value
      o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ())
    (slot : BudgetSlot (R × List o.ChildMap)) (idle : slot.busy = false)
    (c : C) (prepared : prepare (show o.input.kind.Meas Value from hk ▸ p.value).map = .ok c)
    (denied : charge slot.budget.1 c = none)
    (w : Void IO.RealWorld) (entry : rt.atState slot w) :
    ∃ u, (o.bindState x hx prepare charge state).submit p w = .error .failedFunction u ∧
      rt.atState slot u := by
  let m : o.input.kind.Meas Value := hk ▸ p.value
  obtain ⟨u,hr⟩ := rt.reserve (recordBudgetCharge charge) (c,m.map) slot idle w entry (by
    intro n h
    simp [recordBudgetCharge,denied] at h)
  simp only [recordBudgetCharge,denied,Option.map_none] at hr
  obtain ⟨hreserve,hu⟩ := hr
  refine ⟨u,?_,hu⟩
  rw [o.submit_apply x hx prepare charge state p hk w]
  dsimp only [m] at hreserve
  simp only [compatible,o.reserve_apply,prepared,hreserve]

theorem PackedOdometer.serial_deny (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (rt : SerialMutex state)
    (p : PackedMeasurement) (hk : p.input = o.input.kind)
    (compatible : let m : o.input.kind.Meas Value := hk ▸ p.value
      o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ())
    (slot : BudgetSlot (R × List o.ChildMap)) (idle : slot.busy = false)
    (c : C) (prepared : prepare (show o.input.kind.Meas Value from hk ▸ p.value).map = .ok c)
    (denied : charge slot.budget.1 c = none)
    (w : Void IO.RealWorld) (entry : rt.atState slot w) :
    ∃ u, (o.bindState x hx prepare charge state).submit p w = .error .failedFunction u ∧
      rt.atState slot u :=
  o.serial_denyWithWrites x hx prepare charge state (rt.restrictWrites (fun _ _ => False))
    p hk compatible slot idle c prepared denied w entry

/-- A covered exported report observes one ledger snapshot and preserves
    the scoped state. Return the exact primitive snapshot for callers that
    track a separate ambient frame. -/
theorem PackedOdometer.ffiFilterReport_at (o : PackedOdometer)
    (radius : Metric.Distance o.input.kind.M) (x : Domain.Carrier o.input.kind.D)
    (hx : Domain.member o.input.domain x) (charge : R → PrivacyGuarantee → Option R)
    (cell : Std.Mutex (BudgetSlot (R × List o.ChildMap)))
    {writes : BudgetSlot (R × List o.ChildMap) → BudgetSlot (R × List o.ChildMap) → Prop}
    (rt : SerialMutexWithWrites cell writes) (slot : BudgetSlot (R × List o.ChildMap))
    (distance : Value) (raw : o.input.kind.distance.denote) (hd : distance.readDistance o.input.kind = .ok raw)
    (covered : o.input.covers (cast o.input.kind.distance_eq.symm raw) radius = true)
    (w : Void IO.RealWorld) (entry : rt.atState slot w) :
    ∃ u, ffiOdometerPrivacyLoss (.queryable (o.bindFilterState radius x hx charge cell)) distance w =
        EIO.ofExcept (((reportBudgetLedger slot.budget.2 (· (cast o.input.kind.distance_eq.symm raw))).map
          Value.realizedLoss).mapError Error.code) u ∧
      mutexSnapshot cell (fun s => s.budget.2) w = .mk slot.budget.2 u ∧ rt.atState slot u := by
  obtain ⟨u,snap,after⟩ := rt.snapshot (fun s => s.budget.2) slot w entry
  exact ⟨u,by rw [o.ffiFilterReport_snapshot radius x hx charge cell distance raw hd covered w,snap],snap,after⟩

/-- The internal report returns the covered ledger snapshot and preserves
    the supplied observation of other cells. -/
theorem PackedOdometer.serial_report_frame (o : PackedOdometer)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (rt : SerialMutex state)
    (d : Metric.Distance o.input.kind.M) (hd : o.covers d = true)
    (slot : BudgetSlot (R × List o.ChildMap)) (w : Void IO.RealWorld) (entry : rt.atState slot w)
    (ambient : Void IO.RealWorld → Prop) (frame : snapshotFrame state ambient) (entryFrame : ambient w) :
    ∃ u, o.report state d w = EIO.ofExcept (reportBudgetLedger slot.budget.2 (· d)) u ∧
      rt.atState slot u ∧ ambient u := by
  obtain ⟨u,read,hu⟩ := rt.snapshot (fun s => s.budget.2) slot w entry
  exact ⟨u,by rw [o.report_apply state d hd w,read],hu,frame _ entryFrame read⟩

/-- A report does not change the slot whose ledger it reads. -/
theorem PackedOdometer.serial_report (o : PackedOdometer)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (rt : SerialMutex state)
    (d : Metric.Distance o.input.kind.M) (hd : o.covers d = true)
    (slot : BudgetSlot (R × List o.ChildMap)) (w : Void IO.RealWorld) (entry : rt.atState slot w) :
    ∃ u, o.report state d w = EIO.ofExcept (reportBudgetLedger slot.budget.2 (· d)) u ∧
      rt.atState slot u := by
  obtain ⟨u,he,hslot,_⟩ := o.serial_report_frame state rt d hd slot w entry (fun _ => True)
    (by intro A f w u a h read; trivial) trivial
  exact ⟨u,he,hslot⟩

theorem observedSubmissionStepLawOn_denied {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {state : Std.Mutex S} (rt : SerialMutex state)
    (call : EIO Error Value) (before : Ω → Void IO.RealWorld) (slot : S)
    (h : ∀ᵐ ω ∂μ, ∃ u, call (before ω) = .error .failedFunction u ∧ rt.atState slot u) :
    observedSubmissionStepLawOn μ rt.atState call before = Law.dirac (slot,none) := by
  classical
  funext z
  obtain ⟨s,a⟩ := z
  change μ {ω | ∃ u, rt.atState s u ∧ call (before ω) = (match a with
    | none => .error .failedFunction u | some b => .ok b u)} = _
  have heq : {ω | ∃ u, rt.atState s u ∧ call (before ω) = (match a with
      | none => .error .failedFunction u | some b => .ok b u)} =ᵐ[μ]
        {ω : Ω | (s,a) = (slot,none)} := by
    filter_upwards [h] with ω ⟨u,he,hu⟩
    cases a with
    | some a => simp [he]
    | none =>
      change (∃ v, rt.atState s v ∧ call (before ω) = .error .failedFunction v) ↔
        (s,(none : Option Value)) = (slot,none)
      constructor
      · rintro ⟨v,hv,hcall⟩
        rw [he] at hcall
        cases hcall
        exact congrArg (fun t => (t,none)) (rt.unique hv hu)
      · intro eq
        have hs : s = slot := congrArg Prod.fst eq
        subst s
        exact ⟨u,hu,he⟩
  rw [measure_congr heq]
  by_cases hs : (s,a) = (slot,none) <;> simp [hs,Law.dirac]

private theorem observedSubmissionStepLawOn_ok {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) {state : Std.Mutex S} (rt : SerialMutex state)
    (call : EIO Error Value) (before : Ω → Void IO.RealWorld)
    (next : S) (h : ∀ᵐ ω ∂μ, ∃ a u, call (before ω) = .ok a u ∧ rt.atState next u) :
    observedSubmissionStepLawOn μ rt.atState call before =
      Law.push (fun a => μ {ω | ∃ u, call (before ω) = .ok a u}) (fun a => (next,some a)) := by
  classical
  funext z
  obtain ⟨s,_ | a⟩ := z
  · have hn : {ω | ∃ u, rt.atState s u ∧ call (before ω) = .error .failedFunction u} =ᵐ[μ]
        (∅ : Set Ω) := by
      filter_upwards [h] with ω ⟨a,u,he,_⟩
      simp [he]
    change μ {ω | ∃ u, rt.atState s u ∧ call (before ω) = .error .failedFunction u} = _
    rw [measure_congr hn]
    simp [Law.push]
  · by_cases hs : s = next
    · subst s
      have heq : {ω | ∃ u, rt.atState next u ∧ call (before ω) = .ok a u} =ᵐ[μ]
          {ω | ∃ u, call (before ω) = .ok a u} := by
        filter_upwards [h] with ω ⟨b,u,he,hu⟩
        simp [he,hu]
      change μ {ω | ∃ u, rt.atState next u ∧ call (before ω) = .ok a u} = _
      rw [measure_congr heq]
      simp only [Law.push,Prod.mk.injEq, true_and,Option.some.injEq]
      rw [tsum_eq_single a]
      · simp
      · intro b hb
        simp [hb]
    · have hn : {ω | ∃ u, rt.atState s u ∧ call (before ω) = .ok a u} =ᵐ[μ]
          (∅ : Set Ω) := by
        filter_upwards [h] with ω ⟨b,u,he,hu⟩
        simp only [Set.mem_empty_iff_false,iff_false]
        rintro ⟨v,hv,hcall⟩
        rw [he] at hcall
        cases hcall
        exact hs (rt.unique hv hu)
      change μ {ω | ∃ u, rt.atState s u ∧ call (before ω) = .ok a u} = _
      rw [measure_congr hn]
      simp [Law.push,Ne.symm hs]

/-- Lift a completed native call around a certified release to the joint
    output and state law. The wrapper equation is deterministic; the sole
    distributional input is the shared entropy law of the release. -/
theorem observedSubmissionStepLawOn_ofRelease {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) {state : Std.Mutex S} (rt : SerialMutex state)
    (call : EIO Error Value) (before : Ω → Void IO.RealWorld)
    (next : S) (action : Release Value) (draw : Law Value)
    (releaseWorld : Ω → Void IO.RealWorld)
    (released : (∀ᵐ ω ∂μ, ∃ a u, runRelease action (releaseWorld ω) = .ok a u) ∧
      ∀ a, μ {ω | ∃ u, runRelease action (releaseWorld ω) = .ok a u} = draw a)
    (wrapped : ∀ᵐ ω ∂μ, ∃ u,
      call (before ω) = submissionResult (runRelease action (releaseWorld ω)) u ∧ rt.atState next u) :
    (∀ᵐ ω ∂μ, ∃ a u, call (before ω) = .ok a u ∧ rt.atState next u) ∧
      observedSubmissionStepLawOn μ rt.atState call before = Law.push draw (fun a => (next,some a)) := by
  obtain ⟨terminates,law⟩ := released
  have completed : ∀ᵐ ω ∂μ, ∃ a u, call (before ω) = .ok a u ∧ rt.atState next u := by
    filter_upwards [wrapped,terminates] with ω ⟨u,he,hu⟩ ⟨a,t,hr⟩
    rw [hr] at he
    exact ⟨a,u,he,hu⟩
  have outputs : (fun a => μ {ω | ∃ u, call (before ω) = .ok a u}) = draw := by
    funext a
    have heq : {ω | ∃ u, call (before ω) = .ok a u} =ᵐ[μ]
        {ω | ∃ v, runRelease action (releaseWorld ω) = .ok a v} := by
      filter_upwards [wrapped,terminates] with ω ⟨u,he,_⟩ ⟨b,t,hr⟩
      simp [he,hr,submissionResult]
    exact (measure_congr heq).trans (law a)
  exact ⟨completed,by rw [observedSubmissionStepLawOn_ok μ rt call before _ completed,outputs]⟩

theorem submissionStepLaw_denied {state : Std.Mutex S} (rt : SerialMutex state)
    (call : EIO Error Value) (before : Entropy.Stream → Void IO.RealWorld) (slot : S)
    (h : ∀ᵐ ω ∂Entropy.iid, ∃ u, call (before ω) = .error .failedFunction u ∧ rt.atState slot u) :
    submissionStepLaw rt call before = Law.dirac (slot,none) :=
  observedSubmissionStepLawOn_denied Entropy.iid rt call before slot h

theorem submissionStepLaw_ofReleaseLaw {state : Std.Mutex S} (rt : SerialMutex state)
    (q : PackedQueryable) (p : PackedMeasurement) (before : Entropy.Stream → Void IO.RealWorld)
    (next : S) (action : Release Value) (sampler : Compact.Sampler Value)
    (s : Entropy.Session)
    (released : (∀ᵐ ω ∂Entropy.iid, ∃ a u, runRelease action (s.before ω) = .ok a u) ∧
      ∀ a, Entropy.iid {ω | ∃ u, runRelease action (s.before ω) = .ok a u} = sampler.law a)
    (call : ∀ᵐ ω ∂Entropy.iid, ∃ u,
      q.submit p (before ω) = submissionResult (runRelease action (s.before ω)) u ∧ rt.atState next u) :
    (∀ᵐ ω ∂Entropy.iid, ∃ a u, q.submit p (before ω) = .ok a u ∧ rt.atState next u) ∧
      submissionStepLaw rt (q.submit p) before = Law.push sampler.law (fun a => (next,some a)) :=
  observedSubmissionStepLawOn_ofRelease Entropy.iid rt (q.submit p) before next action sampler.law s.before
    released call

theorem submissionStepLaw_released {state : Std.Mutex S} (rt : SerialMutex state)
    (q : PackedQueryable) (p : PackedMeasurement) (before : Entropy.Stream → Void IO.RealWorld)
    (next : S) (action : Release Value) (sampler : Compact.Sampler Value)
    (normalized : sampler.Normalized) (release : Release.Refines action sampler)
    (s : Entropy.Session)
    (opens : ∀ᵐ ω ∂Entropy.iid, Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω))
    (call : ∀ᵐ ω ∂Entropy.iid, ∃ u,
      q.submit p (before ω) = submissionResult (runRelease action (s.before ω)) u ∧ rt.atState next u) :
    (∀ᵐ ω ∂Entropy.iid, ∃ a u, q.submit p (before ω) = .ok a u ∧ rt.atState next u) ∧
      submissionStepLaw rt (q.submit p) before = Law.push sampler.law (fun a => (next,some a)) :=
  submissionStepLaw_ofReleaseLaw rt q p before next action sampler s
    (runRelease_law release normalized s opens) call

/-- Pointwise completion of the reservation and finalizer around the
    actual release. Denial never invokes the release. The admitted case
    retains the coupling to the release session before taking any law. -/
def SubmissionFrameOn {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {state : Std.Mutex S} (rt : SerialMutex state)
    (call : EIO Error Value) (before : Ω → Void IO.RealWorld)
    (initial : S) (grant : Option R) (finish : R → S) (action : Release Value)
    (releaseWorld : Ω → Void IO.RealWorld) : Prop :=
  match grant with
  | none => ∀ᵐ ω ∂μ, ∃ u, call (before ω) = .error .failedFunction u ∧ rt.atState initial u
  | some next => ∀ᵐ ω ∂μ, ∃ u,
      call (before ω) = submissionResult (runRelease action (releaseWorld ω)) u ∧ rt.atState (finish next) u

def SubmissionFrame {state : Std.Mutex S} (rt : SerialMutex state)
    (call : EIO Error Value) (before : Entropy.Stream → Void IO.RealWorld)
    (initial : S) (grant : Option R) (finish : R → S) (action : Release Value) (session : Entropy.Session) :
    Prop :=
  SubmissionFrameOn Entropy.iid rt call before initial grant finish action session.before

/-- Reservation/finalization evidence at one entry, before interpreting its
    source session. Unlike an almost-sure frame for a chosen entry function,
    this can be required simultaneously at every linked entry. -/
def SubmissionFrameAt {state : Std.Mutex S} (rt : SerialMutex state)
    (call : EIO Error Value) (before : Void IO.RealWorld)
    (initial : S) (grant : Option R) (finish : R → S) (action : Release Value)
    (releaseWorld : Void IO.RealWorld) : Prop :=
  match grant with
  | none => ∃ u, call before = .error .failedFunction u ∧ rt.atState initial u
  | some next => ∃ u, call before = submissionResult (runRelease action releaseWorld) u ∧ rt.atState (finish next) u

theorem submissionFrameOn_iff_ae_at {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {state : Std.Mutex S} {rt : SerialMutex state} {call : EIO Error Value} {before : Ω → Void IO.RealWorld}
    {initial : S} {grant : Option R} {finish : R → S} {action : Release Value} {releaseWorld : Ω → Void IO.RealWorld} :
    SubmissionFrameOn μ rt call before initial grant finish action releaseWorld ↔
      ∀ᵐ ω ∂μ, SubmissionFrameAt rt call (before ω) initial grant finish action (releaseWorld ω) := by
  cases grant <;> rfl

/-- A denial retains the slot; a grant pairs a single release with the
    constructor's finalized slot, including the exact ledger. -/
noncomputable def budgetFinalizedLaw (grant : Option R) (draw : Law Value) (old : S)
    (finish : R → S) : Law (S × Option Value) :=
  match grant with
  | none => Law.dirac (old,none)
  | some n => draw.push (fun a => (finish n,some a))

theorem SubmissionFrameOn.law {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {state : Std.Mutex S} (rt : SerialMutex state)
    (call : EIO Error Value) (before : Ω → Void IO.RealWorld)
    (initial : S) (grant : Option R) (finish : R → S) (action : Release Value)
    (releaseWorld : Ω → Void IO.RealWorld) (draw : Law Value)
    (released : ∀ n, grant = some n →
      (∀ᵐ ω ∂μ, ∃ a u, runRelease action (releaseWorld ω) = .ok a u) ∧
      ∀ a, μ {ω | ∃ u, runRelease action (releaseWorld ω) = .ok a u} = draw a)
    (wrapped : SubmissionFrameOn μ rt call before initial grant finish action releaseWorld) :
    observedSubmissionStepLawOn μ rt.atState call before = budgetFinalizedLaw grant draw initial finish := by
  cases grant with
  | none => exact observedSubmissionStepLawOn_denied μ rt call before initial wrapped
  | some n => exact (observedSubmissionStepLawOn_ofRelease μ rt call before (finish n) action draw
      releaseWorld (released n rfl) wrapped).2

/-- The pointwise frame yields the unprojected joint call law. -/
theorem SubmissionFrame.law {state : Std.Mutex S} (rt : SerialMutex state)
    (handle : PackedQueryable) (request : PackedMeasurement) (before : Entropy.Stream → Void IO.RealWorld)
    (initial : S) (grant : Option R) (finish : R → S) (action : Release Value) (session : Entropy.Session)
    (sampler : Compact.Sampler Value) (normalized : sampler.Normalized) (refines : action.Refines sampler)
    (opens : ∀ next, grant = some next → ∀ᵐ ω ∂Entropy.iid,
      Entropy.Opens ω (session.before ω) (session.handle ω) (session.after ω) (session.atOffset ω))
    (wrapped : SubmissionFrame rt (handle.submit request) before initial grant finish action session) :
    submissionStepLaw rt (handle.submit request) before = budgetFinalizedLaw grant sampler.law initial finish := by
  cases grant with
  | none => exact submissionStepLaw_denied _ _ _ _ wrapped
  | some next => exact (submissionStepLaw_released rt handle request before _ action sampler normalized refines
      session (opens next rfl) wrapped).2

/-- A direct submission's joint output and finalized-slot law needs only
    the finite source prefix of an admitted release. A denial needs no source. -/
theorem SubmissionFrame.lawWithin {state : Std.Mutex S} (rt : SerialMutex state)
    (handle : PackedQueryable) (request : PackedMeasurement) (before : Entropy.Stream → Void IO.RealWorld)
    (initial : S) (grant : Option R) (finish : R → S) (action : Release Value) (session : Entropy.Session)
    (sampler : Compact.Sampler Value) (normalized : sampler.Normalized) {cap : Nat}
    (follows : Entropy.FollowsWithin action sampler.logical cap)
    (opens : ∀ next, grant = some next → session.OpensFor sampler.logical cap)
    (wrapped : SubmissionFrame rt (handle.submit request) before initial grant finish action session) :
    submissionStepLaw rt (handle.submit request) before = budgetFinalizedLaw grant sampler.law initial finish := by
  cases grant with
  | none => exact submissionStepLaw_denied _ _ _ _ wrapped
  | some next => exact (submissionStepLaw_ofReleaseLaw rt handle request before _ action sampler session
      (runRelease_lawWithin follows normalized session (opens next rfl)) wrapped).2

/-- The actual admitted submission reserves once and finalizes at the
    release's return world, preserving the exact ledger. -/
theorem PackedOdometer.serial_release_frameAt (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (rt : SerialMutex state)
    (p : PackedMeasurement) (hk : p.input = o.input.kind)
    (compatible : let m : o.input.kind.Meas Value := hk ▸ p.value
      o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ())
    (slot : BudgetSlot (R × List o.ChildMap)) (idle : slot.busy = false)
    (c : C) (next : R)
    (prepared : prepare (show o.input.kind.Meas Value from hk ▸ p.value).map = .ok c)
    (admitted : charge slot.budget.1 c = some next)
    (before releaseWorld : Void IO.RealWorld)
    (entry : rt.atState slot before)
    (source :
      let map := (show o.input.kind.Meas Value from hk ▸ p.value).map
      releaseWorld = resultWorld (o.reserve prepare charge state map before))
    (frame :
      let m : o.input.kind.Meas Value := hk ▸ p.value
      rt.atState ⟨slot.generation+1,true,(next,m.map::slot.budget.2)⟩
        (resultWorld (runRelease (m.eval x) releaseWorld))) :
    let m : o.input.kind.Meas Value := hk ▸ p.value
    let q := o.bindState x hx prepare charge state
    ∃ u, q.submit p before = submissionResult (runRelease (m.eval x) releaseWorld) u ∧
      rt.atState ⟨slot.generation+1,false,(next,m.map::slot.budget.2)⟩ u := by
  obtain ⟨v,reserve,_,finish⟩ := o.serial_admit x hx prepare charge state rt p hk compatible
    slot idle c next prepared admitted before entry
  have hv : releaseWorld = v := source.trans (congrArg resultWorld reserve)
  rw [hv] at frame ⊢
  obtain ⟨u,hresult,hu,_⟩ := finish frame
  exact ⟨u,hresult,hu⟩

theorem PackedOdometer.serial_release_frame (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (rt : SerialMutex state)
    (p : PackedMeasurement) (hk : p.input = o.input.kind)
    (compatible : let m : o.input.kind.Meas Value := hk ▸ p.value
      o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ())
    (slot : BudgetSlot (R × List o.ChildMap)) (idle : slot.busy = false)
    (c : C) (next : R)
    (prepared : prepare (show o.input.kind.Meas Value from hk ▸ p.value).map = .ok c)
    (admitted : charge slot.budget.1 c = some next)
    (before : Entropy.Stream → Void IO.RealWorld) (s : Entropy.Session)
    (entry : ∀ᵐ ω ∂Entropy.iid, rt.atState slot (before ω))
    (source : ∀ᵐ ω ∂Entropy.iid,
      let map := (show o.input.kind.Meas Value from hk ▸ p.value).map
      s.before ω = resultWorld (o.reserve prepare charge state map (before ω)))
    (frame : ∀ᵐ ω ∂Entropy.iid,
      let m : o.input.kind.Meas Value := hk ▸ p.value
      rt.atState ⟨slot.generation+1,true,(next,m.map::slot.budget.2)⟩
        (resultWorld (runRelease (m.eval x) (s.before ω)))) :
    let m : o.input.kind.Meas Value := hk ▸ p.value
    let q := o.bindState x hx prepare charge state
    ∀ᵐ ω ∂Entropy.iid, ∃ u,
      q.submit p (before ω) = submissionResult (runRelease (m.eval x) (s.before ω)) u ∧
      rt.atState ⟨slot.generation+1,false,(next,m.map::slot.budget.2)⟩ u := by
  filter_upwards [entry,source,frame] with ω atEntry fresh atReturn
  exact o.serial_release_frameAt x hx prepare charge state rt p hk compatible slot idle c next prepared admitted
    (before ω) (s.before ω) atEntry fresh atReturn

/-- A serialized, admitted one-shot submit has exactly the certified
    release law. Its final state contains the actual charged map and is
    idle again. This theorem does not assert privacy for execution errors
    under a failing source or for competing reservations. -/
theorem PackedOdometer.serial_submit_law (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (rt : SerialMutex state)
    (p : PackedMeasurement) (hk : p.input = o.input.kind)
    (compatible : let m : o.input.kind.Meas Value := hk ▸ p.value
      o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ())
    (slot : BudgetSlot (R × List o.ChildMap)) (idle : slot.busy = false)
    (c : C) (next : R)
    (prepared : prepare (show o.input.kind.Meas Value from hk ▸ p.value).map = .ok c)
    (admitted : charge slot.budget.1 c = some next)
    (sampler : Compact.Sampler Value) (normalized : sampler.Normalized)
    (release : Release.Refines ((show o.input.kind.Meas Value from hk ▸ p.value).eval x) sampler)
    (before : Entropy.Stream → Void IO.RealWorld) (s : Entropy.Session)
    (entry : ∀ᵐ ω ∂Entropy.iid, rt.atState slot (before ω))
    (source : ∀ᵐ ω ∂Entropy.iid,
      let map := (show o.input.kind.Meas Value from hk ▸ p.value).map
      s.before ω = resultWorld (o.reserve prepare charge state map (before ω)) ∧
      Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω))
    (frame : ∀ᵐ ω ∂Entropy.iid,
      let m : o.input.kind.Meas Value := hk ▸ p.value
      rt.atState ⟨slot.generation+1,true,(next,m.map::slot.budget.2)⟩
        (resultWorld (runRelease (m.eval x) (s.before ω)))) :
    let m : o.input.kind.Meas Value := hk ▸ p.value
    let q := o.bindState x hx prepare charge state
    (∀ᵐ ω ∂Entropy.iid, ∃ a u, q.submit p (before ω) = .ok a u ∧
      rt.atState ⟨slot.generation+1,false,(next,m.map::slot.budget.2)⟩ u) ∧
      submissionStepLaw rt (q.submit p) before = Law.push sampler.law
        (fun a => (⟨slot.generation+1,false,(next,m.map::slot.budget.2)⟩,some a)) := by
  let m : o.input.kind.Meas Value := hk ▸ p.value
  let q := o.bindState x hx prepare charge state
  refine submissionStepLaw_released rt q p before _ (m.eval x) sampler normalized release s
    (source.mono fun _ h => h.2) (o.serial_release_frame x hx prepare charge state rt p hk compatible
      slot idle c next prepared admitted before s entry (source.mono fun _ h => h.1) frame)

end OpenDP.Dynamic
