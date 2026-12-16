module

public import OpenDP.Dynamic.QueryableRefinement
public import OpenDP.Dynamic.SerialMutex
public import OpenDP.Dynamic.EntropyLaw

@[expose] public section

open MeasureTheory

namespace OpenDP.Dynamic

set_option warningAsError true

local instance interactiveRefinementDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance interactiveRefinementMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance interactiveRefinementSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

def resultWorld (result : EST.Out E IO.RealWorld A) : Void IO.RealWorld :=
  match result with
  | .ok _ u | .error _ u => u

/-- The outcome and final world of an admitted release, after its parent
    finalizer. The finalizer changes neither the release value nor its error. -/
def submissionResult (result : EST.Out Error IO.RealWorld Value)
    (u : Void IO.RealWorld) : EST.Out Error IO.RealWorld Value :=
  match result with
  | .ok a _ => .ok a u
  | .error e _ => .error e u

/-- On an idle odometer-backed handle, admission uses the actual map and
    adds that map to the live ledger. A finalizer closes over that same cell.
    `frame` only rules out writes to the parent cell during the private action;
    the latter may initialize separate child allocations or consume entropy. -/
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
           (resultWorld result) = .mk () u) := by
  let m : o.input.kind.Meas Value := hk ▸ p.value
  obtain ⟨v,hr⟩ := rt.reserve (recordBudgetCharge charge) (c,m.map) slot idle w entry
  simp only [recordBudgetCharge,admitted,Option.map_some] at hr
  obtain ⟨hreserve,hv⟩ := hr
  have reserve : o.reserve prepare charge state m.map w = .ok (some (mutexTransition state
      (fun s => (finishBudgetSlot s (slot.generation+1),())))) v := by
    rw [o.reserve_apply,prepared]
    exact congrArg (fun result => EST.Out.ok result.val result.state) hreserve
  refine ⟨v,reserve,hv,?_⟩
  dsimp only
  intro frame
  obtain ⟨u,finish,hu⟩ := rt.finish (slot.generation+1) (next,m.map::slot.budget.2) _ frame
  refine ⟨u,?_,hu,finish⟩
  rw [o.submit_apply x hx prepare charge state p hk w]
  dsimp only [m] at reserve
  rw [compatible,reserve]
  cases he : runRelease ((hk ▸ p.value : o.input.kind.Meas Value).eval x) v <;>
    simp_all only [submissionResult,resultWorld]

/-- A valid request with an unaffordable public cost has an observable
    denial and no release or charge. Same-handle busy or stale rejection
    is deliberately not identified with this case. -/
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
      rt.atState slot u := by
  let m : o.input.kind.Meas Value := hk ▸ p.value
  obtain ⟨u,hr⟩ := rt.reserve (recordBudgetCharge charge) (c,m.map) slot idle w entry
  simp only [recordBudgetCharge,denied,Option.map_none] at hr
  obtain ⟨hreserve,hu⟩ := hr
  refine ⟨u,?_,hu⟩
  rw [o.submit_apply x hx prepare charge state p hk w]
  dsimp only [m] at hreserve
  simp only [compatible,o.reserve_apply,prepared,hreserve]

/-- A supported report observes one ledger snapshot, even during a
    charged action, and preserves the ambient registry observation. -/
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

/-- Law of the successful tagged values of an actual call, with no
    renormalization. The corresponding completion theorem accounts for
    the complementary error event. -/
noncomputable def submissionLaw (q : PackedQueryable) (p : PackedMeasurement)
    (before : Entropy.Stream → Void IO.RealWorld) : Law Value :=
  fun a => Entropy.iid {ω | ∃ u, q.submit p (before ω) = .ok a u}

/-- Decode only the two supported outcomes. An error matching this tag
    is not necessarily a public denial without a separate phase proof. -/
def submissionResponse (a : Option Value) (u : Void IO.RealWorld) : EST.Out Error IO.RealWorld Value :=
  match a with
  | none => .error .failedFunction u
  | some v => .ok v u

/-- Observe a real call's tagged outcome and a relation to its return
    world. No normalization or conditioning on completion is performed. -/
noncomputable def observedSubmissionStepLaw (atState : S → Void IO.RealWorld → Prop)
    (call : EIO Error Value) (before : Entropy.Stream → Void IO.RealWorld) : Law (S × Option Value) :=
  fun (s,a) => Entropy.iid {ω | ∃ u, atState s u ∧ call (before ω) = submissionResponse a u}

/-- The joint call law when observing just the owned slot. -/
noncomputable def submissionStepLaw {state : Std.Mutex S} (rt : SerialMutex state)
    (call : EIO Error Value) (before : Entropy.Stream → Void IO.RealWorld) : Law (S × Option Value) :=
  observedSubmissionStepLaw rt.atState call before

theorem submissionStepLaw_denied {state : Std.Mutex S} (rt : SerialMutex state)
    (call : EIO Error Value) (before : Entropy.Stream → Void IO.RealWorld) (slot : S)
    (h : ∀ᵐ ω ∂Entropy.iid, ∃ u, call (before ω) = .error .failedFunction u ∧ rt.atState slot u) :
    submissionStepLaw rt call before = Law.dirac (slot,none) := by
  classical
  funext z
  obtain ⟨s,a⟩ := z
  change Entropy.iid {ω | ∃ u, rt.atState s u ∧ call (before ω) = (match a with
    | none => .error .failedFunction u | some b => .ok b u)} = _
  have heq : {ω | ∃ u, rt.atState s u ∧ call (before ω) = (match a with
      | none => .error .failedFunction u | some b => .ok b u)} =ᵐ[Entropy.iid]
        {ω : Entropy.Stream | (s,a) = (slot,none)} := by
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

private theorem submissionStepLaw_ok {state : Std.Mutex S} (rt : SerialMutex state)
    (q : PackedQueryable) (p : PackedMeasurement) (before : Entropy.Stream → Void IO.RealWorld)
    (next : S) (h : ∀ᵐ ω ∂Entropy.iid, ∃ a u, q.submit p (before ω) = .ok a u ∧ rt.atState next u) :
    submissionStepLaw rt (q.submit p) before = (submissionLaw q p before).push (fun a => (next,some a)) := by
  classical
  funext z
  obtain ⟨s,_ | a⟩ := z
  · have hn : {ω | ∃ u, rt.atState s u ∧ q.submit p (before ω) = .error .failedFunction u} =ᵐ[Entropy.iid]
        (∅ : Set Entropy.Stream) := by
      filter_upwards [h] with ω ⟨a,u,he,_⟩
      simp [he]
    change Entropy.iid {ω | ∃ u, rt.atState s u ∧ q.submit p (before ω) = .error .failedFunction u} = _
    rw [measure_congr hn]
    simp [Law.push]
  · by_cases hs : s = next
    · subst s
      have heq : {ω | ∃ u, rt.atState next u ∧ q.submit p (before ω) = .ok a u} =ᵐ[Entropy.iid]
          {ω | ∃ u, q.submit p (before ω) = .ok a u} := by
        filter_upwards [h] with ω ⟨b,u,he,hu⟩
        simp [he,hu]
      change Entropy.iid {ω | ∃ u, rt.atState next u ∧ q.submit p (before ω) = .ok a u} = _
      rw [measure_congr heq]
      simp only [Law.push,Prod.mk.injEq, true_and,Option.some.injEq]
      rw [tsum_eq_single a]
      · simp [submissionLaw]
      · intro b hb
        simp [hb]
    · have hn : {ω | ∃ u, rt.atState s u ∧ q.submit p (before ω) = .ok a u} =ᵐ[Entropy.iid]
          (∅ : Set Entropy.Stream) := by
        filter_upwards [h] with ω ⟨b,u,he,hu⟩
        simp only [Set.mem_empty_iff_false,iff_false]
        rintro ⟨v,hv,hcall⟩
        rw [he] at hcall
        cases hcall
        exact hs (rt.unique hv hu)
      change Entropy.iid {ω | ∃ u, rt.atState s u ∧ q.submit p (before ω) = .ok a u} = _
      rw [measure_congr hn]
      simp [Law.push,Ne.symm hs]

/-- Lift a completed native call around a certified release to the joint
    output and state law. The wrapper equation is deterministic; the sole
    distributional input is the shared entropy law of the release. -/
theorem submissionStepLaw_released {state : Std.Mutex S} (rt : SerialMutex state)
    (q : PackedQueryable) (p : PackedMeasurement) (before : Entropy.Stream → Void IO.RealWorld)
    (next : S) (action : Release Value) (sampler : Compact.Sampler Value)
    (normalized : sampler.Normalized) (release : Release.Refines action sampler)
    (s : Entropy.Session)
    (opens : ∀ᵐ ω ∂Entropy.iid, Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω))
    (call : ∀ᵐ ω ∂Entropy.iid, ∃ u,
      q.submit p (before ω) = submissionResult (runRelease action (s.before ω)) u ∧ rt.atState next u) :
    (∀ᵐ ω ∂Entropy.iid, ∃ a u, q.submit p (before ω) = .ok a u ∧ rt.atState next u) ∧
      submissionStepLaw rt (q.submit p) before = Law.push sampler.law (fun a => (next,some a)) := by
  obtain ⟨terminates,law⟩ := runRelease_law release normalized s opens
  have completed : ∀ᵐ ω ∂Entropy.iid, ∃ a u, q.submit p (before ω) = .ok a u ∧ rt.atState next u := by
    filter_upwards [call,terminates] with ω ⟨u,he,hu⟩ ⟨a,t,hr⟩
    rw [hr] at he
    exact ⟨a,u,he,hu⟩
  have outputs : submissionLaw q p before = sampler.law := by
    funext a
    have heq : {ω | ∃ u, q.submit p (before ω) = .ok a u} =ᵐ[Entropy.iid]
        {ω | ∃ v, runRelease action (s.before ω) = .ok a v} := by
      filter_upwards [call,terminates] with ω ⟨u,he,_⟩ ⟨b,t,hr⟩
      simp [he,hr,submissionResult]
    exact (measure_congr heq).trans (law a)
  exact ⟨completed,by rw [submissionStepLaw_ok rt q p before _ completed,outputs]⟩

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
    (source.mono fun _ h => h.2) ?_
  show ∀ᵐ ω ∂Entropy.iid, ∃ u, _
  filter_upwards [entry,source,frame] with ω atEntry fresh atReturn
  obtain ⟨v,reserve,_,finish⟩ := o.serial_admit x hx prepare charge state rt p hk compatible
    slot idle c next prepared admitted (before ω) atEntry
  have hv : s.before ω = v := fresh.1.trans (congrArg resultWorld reserve)
  rw [hv] at atReturn ⊢
  obtain ⟨u,hresult,hu,_⟩ := finish atReturn
  exact ⟨u,hresult,hu⟩

end OpenDP.Dynamic
