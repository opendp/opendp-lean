module

public import OpenDP.Dynamic.InteractiveRefinement

@[expose] public section

namespace OpenDP.Dynamic

set_option warningAsError true

local instance childRefinementDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance childRefinementMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance childRefinementSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

/-- The proof-side allocation contract for one child. The name is not a
    pointer observation in the protocol: it is the live handle identity
    supplied by the native representation. The contract does not specify
    the child constructor, its public map, or its logical admission. -/
structure ChildAllocation (S H : Type) [DecidableEq H]
    (before : List (Option H)) (initial : S) where
  name : Std.Mutex S → H
  mutex : (cell : Std.Mutex S) → SerialMutex cell
  initialized : ∀ (w u : Void IO.RealWorld) cell,
    Std.Mutex.new initial w = .mk cell u → (mutex cell).atState initial u
  fresh : ∀ (w u : Void IO.RealWorld) cell,
    Std.Mutex.new initial w = .mk cell u → ∀ k : Nat, before[k]? ≠ some (some (name cell))

/-- Start a checked filter on the same space through an authorized native
    submit. The child captures the checked input and its own new mutex;
    the parent ends idle with the charged map, and the fresh name decodes
    to the append index. No private draw is made by the initializer.

    This is the local spawn obligation for a nested registry. It does not
    assert a law for arbitrarily interleaved queries to that registry. -/
theorem PackedOdometer.serial_start_filter {H : Type} [DecidableEq H] (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (rt : SerialMutex state)
    (d : Metric.Distance o.input.kind.M) (initial : B)
    (childCharge : B → PrivacyGuarantee → Option B)
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee)
    (hk : (packOdometerFilter o d initial childCharge privacy).input = o.input.kind)
    (compatible : let m : o.input.kind.Meas Value := hk ▸ (packOdometerFilter o d initial childCharge privacy).value
      o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ())
    (slot : BudgetSlot (R × List o.ChildMap)) (idle : slot.busy = false)
    (c : C) (next : R)
    (prepared : prepare (show o.input.kind.Meas Value from
      hk ▸ (packOdometerFilter o d initial childCharge privacy).value).map = .ok c)
    (admitted : charge slot.budget.1 c = some next)
    (w : Void IO.RealWorld) (entry : rt.atState slot w)
    (names : List (Option H)) (distinct : DistinctLiveHandles names)
    (allocates : ChildAllocation _ H names (BudgetSlot.initial (initial,([] : List o.ChildMap))))
    (opens : ∀ s : Void IO.RealWorld, ∃ h v, Entropy.openSource s = .ok h v)
    (parentFrame : ∀ (s v t : Void IO.RealWorld) (h : IO.FS.Handle) cell,
      let m : o.input.kind.Meas Value := hk ▸ (packOdometerFilter o d initial childCharge privacy).value
      let charged : BudgetSlot (R × List o.ChildMap) := ⟨slot.generation+1,true,(next,m.map::slot.budget.2)⟩
      rt.atState charged s → Entropy.openSource s = .ok h v →
      Std.Mutex.new (BudgetSlot.initial (initial,([] : List o.ChildMap))) v = .mk cell t →
      rt.atState charged t) :
    let p := packOdometerFilter o d initial childCharge privacy
    let m : o.input.kind.Meas Value := hk ▸ p.value
    ∃ cell u t,
      (o.bindState x hx prepare charge state).submit p w =
        .ok (.queryable (o.bindFilterState d x hx childCharge cell)) u ∧
      rt.atState ⟨slot.generation+1,false,(next,m.map::slot.budget.2)⟩ u ∧
      (allocates.mutex cell).atState (BudgetSlot.initial (initial,[])) t ∧
      DistinctLiveHandles (names ++ [some (allocates.name cell)]) ∧
      resolveLogicalHandle (names ++ [some (allocates.name cell)]) (allocates.name cell) = some names.length := by
  let p := packOdometerFilter o d initial childCharge privacy
  let m : o.input.kind.Meas Value := hk ▸ p.value
  obtain ⟨s,_,hs,finish⟩ := o.serial_admit x hx prepare charge state rt p hk compatible
    slot idle c next prepared admitted w entry
  obtain ⟨h,v,opened⟩ := opens s
  obtain ⟨hk',released⟩ := packOdometerFilter_runRelease o d initial childCharge privacy x hx s v h opened
  have keys : hk' = hk := Subsingleton.elim _ _
  cases keys
  cases allocated : Std.Mutex.new (BudgetSlot.initial (initial,([] : List o.ChildMap))) v with
  | mk cell t =>
    rw [allocated] at released
    change runRelease (m.eval x) s = .ok (.queryable (o.bindFilterState d x hx childCharge cell)) t at released
    have frame := parentFrame s v t h cell hs opened allocated
    have hframe : rt.atState ⟨slot.generation+1,true,(next,m.map::slot.budget.2)⟩
        (resultWorld (runRelease (m.eval x) s)) := by rw [released]; exact frame
    obtain ⟨u,call,done⟩ := finish hframe
    change (o.bindState x hx prepare charge state).submit p w = submissionResult (runRelease (m.eval x) s) u at call
    rw [released] at call
    have fresh := allocates.fresh v t cell allocated
    exact ⟨cell,u,t,call,done,allocates.initialized v t cell allocated,
      distinctLiveHandles_append names distinct _ fresh,resolveLogicalHandle_append names distinct _ fresh⟩

end OpenDP.Dynamic
