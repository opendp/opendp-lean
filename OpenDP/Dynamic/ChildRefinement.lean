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

/-- Advance both cells through an actual authorized initialization.
    `initRelease` is the constructor's deterministic IO equation, not an
    assumed transition probability. The new cell is initialized in the
    final world of the parent call, not just before its finalizer. -/
theorem PackedOdometer.serial_start_child {H S : Type} [DecidableEq H] (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (rt : SerialMutex state)
    (p : PackedMeasurement) (hk : p.input = o.input.kind)
    (compatible : let m : o.input.kind.Meas Value := hk ▸ p.value
      o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ())
    (initial : S) (child : Std.Mutex S → PackedQueryable)
    (initRelease : ∀ (s v : Void IO.RealWorld) (h : IO.FS.Handle), Entropy.openSource s = .ok h v →
      runRelease ((hk ▸ p.value : o.input.kind.Meas Value).eval x) s =
        match Std.Mutex.new initial v with | .mk cell t => .ok (.queryable (child cell)) t)
    (slot : BudgetSlot (R × List o.ChildMap)) (idle : slot.busy = false)
    (c : C) (next : R)
    (prepared : prepare (hk ▸ p.value : o.input.kind.Meas Value).map = .ok c)
    (admitted : charge slot.budget.1 c = some next)
    (w : Void IO.RealWorld) (entry : rt.atState slot w)
    (names : List (Option H)) (distinct : DistinctLiveHandles names)
    (allocates : ChildAllocation S H names initial)
    (childFrame : ∀ v t cell, Std.Mutex.new initial v = .mk cell t → (allocates.mutex cell).frames state)
    (opens : ∀ s : Void IO.RealWorld, ∃ h v, Entropy.openSource s = .ok h v)
    (parentFrame : ∀ (s v t : Void IO.RealWorld) (h : IO.FS.Handle) cell,
      let m : o.input.kind.Meas Value := hk ▸ p.value
      let charged : BudgetSlot (R × List o.ChildMap) := ⟨slot.generation+1,true,(next,m.map::slot.budget.2)⟩
      rt.atState charged s → Entropy.openSource s = .ok h v →
      Std.Mutex.new initial v = .mk cell t → rt.atState charged t) :
    let m : o.input.kind.Meas Value := hk ▸ p.value
    ∃ cell u,
      (o.bindState x hx prepare charge state).submit p w =
        .ok (.queryable (child cell)) u ∧
      rt.atState ⟨slot.generation+1,false,(next,m.map::slot.budget.2)⟩ u ∧
      (allocates.mutex cell).atState initial u ∧
      DistinctLiveHandles (names ++ [some (allocates.name cell)]) ∧
      resolveLogicalHandle (names ++ [some (allocates.name cell)]) (allocates.name cell) = some names.length := by
  let m : o.input.kind.Meas Value := hk ▸ p.value
  obtain ⟨s,_,hs,finish⟩ := o.serial_admit x hx prepare charge state rt p hk compatible
    slot idle c next prepared admitted w entry
  obtain ⟨h,v,opened⟩ := opens s
  have released := initRelease s v h opened
  cases allocated : Std.Mutex.new initial v with
  | mk cell t =>
    rw [allocated] at released
    change runRelease (m.eval x) s = .ok (.queryable (child cell)) t at released
    have frame := parentFrame s v t h cell hs opened allocated
    have hframe : rt.atState ⟨slot.generation+1,true,(next,m.map::slot.budget.2)⟩
        (resultWorld (runRelease (m.eval x) s)) := by rw [released]; exact frame
    obtain ⟨u,call,done,hfinish⟩ := finish hframe
    change (o.bindState x hx prepare charge state).submit p w = submissionResult (runRelease (m.eval x) s) u at call
    change mutexTransition state (fun b => (finishBudgetSlot b (slot.generation+1),()))
      (resultWorld (runRelease (m.eval x) s)) = .mk () u at hfinish
    rw [released] at call hfinish
    have childLive := childFrame v t cell allocated _ (allocates.initialized v t cell allocated) hfinish
    have fresh := allocates.fresh v t cell allocated
    exact ⟨cell,u,call,done,childLive,
      distinctLiveHandles_append names distinct _ fresh,resolveLogicalHandle_append names distinct _ fresh⟩

/-- Start a checked filter on the parent's stored input. The returned
    child occupies a fresh logical index and both cells are live at the
    same call boundary. No private draw is made by initialization. -/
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
    (prepared : prepare (hk ▸ (packOdometerFilter o d initial childCharge privacy).value : o.input.kind.Meas Value).map = .ok c)
    (admitted : charge slot.budget.1 c = some next)
    (w : Void IO.RealWorld) (entry : rt.atState slot w)
    (names : List (Option H)) (distinct : DistinctLiveHandles names)
    (allocates : ChildAllocation _ H names (BudgetSlot.initial (initial,([] : List o.ChildMap))))
    (childFrame : ∀ v t cell, Std.Mutex.new (BudgetSlot.initial (initial,([] : List o.ChildMap))) v = .mk cell t →
      (allocates.mutex cell).frames state)
    (opens : ∀ s : Void IO.RealWorld, ∃ h v, Entropy.openSource s = .ok h v)
    (parentFrame : ∀ (s v t : Void IO.RealWorld) (h : IO.FS.Handle) cell,
      let m : o.input.kind.Meas Value := hk ▸ (packOdometerFilter o d initial childCharge privacy).value
      let charged : BudgetSlot (R × List o.ChildMap) := ⟨slot.generation+1,true,(next,m.map::slot.budget.2)⟩
      rt.atState charged s → Entropy.openSource s = .ok h v →
      Std.Mutex.new (BudgetSlot.initial (initial,([] : List o.ChildMap))) v = .mk cell t →
      rt.atState charged t) :
    let p := packOdometerFilter o d initial childCharge privacy
    let m : o.input.kind.Meas Value := hk ▸ p.value
    ∃ cell u,
      (o.bindState x hx prepare charge state).submit p w =
        .ok (.queryable (o.bindFilterState d x hx childCharge cell)) u ∧
      rt.atState ⟨slot.generation+1,false,(next,m.map::slot.budget.2)⟩ u ∧
      (allocates.mutex cell).atState (BudgetSlot.initial (initial,[])) u ∧
      DistinctLiveHandles (names ++ [some (allocates.name cell)]) ∧
      resolveLogicalHandle (names ++ [some (allocates.name cell)]) (allocates.name cell) = some names.length := by
  refine o.serial_start_child x hx prepare charge state rt _ hk compatible
    _ (o.bindFilterState d x hx childCharge) ?_ slot idle c next prepared admitted w entry
    names distinct allocates childFrame opens parentFrame
  intro s v h opened
  obtain ⟨_,hr⟩ := packOdometerFilter_runRelease o d initial childCharge privacy x hx s v h opened
  exact hr

/-- The same spawn proof applies to a fixed-budget child, whose new
    cell has no report ledger. The parent still records the submitted
    measurement's actual public map. -/
theorem PackedOdometer.serial_start_fixed {H : Type} [DecidableEq H] (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (rt : SerialMutex state)
    (d : Metric.Distance o.input.kind.M) (initial : B) (childCharge : B → PrivacyGuarantee → Option B)
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee)
    (hk : (packBudgetComposition o.input d initial childCharge privacy).input = o.input.kind)
    (compatible : let m : o.input.kind.Meas Value := hk ▸ (packBudgetComposition o.input d initial childCharge privacy).value
      o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ())
    (slot : BudgetSlot (R × List o.ChildMap)) (idle : slot.busy = false)
    (c : C) (next : R)
    (prepared : prepare (hk ▸ (packBudgetComposition o.input d initial childCharge privacy).value : o.input.kind.Meas Value).map = .ok c)
    (admitted : charge slot.budget.1 c = some next)
    (w : Void IO.RealWorld) (entry : rt.atState slot w)
    (names : List (Option H)) (distinct : DistinctLiveHandles names)
    (allocates : ChildAllocation _ H names (BudgetSlot.initial initial))
    (childFrame : ∀ v t cell, Std.Mutex.new (BudgetSlot.initial initial) v = .mk cell t →
      (allocates.mutex cell).frames state)
    (opens : ∀ s : Void IO.RealWorld, ∃ h v, Entropy.openSource s = .ok h v)
    (parentFrame : ∀ (s v t : Void IO.RealWorld) (h : IO.FS.Handle) cell,
      let m : o.input.kind.Meas Value := hk ▸ (packBudgetComposition o.input d initial childCharge privacy).value
      let charged : BudgetSlot (R × List o.ChildMap) := ⟨slot.generation+1,true,(next,m.map::slot.budget.2)⟩
      rt.atState charged s → Entropy.openSource s = .ok h v →
      Std.Mutex.new (BudgetSlot.initial initial) v = .mk cell t → rt.atState charged t) :
    let p := packBudgetComposition o.input d initial childCharge privacy
    let m : o.input.kind.Meas Value := hk ▸ p.value
    ∃ cell u,
      (o.bindState x hx prepare charge state).submit p w =
        .ok (.queryable (bindBudgetState o.input d childCharge x hx cell)) u ∧
      rt.atState ⟨slot.generation+1,false,(next,m.map::slot.budget.2)⟩ u ∧
      (allocates.mutex cell).atState (BudgetSlot.initial initial) u ∧
      DistinctLiveHandles (names ++ [some (allocates.name cell)]) ∧
      resolveLogicalHandle (names ++ [some (allocates.name cell)]) (allocates.name cell) = some names.length := by
  refine o.serial_start_child x hx prepare charge state rt _ hk compatible
    _ (bindBudgetState o.input d childCharge x hx) ?_ slot idle c next prepared admitted w entry
    names distinct allocates childFrame opens parentFrame
  intro s v h opened
  obtain ⟨_,hr⟩ := packBudgetComposition_runRelease o.input d initial childCharge privacy x hx s v h opened
  exact hr

/-- With the live registry aligned at this index, looking up the native
    name reaches the child's actual FFI submit on the captured cell.
    Restricting reports does not change that submit kernel. The native
    holder of the registry must supply the alignment, not infer it from
    pointer inequality or a successful budget check. -/
theorem PackedOdometer.resolve_boundFilter {H : Type} [DecidableEq H] (o : PackedOdometer)
    (names : List (Option H)) (distinct : DistinctLiveHandles names)
    (children : List PackedQueryable) (name : H) (k : Nat) (named : names[k]? = some (some name))
    (d : Metric.Distance o.input.kind.M) (x : Domain.Carrier o.input.kind.D)
    (hx : Domain.member o.input.domain x) (charge : R → PrivacyGuarantee → Option R)
    (cell : Std.Mutex (BudgetSlot (R × List o.ChildMap)))
    (bound : children[k]? = some (o.bindFilterState d x hx charge cell)) (request : PackedMeasurement) :
    ((resolveLogicalHandle names name).bind (fun i => children[i]?)).map
      (fun q => ffiQueryableEval (.queryable q) request) =
        some (EIO.adapt Error.code ((o.bindState x hx (· d) charge cell).submit request)) := by
  rw [resolveLogicalHandle_route names distinct name k named children,bound]
  simp only [Option.map_some,ffiQueryableEval_bound,o.bindFilterState_submit]

end OpenDP.Dynamic
