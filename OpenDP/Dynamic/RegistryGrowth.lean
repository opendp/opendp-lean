module

public import OpenDP.Dynamic.LiveRegistry
import all OpenDP.Dynamic.Definitions
import all Init.System.IO

@[expose] public section

open MeasureTheory

namespace OpenDP.Dynamic

set_option warningAsError true

local instance registryDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance registryMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance registrySpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

variable {I H : Type} {Slot S : I → Type}

/-- A proof-side binding for a live allocation. The queryable is the actual
    returned closure, not a second implementation of the child. -/
structure LiveBinding (H S : Type) where
  name : H
  queryable : PackedQueryable
  cell : Std.Mutex S
  mutex : SerialMutex cell

/-- The slots retain their types and indices after losing the last native
    reference. An unbound entry has no heap observation and cannot route. -/
structure LiveEntry (H S : Type) where
  slot : S
  binding : Option (LiveBinding H S)

abbrev LiveRegistry (H : Type) (Slot : I → Type) := List ((i : I) × LiveEntry H (Slot i))

def LiveRegistry.names (cs : LiveRegistry H Slot) : List (Option H) :=
  cs.map fun e => e.2.binding.map LiveBinding.name

def LiveRegistry.atWorld (cs : LiveRegistry H Slot) (w : Void IO.RealWorld) : Prop :=
  ∀ e ∈ cs, ∀ b, e.2.binding = some b → b.mutex.atState e.2.slot w

/-- The logical protocol state retains no physical identity. -/
def LiveRegistry.project (cs : LiveRegistry H Slot) (f : ∀ i, Slot i → S i) : List ((i : I) × S i) :=
  cs.map fun e => ⟨e.1,f e.1 e.2.slot⟩

theorem LiveRegistry.atWorld_append (cs : LiveRegistry H Slot) (i : I) (s : Slot i)
    (b : LiveBinding H (Slot i)) (w : Void IO.RealWorld) (prior : cs.atWorld w)
    (child : b.mutex.atState s w) : LiveRegistry.atWorld (cs ++ [Sigma.mk i ⟨s,some b⟩]) w := by
  intro e he binding hb
  rcases List.mem_append.mp he with old | new
  · exact prior e old binding hb
  · obtain rfl := List.mem_singleton.mp new
    cases hb
    exact child

/-- Route through the entry whose name is actually live. The input name
    belongs to a retained native reference, not an arbitrary stale address. -/
theorem LiveRegistry.route [DecidableEq H] (cs : LiveRegistry H Slot)
    (valid : DistinctLiveHandles cs.names) (name : H) (k : Nat)
    (i : I) (s : Slot i) (b : LiveBinding H (Slot i))
    (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩) (hn : b.name = name) (request : PackedMeasurement) :
    ((resolveLogicalHandle cs.names name).bind (fun j => cs[j]?.bind fun e => e.2.binding.map
      (fun live => ffiQueryableEval (.queryable live.queryable) request))) =
        some (ffiQueryableEval (.queryable b.queryable) request) := by
  have hit : cs.names[k]? = some (some name) := by
    simp [LiveRegistry.names, List.getElem?_map, entry, hn]
  rw [(resolveLogicalHandle_eq _ valid name k).2 hit]
  simp [entry]

/-- Forget a last reference in the proof registry, without recycling its
    logical number or refunding the root's charge. This is not a proof that
    a physical reference has been freed. -/
def LiveRegistry.forget (cs : LiveRegistry H Slot) (k : Nat) : LiveRegistry H Slot :=
  match cs[k]? with
  | none => cs
  | some e => cs.set k ⟨e.1,⟨e.2.slot,none⟩⟩

theorem LiveRegistry.forget_atWorld (cs : LiveRegistry H Slot) (k : Nat) (w : Void IO.RealWorld)
    (prior : cs.atWorld w) : (cs.forget k).atWorld w := by
  unfold LiveRegistry.forget
  split
  · exact prior
  · intro out mem b hb
    rcases List.mem_or_eq_of_mem_set mem with old | he
    · exact prior out old b hb
    · subst out
      cases hb

theorem LiveRegistry.forget_names (cs : LiveRegistry H Slot) (k : Nat) :
    (cs.forget k).names = cs.names.set k none := by
  unfold LiveRegistry.forget
  split
  · rename_i h
    symm
    apply List.set_eq_of_length_le
    simpa [LiveRegistry.names] using (List.getElem?_eq_none_iff.mp h)
  · simp [LiveRegistry.names, List.map_set]

theorem LiveRegistry.forget_project (cs : LiveRegistry H Slot) (k : Nat) (f : ∀ i, Slot i → S i) :
    (cs.forget k).project f = cs.project f := by
  unfold LiveRegistry.project LiveRegistry.forget
  split
  · rfl
  · rename_i e he
    rw [List.map_set]
    have hk : k < cs.length := List.getElem?_eq_some_iff.mp he |>.1
    have hm : k < (cs.map fun e => Sigma.mk e.1 (f e.1 e.2.slot)).length := by simpa using hk
    have eq : cs[k] = e := (List.getElem?_eq_some_iff.mp he).2
    have same := List.set_getElem_self hm
    rw [List.getElem_map] at same
    exact (congrArg (fun a => (cs.map _).set k a)
      (congrArg (fun z => Sigma.mk z.1 (f z.1 z.2.slot)) eq)).symm.trans same

/-- Dropping a binding invalidates its name in this registry, without
    changing any other live name or its index. A later allocation may use
    the same native name, but cannot reuse the old logical index. -/
theorem LiveRegistry.forget_resolve [DecidableEq H] (cs : LiveRegistry H Slot)
    (valid : DistinctLiveHandles cs.names) (k j : Nat) (name : H)
    (hit : resolveLogicalHandle cs.names name = some j) :
    resolveLogicalHandle (cs.forget k).names name = if k = j then none else some j := by
  rw [cs.forget_names]
  have named := (resolveLogicalHandle_eq _ valid name j).1 hit
  split
  · rename_i eq
    subst j
    cases found : resolveLogicalHandle (cs.names.set k none) name with
    | none => rfl
    | some n =>
      have hn := (resolveLogicalHandle_eq _ (distinctLiveHandles_drop _ valid k) name n).1 found
      by_cases eq : k = n
      · subst n
        simp [List.getElem?_set_self',named,Function.const] at hn
      · rw [List.getElem?_set_ne eq] at hn
        exact (eq (valid _ _ name named hn)).elim
  · exact resolveLogicalHandle_drop_other _ valid name j k named ‹k ≠ j›

/-- A routed operation changes only the selected slot. Removing its
    binding from the frame lets the remaining observations stay fixed. -/
theorem LiveRegistry.set_atWorld (cs : LiveRegistry H Slot) (k : Nat)
    (i : I) (s t : Slot i) (b : LiveBinding H (Slot i))
    (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩) (w : Void IO.RealWorld) :
    LiveRegistry.atWorld (cs.set k (Sigma.mk i ⟨t,some b⟩)) w ↔
      b.mutex.atState t w ∧ (cs.forget k).atWorld w := by
  have hk : k < cs.length := (List.getElem?_eq_some_iff.mp entry).1
  let changed : (i : I) × LiveEntry H (Slot i) := ⟨i,⟨t,some b⟩⟩
  let cleared : (i : I) × LiveEntry H (Slot i) := ⟨i,⟨s,none⟩⟩
  have forget : cs.forget k = cs.set k cleared := by simp [LiveRegistry.forget,entry,cleared]
  have move (a d e : (i : I) × LiveEntry H (Slot i)) (he : e ≠ a) (mem : e ∈ cs.set k a) :
      e ∈ cs.set k d := by
    obtain ⟨j,hj⟩ := List.getElem?_of_mem mem
    by_cases eq : k = j
    · subst j
      rw [List.getElem?_set_self',entry] at hj
      exact (he (by simpa [Function.const] using hj.symm)).elim
    · apply List.mem_of_getElem? (i := j)
      rw [List.getElem?_set_ne eq] at hj ⊢
      exact hj
  change LiveRegistry.atWorld (cs.set k changed) w ↔ _
  rw [forget]
  constructor
  · intro live
    refine ⟨live changed (List.mem_set hk _) b rfl,?_⟩
    intro e mem binding hb
    exact live e (move cleared changed e (by rintro rfl; cases hb) mem) binding hb
  · rintro ⟨localCell,framed⟩ e mem binding hb
    by_cases he : e = changed
    · subst e
      cases hb
      exact localCell
    · exact framed e (move changed cleared e he mem) binding hb

/-- Lift the selected child's actual joint submission law to the growing
    registry. The observer sees the updated slot and requires all other
    bindings to survive in the same return world. The projection uses
    the same list update as `concurrentStep`. -/
theorem LiveRegistry.routed_step (cs : LiveRegistry H Slot) (k : Nat)
    (i : I) (s : Slot i) (b : LiveBinding H (Slot i))
    (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩) (p : PackedMeasurement)
    (project : ∀ j, Slot j → S j) (before : Entropy.Stream → Void IO.RealWorld)
    (ambient : Void IO.RealWorld → Prop)
    (frame : ∀ᵐ ω ∂Entropy.iid, ∀ a u, b.queryable.submit p (before ω) = submissionResponse a u →
      (cs.forget k).atWorld u ∧ ambient u) :
    (observedSubmissionStepLaw (fun t u => LiveRegistry.atWorld (cs.set k (Sigma.mk i ⟨t,some b⟩)) u ∧ ambient u)
      (b.queryable.submit p) before).push
        (fun (t,a) => (LiveRegistry.project (cs.set k (Sigma.mk i ⟨t,some b⟩)) project,a)) =
    (submissionStepLaw b.mutex (b.queryable.submit p) before).push
      (fun (t,a) => ((cs.project project).set k ⟨i,project i t⟩,a)) := by
  have observed : observedSubmissionStepLaw
      (fun t u => LiveRegistry.atWorld (cs.set k (Sigma.mk i ⟨t,some b⟩)) u ∧ ambient u)
      (b.queryable.submit p) before = submissionStepLaw b.mutex (b.queryable.submit p) before := by
    funext z
    obtain ⟨t,a⟩ := z
    apply measure_congr
    filter_upwards [frame] with ω hf
    constructor
    · rintro ⟨u,live,he⟩
      exact ⟨u,((cs.set_atWorld k i s t b entry u).mp live.1).1,he⟩
    · rintro ⟨u,localCell,he⟩
      obtain ⟨untouched,root⟩ := hf a u he
      exact ⟨u,⟨(cs.set_atWorld k i s t b entry u).mpr ⟨localCell,untouched⟩,root⟩,he⟩
  rw [observed]
  simp only [LiveRegistry.project,List.map_set]

/-- A proved child kernel transfers through a live route to the existing
    concurrent protocol. An answered child denial is still a reply from
    that child (`some (.inr _)`), not a missing-route denial. The ambient
    observation can track the root or any ancestor cells at their old slots. -/
theorem LiveRegistry.routed_protocol_step {X Q A R : Type} (cs : LiveRegistry H Slot) (k : Nat)
    (i : I) (s : Slot i) (b : LiveBinding H (Slot i))
    (entry : cs[k]? = some ⟨i,⟨s,some b⟩⟩) (p : PackedMeasurement)
    (child : I → Protocol X Q A) (x : X) (q : Q) (project : ∀ j, Slot j → (child j).State)
    (answer : Option Value → A) (before : Entropy.Stream → Void IO.RealWorld)
    (charge : R → I → Option R) (initial r : R) (ambient : Void IO.RealWorld → Prop)
    (frame : ∀ᵐ ω ∂Entropy.iid, ∀ a u, b.queryable.submit p (before ω) = submissionResponse a u →
      (cs.forget k).atWorld u ∧ ambient u)
    (localLaw : (submissionStepLaw b.mutex (b.queryable.submit p) before).push (fun (t,a) => (project i t,answer a)) =
      (child i).step x (project i s) q) :
    (observedSubmissionStepLaw (fun t u => LiveRegistry.atWorld (cs.set k (Sigma.mk i ⟨t,some b⟩)) u ∧ ambient u)
      (b.queryable.submit p) before).push
        (fun (t,a) => ((r,LiveRegistry.project (cs.set k (Sigma.mk i ⟨t,some b⟩)) project),some (.inr (answer a)))) =
    (concurrentProtocol child charge initial).step x (r,cs.project project) (.inr (k,q)) := by
  have hit : (cs.project project)[k]? = some ⟨i,project i s⟩ := by
    simp [LiveRegistry.project,List.getElem?_map,entry]
  let f : (List ((j : I) × (child j).State) × Option Value) → ConcurrentState child R × ConcurrentAnswer A :=
    fun (ts,a) => ((r,ts),some (.inr (answer a)))
  let g : (child i).State × A → ConcurrentState child R × ConcurrentAnswer A :=
    fun (t,a) => ((r,(cs.project project).set k ⟨i,t⟩),some (.inr a))
  simp only [concurrentProtocol,concurrentStep,hit]
  change _ = ((child i).step x (project i s) q).push g
  rw [← localLaw,Law.push_comp]
  have framed := congrArg (fun law => Law.push law f) (cs.routed_step k i s b entry p project before ambient frame)
  rw [Law.push_comp,Law.push_comp] at framed
  exact framed

/-- Checked native start request with its actual initialization equation.
    Entropy opening is required by the driver; this constructor draws no
    bytes. The equation is proved by each supported packed constructor. -/
structure SerialChildRequest (o : PackedOdometer) (S : Type) where
  packed : PackedMeasurement
  key : packed.input = o.input.kind
  compatible : let m : o.input.kind.Meas Value := key ▸ packed.value
    o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ()
  initial : S
  bind : (x : ValidInput o.input.domain) → Std.Mutex S → PackedQueryable
  eval_allocated : ∀ (x : ValidInput o.input.domain) (h : IO.FS.Handle)
    (c : Compact.Cursor) (w : Void IO.RealWorld),
    (key ▸ packed.value : o.input.kind.Meas Value).eval x.val h c w =
      match Std.Mutex.new initial w with | .mk cell t => .ok (.queryable (bind x cell),c) t

/-- A standalone start opens its own session; a roster can instead use
    `eval_allocated` at the cursor left by the preceding occurrence. -/
theorem SerialChildRequest.run {o : PackedOdometer} {S : Type} (q : SerialChildRequest o S)
    (x : ValidInput o.input.domain) (s v : Void IO.RealWorld) (h : IO.FS.Handle)
    (opened : Entropy.openSource s = .ok h v) :
    runRelease ((q.key ▸ q.packed.value : o.input.kind.Meas Value).eval x.val) s =
      match Std.Mutex.new q.initial v with | .mk cell t => .ok (.queryable (q.bind x cell)) t := by
  rw [runRelease_open _ _ _ _ opened,q.eval_allocated]

def SerialChildRequest.publicMap {o : PackedOdometer} {T : Type} (q : SerialChildRequest o T) : o.ChildMap :=
  (q.key ▸ q.packed.value : o.input.kind.Meas Value).map

/-- Package the existing checked filter initializer; it is not a certified
    one-shot release. The returned filter keeps the supplied checked input. -/
def SerialChildRequest.filter (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee)
    (key : (packOdometerFilter o d initial charge privacy).input = o.input.kind)
    (compatible : let m : o.input.kind.Meas Value := key ▸ (packOdometerFilter o d initial charge privacy).value
      o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ()) :
    SerialChildRequest o (BudgetSlot (R × List o.ChildMap)) where
  packed := packOdometerFilter o d initial charge privacy
  key := key
  compatible := compatible
  initial := BudgetSlot.initial (initial,[])
  bind x := o.bindFilterState d x.val x.property charge
  eval_allocated x h c w := by
    obtain ⟨_,hr⟩ := packOdometerFilter_eval_allocated o d initial charge privacy x.val x.property h c w
    exact hr

/-- Fixed-budget children use the same registration boundary, but the
    captured allocation does not contain a ledger. -/
def SerialChildRequest.fixed (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee)
    (key : (packBudgetComposition o.input d initial charge privacy).input = o.input.kind)
    (compatible : let m : o.input.kind.Meas Value := key ▸ (packBudgetComposition o.input d initial charge privacy).value
      o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ()) :
    SerialChildRequest o (BudgetSlot R) where
  packed := packBudgetComposition o.input d initial charge privacy
  key := key
  compatible := compatible
  initial := BudgetSlot.initial initial
  bind x := bindBudgetState o.input d charge x.val x.property
  eval_allocated x h c w := by
    obtain ⟨_,hr⟩ := packBudgetComposition_eval_allocated o.input d initial charge privacy x.val x.property h c w
    exact hr

/-- The observation changes neither the typed start nor its installed handle. -/
@[no_expose] def SerialChildRequest.withFilterObservation {o : PackedOdometer} {S : Type}
    (q : SerialChildRequest o S) (sound : FilterSerialObservation q.packed.input q.packed.value) :
    SerialChildRequest o S :=
  { q with
    packed := q.packed.withFilterObservation sound
    key := by unfold PackedMeasurement.withFilterObservation; exact q.key
    compatible := by unfold PackedMeasurement.withFilterObservation; exact q.compatible
    eval_allocated := by unfold PackedMeasurement.withFilterObservation; exact q.eval_allocated }

/-- The observation changes neither the typed start nor its installed handle. -/
abbrev SerialChildRequest.withFixedObservation {o : PackedOdometer} {S : Type}
    (q : SerialChildRequest o S) (sound : FixedSerialObservation q.packed.input q.packed.value) :
    SerialChildRequest o S :=
  { q with
    packed := q.packed.withFixedObservation sound
    key := by unfold PackedMeasurement.withFixedObservation; exact q.key
    compatible := by unfold PackedMeasurement.withFixedObservation; exact q.compatible
    eval_allocated := by unfold PackedMeasurement.withFixedObservation; exact q.eval_allocated }

@[simp] theorem SerialChildRequest.withFixedObservation_map {o : PackedOdometer} {S : Type}
    (q : SerialChildRequest o S) (sound : FixedSerialObservation q.packed.input q.packed.value) :
    (q.withFixedObservation sound).publicMap = q.publicMap := by
  unfold SerialChildRequest.publicMap SerialChildRequest.withFixedObservation PackedMeasurement.withFixedObservation
  rfl

@[simp] theorem SerialChildRequest.withFixedObservation_inputSpace {o : PackedOdometer} {S : Type}
    (q : SerialChildRequest o S) (sound : FixedSerialObservation q.packed.input q.packed.value) :
    (q.withFixedObservation sound).packed.inputSpace = q.packed.inputSpace := by
  unfold SerialChildRequest.withFixedObservation PackedMeasurement.inputSpace PackedMeasurement.withFixedObservation
  rfl

/-- Frame the old registry through each actual primitive of an admitted
    start. The allocation contract separately frames the new cell through
    the parent's finalizer. No freshness is inferred from distinct names. -/
structure RegistryStartFrame {S T : Type} (parent : Std.Mutex T) (initial : S)
    (ambient : Void IO.RealWorld → Prop) where
  read : snapshotFrame parent ambient
  write : transitionFrame parent ambient
  allocate : ∀ w v u h cell, ambient w → Entropy.openSource w = .ok h v →
    Std.Mutex.new initial v = .mk cell u → ambient u

/-- A successful exported start grows a simultaneous live registry. The
    exact child closure is inserted at the logical append index; the full
    old registry, parent ledger and newly initialized cell coexist after
    the parent's finalizer. -/
theorem PackedOdometer.ffi_start_registered {I H : Type} [DecidableEq H] {Slot : I → Type}
    (o : PackedOdometer) (x : ValidInput o.input.domain)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (parent : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (rt : SerialMutex parent)
    (slot : BudgetSlot (R × List o.ChildMap)) (idle : slot.busy = false)
    (cs : LiveRegistry H Slot) (valid : DistinctLiveHandles cs.names)
    (i : I) (q : SerialChildRequest o (Slot i)) (c : C) (next : R)
    (prepared : prepare q.publicMap = .ok c) (admitted : charge slot.budget.1 c = some next)
    (w : Void IO.RealWorld) (entry : rt.atState slot w) (live : cs.atWorld w)
    (alloc : ChildAllocation (Slot i) H cs.names q.initial)
    (frame : RegistryStartFrame parent q.initial cs.atWorld)
    (childFrame : ∀ v t cell, Std.Mutex.new q.initial v = .mk cell t → (alloc.mutex cell).frames parent)
    (opens : ∀ s : Void IO.RealWorld, ∃ h v, Entropy.openSource s = .ok h v)
    (parentFrame : ∀ s v t h cell,
      let charged : BudgetSlot (R × List o.ChildMap) := ⟨slot.generation+1,true,(next,q.publicMap::slot.budget.2)⟩
      rt.atState charged s → Entropy.openSource s = .ok h v →
      Std.Mutex.new q.initial v = .mk cell t → rt.atState charged t) :
    ∃ cell u,
      let b : LiveBinding H (Slot i) := ⟨alloc.name cell,q.bind x cell,cell,alloc.mutex cell⟩
      let grown := cs ++ [⟨i,⟨q.initial,some b⟩⟩]
      ffiQueryableEval (.queryable (o.bindState x.val x.property prepare charge parent)) q.packed w =
        .ok (.queryable b.queryable) u ∧
      rt.atState ⟨slot.generation+1,false,(next,q.publicMap::slot.budget.2)⟩ u ∧ grown.atWorld u ∧
      DistinctLiveHandles grown.names ∧ resolveLogicalHandle grown.names b.name = some cs.length := by
  let framed := rt.withFrame cs.atWorld frame.read frame.write
  obtain ⟨cell,u,call,done,started,unique,named⟩ := o.serial_start_child x.val x.property prepare charge parent
    framed q.packed q.key q.compatible q.initial (q.bind x) (q.run x) slot idle c next prepared admitted w
    ⟨entry,live⟩ cs.names valid alloc childFrame opens (by
      dsimp only
      intro s v t h cell hs ho ha
      exact ⟨parentFrame s v t h cell hs.1 ho ha,frame.allocate s v t h cell hs.2 ho ha⟩)
  refine ⟨cell,u,?_,done.1,cs.atWorld_append i q.initial _ u done.2 started,?_,?_⟩
  · rw [ffiQueryableEval_bound]
    unfold EIO.adapt
    rw [call]
  · simpa [LiveRegistry.names] using unique
  · simpa [LiveRegistry.names] using named

/-- Denial of a checked start does not open an entropy source, append a
    child, charge the parent, or modify another live slot. -/
theorem PackedOdometer.ffi_deny_registered {I H : Type} {Slot : I → Type}
    (o : PackedOdometer) (x : ValidInput o.input.domain)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (parent : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (rt : SerialMutex parent)
    (slot : BudgetSlot (R × List o.ChildMap)) (idle : slot.busy = false)
    (cs : LiveRegistry H Slot) (i : I) (q : SerialChildRequest o (Slot i)) (c : C)
    (prepared : prepare q.publicMap = .ok c) (denied : charge slot.budget.1 c = none)
    (w : Void IO.RealWorld) (entry : rt.atState slot w) (live : cs.atWorld w)
    (read : snapshotFrame parent cs.atWorld) (write : transitionFrame parent cs.atWorld) :
    ∃ u, ffiQueryableEval (.queryable (o.bindState x.val x.property prepare charge parent)) q.packed w =
      .error Error.failedFunction.code u ∧ rt.atState slot u ∧ cs.atWorld u := by
  obtain ⟨u,he,hu,hcs⟩ := o.serial_deny x.val x.property prepare charge parent
    (rt.withFrame cs.atWorld read write) q.packed q.key q.compatible slot idle c prepared denied w ⟨entry,live⟩
  refine ⟨u,?_,hu,hcs⟩
  rw [ffiQueryableEval_bound]
  unfold EIO.adapt
  rw [he]

/-- Compare the actual exported start with the existing dispatcher's joint
    kernel. `cost` is public and the child's verified initializer must be
    a point mass at the projection of the initialized native slot. The
    observation is the logical index, never a distribution over pointers. -/
theorem PackedOdometer.ffi_start_step {I H Q A : Type} [DecidableEq H] {Slot : I → Type}
    (o : PackedOdometer) (x : ValidInput o.input.domain)
    (child : I → Protocol (ValidInput o.input.domain) Q A)
    (project : ∀ i, Slot i → (child i).State)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (cost : I → C) (initial : R)
    (parent : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (rt : SerialMutex parent)
    (slot : BudgetSlot (R × List o.ChildMap)) (idle : slot.busy = false)
    (cs : LiveRegistry H Slot) (valid : DistinctLiveHandles cs.names)
    (i : I) (q : SerialChildRequest o (Slot i))
    (prepared : prepare q.publicMap = .ok (cost i))
    (init_eq : (child i).init x = Law.dirac (project i q.initial))
    (w : Void IO.RealWorld) (entry : rt.atState slot w) (live : cs.atWorld w)
    (alloc : ChildAllocation (Slot i) H cs.names q.initial)
    (frame : RegistryStartFrame parent q.initial cs.atWorld)
    (childFrame : ∀ v t cell, Std.Mutex.new q.initial v = .mk cell t → (alloc.mutex cell).frames parent)
    (opens : ∀ s : Void IO.RealWorld, ∃ h v, Entropy.openSource s = .ok h v)
    (parentFrame : ∀ next s v t h cell,
      charge slot.budget.1 (cost i) = some next →
      let charged : BudgetSlot (R × List o.ChildMap) := ⟨slot.generation+1,true,(next,q.publicMap::slot.budget.2)⟩
      rt.atState charged s → Entropy.openSource s = .ok h v →
      Std.Mutex.new q.initial v = .mk cell t → rt.atState charged t) :
    let p := concurrentProtocol child (fun r j => charge r (cost j)) initial
    let call := ffiQueryableEval (.queryable (o.bindState x.val x.property prepare charge parent)) q.packed
    let prior : p.State := (slot.budget.1,cs.project project)
    match charge slot.budget.1 (cost i) with
    | none => ∃ u, call w = .error Error.failedFunction.code u ∧ rt.atState slot u ∧ cs.atWorld u ∧
        p.step x prior (.inl i) = Law.dirac (prior,none)
    | some next => ∃ cell u,
        let b : LiveBinding H (Slot i) := ⟨alloc.name cell,q.bind x cell,cell,alloc.mutex cell⟩
        let grown := cs ++ [⟨i,⟨q.initial,some b⟩⟩]
        call w = .ok (.queryable b.queryable) u ∧
        rt.atState ⟨slot.generation+1,false,(next,q.publicMap::slot.budget.2)⟩ u ∧ grown.atWorld u ∧
        DistinctLiveHandles grown.names ∧ resolveLogicalHandle grown.names b.name = some cs.length ∧
        p.step x prior (.inl i) = Law.dirac ((next,grown.project project),some (.inl cs.length)) := by
  dsimp only
  cases h : charge slot.budget.1 (cost i) with
  | none =>
    obtain ⟨u,call,done,withRegistry⟩ := o.ffi_deny_registered x prepare charge parent rt slot idle
      cs i q (cost i) prepared h w entry live frame.read frame.write
    exact ⟨u,call,done,withRegistry,by simp only [concurrentProtocol,concurrentStep,h]⟩
  | some next =>
    obtain ⟨cell,u,call,done,withRegistry,distinct,named⟩ := o.ffi_start_registered x prepare charge parent rt
      slot idle cs valid i q (cost i) next prepared h w entry live alloc frame childFrame opens (parentFrame next · · · · · h)
    refine ⟨cell,u,call,done,withRegistry,distinct,named,?_⟩
    simp only [concurrentProtocol,concurrentStep,h,init_eq,Law.dirac_push,
      LiveRegistry.project,List.map_append,List.map_cons,List.map_nil,List.length_map]

end OpenDP.Dynamic
