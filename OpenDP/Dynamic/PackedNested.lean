module

public import OpenDP.Dynamic.RegistryModes
import all OpenDP.Dynamic.Core
import all OpenDP.Dynamic.FixedTranscript
import all Init.System.IO

@[expose] public section

open MeasureTheory

namespace OpenDP.Dynamic

set_option warningAsError true

local instance (k : SpaceKey) : Domain k.D := k.domainInst
local instance (k : SpaceKey) : Metric k.M := k.metricInst
local instance (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

theorem eval_rekey {k l : SpaceKey} (key : k = l) (m : k.Meas Value)
    (x : Domain.Carrier l.D) : (key ▸ m : l.Meas Value).eval x = m.eval (key.symm ▸ x) := by
  cases key
  rfl

/-- A checked start can also be invoked directly. The observation is the
    initialized binding at its return world, not a private law on identities. -/
theorem SerialChildRequest.invoke_allocated {o : PackedOdometer} (q : SerialChildRequest o S)
    (x : ValidInput o.input.domain) (v : Value) (decoded : q.packed.inputSpace.readMember v =
      .ok (show Domain.Carrier q.packed.input.D from q.key.symm ▸ x.val))
    (w s u : Void IO.RealWorld) (h : IO.FS.Handle) (opened : Entropy.openSource w = .ok h s)
    (cell : Std.Mutex S) (allocated : Std.Mutex.new q.initial s = .mk cell u) :
    ffiMeasureInvoke q.packed v w = .ok (.queryable (q.bind x cell)) u := by
  apply (ffiMeasureInvoke_ok _ _ _ decoded _ _ _).mpr
  have hr := q.run x w s h opened
  rw [allocated] at hr
  rw [eval_rekey] at hr
  exact hr

/-- Native serial schedule: allocate the capped root, start one fixed child,
    then make one ordinary submission on the root. The child stays live
    across that call and can later spend its own budget.
    `afterStart` and `releaseFrame` connect returned bindings and worlds to the next
    conditional experiment; they do not prescribe any output probabilities. -/
structure NestedFixedSchedule (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (budget : Rat × Rat) (slots : List (Rat × Rat))
    (release : SerialRequest o (· d)) (H : Type) [DecidableEq H]
    (start : SerialChildRequest o (BudgetSlot (List (Rat × Rat)))) where
  root : SerialOdometerRuntime o (· d) (scalarDPFilterCharge budget.2)
  rootEntry : ValidInput o.input.domain → Void IO.RealWorld
  opensRoot : ∀ x, ∃ h s, Entropy.openSource (rootEntry x) = .ok h s
  initRoot : ∀ x h s, Entropy.openSource (rootEntry x) = .ok h s →
    ∃ u, Std.Mutex.new (BudgetSlot.initial ((budget.1,1),([] : List o.ChildMap))) s = .mk (root.cell x) u ∧
      (root.mutex x).atState (BudgetSlot.initial ((budget.1,1),([] : List o.ChildMap))) u
  alloc : ValidInput o.input.domain → ChildAllocation _ H [] start.initial
  childFrame : ∀ x v t cell, Std.Mutex.new start.initial v = .mk cell t → ((alloc x).mutex cell).frames (root.cell x)
  opensStart : ∀ w : Void IO.RealWorld, ∃ h s, Entropy.openSource w = .ok h s
  parentFrame : ∀ x b w s u h cell, (root.mutex x).atState b w → Entropy.openSource w = .ok h s →
    Std.Mutex.new start.initial s = .mk cell u → (root.mutex x).atState b u
  child : Value → FixedBudgetRuntime o d fixedDPCharge
  /-- For a fixed boundary, the conditional experiments use the same
      physical child cell for all covered answers, including across aliases. -/
  afterStart : ∀ x w u cell,
    ffiQueryableEval (.queryable (o.bindFilterState d x.val x.property (scalarDPFilterCharge budget.2) (root.cell x)))
      start.packed w = .ok (.queryable (start.bind x cell)) u →
    (∀ a, (child a).cell x = cell) ∧
    (∀ a, HEq ((child a).mutex x) ((alloc x).mutex cell))
  /-- The serial source can couple to worlds after the deterministic start.
      Over this call neither the child binding nor its remaining slots change. -/
  releaseFrame : ∀ x s cell u, (alloc x).mutex cell |>.atState start.initial u →
    (root.mutex x).atState (serialSlot s) u → ∀ᵐ ω ∂Entropy.iid,
    ((alloc x).mutex cell).atState start.initial (root.before x s release ω) ∧
    ∀ a t, (o.bindFilterState d x.val x.property (scalarDPFilterCharge budget.2) (root.cell x)).submit
      release.packed (root.before x s release ω) = .ok a t →
      ((alloc x).mutex cell).atState start.initial t

theorem checked_rekey (p : PackedMeasurement) (s : PackedSpace) (space : p.inputSpace = s)
    (key : p.input = s.kind)
    (checked : s.kind.checkDescriptors s.domain s.domain s.metric s.metric = .ok ()) :
    let m : s.kind.Meas Value := key ▸ p.value
    s.kind.checkDescriptors m.inputDomain s.domain m.inputMetric s.metric = .ok () := by
  subst s
  exact checked

theorem readMember_rekey (p : PackedMeasurement) (s : PackedSpace) (space : p.inputSpace = s)
    (key : p.input = s.kind) (v : Value) (x : Domain.Carrier s.kind.D)
    (decoded : s.readMember v = .ok x) : p.inputSpace.readMember v =
      .ok (show Domain.Carrier p.input.D from key.symm ▸ x) := by
  subst s
  exact decoded

def scalarDPFilterStart (o : PackedOdometer) (d : Metric.Distance o.input.kind.M) (budget : Rat × Rat)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ()) :
    SerialChildRequest o (BudgetSlot ((Rat × Rat) × List o.ChildMap)) :=
  let cap := approxDPBudgetMap (fun e => o.input.covers e d) budget
  let h := packOdometerFilter_inputSpace o d (budget.1,1) (scalarDPFilterCharge budget.2) cap
  .filter o d (budget.1,1) (scalarDPFilterCharge budget.2) cap (congrArg PackedSpace.kind h)
    (checked_rekey _ _ h _ checked)

theorem scalarDPFilterStart_inputSpace (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (budget : Rat × Rat) (checked) : (scalarDPFilterStart o d budget checked).packed.inputSpace = o.input :=
  packOdometerFilter_inputSpace _ _ _ _ _

def fixedDPStart (o : PackedOdometer) (d : Metric.Distance o.input.kind.M) (slots : List (Rat × Rat))
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ()) :
    SerialChildRequest o (BudgetSlot (List (Rat × Rat))) :=
  let cap := fixedApproxDPMap (fun e => o.input.covers e d) slots
  let h := packBudgetComposition_inputSpace o.input d slots fixedDPCharge cap
  let start := SerialChildRequest.fixed o d slots fixedDPCharge cap (congrArg PackedSpace.kind h)
    (checked_rekey _ _ h _ checked)
  { start with
    packed := packFixedDPStart o.input d slots
    key := by unfold packFixedDPStart; exact start.key
    compatible := by unfold packFixedDPStart; exact start.compatible
    eval_allocated := by unfold packFixedDPStart; exact start.eval_allocated }

theorem fixedDPStart_packed (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (slots : List (Rat × Rat)) (checked)
    (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1) :
    (fixedDPStart o d slots checked).packed = packFixedDP o.input d slots valid :=
  packFixedDPStart_eq o.input d slots valid

theorem fixedDPStart_inputSpace (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (slots : List (Rat × Rat)) (checked) : (fixedDPStart o d slots checked).packed.inputSpace = o.input := by
  unfold fixedDPStart packFixedDPStart
  exact packBudgetComposition_inputSpace _ _ _ _ _

theorem scalarDPFilterStart_map (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (budget : Rat × Rat) (checked) (e : Metric.Distance o.input.kind.M) :
    (scalarDPFilterStart o d budget checked).publicMap e =
      if o.input.covers e d then .ok (.symmetric {approxDP := some ⟨Numerics.roundUp budget.1,budget.2⟩})
      else .error .invalidDistance := by
  calc
    _ = (match approxDPBudgetMap (fun e => o.input.covers e d) budget e with
      | some g => Except.ok g | none => Except.error Error.invalidDistance) :=
      packOdometerFilter_map o d (budget.1,1) (scalarDPFilterCharge budget.2) _
        (congrArg PackedSpace.kind (scalarDPFilterStart_inputSpace o d budget checked)) e
    _ = _ := by by_cases he : o.input.covers e d = true <;> simp [approxDPBudgetMap,he]

theorem fixedDPStart_map_eq (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (slots : List (Rat × Rat)) (checked) (e : Metric.Distance o.input.kind.M) :
    (fixedDPStart o d slots checked).publicMap e =
      match fixedApproxDPMap (fun e => o.input.covers e d) slots e with
      | some g => .ok g
      | none => .error .invalidDistance := by
  let cap := fixedApproxDPMap (fun e => o.input.covers e d) slots
  unfold SerialChildRequest.publicMap fixedDPStart packFixedDPStart
  exact packBudgetComposition_map o.input d slots fixedDPCharge cap
    (congrArg PackedSpace.kind (packBudgetComposition_inputSpace o.input d slots fixedDPCharge cap)) e

theorem fixedDPStart_map (o : PackedOdometer) (d : Metric.Distance o.input.kind.M)
    (slots : List (Rat × Rat)) (checked) (e : Metric.Distance o.input.kind.M) :
    (fixedDPStart o d slots checked).publicMap e =
      if o.input.covers e d then
        .ok (.symmetric {approxDP := some ⟨Numerics.roundUp (scalarMixtureTotal slots).1,(scalarMixtureTotal slots).2⟩})
      else .error .invalidDistance := by
  rw [fixedDPStart_map_eq]
  by_cases he : o.input.covers e d = true <;> simp [fixedApproxDPMap,approxDPBudgetMap,he]

namespace NestedFixedSchedule

variable {o : PackedOdometer} {d : Metric.Distance o.input.kind.M} {budget slots release H}
  [DecidableEq H] {start : SerialChildRequest o (BudgetSlot (List (Rat × Rat)))}

/-- The ordinary release is observed immediately. The continuation can
    adapt its child analyst to that release, including not querying at all. -/
noncomputable def view (run : NestedFixedSchedule o d budget slots release H start)
    (remaining : Rat × Rat) (x : ValidInput o.input.domain)
    (analyst : Value → Analyst (SerialRequest o (· d)) (Option Value)) (n : Nat) :
    Law (Value × History (SerialRequest o (· d)) (Option Value)) :=
  let s : SerialBudgetState o _ := (1,remaining,[start.publicMap])
  let handle := o.bindFilterState d x.val x.property (scalarDPFilterCharge budget.2) (run.root.cell x)
  (submissionLaw handle release.packed (run.root.before x s release)).bind fun a =>
    ((run.child a).protocol slots |>.view x (analyst a) n).push (a, ·)

/-- Identify the first two actual handles and the final parent slot.
    There is no second charge when the fixed child is called. -/
theorem boundaries (run : NestedFixedSchedule o d budget slots release H start)
    (rootStart : SerialChildRequest o (BudgetSlot ((Rat × Rat) × List o.ChildMap)))
    (rootInit : rootStart.initial = BudgetSlot.initial ((budget.1,1),[]))
    (rootBind : ∀ x cell, rootStart.bind x cell =
      o.bindFilterState d x.val x.property (scalarDPFilterCharge budget.2) cell)
    (childInit : start.initial = BudgetSlot.initial slots)
    (childBind : ∀ x cell, start.bind x cell = bindBudgetState o.input d fixedDPCharge x.val x.property cell)
    (x : ValidInput o.input.domain) (v : Value) (decoded : rootStart.packed.inputSpace.readMember v =
      .ok (show Domain.Carrier rootStart.packed.input.D from rootStart.key.symm ▸ x.val))
    (g : PrivacyGuarantee) (r t : Rat × Rat) (prepared : start.publicMap d = .ok g)
    (admitStart : scalarDPFilterCharge budget.2 (budget.1,1) g = some r)
    (admitRelease : scalarDPFilterCharge budget.2 r release.cost = some t) :
    let parent := o.bindFilterState d x.val x.property (scalarDPFilterCharge budget.2) (run.root.cell x)
    let s : SerialBudgetState o _ := (1,r,[start.publicMap])
    ∃ w u cell,
      ffiMeasureInvoke rootStart.packed v (run.rootEntry x) = .ok (.queryable parent) w ∧
      ffiQueryableEval (.queryable parent) start.packed w = .ok (.queryable (start.bind x cell)) u ∧
      resolveLogicalHandle [some ((run.alloc x).name cell)] ((run.alloc x).name cell) = some 0 ∧
      (∀ a, (run.child a).handle x = start.bind x cell) ∧
      (∀ᵐ ω ∂Entropy.iid, ∃ a z, parent.submit release.packed (run.root.before x s release ω) = .ok a z ∧
        (run.root.mutex x).atState (serialSlot (2,t,[release.publicMap,start.publicMap])) z ∧
        ((run.child a).mutex x).atState (BudgetSlot.initial slots) z) ∧
      submissionLaw parent release.packed (run.root.before x s release) = (release.sampler x).law := by
  let parent := o.bindFilterState d x.val x.property (scalarDPFilterCharge budget.2) (run.root.cell x)
  let s : SerialBudgetState o _ := (1,r,[start.publicMap])
  obtain ⟨h,v',opened⟩ := run.opensRoot x
  obtain ⟨w,new,entry⟩ := run.initRoot x h v' opened
  have allocated : Std.Mutex.new rootStart.initial v' = .mk (run.root.cell x) w := by
    rw [rootInit]
    exact new
  have invoked := rootStart.invoke_allocated x v decoded _ _ _ h opened _ allocated
  rw [rootBind] at invoked
  obtain ⟨cell,u,call,done,started,_,named⟩ := o.serial_start_child x.val x.property (· d)
    (scalarDPFilterCharge budget.2) (run.root.cell x) (run.root.mutex x) start.packed start.key
    start.compatible start.initial (start.bind x) (start.run x) (BudgetSlot.initial ((budget.1,1),[])) rfl
    g r prepared admitStart w entry [] (by simp [DistinctLiveHandles]) (run.alloc x)
    (run.childFrame x) run.opensStart (run.parentFrame x _)
  have exported : ffiQueryableEval (.queryable parent) start.packed w = .ok (.queryable (start.bind x cell)) u := by
    rw [ffiQueryableEval_bound,o.bindFilterState_submit]
    unfold EIO.adapt
    rw [call]
  have frames : ∀ᵐ ω ∂Entropy.iid,
      ((run.alloc x).mutex cell).atState start.initial (run.root.before x s release ω) ∧
      ∀ a z, parent.submit release.packed (run.root.before x s release ω) = .ok a z →
        ((run.alloc x).mutex cell).atState start.initial z := run.releaseFrame x s cell u started done
  obtain ⟨completed,law⟩ := o.serial_submit_law x.val x.property (· d) (scalarDPFilterCharge budget.2)
    (run.root.cell x) (run.root.mutex x) release.packed release.key release.checked (serialSlot s) rfl
    release.cost t release.prepared admitRelease (release.sampler x) (release.normalized x) (release.refines.eval x.val)
    (run.root.before x s release) (run.root.entropy x s release) (run.root.entry x s release)
    (run.root.source x s release t admitRelease) (run.root.frame x s release t admitRelease)
  simp only [← o.bindFilterState_submit d x.val x.property (scalarDPFilterCharge budget.2)] at completed law
  obtain ⟨sameCell,sameMutex⟩ := run.afterStart x w u cell exported
  have preserves {S : Type} {c d : Std.Mutex S} (same : c = d)
      {rc : SerialMutex c} {rd : SerialMutex d} (eq : HEq rc rd) (b : S) (z : Void IO.RealWorld)
      (live : rd.atState b z) : rc.atState b z := by
    cases same
    cases eq
    exact live
  refine ⟨w,u,cell,invoked,exported,named,?_,?_,?_⟩
  · intro a
    rw [childBind]
    unfold FixedBudgetRuntime.handle
    exact congrArg (bindBudgetState o.input d fixedDPCharge x.val x.property) (sameCell a)
  · filter_upwards [completed,frames] with ω ⟨a,z,actual,owned⟩ ⟨_,keeps⟩
    exact ⟨a,z,actual,owned,preserves (sameCell a) (sameMutex a) _ z (childInit ▸ keeps a z actual)⟩
  · funext a
    let slot : BudgetSlot ((Rat × Rat) × List o.ChildMap) := serialSlot (2,t,[release.publicMap,start.publicMap])
    have obs := congrFun law (slot,some a)
    have eq : {ω | ∃ z, parent.submit release.packed (run.root.before x s release ω) = .ok a z} =ᵐ[Entropy.iid]
        {ω | ∃ z, (run.root.mutex x).atState slot z ∧
          parent.submit release.packed (run.root.before x s release ω) = .ok a z} := by
      filter_upwards [completed] with ω ⟨b,z,actual,owned⟩
      change parent.submit release.packed (run.root.before x s release ω) = .ok b z at actual
      change (run.root.mutex x).atState slot z at owned
      change (∃ u, parent.submit release.packed (run.root.before x s release ω) = .ok a u) ↔
        (∃ u, (run.root.mutex x).atState slot u ∧ parent.submit release.packed (run.root.before x s release ω) = .ok a u)
      rw [actual]
      constructor
      · rintro ⟨u,eq⟩
        cases eq
        exact ⟨z,owned,rfl⟩
      · rintro ⟨u,_,eq⟩
        exact ⟨u,eq⟩
    change Entropy.iid _ = _
    rw [measure_congr eq]
    change submissionStepLaw (run.root.mutex x) (parent.submit release.packed) (run.root.before x s release)
      (slot,some a) = _
    rw [obs]
    classical
    simp only [Law.push,slot,serialSlot,SerialRequest.publicMap,s,Prod.mk.injEq,true_and,Option.some.injEq]
    rw [tsum_eq_single a]
    · simp
    · intro b ne
      simp [ne]

/-- The admitted child cap and the ordinary cost fit the parent by the
    two actual native transitions, in remaining-cost/good-mass coordinates. -/
private theorem twoCharges (budget r t c b : Rat × Rat)
    (start : scalarMassCharge (1-budget.2) (budget.1,1) c = some r)
    (release : scalarMassCharge (1-budget.2) r b = some t) :
    t = (budget.1-c.1-b.1,(1-c.2)*(1-b.2)) ∧
    b.1+c.1 ≤ budget.1 ∧ productSlack b.2 c.2 ≤ budget.2 := by
  unfold scalarMassCharge at start release
  dsimp only at start release
  split at start
  next first =>
    cases start
    split at release
    next second =>
      cases release
      refine ⟨by simp,?_,?_⟩
      · linarith [second.2.1]
      · unfold productSlack
        nlinarith [second.2.2.2]
    next => contradiction
  next => contradiction

/-- Additive exhaustion is derived from the accepted transitions. It
    denies every strictly positive additive charge, not every request. -/
theorem exhausted_additive (budget r t c b : Rat × Rat)
    (start : scalarMassCharge (1-budget.2) (budget.1,1) c = some r)
    (release : scalarMassCharge (1-budget.2) r b = some t)
    (total : b.1+c.1 = budget.1) :
    t.1 = 0 ∧ ∀ cost : Rat × Rat, 0 < cost.1 → scalarMassCharge (1-budget.2) t cost = none := by
  have ht := congrArg Prod.fst (twoCharges budget r t c b start release).1
  have zero : t.1 = 0 := by
    change t.1 = budget.1-c.1-b.1 at ht
    linarith
  refine ⟨zero,fun cost pos => ?_⟩
  unfold scalarMassCharge
  dsimp only
  rw [zero]
  exact ite_eq_right (fun h => ((not_le_of_gt pos) h.2.1).elim)

/-- Admit a fixed child, make one certified ordinary submission, then
    adaptively call the child (or stop immediately). The bound is the
    parent's declared map, not the remaining parent ledger. `boundaries`
    identifies the actual handles and preserves the child's cell across the
    ordinary release. Neither charge requires exhausting the parent. -/
theorem approxDP (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (run : NestedFixedSchedule o d budget slots release H (fixedDPStart o d slots checked))
    (valid : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (validSlots : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (builtin : o.input.kind.Builtin) (covered : o.input.covers d d = true)
    (c b r t : Rat × Rat)
    (childCost : (PrivacyGuarantee.symmetric
      {approxDP := some ⟨Numerics.roundUp (scalarMixtureTotal slots).1,(scalarMixtureTotal slots).2⟩}).approxDPCost = some c)
    (releaseCost : release.cost.approxDPCost = some b)
    (admitted : scalarMassCharge (1-budget.2) (budget.1,1) c = some r)
    (spent : scalarMassCharge (1-budget.2) r b = some t)
    (e : Metric.Distance o.input.kind.M) (within : o.input.covers e d = true)
    (x y : ValidInput o.input.domain) (neighbors : MetricSpace.close o.input.domain o.input.metric x.val y.val e)
    (analyst : Value → Analyst (SerialRequest o (· d)) (Option Value)) (n : Nat) :
    let root := scalarDPFilterStart o d budget checked
    let g : PrivacyGuarantee := .symmetric {approxDP := some ⟨Numerics.roundUp budget.1,budget.2⟩}
    root.publicMap e = .ok g ∧ g.Holds (run.view r x analyst n) (run.view r y analyst n) := by
  have close := o.input.covers_sound builtin.1 builtin.2 e d within x.val y.val neighbors
  let root := scalarDPFilterStart o d budget checked
  let cap : PrivacyGuarantee := .symmetric
    {approxDP := some ⟨Numerics.roundUp (scalarMixtureTotal slots).1,(scalarMixtureTotal slots).2⟩}
  have prep : (fixedDPStart o d slots checked).publicMap d = .ok cap := by
    rw [fixedDPStart_map,ite_eq_left covered]
  have hcap : cap.approxDPCost = some c := childCost
  have hstart : scalarDPFilterCharge budget.2 (budget.1,1) cap = some r := by
    simpa only [scalarDPFilterCharge,hcap,Option.bind_some] using admitted
  have hspent : scalarDPFilterCharge budget.2 r release.cost = some t := by
    simpa only [scalarDPFilterCharge,releaseCost,Option.bind_some] using spent
  have laws (z : ValidInput o.input.domain) :
      run.view r z analyst n = Law.bind (release.sampler z).law (fun a =>
        ((run.child a).protocol slots |>.view z (analyst a) n).push (a, ·)) := by
    let v := Value.mk o.input.kind.code (cast o.input.kind.carrier_eq z.val)
    have rootSpace : root.packed.inputSpace = o.input := scalarDPFilterStart_inputSpace _ _ _ _
    have decoded := readMember_rekey _ _ rootSpace root.key v z.val
      (PackedSpace.readMember_encoded o.input z.val z.property)
    obtain ⟨_,_,_,_,_,_,_,_,law⟩ := run.boundaries root rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)
      z v decoded cap r t prep hstart hspent
    dsimp only [view]
    rw [law]
  refine ⟨?_,?_⟩
  · rw [scalarDPFilterStart_map,ite_eq_left within]
  rw [laws x,laws y]
  let continuation (z : ValidInput o.input.domain) (a : Value) :=
    ((run.child a).protocol slots |>.view z (analyst a) n).push (a, ·)
  have normalized z a : (continuation z a).IsProbability :=
    Law.push_probability _ (Protocol.view_probability _ _ _ _) _
  have fixed (a : Value) : cap.Holds (continuation x a) (continuation y a) :=
    cap.push_sound _ _ _ ((run.child a).approxDP slots validSlots x y close (analyst a) n)
      (Protocol.view_probability _ _ _ _) (Protocol.view_probability _ _ _ _)
  have hfixed a := cap.approxDPCost_sound _ _ (fixed a) _ childCost
  have hrelease := release.cost.approxDPCost_sound _ _ (release.map_holds d x y close) _ releaseCost
  have fit := (twoCharges budget r t c b admitted spent).2
  have hproof {p q : Law Value} {u v : Value → Law (Value × History (SerialRequest o (· d)) (Option Value))}
      (hp : p.IsProbability) (hq : q.IsProbability) (hu : ∀ a, (u a).IsProbability)
      (h : ApproxDPBound b.1 b.2 p q) (hnext : ∀ a, ApproxDPBound c.1 c.2 (u a) (v a)) :
      (⟨Numerics.roundUp budget.1,budget.2⟩ : ApproxDP).Holds (p.bind u) (q.bind v) := by
    apply ApproxDPBound.roundUp _ _ _ _ valid.1 valid.2.1 valid.2.2.le
    apply ApproxDPBound.weaken _ _ _ _ _ _ ?_ fit.1 fit.2
    exact ApproxDPBound.bind _ _ _ _ p q u v hp hq hu
      hrelease.1.2.1 hrelease.1.2.2 (hfixed (.list #[])).1.2.1 (hfixed (.list #[])).1.2.2 h hnext
  simpa [PrivacyGuarantee.Holds,PrivacyGuarantee.symmetric,DirectionalGuarantee.Holds,OptionalHolds,
    continuation] using And.intro
    (hproof (release.normalized x) (release.normalized y) (normalized x) hrelease.2.1 (fun a => (hfixed a).2.1))
    (hproof (release.normalized y) (release.normalized x) (normalized y) hrelease.2.2 (fun a => (hfixed a).2.2))

/-- The original unit-allocation example is a specialization, not a
    hypothesis of nested privacy. -/
theorem exhausted_approxDP {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {release : SerialRequest o (· d)} {H : Type} [DecidableEq H]
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (run : NestedFixedSchedule o d (2,0) [(1,0)] release H (fixedDPStart o d [(1,0)] checked))
    (builtin : o.input.kind.Builtin) (covered : o.input.covers d d = true)
    (unitCost : release.cost.approxDPCost = some (1,0))
    (e : Metric.Distance o.input.kind.M) (within : o.input.covers e d = true)
    (x y : ValidInput o.input.domain) (neighbors : MetricSpace.close o.input.domain o.input.metric x.val y.val e)
    (analyst : Value → Analyst (SerialRequest o (· d)) (Option Value)) (n : Nat) :
    let root := scalarDPFilterStart o d (2,0) checked
    let g : PrivacyGuarantee := .symmetric {approxDP := some ⟨Numerics.roundUp 2,0⟩}
    root.publicMap e = .ok g ∧ g.Holds (run.view (1,1) x analyst n) (run.view (1,1) y analyst n) := by
  refine run.approxDP checked (by decide) ?_ builtin covered (1,0) (1,0) (1,1) (0,1)
    (by decide +kernel) unitCost (by decide +kernel) (by decide +kernel) e within x y neighbors analyst n
  intro b hb
  rw [List.mem_singleton.mp hb]
  decide

end NestedFixedSchedule

end OpenDP.Dynamic
