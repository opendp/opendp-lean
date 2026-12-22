module

public import OpenDP.Queryable
public import OpenDP.Adaptive
public import OpenDP.Dynamic.ContextualLaw
public import Std.Data.HashMap

@[expose] public section

set_option warningAsError true

namespace OpenDP.Dynamic

abbrev SpaceKey.PureTrans (i o : SpaceKey) :=
  @Transformation i.D i.M o.D o.M Id i.domainInst i.metricInst i.spaceInst o.domainInst o.metricInst o.spaceInst _

abbrev SpaceKey.SamplerMeas (i : SpaceKey) (a : Type) :=
  @Measurement i.D i.M a Id Compact.Sampler i.domainInst i.metricInst i.spaceInst _

abbrev SpaceKey.Trans (i o : SpaceKey) :=
  @Transformation i.D i.M o.D o.M (Except Error) i.domainInst i.metricInst i.spaceInst o.domainInst o.metricInst o.spaceInst _

abbrev SpaceKey.Meas (i : SpaceKey) (a : Type) :=
  @Internal.MeasurementProgram i.D i.M a (Except Error) Release i.domainInst i.metricInst i.spaceInst

abbrev SpaceKey.LiveMeasurement (i : SpaceKey) (a : Type) :=
  @Contextual.LiveMeasurement i.D i.M a i.domainInst i.metricInst i.spaceInst

local instance (k : SpaceKey) : Domain k.D := k.domainInst
local instance (k : SpaceKey) : Metric k.M := k.metricInst
local instance (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

/-- A registered domain is independent of any compatible metric. -/
structure PackedDomain where
  kind : DomainKey
  domain : kind.spec.D

/-- A runtime space carries the actual descriptors and their compatibility,
    independently of any transformation or measurement. -/
structure PackedSpace where
  kind : SpaceKey
  domain : kind.D
  metric : kind.M
  compatible : MetricSpace.compatible domain metric

/-- A queryable is data and shared state, not an erased recursive closure.
    Neither its private input nor its budget is exposed by the native ABI. -/
structure PackedQueryable where
  private mk ::
  input : PackedSpace
  private data : Domain.Carrier input.kind.D
  private valid : Domain.member input.domain data
  private reserve : (Metric.Distance input.kind.M → Except Error PrivacyGuarantee) →
    EIO Error (Option (BaseIO Unit))
  private privacyLoss : Option (Metric.Distance input.kind.M → EIO Error RealizedPrivacyLoss) := none

/-- An odometer is not a measurement: it has no fixed transcript guarantee.
    The optional radius restricts subsequent accounting queries. -/
structure PackedOdometer where
  private mk ::
  input : PackedSpace
  private distance : Option (Metric.Distance input.kind.M)

/-- Typed data and heterogeneous releases. Input carrier codes do not
    need to describe the shape of every composite release. -/
inductive Value where
  | mk (code : Code) (data : code.denote)
  | list (values : Array Value)
  | product (left right : Value)
  | queryable (state : PackedQueryable)
  | odometer (value : PackedOdometer)
  | realizedLoss (value : RealizedPrivacyLoss)
  | optional (value : Option Value)

def SpaceKey.Builtin (k : SpaceKey) : Prop := k.domain ≠ .host ∧ k.metric ≠ .host

def lowerTransformation (i o : SpaceKey) (t : i.PureTrans o) (premise : Prop := True) : i.Trans o :=
  .ofChecked t.inputDomain t.inputMetric t.outputDomain t.outputMetric
    (fun x => .ok (t.eval x)) (fun d => .ok (t.map d)) t.inputCompatible t.outputCompatible premise
    (fun _ => ⟨fun x hx => ⟨t.eval x,rfl,t.valid x hx⟩, by
      intro x y d a b s hx hy hc ha hb hs
      cases ha; cases hb; cases hs
      exact t.stable x y d hx hy hc⟩)

/-- The claim and its proof are erased. Keeping them at the private packing
    boundary makes a new source of certification a proof obligation. -/
structure Packed where
  private mk ::
  input : SpaceKey
  output : SpaceKey
  value : input.Trans output
  momentViews : Option Value
  rowMomentTerms : Option ((d : MomentFieldDomain) ×
    Array (MomentCoordinate (MomentFieldIndex d)) × Std.HashMap (List Nat) (List (Nat × Rat)))
  certified : Prop
  sound : certified → input.Builtin ∧ output.Builtin ∧
    ∃ (t : input.PureTrans output) (premise : Prop), value = lowerTransformation input output t premise

abbrev Packed.assumptions (p : Packed) : Prop := p.value.assumptions

theorem Packed.valid (p : Packed) (h : p.assumptions) : p.value.IsSound := p.value.checked h

/-- Descriptor and public-map agreement, with pathwise release correspondence.
    Constructors prove this contract; it is not an external assumption. -/
structure MeasurementRefines [Domain D] [Metric M] [MetricSpace D M]
    (r : Internal.MeasurementProgram D M A (Except Error) Release) (m : Measurement D M A Id Compact.Sampler) : Prop where
  domain : r.inputDomain = m.inputDomain
  metric : r.inputMetric = m.inputMetric
  map : ∀ d, r.map d = .ok (m.map d)
  eval : ∀ x, Release.Refines (r.eval x) (m.eval x)

abbrev SpaceKey.MeasurementRefines (k : SpaceKey) (r : k.Meas A) (m : k.SamplerMeas A) :=
  OpenDP.Dynamic.MeasurementRefines r m

def DomainKey.accepts (k : DomainKey) (d : k.spec.D)
    (x : @Domain.Carrier k.spec.D k.spec.inst) : Bool :=
  @decide (@Domain.member k.spec.D k.spec.inst d x) (k.spec.memberDecidable d x)

def SpaceKey.accepts (k : SpaceKey) (d : k.D) (x : @Domain.Carrier k.D k.domainInst) : Bool :=
  k.domain.accepts d x

/-- The executable test checks membership in the actual descriptor. -/
theorem SpaceKey.accepts_sound (k : SpaceKey) (d : k.D)
    (x : @Domain.Carrier k.D k.domainInst) (h : k.accepts d x = true) :
    @Domain.member k.D k.domainInst d x :=
  @of_decide_eq_true _ (k.domain.spec.memberDecidable d x) h

local instance (k : SpaceKey) : Domain k.D := k.domainInst
local instance (k : SpaceKey) : Metric k.M := k.metricInst
local instance (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

/-- Shared native initializer: check membership, spawn once, preserve the cursor. -/
@[no_expose] def PackedSpace.queryableProgram (s : PackedSpace)
    (privacy : Metric.Distance s.kind.M → Option PrivacyGuarantee)
    (spawn : (x : Domain.Carrier s.kind.D) → Domain.member s.domain x → EIO Error PackedQueryable) : s.kind.Meas Value where
  inputDomain := s.domain
  inputMetric := s.metric
  inputCompatible := s.compatible
  map d := match privacy d with
    | some g => .ok g
    | none => .error .invalidDistance
  eval x _ cursor := do
    if hx : s.kind.accepts s.domain x = true then
      let q ← spawn x (s.kind.accepts_sound s.domain x hx)
      return (.queryable q,cursor)
    else throw .domainMismatch

/-- The fixed handle reserves on its captured slot and exposes no report. -/
@[no_expose] def bindBudgetState (s : PackedSpace) (dIn : Metric.Distance s.kind.M)
    (charge : R → PrivacyGuarantee → Option R)
    (x : Domain.Carrier s.kind.D) (hx : Domain.member s.domain x)
    (state : Std.Mutex (BudgetSlot R)) : PackedQueryable :=
  ⟨s,x,hx,(fun map => do
    let g ← EIO.ofExcept (map dIn)
    reserveBudgetQuery state charge g),none⟩

@[no_expose] def spawnBudgetQueryable (s : PackedSpace) (dIn : Metric.Distance s.kind.M)
    (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (x : Domain.Carrier s.kind.D) (hx : Domain.member s.domain x) : EIO Error PackedQueryable := do
  let state ← Std.Mutex.new (BudgetSlot.initial initial)
  return bindBudgetState s dIn charge x hx state

def Value.as (v : Value) (c : Code) : Option c.denote :=
  match v with
  | .mk k x => if h : k = c then some (h ▸ x) else none
  | _ => none

def Value.scalarDistanceLE (a b : Value) : Option Bool :=
  match a with
  | .mk .nat x => (b.as .nat).map (fun y => decide (x ≤ y))
  | .mk .int x => (b.as .int).map (fun y => decide (0 ≤ x ∧ x ≤ y))
  | .mk .bool x => (b.as .bool).map (fun y => !x || y)
  | .mk .radius x => (b.as .radius).map (fun y => decide (0 ≤ x ∧ x ≤ y))
  | .mk .float x => (b.as .float).map (fun y => decide (0 ≤ x ∧ x ≤ y))
  | .mk .float32 x => (b.as .float32).map (fun y => decide (0 ≤ x ∧ x ≤ y))
  | .mk (.pair .nat .nat) x =>
    (b.as (.pair .nat .nat)).map (fun y => decide (x.1 ≤ y.1 ∧ x.2 ≤ y.2))
  | _ => none

def Value.distanceLE (a b : Value) : Option Bool :=
  match a with
  | .mk (.partition q) (n,x,y) => do
    let (m,u,v) ← b.as (.partition q)
    let h₁ ← (Value.mk q x).scalarDistanceLE (.mk q u)
    let h₂ ← (Value.mk q y).scalarDistanceLE (.mk q v)
    return decide (n ≤ m) && h₁ && h₂
  | _ => a.scalarDistanceLE b

@[no_expose] def PackedSpace.hostMetric? (s : PackedSpace) : Option HostMetric :=
  if h : s.kind.metric = .host then
    some (cast (congrArg (fun k : MetricKey => k.spec.M) h) s.metric)
  else none

/-- The foreign comparator is trusted runtime evidence only. It never
    constructs a proof or a Transformation/Measurement. -/
def PackedSpace.compareDistance (s : PackedSpace) (a b : Value) : Option Bool := do
  if let some m := s.hostMetric? then
    let x ← a.as .host
    let y ← b.as .host
    m.le x y
  else if s.kind.domain = .host then a.distanceLE b
  else
    let x ← a.as s.kind.distance
    let y ← b.as s.kind.distance
    return (s.kind.spaceInst.covers (cast s.kind.distance_eq.symm x)
      (cast s.kind.distance_eq.symm y)).val

def PackedSpace.covers (s : PackedSpace) (a b : Metric.Distance s.kind.M) : Bool :=
  if s.kind.metric = .host ∨ s.kind.domain = .host then
    (s.compareDistance (.mk s.kind.distance (cast s.kind.distance_eq a))
      (.mk s.kind.distance (cast s.kind.distance_eq b))).getD false
  else (s.kind.spaceInst.covers a b).val

/-- A caller using a host descriptor must justify weakening for the actual
    packed comparator and the adjacency of this space. -/
def PackedSpace.CoverageSound (s : PackedSpace) : Prop :=
  ∀ (a b : Metric.Distance s.kind.M), s.covers a b = true →
    ∀ x y, MetricSpace.close s.domain s.metric x y a → MetricSpace.close s.domain s.metric x y b

/-- Public maps are stored in the ledger, not their private results. -/
abbrev PackedOdometer.ChildMap (o : PackedOdometer) :=
  Metric.Distance o.input.kind.M → Except Error PrivacyGuarantee

/-- An unrestricted odometer accepts any distance; a restricted one
    accepts distances covered by its declared radius. -/
@[no_expose] def PackedOdometer.covers (o : PackedOdometer) (d : Metric.Distance o.input.kind.M) : Bool :=
  o.distance.all (o.input.covers d)

/-- Read the live ledger under the mutex, then evaluate the public maps
    without the mutex. Admission need not have finished executing. -/
@[no_expose] def PackedOdometer.report (o : PackedOdometer)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (d : Metric.Distance o.input.kind.M) :
    EIO Error RealizedPrivacyLoss := do
  if !o.covers d then throw .invalidDistance
  let maps ← mutexSnapshot state (fun slot => slot.budget.2)
  EIO.ofExcept (reportBudgetLedger maps fun m => m d)

/-- Prepare the public cost before committing it and its map together. -/
@[no_expose] def PackedOdometer.reserve (o : PackedOdometer)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) (m : o.ChildMap) :
    EIO Error (Option (BaseIO Unit)) := do
  let c ← EIO.ofExcept (prepare m)
  reserveBudgetQuery state (recordBudgetCharge charge) (c,m)

/-- The Lean handle captures one mutex for both reservation and reporting.
    Passing a copy of this value does not run another allocation. -/
@[no_expose] def PackedOdometer.bindState (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x)
    (prepare : o.ChildMap → Except Error C) (charge : R → C → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) : PackedQueryable :=
  ⟨o.input,x,hx,o.reserve prepare charge state,some (o.report state)⟩

/-- One odometer execution path, optionally constrained by a verified
    public admission rule. The accounting state and map history are
    reserved together, before invoking the private computation. -/
@[no_expose] def PackedOdometer.spawn (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (hx : Domain.member o.input.domain x) (initial : R)
    (prepare : (Metric.Distance o.input.kind.M → Except Error PrivacyGuarantee) → Except Error C)
    (charge : R → C → Option R) : EIO Error PackedQueryable := do
  let state ← Std.Mutex.new (BudgetSlot.initial (initial,([] : List o.ChildMap)))
  return o.bindState x hx prepare charge state

private def PackedOdometer.restrict (o : PackedOdometer)
    (d : Metric.Distance o.input.kind.M) : PackedOdometer :=
  {o with distance := some d}

/-- The state captured by a filter additionally limits reporting to its
    configured radius. The input space and the accounting type do not change. -/
@[no_expose] def PackedOdometer.bindFilterState (o : PackedOdometer)
    (d : Metric.Distance o.input.kind.M) (x : Domain.Carrier o.input.kind.D)
    (hx : Domain.member o.input.domain x) (charge : R → PrivacyGuarantee → Option R)
    (state : Std.Mutex (BudgetSlot (R × List o.ChildMap))) : PackedQueryable :=
  (o.restrict d).bindState x hx (fun m => m d) charge state

/-- The successful map bounds the checked catalogue at the preparation
    radius, under the same initial state and charge as execution. -/
def PackedSpace.SerialPolicySound (s : PackedSpace)
    (map : Metric.Distance s.kind.M → Except Error PrivacyGuarantee)
    (radius : Metric.Distance s.kind.M) (initial : R) (charge : R → PrivacyGuarantee → Option R) : Prop :=
  ∀ (e : Metric.Distance s.kind.M) g (x y : ValidInput s.domain), map e = .ok g →
    MetricSpace.close s.domain s.metric x.val y.val e →
    ∀ (Q : Type 1) (reply : ValidInput s.domain → Q → Law Value)
      (normalized : ∀ z q, (reply z q).IsProbability) (cost : Q → PrivacyGuarantee),
      (∀ a b : ValidInput s.domain, MetricSpace.close s.domain s.metric a.val b.val radius →
        ∀ q, (cost q).Holds (reply a q) (reply b q)) →
      (budgetProtocol reply normalized (fun r q => charge r (cost q)) initial).TranscriptPrivate x y g

/-- The witness fixes the actual membership test, map, allocation and
    installed reservation closure. The policy applies to built-in
    descriptors, not a foreign distance comparator. -/
@[no_expose] def FixedSerialObservation (k : SpaceKey) (r : k.Meas Value) : Prop :=
  ∃ (s : PackedSpace) (key : s.kind = k) (R : Type)
    (d : Metric.Distance s.kind.M) (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance s.kind.M → Option PrivacyGuarantee),
    r = (key ▸ s.queryableProgram privacy (spawnBudgetQueryable s d initial charge)) ∧
    (s.kind.Builtin → s.SerialPolicySound
      (s.queryableProgram privacy (spawnBudgetQueryable s d initial charge)).map d initial charge)

/-- A filter installs reservation and restricted reporting on the same
    ledger-bearing mutex. Its policy bounds the checked submission catalogue;
    native execution and the replay of public report turns are separate. -/
@[no_expose] def FilterSerialObservation (k : SpaceKey) (r : k.Meas Value) : Prop :=
  ∃ (o : PackedOdometer) (key : o.input.kind = k) (R : Type)
    (d : Metric.Distance o.input.kind.M) (initial : R) (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee),
    let program := o.input.queryableProgram privacy (fun x hx => (o.restrict d).spawn x hx initial (· d) charge)
    r = (key ▸ program) ∧ (o.input.kind.Builtin → o.input.SerialPolicySound program.map d initial charge)

/-- A packed one-shot contract is about the exact executable program.
    A handle-producing program does not carry a one-shot obligation. -/
inductive PackedObservation : (k : SpaceKey) → k.Meas Value → Type where
  | oneShot {k r} (premise : NativeSession.Guard → Prop) (valid : ∀ g, premise g → Contextual.Sound g r)
      (cert : Prop) (sound : cert → k.Builtin ∧ ∃ m : k.SamplerMeas Value, k.MeasurementRefines r m) : PackedObservation k r
  | fixedSerial {k r} (sound : FixedSerialObservation k r) : PackedObservation k r
  | filterSerial {k r} (sound : FilterSerialObservation k r) : PackedObservation k r
  /-- Reuse the child's observation after the exact preprocessor. Its
      stability obligation is `f.assumptions`; `agreement` is the separate
      local obligation for a foreign descriptor comparator. -/
  | chainMT {k j : SpaceKey} {r : k.Meas Value} (f : k.Trans j) (child : j.Meas Value)
      (observation : PackedObservation j child) (agreement : Prop)
      (descriptors : agreement → f.outputDomain = child.inputDomain ∧ f.outputMetric = child.inputMetric)
      (exactProgram : r = f.thenMeasurementUnchecked child Contextual.liftEval) : PackedObservation k r
  | uncheckedInteractive {k r} : PackedObservation k r

structure PackedMeasurement where
  private mk ::
  input : SpaceKey
  value : input.Meas Value
  observation : PackedObservation input value

/-- Attach a fixed serial policy without changing the indexed executable. -/
@[no_expose] def PackedMeasurement.withFixedObservation (p : PackedMeasurement)
    (sound : FixedSerialObservation p.input p.value) : PackedMeasurement :=
  ⟨p.input,p.value,.fixedSerial sound⟩

/-- Attach a filter policy without changing the indexed executable. -/
@[no_expose] def PackedMeasurement.withFilterObservation (p : PackedMeasurement)
    (sound : FilterSerialObservation p.input p.value) : PackedMeasurement :=
  ⟨p.input,p.value,.filterSerial sound⟩

abbrev PackedMeasurement.interactive (p : PackedMeasurement) : Bool :=
  match p.observation with
  | .oneShot .. => false
  | .fixedSerial _ | .filterSerial _ | .chainMT .. | .uncheckedInteractive => true

abbrev PackedMeasurement.certified (p : PackedMeasurement) : Prop :=
  match p.observation with
  | .oneShot _ _ cert _ => cert
  | .fixedSerial _ | .filterSerial _ | .chainMT .. | .uncheckedInteractive => False

abbrev PackedMeasurement.assumptions (p : PackedMeasurement) (g : NativeSession.Guard) : Prop :=
  match p.observation with
  | .oneShot premise .. => premise g
  | .fixedSerial _ | .filterSerial _ | .chainMT .. | .uncheckedInteractive => False

theorem PackedMeasurement.sound (p : PackedMeasurement) (h : p.certified) :
    p.input.Builtin ∧ p.interactive = false ∧ ∃ m : p.input.SamplerMeas Value,
      p.input.MeasurementRefines p.value m := by
  rcases p with ⟨k,r,obs⟩
  cases obs with
  | oneShot premise valid cert sound => exact ⟨(sound h).1,rfl,(sound h).2⟩
  | fixedSerial | filterSerial | chainMT | uncheckedInteractive => exact h.elim

theorem PackedMeasurement.valid (p : PackedMeasurement) (g : NativeSession.Guard)
    (h : p.assumptions g) : p.interactive = false ∧ Contextual.Sound g p.value := by
  rcases p with ⟨k,r,obs⟩
  cases obs with
  | oneShot premise valid cert sound => exact ⟨rfl,valid g h⟩
  | fixedSerial | filterSerial | chainMT | uncheckedInteractive => exact h.elim

private abbrev PackedMeasurement.ofLive (k : SpaceKey) (m : k.LiveMeasurement Value) (cert : Prop)
    (sound : cert → k.Builtin ∧ ∃ s : k.SamplerMeas Value, k.MeasurementRefines m.toProgram s) : PackedMeasurement :=
  ⟨k,m.toProgram,.oneShot m.assumptions m.checked cert sound⟩

private abbrev PackedMeasurement.ofInteractive (k : SpaceKey) (r : k.Meas Value) : PackedMeasurement :=
  ⟨k,r,.uncheckedInteractive⟩

private abbrev PackedMeasurement.ofProgram (k : SpaceKey) (r : k.Meas Value) (interactive : Bool)
    (cert : Prop) (sound : cert → k.Builtin ∧ interactive = false ∧
      ∃ m : k.SamplerMeas Value, k.MeasurementRefines r m)
    (premise : NativeSession.Guard → Prop)
    (valid : ∀ g, premise g → interactive = false ∧ Contextual.Sound g r) : PackedMeasurement :=
  ⟨k,r,if interactive then .uncheckedInteractive else
    .oneShot premise (fun g h => (valid g h).2) cert (fun h => ⟨(sound h).1,(sound h).2.2⟩)⟩

private theorem PackedMeasurement.ofProgram_unchecked (k : SpaceKey) (r : k.Meas Value)
    (i cert sound premise valid) :
    (ofProgram k r i cert sound premise valid).observation = .uncheckedInteractive ↔ i = true := by
  cases i <;> simp [ofProgram]

@[simp] private theorem PackedMeasurement.ofProgram_certified (k : SpaceKey) (r : k.Meas Value) (i cert sound premise valid) :
    (ofProgram k r i cert sound premise valid).certified ↔ cert := by
  cases i
  · rfl
  · exact ⟨False.elim,fun h => Bool.noConfusion (sound h).2.1⟩

@[simp] private theorem PackedMeasurement.ofProgram_assumptions (k : SpaceKey) (r : k.Meas Value)
    (i cert sound premise valid g) : (ofProgram k r i cert sound premise valid).assumptions g ↔ premise g := by
  cases i
  · rfl
  · exact ⟨False.elim,fun h => Bool.noConfusion (valid g h).1⟩


private def PackedObservation.hasInteractiveContract {k : SpaceKey} {r : k.Meas Value}
    (o : PackedObservation k r) : Bool :=
  match o with
  | .oneShot .. | .uncheckedInteractive => false
  | .fixedSerial _ | .filterSerial _ | .chainMT .. => true

private def PackedMeasurement.ofChainMTProgram {k : SpaceKey} (q : PackedMeasurement)
    (f : k.Trans q.input) (agreement : Prop)
    (descriptors : agreement → f.outputDomain = q.value.inputDomain ∧ f.outputMetric = q.value.inputMetric)
    (cert : Prop) (sound : cert → k.Builtin ∧ q.interactive = false ∧
      ∃ m : k.SamplerMeas Value, k.MeasurementRefines (f.thenMeasurementUnchecked q.value Contextual.liftEval) m)
    (premise : NativeSession.Guard → Prop)
    (valid : ∀ g, premise g → q.interactive = false ∧ Contextual.Sound g (f.thenMeasurementUnchecked q.value Contextual.liftEval)) :
    PackedMeasurement :=
  let base := ofProgram k (f.thenMeasurementUnchecked q.value Contextual.liftEval) q.interactive cert sound premise valid
  ⟨k,base.value,if q.observation.hasInteractiveContract then
    .chainMT f q.value q.observation agreement descriptors rfl else base.observation⟩

private theorem PackedMeasurement.ofChainMTProgram_certified {k : SpaceKey} (q : PackedMeasurement) (f : k.Trans q.input)
    (agreement descriptors cert sound premise valid) :
    (ofChainMTProgram q f agreement descriptors cert sound premise valid).certified ↔ cert := by
  rcases q with ⟨j,r,o⟩
  cases o <;> first | rfl | exact ⟨False.elim, fun h => Bool.noConfusion (sound h).2.1⟩

private theorem PackedMeasurement.ofChainMTProgram_assumptions {k : SpaceKey} (q : PackedMeasurement) (f : k.Trans q.input)
    (agreement descriptors cert sound premise valid g) :
    (ofChainMTProgram q f agreement descriptors cert sound premise valid).assumptions g ↔ premise g := by
  rcases q with ⟨j,r,o⟩
  cases o <;> first | rfl | exact ⟨False.elim, fun h => Bool.noConfusion (valid g h).1⟩

private theorem PackedMeasurement.ofChainMTProgram_interactive {k : SpaceKey} (q : PackedMeasurement) (f : k.Trans q.input)
    (agreement descriptors cert sound premise valid) :
    (ofChainMTProgram q f agreement descriptors cert sound premise valid).interactive = q.interactive := by
  rcases q with ⟨j,r,o⟩
  cases o <;> rfl

private theorem PackedMeasurement.ofChainMTProgram_unchecked {k : SpaceKey} (q : PackedMeasurement) (f : k.Trans q.input)
    (agreement descriptors cert sound premise valid) :
    (ofChainMTProgram q f agreement descriptors cert sound premise valid).observation = .uncheckedInteractive ↔
      q.observation = .uncheckedInteractive := by
  rcases q with ⟨j,r,o⟩
  cases o <;> simp [ofChainMTProgram, ofProgram, PackedMeasurement.interactive, PackedObservation.hasInteractiveContract]

end OpenDP.Dynamic
