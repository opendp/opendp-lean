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

/-- A packed one-shot contract is about the exact executable program.
    A handle-producing program does not carry a one-shot obligation. -/
inductive PackedObservation (k : SpaceKey) (r : k.Meas Value) where
  | oneShot (premise : NativeSession.Guard → Prop) (valid : ∀ g, premise g → Contextual.Sound g r)
      (cert : Prop) (sound : cert → k.Builtin ∧ ∃ m : k.SamplerMeas Value, k.MeasurementRefines r m)
  | fixedSerial (sound : FixedSerialObservation k r)
  | uncheckedInteractive

structure PackedMeasurement where
  private mk ::
  input : SpaceKey
  value : input.Meas Value
  observation : PackedObservation input value

/-- Attach a fixed serial policy without changing the indexed executable. -/
@[no_expose] def PackedMeasurement.withFixedObservation (p : PackedMeasurement)
    (sound : FixedSerialObservation p.input p.value) : PackedMeasurement :=
  ⟨p.input,p.value,.fixedSerial sound⟩

abbrev PackedMeasurement.interactive (p : PackedMeasurement) : Bool :=
  match p.observation with
  | .oneShot .. => false
  | .fixedSerial _ | .uncheckedInteractive => true

abbrev PackedMeasurement.certified (p : PackedMeasurement) : Prop :=
  match p.observation with
  | .oneShot _ _ cert _ => cert
  | .fixedSerial _ | .uncheckedInteractive => False

abbrev PackedMeasurement.assumptions (p : PackedMeasurement) (g : NativeSession.Guard) : Prop :=
  match p.observation with
  | .oneShot premise .. => premise g
  | .fixedSerial _ | .uncheckedInteractive => False

theorem PackedMeasurement.sound (p : PackedMeasurement) (h : p.certified) :
    p.input.Builtin ∧ p.interactive = false ∧ ∃ m : p.input.SamplerMeas Value,
      p.input.MeasurementRefines p.value m := by
  rcases p with ⟨k,r,obs⟩
  cases obs with
  | oneShot premise valid cert sound => exact ⟨(sound h).1,rfl,(sound h).2⟩
  | fixedSerial | uncheckedInteractive => exact h.elim

theorem PackedMeasurement.valid (p : PackedMeasurement) (g : NativeSession.Guard)
    (h : p.assumptions g) : p.interactive = false ∧ Contextual.Sound g p.value := by
  rcases p with ⟨k,r,obs⟩
  cases obs with
  | oneShot premise valid cert sound => exact ⟨rfl,valid g h⟩
  | fixedSerial | uncheckedInteractive => exact h.elim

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


end OpenDP.Dynamic
