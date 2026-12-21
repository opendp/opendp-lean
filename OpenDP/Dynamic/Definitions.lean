module

public import OpenDP.Queryable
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

/-- A packed one-shot contract is about the exact executable program.
    A handle-producing program does not carry a one-shot obligation. -/
inductive PackedObservation (k : SpaceKey) (r : k.Meas Value) where
  | oneShot (premise : NativeSession.Guard → Prop) (valid : ∀ g, premise g → Contextual.Sound g r)
      (cert : Prop) (sound : cert → k.Builtin ∧ ∃ m : k.SamplerMeas Value, k.MeasurementRefines r m)
  | uncheckedInteractive

structure PackedMeasurement where
  private mk ::
  input : SpaceKey
  value : input.Meas Value
  observation : PackedObservation input value

abbrev PackedMeasurement.interactive (p : PackedMeasurement) : Bool :=
  match p.observation with
  | .oneShot .. => false
  | .uncheckedInteractive => true

abbrev PackedMeasurement.certified (p : PackedMeasurement) : Prop :=
  match p.observation with
  | .oneShot _ _ cert _ => cert
  | .uncheckedInteractive => False

abbrev PackedMeasurement.assumptions (p : PackedMeasurement) (g : NativeSession.Guard) : Prop :=
  match p.observation with
  | .oneShot premise .. => premise g
  | .uncheckedInteractive => False

theorem PackedMeasurement.sound (p : PackedMeasurement) (h : p.certified) :
    p.input.Builtin ∧ p.interactive = false ∧ ∃ m : p.input.SamplerMeas Value,
      p.input.MeasurementRefines p.value m := by
  rcases p with ⟨k,r,obs⟩
  cases obs with
  | oneShot premise valid cert sound => exact ⟨(sound h).1,rfl,(sound h).2⟩
  | uncheckedInteractive => exact h.elim

theorem PackedMeasurement.valid (p : PackedMeasurement) (g : NativeSession.Guard)
    (h : p.assumptions g) : p.interactive = false ∧ Contextual.Sound g p.value := by
  rcases p with ⟨k,r,obs⟩
  cases obs with
  | oneShot premise valid cert sound => exact ⟨rfl,valid g h⟩
  | uncheckedInteractive => exact h.elim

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
