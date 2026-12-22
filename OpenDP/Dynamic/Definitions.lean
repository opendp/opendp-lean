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

-- Execution plans are distinct from decoder metadata. Each constructor
-- records the logical evaluator that it is allowed to replace.
inductive RowExecution : (i o : SpaceKey) → i.PureTrans o → Type where
  | design {s source target} (m : MomentBatchRowMap s source target) (n : Nat) (fixed : Bool) :
    RowExecution ⟨.momentBatch,.symmetric⟩ ⟨.momentRows,.symmetric⟩ (m.toTransformation n fixed)
  | reduce (d : MomentFieldDomain) (blocks : List (CertifiedMomentBlock d))
      (t : SpaceKey.PureTrans ⟨.momentRows,.symmetric⟩ ⟨.f64Array,.l2Rat⟩)
      (sound : ∀ xs, t.eval xs = ⟨(blocks.flatMap fun b => b.program.run
        (momentFieldCoordinate d) xs).toArray⟩) :
    RowExecution ⟨.momentRows,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t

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
  rowExecution : Option ((t : input.PureTrans output) ×
    {_plan : RowExecution input output t // value = lowerTransformation input output t})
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

/-- `certified` is the one-shot sampler contract: `sound` recovers the
    typed map, normalization, and pathwise sampler refinement. It is not
    a runtime trust flag or a characterization of private interactions.
    A bounded native interaction is proved separately at its observation
    boundary; neither foreign callbacks nor returned handles have a
    one-shot sampler certificate by assertion. -/
structure PackedMeasurement where
  private mk ::
  input : SpaceKey
  measurement : input.LiveMeasurement Value
  interactive : Bool
  certified : Prop
  sound : certified → input.Builtin ∧ interactive = false ∧
    ∃ m : input.SamplerMeas Value, input.MeasurementRefines measurement.toProgram m
  private noninteractive : ∀ g, measurement.assumptions g → interactive = false

/-- Projection used to state pathwise replay and execution equations. -/
abbrev PackedMeasurement.value (p : PackedMeasurement) : p.input.Meas Value := p.measurement.toProgram

abbrev PackedMeasurement.assumptions (p : PackedMeasurement) (g : NativeSession.Guard) : Prop :=
  p.measurement.assumptions g

theorem PackedMeasurement.valid (p : PackedMeasurement) (g : NativeSession.Guard)
    (h : p.assumptions g) : p.interactive = false ∧ Contextual.Sound g p.value :=
  ⟨p.noninteractive g h, p.measurement.checked g h⟩

private abbrev PackedMeasurement.ofProgram (k : SpaceKey) (r : k.Meas Value) (interactive : Bool)
    (cert : Prop) (sound : cert → k.Builtin ∧ interactive = false ∧
      ∃ m : k.SamplerMeas Value, k.MeasurementRefines r m)
    (premise : NativeSession.Guard → Prop)
    (valid : ∀ g, premise g → interactive = false ∧ Contextual.Sound g r) : PackedMeasurement :=
  ⟨k, ⟨r, premise, fun g h => (valid g h).2⟩, interactive, cert, sound, fun g h => (valid g h).1⟩

end OpenDP.Dynamic
