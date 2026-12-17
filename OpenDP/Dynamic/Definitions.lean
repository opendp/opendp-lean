module

public import OpenDP.Queryable
public import OpenDP.Dynamic.Registry
public import Std.Data.HashMap

@[expose] public section

set_option warningAsError true

namespace OpenDP.Dynamic

/-- A completed release commits its unused cursor. Foreign execution is
    outside the replayable finite-tape sampler. -/
abbrev Release := ReaderT IO.FS.Handle (StateT Compact.Cursor (EIO Error))

/-- The dynamic execution certificate retains unconditional support inclusion
    and proves pathwise execution on successful prefixes of a faithful source.
    It does not assume an output distribution. -/
structure Release.Refines (r : Release A) (p : Compact.Sampler A) : Prop where
  support : ∀ (h : IO.FS.Handle) (c : Compact.Cursor) (w : Void IO.RealWorld)
    (a : A) (d : Compact.Cursor) (u : Void IO.RealWorld),
    r h c w = .ok (a,d) u →
      ∃ more : List Sampling.Byte, p.logical (c.view ++ more) = some (a,d.view)
  follows : Entropy.Follows r p.logical

abbrev SpaceKey.VerifiedTrans (i o : SpaceKey) :=
  @VerifiedTransformation i.D i.M o.D o.M i.domainInst i.metricInst i.spaceInst o.domainInst o.metricInst o.spaceInst

abbrev SpaceKey.VerifiedMeas (i : SpaceKey) (a : Type) :=
  @VerifiedMeasurement i.D i.M a i.domainInst i.metricInst i.spaceInst

abbrev SpaceKey.Trans (i o : SpaceKey) :=
  @Transformation i.D i.M o.D o.M (Except Error) i.domainInst i.metricInst i.spaceInst o.domainInst o.metricInst o.spaceInst

abbrev SpaceKey.Meas (i : SpaceKey) (a : Type) :=
  @Measurement i.D i.M a (Except Error) Release i.domainInst i.metricInst i.spaceInst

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

def lowerTransformation (i o : SpaceKey) (t : i.VerifiedTrans o) : i.Trans o :=
  { inputDomain := t.inputDomain, inputMetric := t.inputMetric,
         outputDomain := t.outputDomain, outputMetric := t.outputMetric,
         eval := fun x => .ok (t.eval x), map := fun d => .ok (t.map d),
    inputCompatible := t.inputCompatible, outputCompatible := t.outputCompatible }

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
    ∃ t : input.VerifiedTrans output, value = lowerTransformation input output t

/-- Descriptor and public-map agreement, with pathwise release correspondence.
    Constructors prove this contract; it is not an external assumption. -/
structure MeasurementRefines [Domain D] [Metric M] [MetricSpace D M]
    (r : Measurement D M A (Except Error) Release) (m : VerifiedMeasurement D M A) : Prop where
  domain : r.inputDomain = m.inputDomain
  metric : r.inputMetric = m.inputMetric
  map : ∀ d, r.map d = .ok (m.map d)
  eval : ∀ x, Release.Refines (r.eval x) (m.eval x)

abbrev SpaceKey.MeasurementRefines (k : SpaceKey) (r : k.Meas A) (m : k.VerifiedMeas A) :=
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
  value : input.Meas Value
  interactive : Bool
  certified : Prop
  sound : certified → input.Builtin ∧ interactive = false ∧
    ∃ m : input.VerifiedMeas Value, input.MeasurementRefines value m

end OpenDP.Dynamic
