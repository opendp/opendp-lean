module

public import OpenDP.Transformations
public import OpenDP.Measurements
public import OpenDP.Measurements.Laplace
public import OpenDP.Measurements.Gaussian
public import OpenDP.Measurements.Vector
public import OpenDP.Measurements.Continuous
public import OpenDP.Accounting
public import OpenDP.Protocols
public import OpenDP.Adaptive
public import OpenDP.AdaptiveMeasurements
public import OpenDP.AdaptiveRenyi
public import OpenDP.Queryable
public import OpenDP.PLD.Profiles
public import OpenDP.PLD.Reporting

@[expose] public section

set_option warningAsError true

namespace OpenDP.Dynamic

open Compact (Sampler)

/-- Executable boundary failures; proof-carrying constructors remain total. -/
inductive Error where
  | domainMismatch
  | metricMismatch
  | invalidDistance
  | type
  | numericError
  | overflow
  | callback
  deriving DecidableEq

/-- Stable ABI status codes; 1 and 2 remain reserved for legacy failures. -/
def Error.code : Error → UInt64
  | .domainMismatch => 3
  | .metricMismatch => 4
  | .invalidDistance => 5
  | .type => 6
  | .numericError => 7
  | .overflow => 8
  | .callback => 9


/-- Reified interchange types; no registry or Cartesian product of types. -/
inductive Code where
  | nat
  | int
  | bool
  | f64Array
  | natList
  | intList
  | guarantee
  | accountant
  | pair (left right : Code)
  | radius
  | float
  | rat
  | float32
  | f32List
  deriving DecidableEq

abbrev Code.denote : Code → Type
  | .nat => Nat
  | .int => Int
  | .bool => Bool
  | .f64Array => FloatArray
  | .natList => List Nat
  | .intList => List Int
  | .guarantee => PrivacyGuarantee
  | .accountant => Σ orders : Array Numerics.Binary64, MultiDPAccountant orders
  | .pair a b => a.denote × b.denote
  | .radius => Rat
  | .float => Float
  | .rat => Rat
  | .float32 => Float32
  | .f32List => List Float32

/-- Stable public interchange tags, independent of Lean's constructor layout. -/
def Code.tag : Code → UInt64
  | .nat => 0
  | .int => 1
  | .bool => 2
  | .f64Array => 3
  | .natList => 4
  | .intList => 5
  | .guarantee => 6
  | .accountant => 7
  | .pair _ _ => 8
  | .radius => 9
  | .float => 10
  | .rat => 11
  | .float32 => 12
  | .f32List => 13

structure Value where
  code : Code
  data : code.denote

def Value.as (v : Value) (c : Code) : Option c.denote :=
  if h : v.code = c then some (h ▸ v.data) else none

def Value.read (v : Value) (c : Code) : Except Error c.denote :=
  match v.as c with
  | some x => .ok x
  | none => .error .type

def Value.pair (a b : Value) : Value :=
  ⟨.pair a.code b.code, (a.data, b.data)⟩

def Value.first : Value → Option Value
  | ⟨.pair a _, (x, _)⟩ => some ⟨a, x⟩
  | _ => none

def Value.second : Value → Option Value
  | ⟨.pair _ b, (_, y)⟩ => some ⟨b, y⟩
  | _ => none


/-- Domain and metric type identities are independent. -/
inductive DomainKey where
  | nat
  | int
  | natList
  | intList
  | f64Array
  | bool
  | rat
  | float
  | float32
  | f32List
  deriving DecidableEq

inductive MetricKey where
  | absoluteNat
  | absoluteFloat
  | absoluteRat
  | directional
  | length
  | symmetric
  | l1Nat
  | l1Float
  | l2Float
  | discrete
  deriving DecidableEq

structure SpaceKey where
  domain : DomainKey
  metric : MetricKey
  deriving DecidableEq

def acceptsInt [LE A] [DecidableRel ((· ≤ ·) : A → A → Prop)]
    (d : IntDomain A) (x : A) : Bool :=
  @decide (Domain.member d x) (IntDomain.memberDecidable d x)

def intListMemberDecidable [LE A] [DecidableRel ((· ≤ ·) : A → A → Prop)]
    (d : VectorDomain (IntDomain A)) (xs : List A) : Decidable (Domain.member d xs) :=
  d.memberDecidable (IntDomain.memberDecidable d.elementDomain) xs

structure DomainInfo where
  lower : Option Value := none
  upper : Option Value := none
  size : Option Nat := none
  nan : Bool := false
  integerWidth : UInt64 := 0

def integerInfo (c : Code) (d : IntDomain c.denote) : DomainInfo :=
  { lower := d.bounds.lower.map (fun x => ⟨c,x⟩)
    upper := d.bounds.upper.map (fun x => ⟨c,x⟩) }

def integerVectorInfo (c : Code) (d : VectorDomain (IntDomain c.denote)) : DomainInfo :=
  { integerInfo c d.elementDomain with size := d.size }

def unsignedInfo (d : IntDomain Nat) : DomainInfo :=
  { integerInfo .nat d with integerWidth :=
    if d.carrierBounds = unsignedCarrierBounds 8 then 8
    else if d.carrierBounds = unsignedCarrierBounds 16 then 16
    else if d.carrierBounds = unsignedCarrierBounds 32 then 32
    else if d.carrierBounds = unsignedCarrierBounds 64 then 64
    else 0 }

def unsignedVectorInfo (d : VectorDomain (IntDomain Nat)) : DomainInfo :=
  { unsignedInfo d.elementDomain with size := d.size }

def signedInfo (d : IntDomain Int) : DomainInfo :=
  { integerInfo .int d with integerWidth :=
    if d.carrierBounds = signedCarrierBounds 8 then 8
    else if d.carrierBounds = signedCarrierBounds 16 then 16
    else if d.carrierBounds = signedCarrierBounds 32 then 32
    else if d.carrierBounds = signedCarrierBounds 64 then 64
    else 0 }

def signedVectorInfo (d : VectorDomain (IntDomain Int)) : DomainInfo :=
  { signedInfo d.elementDomain with size := d.size }

def floatArrayInfo (d : FloatArrayDomain) : DomainInfo :=
  { lower := d.elementDomain.bounds.lower.map (fun x => ⟨.float,x⟩)
    upper := d.elementDomain.bounds.upper.map (fun x => ⟨.float,x⟩)
    size := d.size
    nan := d.elementDomain.nan }

def supportedSignedWidth (width : UInt8) : Bool :=
  width == 8 || width == 16 || width == 32 || width == 64

/-- Interchange and membership information belong to the domain alone. -/
structure DomainSpec where
  D : Type
  inst : Domain D
  eq : DecidableEq D
  code : Code
  carrier_eq : @Domain.Carrier D inst = code.denote
  memberDecidable : (d : D) → (x : @Domain.Carrier D inst) →
    Decidable (@Domain.member D inst d x)
  info : D → DomainInfo

abbrev registerDomain (D : Type) [di : Domain D] [de : DecidableEq D]
    (code : Code) (hc : Domain.Carrier D = code.denote)
    (memberDecidable : (d : D) → (x : Domain.Carrier D) → Decidable (Domain.member d x))
    (info : D → DomainInfo) : DomainSpec :=
  ⟨D,di,de,code,hc,memberDecidable,info⟩

abbrev DomainKey.spec : DomainKey → DomainSpec
  | .nat => registerDomain (IntDomain Nat) .nat rfl IntDomain.memberDecidable unsignedInfo
  | .int => registerDomain (IntDomain Int) .int rfl IntDomain.memberDecidable signedInfo
  | .natList => registerDomain (VectorDomain (IntDomain Nat)) .natList
      rfl intListMemberDecidable unsignedVectorInfo
  | .intList => registerDomain (VectorDomain (IntDomain Int)) .intList
      rfl intListMemberDecidable signedVectorInfo
  | .f64Array => registerDomain FloatArrayDomain .f64Array
      rfl FloatArrayDomain.memberDecidable floatArrayInfo
  | .bool => registerDomain BoolDomain .bool rfl (fun _ _ => isTrue True.intro) (fun _ => {})
  | .rat => registerDomain RatDomain .rat rfl RatDomain.memberDecidable (fun d => {
      lower := d.bounds.lower.map (fun q => ⟨.rat,q⟩)
      upper := d.bounds.upper.map (fun q => ⟨.rat,q⟩) })
  | .float => registerDomain (FloatDomain Float) .float
      rfl (FloatDomain.memberDecidable Float.isNaN · ·) (fun d => {
        lower := d.bounds.lower.map (fun x => ⟨.float,x⟩)
        upper := d.bounds.upper.map (fun x => ⟨.float,x⟩)
        nan := d.nan })

  | .float32 => registerDomain (FloatDomain Float32) .float32
      rfl (FloatDomain.memberDecidable Float32.isNaN · ·) (fun d => {
        lower := d.bounds.lower.map (fun x => ⟨.float32,x⟩)
        upper := d.bounds.upper.map (fun x => ⟨.float32,x⟩)
        nan := d.nan })
  | .f32List => registerDomain (VectorDomain (FloatDomain Float32)) .f32List rfl
      (fun d xs => d.memberDecidable
        (FloatDomain.memberDecidable Float32.isNaN d.elementDomain) xs)
      (fun d => {
        lower := d.elementDomain.bounds.lower.map (fun x => ⟨.float32,x⟩)
        upper := d.elementDomain.bounds.upper.map (fun x => ⟨.float32,x⟩)
        nan := d.elementDomain.nan
        size := d.size })

structure MetricSpec where
  M : Type
  inst : Metric M
  eq : DecidableEq M
  distance : Code
  distance_eq : @Metric.Distance M inst = distance.denote
  tag : UInt64
  value : M

abbrev registerMetric (M : Type) [mi : Metric M] [me : DecidableEq M]
    (distance : Code) (hd : Metric.Distance M = distance.denote) (tag : UInt64)
    (value : M) : MetricSpec :=
  ⟨M,mi,me,distance,hd,tag,value⟩

abbrev MetricKey.spec : MetricKey → MetricSpec
  | .absoluteNat => registerMetric (AbsoluteDistance Nat) .nat rfl 0 .unit
  | .absoluteFloat => registerMetric (AbsoluteDistance Float) .float rfl 8 .unit
  | .absoluteRat => registerMetric (AbsoluteDistance Rat) .radius rfl 10 .unit
  | .directional => registerMetric DirectionalDistance (.pair .nat .nat) rfl 1 .unit
  | .length => registerMetric LengthDistance .nat rfl 2 .unit
  | .symmetric => registerMetric SymmetricDistance .nat rfl 7 .unit
  | .l1Nat => registerMetric (L1Distance Nat) .nat rfl 4 .unit
  | .l1Float => registerMetric (L1Distance Float) .float rfl 9 .unit
  | .l2Float => registerMetric (L2Distance Float) .float rfl 5 .unit
  | .discrete => registerMetric DiscreteDistance .bool rfl 6 .unit

/-- A single metric selector namespace for every foreign domain constructor. -/
def MetricKey.ofSelector : UInt8 → Option MetricKey
  | 0 => some .absoluteNat
  | 1 => some .directional
  | 2 => some .length
  | 4 => some .l1Nat
  | 5 => some .l2Float
  | 6 => some .discrete
  | 7 => some .symmetric
  | 8 => some .absoluteFloat
  | 9 => some .l1Float
  | 10 => some .absoluteRat
  | _ => none

abbrev SpaceKey.D (k : SpaceKey) : Type := k.domain.spec.D
abbrev SpaceKey.M (k : SpaceKey) : Type := k.metric.spec.M
abbrev SpaceKey.domainInst (k : SpaceKey) : Domain k.D := k.domain.spec.inst
abbrev SpaceKey.metricInst (k : SpaceKey) : Metric k.M := k.metric.spec.inst

/-- Resolve canonical space semantics at elaboration, using the existing
    instances (including generic instances). Unsupported combinations have
    an uninhabited compatibility condition: neither a packed space nor a
    typed computation can certify one. No runtime instance search. -/
abbrev SpaceKey.spaceInst (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := by
  rcases k with ⟨d,m⟩
  cases d <;> cases m <;>
    first
    | exact inferInstance
    | exact { compatible := fun _ _ => False, close := fun _ _ _ _ _ => False }

def SpaceKey.domainEq (k : SpaceKey) : DecidableEq k.D := k.domain.spec.eq
def SpaceKey.metricEq (k : SpaceKey) : DecidableEq k.M := k.metric.spec.eq
abbrev SpaceKey.code (k : SpaceKey) : Code := k.domain.spec.code
abbrev SpaceKey.distance (k : SpaceKey) : Code := k.metric.spec.distance

theorem SpaceKey.carrier_eq (k : SpaceKey) :
    @Domain.Carrier k.D k.domainInst = k.code.denote := k.domain.spec.carrier_eq

theorem SpaceKey.distance_eq (k : SpaceKey) :
    @Metric.Distance k.M k.metricInst = k.distance.denote := k.metric.spec.distance_eq

abbrev SpaceKey.Trans (i o : SpaceKey) :=
  @Transformation i.D i.M o.D o.M i.domainInst i.metricInst i.spaceInst o.domainInst o.metricInst o.spaceInst

abbrev SpaceKey.Meas (i : SpaceKey) (a : Type) :=
  @Measurement i.D i.M a i.domainInst i.metricInst i.spaceInst

def SpaceKey.accepts (k : SpaceKey) (d : k.D) (x : @Domain.Carrier k.D k.domainInst) : Bool :=
  @decide (@Domain.member k.D k.domainInst d x) (k.domain.spec.memberDecidable d x)

/-- The type indices carry the selected instances, including when a
    concrete space key is only known at runtime. Keep this dispatch local. -/
local instance (k : SpaceKey) : Domain k.D := k.domainInst
local instance (k : SpaceKey) : Metric k.M := k.metricInst
local instance (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

/-- A runtime space carries the actual descriptors and their compatibility,
    independently of any transformation or measurement. -/
structure PackedSpace where
  kind : SpaceKey
  domain : kind.D
  metric : kind.M
  compatible : MetricSpace.compatible domain metric

/-- The canonical compatibility proposition determines whether a domain
    and metric may be combined. -/
def SpaceKey.compatibleDecidable (k : SpaceKey) (d : k.D) (m : k.M) :
    Decidable (MetricSpace.compatible d m) := by
  rcases k with ⟨dk,mk⟩
  cases dk <;> cases mk <;>
    first
    | exact isTrue True.intro
    | exact isFalse (fun h => h)
    | change Decidable (_ = false)
      infer_instance

def makeSpace (dk : DomainKey) (d : dk.spec.D) (selector : UInt8) : Option PackedSpace := do
  let mk ← MetricKey.ofSelector selector
  let k : SpaceKey := ⟨dk,mk⟩
  let domain : k.D := d
  let m : k.M := mk.spec.value
  letI := k.compatibleDecidable domain m
  if h : @MetricSpace.compatible k.D k.M k.domainInst k.metricInst k.spaceInst domain m then
    some ⟨k,domain,m,h⟩
  else none

def PackedSpace.info (s : PackedSpace) : DomainInfo := s.kind.domain.spec.info s.domain

@[export odp_lean_space_member]
def ffiSpaceMember (s : PackedSpace) (v : Value) : Option UInt64 := do
  let raw ← v.as s.kind.code
  return if s.kind.accepts s.domain (cast s.kind.carrier_eq.symm raw) then 1 else 0

@[export odp_lean_space_carrier_tag]
def ffiSpaceCarrierTag (s : PackedSpace) : Option UInt64 := some s.kind.code.tag

@[export odp_lean_space_distance_tag]
def ffiSpaceDistanceTag (s : PackedSpace) : Option UInt64 := some s.kind.distance.tag

@[export odp_lean_space_metric_tag]
def ffiSpaceMetricTag (s : PackedSpace) : Option UInt64 := some s.kind.metric.spec.tag

@[export odp_lean_space_lower]
def ffiSpaceLower (s : PackedSpace) : Option Value := s.info.lower

@[export odp_lean_space_upper]
def ffiSpaceUpper (s : PackedSpace) : Option Value := s.info.upper

@[export odp_lean_space_size]
def ffiSpaceSize (s : PackedSpace) : Option Value :=
  s.info.size.map (fun n => ⟨.nat,n⟩)

@[export odp_lean_space_integer_width]
def ffiSpaceIntegerWidth (s : PackedSpace) : Option UInt64 := some s.info.integerWidth

@[export odp_lean_space_nan]
def ffiSpaceNan (s : PackedSpace) : Option UInt64 := some (if s.info.nan then 1 else 0)

def PackedSpace.identity (s : PackedSpace) : s.kind.Trans s.kind :=
  OpenDP.identity s.domain s.metric s.compatible

def PackedSpace.same (s t : PackedSpace) : Bool :=
  if h : s.kind = t.kind then
    letI := t.kind.domainEq
    letI := t.kind.metricEq
    decide ((h ▸ s.domain) = t.domain ∧ (h ▸ s.metric) = t.metric)
  else false

structure Packed where
  input : SpaceKey
  output : SpaceKey
  value : input.Trans output

def SpaceKey.mismatch (a b : SpaceKey) : Error :=
  if a.domain = b.domain then .metricMismatch else .domainMismatch

def Packed.chain (p q : Packed) : Except Error Packed :=
  if h : p.output = q.input then
    letI := q.input.domainEq
    letI := q.input.metricEq
    let f : p.input.Trans q.input := h ▸ p.value
    if hd : f.outputDomain = q.value.inputDomain then
      if hm : f.outputMetric = q.value.inputMetric then
        .ok ⟨p.input,q.output,chainCompatible f q.value hd hm⟩
      else .error .metricMismatch
    else .error .domainMismatch
  else .error (p.output.mismatch q.input)

def Packed.invoke (p : Packed) (v : Value) : Option Value := do
  let raw ← v.as p.input.code
  let x := cast p.input.carrier_eq.symm raw
  if p.input.accepts p.value.inputDomain x then
    some ⟨p.output.code, cast p.output.carrier_eq (p.value.eval x)⟩
  else none

def Value.validDistance : Value → Bool
  | ⟨.float,x⟩ => decide (0 ≤ x)
  | ⟨.radius,x⟩ => decide (0 ≤ x)
  | _ => true

def Value.readDistance (d : Value) (code : Code) : Except Error code.denote := do
  let raw ← d.read code
  if !d.validDistance then throw .invalidDistance
  return raw

def Packed.map (p : Packed) (d : Value) : Except Error Value := do
  let raw ← d.readDistance p.input.distance
  let result : Value := ⟨p.output.distance,
    cast p.output.distance_eq (p.value.map (cast p.input.distance_eq.symm raw))⟩
  if !result.validDistance then throw .numericError
  return result

def Value.distanceLE (a b : Value) : Option Bool :=
  match a with
  | ⟨.nat,x⟩ => (b.as .nat).map (fun y => decide (x ≤ y))
  | ⟨.bool,x⟩ => (b.as .bool).map (fun y => !x || y)
  | ⟨.radius,x⟩ => (b.as .radius).map (fun y => decide (0 ≤ x ∧ x ≤ y))
  | ⟨.float,x⟩ => (b.as .float).map (fun y => decide (0 ≤ x ∧ x ≤ y))
  | ⟨.pair .nat .nat,x⟩ =>
    (b.as (.pair .nat .nat)).map (fun y => decide (x.1 ≤ y.1 ∧ x.2 ≤ y.2))
  | _ => none

/-- Internal coordinate types, including the exact binary64 release model.
    Reification keeps the bulk plan in Type rather than Type 1. -/
inductive BulkCarrier where
  | nat
  | int
  | float
  | binary64
  | float32
  | binary32

abbrev BulkCarrier.denote : BulkCarrier → Type
  | .nat => Nat
  | .int => Int
  | .float => Float
  | .binary64 => Numerics.Binary64
  | .float32 => Float32
  | .binary32 => FloatLib.Floats.Formats.BinaryInterchange.Model Numerics.release32.val

structure BulkRelease (A : Type) where
  X : BulkCarrier
  Y : BulkCarrier
  draw : X.denote → Sampler Y.denote
  xs : List X.denote
  finish : List Y.denote → A

def BulkRelease.eval (p : BulkRelease A) : Sampler A :=
  Sampler.map p.finish (Sampler.traverse p.draw p.xs)

def BulkRelease.runBuffered (p : BulkRelease A) (h : IO.FS.Handle)
    (c : Compact.Cursor) : IO (A × Compact.Cursor) := do
  let (xs,d) ← Sampler.runBufferedTraverse p.draw p.xs h c
  return (p.finish xs,d)

structure PackedMeasurement where
  input : SpaceKey
  output : Code
  value : input.Meas output.denote
  bulk : Option {plan : Domain.Carrier input.D → BulkRelease output.denote //
    ∀ x, (plan x).eval = value.eval x} := none

def Packed.thenMeasurement (p : Packed) (q : PackedMeasurement) : Except Error PackedMeasurement :=
  if h : p.output = q.input then
    letI := q.input.domainEq
    letI := q.input.metricEq
    let f : p.input.Trans q.input := h ▸ p.value
    if hd : f.outputDomain = q.value.inputDomain then
      if hm : f.outputMetric = q.value.inputMetric then
        .ok { input := p.input, output := q.output,
              value := thenMeasurementCompatible f q.value hd hm
              bulk := q.bulk.map fun b =>
                ⟨fun x => b.val (f.eval x), fun x => b.property (f.eval x)⟩ }
      else .error .metricMismatch
    else .error .domainMismatch
  else .error (p.output.mismatch q.input)

def PackedMeasurement.pair (p q : PackedMeasurement) : Except Error PackedMeasurement :=
  if h : p.input = q.input then
    letI := q.input.domainEq
    letI := q.input.metricEq
    let f : q.input.Meas p.output.denote := h ▸ p.value
    if hd : f.inputDomain = q.value.inputDomain then
      if hm : f.inputMetric = q.value.inputMetric then
        .ok { input := q.input, output := .pair p.output q.output,
              value := pairMeasurementCompatible f q.value hd hm }
      else .error .metricMismatch
    else .error .domainMismatch
  else .error (p.input.mismatch q.input)

def PackedMeasurement.prepare (p : PackedMeasurement) (v : Value) :
    Option (Domain.Carrier p.input.D) := do
  let raw ← v.as p.input.code
  let x := cast p.input.carrier_eq.symm raw
  if p.input.accepts p.value.inputDomain x then some x else none

/-- The equality witness ensures the optimized execution cannot change the
    sampler whose law is used by the measurement's privacy proof. -/
def packVector (k : SpaceKey) (out : Code) (X Y : BulkCarrier)
    (m : k.Meas out.denote) (draw : X.denote → Sampler Y.denote)
    (xs : Domain.Carrier k.D → List X.denote)
    (finish : List Y.denote → out.denote)
    (he : ∀ x, m.eval x = Sampler.map finish (Sampler.traverse draw (xs x))) :
    PackedMeasurement :=
  { input := k, output := out, value := m
    bulk := some ⟨fun x => ⟨X,Y,draw,xs x,finish⟩, fun x => (he x).symm⟩ }

def PackedMeasurement.map (p : PackedMeasurement) (d : Value) : Except Error Value := do
  let raw ← d.readDistance p.input.distance
  return ⟨.guarantee, p.value.map (cast p.input.distance_eq.symm raw)⟩

def Packed.inputSpace (p : Packed) : PackedSpace :=
  ⟨p.input,p.value.inputDomain,p.value.inputMetric,p.value.inputCompatible⟩

def Packed.outputSpace (p : Packed) : PackedSpace :=
  ⟨p.output,p.value.outputDomain,p.value.outputMetric,p.value.outputCompatible⟩

def PackedMeasurement.inputSpace (p : PackedMeasurement) : PackedSpace :=
  ⟨p.input,p.value.inputDomain,p.value.inputMetric,p.value.inputCompatible⟩

def PackedSpace.packIdentity (s : PackedSpace) : Packed :=
  ⟨s.kind,s.kind,s.identity⟩

/-- A foreign deterministic callback returns an asserted value, not a proof. -/
abbrev ForeignCallback := Value → Option Value

/-- Dynamic execution has an explicit extrinsic case. The verified case still
    uses the original dependent, proof-carrying representation. -/
inductive RuntimeTransformation where
  | verified (p : Packed)
  | extrinsic (input output : PackedSpace) (eval : ForeignCallback)
      (map : Value → Except Error Value) (trust : UInt64)

def RuntimeTransformation.inputSpace : RuntimeTransformation → PackedSpace
  | .verified p => p.inputSpace
  | .extrinsic s _ _ _ _ => s

def RuntimeTransformation.outputSpace : RuntimeTransformation → PackedSpace
  | .verified p => p.outputSpace
  | .extrinsic _ s _ _ _ => s

def RuntimeTransformation.trust : RuntimeTransformation → UInt64
  | .verified _ => 0
  | .extrinsic _ _ _ _ t => t

def RuntimeTransformation.invoke : RuntimeTransformation → ForeignCallback
  | .verified p => p.invoke
  | .extrinsic _ _ f _ _ => f

def RuntimeTransformation.map : RuntimeTransformation → Value → Except Error Value
  | .verified p => p.map
  | .extrinsic _ _ _ f _ => f

def PackedSpace.checkCompatible (s t : PackedSpace) : Except Error Unit :=
  if h : s.kind = t.kind then
    letI := t.kind.domainEq
    letI := t.kind.metricEq
    if (h ▸ s.domain) = t.domain then
      if (h ▸ s.metric) = t.metric then .ok () else .error .metricMismatch
    else .error .domainMismatch
  else .error (s.kind.mismatch t.kind)

def RuntimeTransformation.chain (p q : RuntimeTransformation) : Except Error RuntimeTransformation :=
  match p,q with
  | .verified a,.verified b => RuntimeTransformation.verified <$> a.chain b
  | _,_ => do
    p.outputSpace.checkCompatible q.inputSpace
    return .extrinsic p.inputSpace q.outputSpace
      (fun x => (p.invoke x).bind q.invoke)
      (fun d => (p.map d).bind q.map)
      (p.trust ||| q.trust)

def RuntimeTransformation.check (p : RuntimeTransformation) (dIn dOut : Value) : Except Error UInt64 := do
  let _ ← dOut.readDistance p.outputSpace.kind.distance
  let actual ← p.map dIn
  let some ok := actual.distanceLE dOut | throw .type
  return if ok then 1 else 0

@[export odp_lean_make_extrinsic_transformation]
def ffiMakeExtrinsicTransformation (input output : PackedSpace)
    (eval map : ForeignCallback) (trust : UInt64) : Option RuntimeTransformation :=
  if trust == 1 || trust == 2 then
    some (.extrinsic input output
      (fun x => do
        if (ffiSpaceMember input x) != some 1 then none else
        let y ← eval x
        if (ffiSpaceMember output y) == some 1 then some y else none)
      (fun d => do
        let _ ← d.readDistance input.kind.distance
        let some r := map d | throw .callback
        let _ ← r.readDistance output.kind.distance
        return r)
      trust)
  else none

/-- Foreign preprocessing may precede a verified measurement. Its map and
    execution are composed without manufacturing a proof for the result. -/
inductive RuntimeMeasurement where
  | verified (p : PackedMeasurement)
  | extrinsic (input : PackedSpace) (eval : Value → IO (Option Value))
      (map : Value → Except Error Value) (trust : UInt64)

def RuntimeMeasurement.inputSpace : RuntimeMeasurement → PackedSpace
  | .verified p => p.inputSpace
  | .extrinsic s _ _ _ => s

def RuntimeMeasurement.trust : RuntimeMeasurement → UInt64
  | .verified _ => 0
  | .extrinsic _ _ _ t => t

def RuntimeMeasurement.map : RuntimeMeasurement → Value → Except Error Value
  | .verified p => p.map
  | .extrinsic _ _ f _ => f

@[export odp_lean_dyn_input_space]
def ffiDynInputSpace (p : RuntimeTransformation) : PackedSpace := p.inputSpace

@[export odp_lean_dyn_output_space]
def ffiDynOutputSpace (p : RuntimeTransformation) : PackedSpace := p.outputSpace

@[export odp_lean_measure_input_space]
def ffiMeasureInputSpace (p : RuntimeMeasurement) : PackedSpace := p.inputSpace

@[export odp_lean_dyn_trust]
def ffiDynTrust (p : RuntimeTransformation) : Option UInt64 := some p.trust

@[export odp_lean_measure_trust]
def ffiMeasureTrust (p : RuntimeMeasurement) : Option UInt64 := some p.trust

@[export odp_lean_space_identity]
def ffiSpaceIdentity (s : PackedSpace) : RuntimeTransformation := .verified s.packIdentity

@[export odp_lean_space_equal]
def ffiSpaceEqual (s t : PackedSpace) : Option UInt64 :=
  some (if s.same t then 1 else 0)

@[export odp_lean_dyn_chain]
def ffiChain (p q : RuntimeTransformation) : Except UInt64 RuntimeTransformation :=
  (p.chain q).mapError Error.code

@[export odp_lean_dyn_invoke]
def ffiInvoke (p : RuntimeTransformation) (v : Value) : Option Value := p.invoke v

@[export odp_lean_dyn_map]
def ffiMap (p : RuntimeTransformation) (d : Value) : Except UInt64 Value := (p.map d).mapError Error.code

@[export odp_lean_dyn_check]
def ffiCheck (p : RuntimeTransformation) (dIn dOut : Value) : Except UInt64 UInt64 :=
  (p.check dIn dOut).mapError Error.code

/-- Public binary64 parameters enter through their exact bit patterns. -/
@[export odp_lean_make_rr]
def ffiMakeRR (bits : UInt64) : Option RuntimeMeasurement := do
  let m ← makeRandomizedResponseBool (Float.ofBits bits)
  return .verified ⟨⟨.bool,.discrete⟩, .bool, m, none⟩

open FloatLib.Floats.Formats.BinaryInterchange

/-- Parse the public scale once. Distribution and space selection do not
    change the exact parameter passed to the sampling kernel. -/
def ffiMakeNoise (gaussian : Bool) (s : PackedSpace) (bits : UInt64) :
    Option PackedMeasurement := do
  let scale ← decodeFloat (Float.ofBits bits)
  if hs : 0 < scale then
    have hn : 0 < scale.num.toNat := by
      have h : 0 < scale.num := by exact?
      omega
    let num := scale.num.toNat
    let den := scale.den
    let hd := scale.den_pos
    let lap := laplaceAt num den hn hd
    let gau := gaussianAt num den hn hd
    match s with
    | ⟨⟨.nat,.absoluteNat⟩,d,m,_⟩ =>
      some ⟨⟨.nat,.absoluteNat⟩,.nat,
        if gaussian then makeDiscreteGaussian d m num den hn hd
        else makeDiscreteLaplace d m num den hn hd,none⟩
    | ⟨⟨.int,.absoluteNat⟩,d,m,_⟩ =>
      some ⟨⟨.int,.absoluteNat⟩,.int,
        if gaussian then makeDiscreteGaussian d m num den hn hd
        else makeDiscreteLaplace d m num den hn hd,none⟩
    | ⟨⟨.nat,.absoluteFloat⟩,d,m,_⟩ =>
      let p := if gaussian then makeDiscreteGaussian d .unit num den hn hd
               else makeDiscreteLaplace d .unit num den hn hd
      some ⟨⟨.nat,.absoluteFloat⟩,.nat,
        p.withDistance m integralFloatRadius True.intro
          (fun _ _ _ _ hr h => floatIntegralClose_of_some hr h),none⟩
    | ⟨⟨.int,.absoluteFloat⟩,d,m,_⟩ =>
      let p := if gaussian then makeDiscreteGaussian d .unit num den hn hd
               else makeDiscreteLaplace d .unit num den hn hd
      some ⟨⟨.int,.absoluteFloat⟩,.int,
        p.withDistance m integralFloatRadius True.intro
          (fun _ _ _ _ hr h => floatIntegralClose_of_some hr h),none⟩
    | ⟨⟨.natList,.l1Nat⟩,d,m,_⟩ =>
      if gaussian then none else
        some (packVector ⟨.natList,.l1Nat⟩ .natList .nat .int
          (makeVectorLaplace d m num den hn hd) (fun a => lap (Int.ofNat a))
          id (vectorReleaseFinish d) (fun _ => rfl))
    | ⟨⟨.intList,.l1Nat⟩,d,m,_⟩ =>
      if gaussian then none else
        some (packVector ⟨.intList,.l1Nat⟩ .intList .int .int
          (makeVectorLaplace d m num den hn hd) lap
          id (vectorReleaseFinish d) (fun _ => rfl))
    | ⟨⟨.natList,.l1Float⟩,d,m,_⟩ =>
      if gaussian then none else
        some (packVector ⟨.natList,.l1Float⟩ .natList .nat .int
          (makeVectorLaplaceFloatDistance d m num den hn hd) (fun a => lap (Int.ofNat a))
          id (vectorReleaseFinish d) (fun _ => rfl))
    | ⟨⟨.intList,.l1Float⟩,d,m,_⟩ =>
      if gaussian then none else
        some (packVector ⟨.intList,.l1Float⟩ .intList .int .int
          (makeVectorLaplaceFloatDistance d m num den hn hd) lap
          id (vectorReleaseFinish d) (fun _ => rfl))
    | ⟨⟨.natList,.l2Float⟩,d,m,_⟩ =>
      if !gaussian then none else
        some (packVector ⟨.natList,.l2Float⟩ .natList .nat .int
          (makeVectorGaussian d m num den hn hd) (fun a => gau (Int.ofNat a))
          id (vectorReleaseFinish d) (fun _ => rfl))
    | ⟨⟨.intList,.l2Float⟩,d,m,_⟩ =>
      if !gaussian then none else
        some (packVector ⟨.intList,.l2Float⟩ .intList .int .int
          (makeVectorGaussian d m num den hn hd) gau
          id (vectorReleaseFinish d) (fun _ => rfl))
    | ⟨⟨.f64Array,.l1Float⟩,d,m,hc⟩ =>
      if gaussian then none else
        some (packVector ⟨.f64Array,.l1Float⟩ .f64Array .float .binary64
          (makeFloatVectorLaplace d m hc scale hs) (floatRelease false scale)
          (fun x => x.data.toList) (fun zs => (zs.map Numerics.toFloat).toFloatArray)
          (fun _ => rfl))
    | ⟨⟨.f64Array,.l2Float⟩,d,m,hc⟩ =>
      if !gaussian then none else
        some (packVector ⟨.f64Array,.l2Float⟩ .f64Array .float .binary64
          (makeFloatVectorGaussian d m hc scale hs) (floatRelease true scale)
          (fun x => x.data.toList) (fun zs => (zs.map Numerics.toFloat).toFloatArray)
          (fun _ => rfl))
    | ⟨⟨.rat,.absoluteRat⟩,d,m,_⟩ =>
      let p := if gaussian then makeContinuousGaussian d m scale hs
               else makeContinuousLaplace d m scale hs
      some ⟨⟨.rat,.absoluteRat⟩,.float,p.postprocess Numerics.toFloat,none⟩
    | ⟨⟨.float,.absoluteFloat⟩,d,m,hc⟩ =>
      some ⟨⟨.float,.absoluteFloat⟩,.float,
        makeFloatNoise gaussian d m hc scale hs,none⟩
    | ⟨⟨.float32,.absoluteFloat⟩,d,m,hc⟩ =>
      some ⟨⟨.float32,.absoluteFloat⟩,.float32,
        makeFloatNoise gaussian d m hc scale hs,none⟩
    | ⟨⟨.f32List,.l1Float⟩,d,m,hc⟩ =>
      if gaussian then none else
        some (packVector ⟨.f32List,.l1Float⟩ .f32List .float32 .binary32
          (makeFloatListLaplace d m hc scale hs) (floatRelease false scale)
          id (List.map (FloatCarrier.decode (A := Float32))) (fun _ => rfl))
    | ⟨⟨.f32List,.l2Float⟩,d,m,hc⟩ =>
      if !gaussian then none else
        some (packVector ⟨.f32List,.l2Float⟩ .f32List .float32 .binary32
          (makeFloatListGaussian d m hc scale hs) (floatRelease true scale)
          id (List.map (FloatCarrier.decode (A := Float32))) (fun _ => rfl))
    | _ => none
  else none

@[export odp_lean_make_laplace]
def ffiMakeLaplace (s : PackedSpace) (bits : UInt64) : Option RuntimeMeasurement :=
  RuntimeMeasurement.verified <$> ffiMakeNoise false s bits

@[export odp_lean_make_gaussian]
def ffiMakeGaussian (s : PackedSpace) (bits : UInt64) : Option RuntimeMeasurement :=
  RuntimeMeasurement.verified <$> ffiMakeNoise true s bits

/-- Both verified execution paths retain their original cursor semantics. -/
def PackedMeasurement.invoke (p : PackedMeasurement) (v : Value) : IO (Option Value) := do
  match p.prepare v with
  | none => pure none
  | some x =>
    let h ← IO.FS.Handle.mk "/dev/urandom" .read
    let c : Compact.Cursor := ⟨ByteArray.empty,0,Nat.zero_le _⟩
    let (a,_) ← match p.bulk with
      | none => (p.value.eval x).runBuffered h c
      | some b => (b.val x).runBuffered h c
    return some ⟨p.output,a⟩

def RuntimeMeasurement.invoke : RuntimeMeasurement → Value → IO (Option Value)
  | .verified p => p.invoke
  | .extrinsic _ f _ _ => f

def RuntimeTransformation.thenMeasurement (p : RuntimeTransformation) (q : RuntimeMeasurement) :
    Except Error RuntimeMeasurement :=
  match p,q with
  | .verified a,.verified b => RuntimeMeasurement.verified <$> a.thenMeasurement b
  | _,_ => do
    p.outputSpace.checkCompatible q.inputSpace
    return .extrinsic p.inputSpace (fun x => do
      match p.invoke x with
      | none => pure none
      | some y => q.invoke y)
      (fun d => (p.map d).bind q.map) (p.trust ||| q.trust)

def RuntimeMeasurement.pair (p q : RuntimeMeasurement) : Except Error RuntimeMeasurement :=
  match p,q with
  | .verified a,.verified b => RuntimeMeasurement.verified <$> a.pair b
  | _,_ => do
    p.inputSpace.checkCompatible q.inputSpace
    return .extrinsic p.inputSpace (fun x => do
      let some a ← p.invoke x | pure none
      let some b ← q.invoke x | pure none
      return some (a.pair b))
      (fun d => do
        let a ← p.map d
        let b ← q.map d
        let ga ← a.read .guarantee
        let gb ← b.read .guarantee
        return ⟨.guarantee, ga.product gb⟩) (p.trust ||| q.trust)

@[export odp_lean_then_measurement]
def ffiThenMeasurement (p : RuntimeTransformation) (q : RuntimeMeasurement) :
    Except UInt64 RuntimeMeasurement := (p.thenMeasurement q).mapError Error.code

@[export odp_lean_measure_pair]
def ffiMeasurePair (p q : RuntimeMeasurement) : Except UInt64 RuntimeMeasurement :=
  (p.pair q).mapError Error.code

@[export odp_lean_measure_invoke]
def ffiMeasureInvoke (p : RuntimeMeasurement) (v : Value) : IO (Option Value) := p.invoke v

@[export odp_lean_measure_map]
def ffiMeasureMap (p : RuntimeMeasurement) (d : Value) : Except UInt64 Value := (p.map d).mapError Error.code

/-- Initialize an independent-composition accountant on a public order grid.
    All subsequent updates use this same grid. -/
@[export odp_lean_accountant_new]
def ffiAccountantNew (v grid : Value) : Option Value := do
  let g ← v.as .guarantee
  let xs ← grid.as .f64Array
  let orders := xs.data.map Numerics.ofFloat
  if orders.isEmpty || !(orders.all fun x =>
    match FloatLib.Floats.Formats.BinaryInterchange.Model.toRat? x with
    | some a => decide (1 < a)
    | none => false) then none
  else some ⟨.accountant, ⟨orders,g.accountant orders⟩⟩

/-- Functional update; the previous accountant remains available. -/
@[export odp_lean_accountant_add]
def ffiAccountantAdd (state v : Value) : Option Value := do
  let ⟨orders,a⟩ ← state.as .accountant
  let g ← v.as .guarantee
  return ⟨.accountant,⟨orders,a.add g⟩⟩

/-- A snapshot uses the ordinary guarantee reporting ABI. -/
@[export odp_lean_accountant_guarantee]
def ffiAccountantGuarantee (state : Value) : Option Value := do
  let ⟨_,a⟩ ← state.as .accountant
  return ⟨.guarantee,a.representation⟩

/-- Validate the interchange before constructing the dependent curve result. -/
def foreignCurve (callback : ForeignCallback) (profile : Bool) : Curve := fun xs => do
  if !(xs.all fun x =>
    if profile then !Model.isNaN x && decide (0 ≤ Numerics.toFloat x)
    else match Model.toRat? x with
      | some a => decide (1 < a)
      | none => false) then none else
  let v ← callback ⟨.f64Array, ⟨xs.map Numerics.toFloat⟩⟩
  let a ← v.as .f64Array
  let ys := a.data.map Numerics.ofFloat
  if h : ys.size = xs.size then
    if ys.all (fun y => !Model.isNaN y &&
        (if profile then decide (Numerics.toFloat y ≤ 0)
         else decide (0 ≤ Numerics.toFloat y))) then
      some ⟨ys,h⟩
    else none
  else none

/-- Attach an extrinsic curve to a standalone guarantee. Nothing here proves
    that the guarantee holds for any particular pair of laws. -/
@[export odp_lean_guarantee_with_curve]
def ffiGuaranteeWithCurve (v : Value) (callback : ForeignCallback)
    (delta : UInt64) (profile : UInt8) : Option Value := do
  let g ← v.as .guarantee
  let d ← Model.toRat? (Numerics.ofFloat (Float.ofBits delta))
  if d < 0 ∨ 1 < d then none else
  match profile with
  | 0 =>
    let b : RenyiRepresentation := ⟨foreignCurve callback false,d,none⟩
    some ⟨.guarantee, ⟨{ g.forward with renyi := some b }, { g.reverse with renyi := some b }⟩⟩
  | 1 =>
    let b : Profile := ⟨foreignCurve callback true,d⟩
    some ⟨.guarantee, ⟨{ g.forward with profile := some b }, { g.reverse with profile := some b }⟩⟩
  | _ => none

/-- Standalone asserted bounds. These values are not measurement constructors:
    a PackedMeasurement still requires its Lean privacy proof. -/
@[export odp_lean_guarantee_new]
def ffiGuaranteeNew (_ : Unit) : Value :=
  ⟨.guarantee, PrivacyGuarantee.symmetric {}⟩

@[export odp_lean_guarantee_with_approx_dp]
def ffiGuaranteeWithApproxDP (v : Value) (epsilon delta : UInt64) : Option Value := do
  let g ← v.as .guarantee
  let eps := Numerics.ofFloat (Float.ofBits epsilon)
  let e ← Model.toRat? eps
  let d ← Model.toRat? (Numerics.ofFloat (Float.ofBits delta))
  if e < 0 ∨ d < 0 ∨ 1 < d then none else
    let b : ApproxDP := ⟨eps,d⟩
    return ⟨.guarantee, ⟨{ g.forward with approxDP := some b },
      { g.reverse with approxDP := some b }⟩⟩

@[export odp_lean_guarantee_with_zcdp]
def ffiGuaranteeWithZCDP (v : Value) (rho delta : UInt64) : Option Value := do
  let g ← v.as .guarantee
  let r ← Model.toRat? (Numerics.ofFloat (Float.ofBits rho))
  let d ← Model.toRat? (Numerics.ofFloat (Float.ofBits delta))
  if r < 0 ∨ d < 0 ∨ 1 < d then none else
    let b : ZCDPRepresentation := ⟨r,d⟩
    return ⟨.guarantee, ⟨{ g.forward with zcdp := some b },
      { g.reverse with zcdp := some b }⟩⟩

/-- The epsilon budget is supplied as its exact binary64 bits, and slack
    as a public rational numerator and denominator. -/
@[export odp_lean_guarantee_allows]
def ffiGuaranteeAllows (v : Value) (eps num den : UInt64) : Option UInt64 := do
  let g ← v.as .guarantee
  if den == 0 then none else
    let b : ApproxDP := ⟨Numerics.ofFloat (Float.ofBits eps), (num.toNat : Rat) / (den.toNat : Rat)⟩
    some (if g.allows b then 1 else 0)

-- Binary64 probabilities include subnormals and need not fit a u64 denominator.
@[export odp_lean_guarantee_allows_f64]
def ffiGuaranteeAllowsF64 (v : Value) (eps delta : UInt64) : Option UInt64 := do
  let g ← v.as .guarantee
  let d ← Model.toRat? (Numerics.ofFloat (Float.ofBits delta))
  return if g.allows ⟨Numerics.ofFloat (Float.ofBits eps),d⟩ then 1 else 0

/-- Reporting direction: 0 bounds both ordered pairs, 1 is forward, 2 reverse.
    Single-direction reports do not fabricate a symmetric guarantee. -/
def reportCurve (g : PrivacyGuarantee) (direction : UInt8)
    (f : DirectionalGuarantee → Curve) : Option Curve :=
  match direction with
  | 0 => some (symmetricBatch (f g.forward) (f g.reverse))
  | 1 => some (f g.forward)
  | 2 => some (f g.reverse)
  | _ => none

@[export odp_lean_guarantee_log_delta_batch]
def ffiGuaranteeLogDeltaBatch (v eps : Value) (direction : UInt8) : Option Value := do
  let g ← v.as .guarantee
  let xs ← eps.as .f64Array
  let curve ← reportCurve g direction DirectionalGuarantee.logDeltaBatch
  let ys ← curve (xs.data.map Numerics.ofFloat)
  return ⟨.f64Array, ⟨ys.toArray.map Numerics.toFloat⟩⟩

@[export odp_lean_guarantee_tradeoff_batch]
def ffiGuaranteeTradeoffBatch (v alphas : Value) (direction : UInt8) : Option Value := do
  let g ← v.as .guarantee
  let xs ← alphas.as .f64Array
  let inputs := xs.data.map Numerics.ofFloat
  let reverse : PrivacyGuarantee := ⟨g.reverse,g.forward⟩
  let ys ← match direction with
    | 0 => do
      let u ← g.tradeoffBatch inputs
      let w ← reverse.tradeoffBatch inputs
      some (Vector.ofFn fun i => tighterBound u[i.val] w[i.val])
    | 1 => g.tradeoffBatch inputs
    | 2 => reverse.tradeoffBatch inputs
    | _ => none
  return ⟨.f64Array, ⟨ys.toArray.map Numerics.toFloat⟩⟩

@[export odp_lean_guarantee_epsilon_batch]
def ffiGuaranteeEpsilonBatch (v logs : Value) (direction : UInt8) : Option Value := do
  let g ← v.as .guarantee
  let xs ← logs.as .f64Array
  let curve ← reportCurve g direction DirectionalGuarantee.epsilonBatch
  let negInf := Model.negInf FloatFormat.binary64
  let pureBound := match direction with
    | 1 => g.forward.pureBound
    | 2 => g.reverse.pureBound
    | _ => do
      let e ← g.forward.pureBound
      let f ← g.reverse.pureBound
      some (max e f)
  let pureEpsilon := (pureBound.map Numerics.roundUp).getD (Model.posInf FloatFormat.binary64)
  let inputs := xs.data.map Numerics.ofFloat
  let ys ← curve (inputs.map fun l =>
    if l = negInf then Model.posZero FloatFormat.binary64 else l)
  return ⟨.f64Array, ⟨(inputs.zip ys.toArray).map fun (l, e) =>
    Numerics.toFloat (if l = negInf then pureEpsilon else e)⟩⟩

@[export odp_lean_guarantee_epsilon_probability_batch]
def ffiGuaranteeEpsilonProbabilityBatch (v deltas : Value) (direction : UInt8) : Option Value := do
  let g ← v.as .guarantee
  let xs ← deltas.as .f64Array
  let logs ← xs.data.mapM fun x => do
    let d ← Model.toRat? (Numerics.ofFloat x)
    if d < 0 ∨ 1 < d then none
    else some (Numerics.toFloat (if d = 0 then Model.negInf FloatFormat.binary64
      else if d = 1 then Model.posZero FloatFormat.binary64 else Numerics.probabilityLogLower d))
  let result ← ffiGuaranteeEpsilonBatch v ⟨.f64Array, ⟨logs⟩⟩ direction
  let ys ← result.as .f64Array
  let bounds ← (xs.data.zip ys.data).mapM fun (x, y) => do
    let d ← Model.toRat? (Numerics.ofFloat x)
    let direct := match direction with
      | 1 => g.forward.epsilonAtProbabilityDirect d
      | 2 => g.reverse.epsilonAtProbabilityDirect d
      | _ => do
        let a ← g.forward.epsilonAtProbabilityDirect d
        let b ← g.reverse.epsilonAtProbabilityDirect d
        return Model.maximum a b
    return Numerics.toFloat (tighterBound (Numerics.ofFloat y)
      (direct.getD (Model.posInf FloatFormat.binary64)))
  return ⟨.f64Array, ⟨bounds⟩⟩

@[export odp_lean_guarantee_delta_batch]
def ffiGuaranteeDeltaBatch (v eps : Value) (direction : UInt8) : Option Value := do
  let logs ← ffiGuaranteeLogDeltaBatch v eps direction
  let xs ← logs.as .f64Array
  let ys ← xs.data.mapM fun x => do
    let l := Numerics.ofFloat x
    if l = Model.negInf FloatFormat.binary64 then some 0.0
    else
      let q ← Model.toRat? l
      return if 0 ≤ q then 1.0 else Numerics.toFloat (Numerics.probabilityUpper q)
  return ⟨.f64Array, ⟨ys⟩⟩

@[export odp_lean_guarantee_allows_zcdp]
def ffiGuaranteeAllowsZCDP (v : Value) (num den : UInt64) : Option UInt64 := do
  let g ← v.as .guarantee
  if den == 0 then none else
    some (if g.allowsZCDP ((num.toNat : Rat)/(den.toNat : Rat)) then 1 else 0)

@[export odp_lean_guarantee_allows_approx_zcdp]
def ffiGuaranteeAllowsApproxZCDP (v : Value) (rho delta : UInt64) : Option UInt64 := do
  let g ← v.as .guarantee
  let r ← Model.toRat? (Numerics.ofFloat (Float.ofBits rho))
  let d ← Model.toRat? (Numerics.ofFloat (Float.ofBits delta))
  return if g.forward.allowsApproxZCDP r d && g.reverse.allowsApproxZCDP r d then 1 else 0

@[export odp_lean_guarantee_allows_renyi]
def ffiGuaranteeAllowsRenyi (v : Value) (order eps delta : UInt64) : Option UInt64 := do
  let g ← v.as .guarantee
  let a := Numerics.ofFloat (Float.ofBits order)
  let r ← Model.toRat? a
  let e ← Model.toRat? (Numerics.ofFloat (Float.ofBits eps))
  let d ← Model.toRat? (Numerics.ofFloat (Float.ofBits delta))
  if r ≤ 1 ∨ e < 0 ∨ d < 0 ∨ 1 < d then none else
    return if g.forward.allowsRenyiAt a e d && g.reverse.allowsRenyiAt a e d then 1 else 0

@[export odp_lean_value_nat]
def ffiNat (n : UInt64) : Value := ⟨.nat, n.toNat⟩

/-- Signed 64-bit interchange is two's-complement in a UInt64 word.
    The internal carrier remains an unbounded mathematical Int. -/
def intOfBits (bits : UInt64) : Int :=
  let n : Int := Int.ofNat bits.toNat
  if n < 9223372036854775808 then n else n - 18446744073709551616

/-- Public flags: bit 0 denotes a lower bound, bit 1 an upper bound.
    Vector constructors additionally use bit 2 for a known length. -/
def publicBounds [LE A] [DecidableRel ((· ≤ ·) : A → A → Prop)]
    (flags : Nat) (lo hi : A) : Option (Bounds A) :=
  if flags % 4 = 3 ∧ ¬ lo ≤ hi then none
  else some ⟨if flags % 2 = 1 then some lo else none,
             if flags / 2 % 2 = 1 then some hi else none⟩

def publicUnsignedDomain (width : UInt8) (flags : Nat) (lo hi : UInt64) :
    Option (IntDomain Nat) := do
  if width != 0 && !supportedSignedWidth width then none else
  let b ← publicBounds flags lo.toNat hi.toNat
  let d : IntDomain Nat := {carrierBounds := if width == 0 then {} else unsignedCarrierBounds width.toNat}
  if (match b.lower with | none => true | some x => acceptsInt d x) &&
      (match b.upper with | none => true | some x => acceptsInt d x) then
    some {d with bounds := b}
  else none

@[export odp_lean_space_nat]
def ffiSpaceNat (metric width flags : UInt8) (lo hi : UInt64) : Option PackedSpace := do
  if flags.toNat ≥ 4 then none else
  let d ← publicUnsignedDomain width flags.toNat lo hi
  makeSpace .nat d metric

def publicSignedDomain (width : UInt8) (flags : Nat) (lo hi : UInt64) :
    Option (IntDomain Int) := do
  if !supportedSignedWidth width then none else
  let b ← publicBounds flags (intOfBits lo) (intOfBits hi)
  let d : IntDomain Int := {carrierBounds := signedCarrierBounds width.toNat}
  if (match b.lower with | none => true | some x => acceptsInt d x) &&
      (match b.upper with | none => true | some x => acceptsInt d x) then
    some {d with bounds := b}
  else none

@[export odp_lean_space_int]
def ffiSpaceInt (metric width flags : UInt8) (lo hi : UInt64) : Option PackedSpace := do
  if flags.toNat ≥ 4 then none else
  let d ← publicSignedDomain width flags.toNat lo hi
  makeSpace .int d metric

@[export odp_lean_space_nat_vector]
def ffiSpaceNatVector (metric width flags : UInt8) (lo hi size : UInt64) : Option PackedSpace := do
  if flags.toNat ≥ 8 then none else
  let element ← publicUnsignedDomain width flags.toNat lo hi
  let d : VectorDomain (IntDomain Nat) := ⟨element,if flags.toNat ≥ 4 then some size.toNat else none⟩
  makeSpace .natList d metric

@[export odp_lean_space_int_vector]
def ffiSpaceIntVector (metric width flags : UInt8) (lo hi size : UInt64) : Option PackedSpace := do
  if flags.toNat ≥ 8 then none else
  let element ← publicSignedDomain width flags.toNat lo hi
  let d : VectorDomain (IntDomain Int) :=
    ⟨element,if flags.toNat ≥ 4 then some size.toNat else none⟩
  makeSpace .intList d metric

/-- Exact-rational intermediate space for noise addition. -/
@[export odp_lean_space_rat]
def ffiSpaceRat (metric : UInt8) : Option PackedSpace := makeSpace .rat {} metric

@[export odp_lean_value_rat_from_f64_bits]
def ffiRatFromF64Bits (bits : UInt64) : Option Value := do
  let q ← Model.toRat? (Numerics.ofFloat (Float.ofBits bits))
  return ⟨.rat,q⟩

@[export odp_lean_space_bool]
def ffiSpaceBool (metric : UInt8) : Option PackedSpace := makeSpace .bool .all metric

@[export odp_lean_space_f64_array]
def ffiSpaceFloatArray (metric flags nan : UInt8) (lo hi size : UInt64) : Option PackedSpace := do
  if flags.toNat ≥ 8 || nan > 1 then none else
  let l := Float.ofBits lo
  let u := Float.ofBits hi
  if (flags.toNat % 2 = 1 && l.isNaN) || (flags.toNat / 2 % 2 = 1 && u.isNaN) then none else
  let b ← publicBounds flags.toNat l u
  let d : FloatArrayDomain := ⟨⟨b, nan == 1⟩, if flags.toNat ≥ 4 then some size.toNat else none⟩
  makeSpace .f64Array d metric

@[export odp_lean_space_float]
def ffiSpaceFloat (metric flags nan : UInt8) (lo hi : UInt64) : Option PackedSpace := do
  if flags.toNat ≥ 4 || nan > 1 then none else
  let l := Float.ofBits lo
  let u := Float.ofBits hi
  if (flags.toNat % 2 = 1 && l.isNaN) || (flags.toNat / 2 % 2 = 1 && u.isNaN) then none else
  let b ← publicBounds flags.toNat l u
  makeSpace .float ⟨b,nan == 1⟩ metric

def publicFloat32Domain (flags nan : UInt8) (lo hi : UInt64) :
    Option (FloatDomain Float32) := do
  if nan > 1 || lo > 0xffffffff || hi > 0xffffffff then none else
  let l := Float32.ofBits lo.toUInt32
  let u := Float32.ofBits hi.toUInt32
  if (flags.toNat % 2 = 1 && l.isNaN) || (flags.toNat / 2 % 2 = 1 && u.isNaN) then none else
  let b ← publicBounds flags.toNat l u
  return ⟨b,nan == 1⟩

@[export odp_lean_space_float32]
def ffiSpaceFloat32 (metric flags nan : UInt8) (lo hi : UInt64) : Option PackedSpace := do
  if flags.toNat ≥ 4 then none else
  let d ← publicFloat32Domain flags nan lo hi
  makeSpace .float32 d metric

@[export odp_lean_space_f32_list]
def ffiSpaceF32List (metric flags nan : UInt8) (lo hi size : UInt64) : Option PackedSpace := do
  if flags.toNat ≥ 8 then none else
  let element ← publicFloat32Domain flags nan lo hi
  makeSpace .f32List ⟨element,if flags.toNat ≥ 4 then some size.toNat else none⟩ metric

@[export odp_lean_value_float32_bits]
def ffiFloat32Bits (bits : UInt64) : Option Value :=
  if bits > 0xffffffff then none else some ⟨.float32,Float32.ofBits bits.toUInt32⟩

@[export odp_lean_value_as_float32_bits]
def ffiAsFloat32Bits (v : Value) : Option UInt64 := do
  return (← v.as .float32).toBits.toUInt64

@[export odp_lean_value_f32_array]
def ffiF32List (xs : Array UInt64) : Option Value :=
  if xs.any (· > 0xffffffff) then none
  else some ⟨.f32List,xs.toList.map (fun x => Float32.ofBits x.toUInt32)⟩

@[export odp_lean_value_as_f32_array]
def ffiAsF32List (v : Value) : Except UInt64 (Array UInt64) := do
  let xs ← (v.read .f32List).mapError Error.code
  return (xs.map (fun x => x.toBits.toUInt64)).toArray

@[export odp_lean_value_f32_array_len]
def ffiF32ArrayLen (v : Value) : Option UInt64 := do
  let xs ← v.as .f32List
  if xs.length < 18446744073709551616 then some xs.length.toUInt64 else none

@[export odp_lean_value_float_bits]
def ffiFloatBits (bits : UInt64) : Value := ⟨.float,Float.ofBits bits⟩

@[export odp_lean_value_as_float_bits]
def ffiAsFloatBits (v : Value) : Option UInt64 := do
  return (← v.as .float).toBits

@[export odp_lean_value_int64_bits]
def ffiInt64Bits (bits : UInt64) : Value := ⟨.int, intOfBits bits⟩

/-- Bulk interchange uses words, while the internal carrier is mathematical Int. -/
@[export odp_lean_value_int64_array]
def ffiInt64Array (xs : Array UInt64) : Value :=
  ⟨.intList, xs.toList.map intOfBits⟩

@[export odp_lean_value_nat64_array]
def ffiNat64Array (xs : Array UInt64) : Value :=
  ⟨.natList, xs.toList.map UInt64.toNat⟩

@[export odp_lean_value_bool]
def ffiBool (n : UInt8) : Value := ⟨.bool, n != 0⟩

@[export odp_lean_value_pair]
def ffiPair (a b : Value) : Value := a.pair b

@[export odp_lean_value_first]
def ffiFirst (v : Value) : Option Value := v.first

@[export odp_lean_value_second]
def ffiSecond (v : Value) : Option Value := v.second

@[export odp_lean_value_array]
def ffiArray (xs : FloatArray) : Value := ⟨.f64Array, xs⟩

/-- Binary64 radius interchange is exact, including subnormals.
    Reject nonfinite and negative radii rather than silently changing the budget. -/
@[export odp_lean_value_radius]
def ffiRadius (bits : UInt64) : Option Value := do
  let q ← FloatLib.Floats.Formats.BinaryInterchange.Model.toRat?
    (Numerics.ofFloat (Float.ofBits bits))
  if 0 ≤ q then some ⟨.radius,q⟩ else none

@[export odp_lean_value_as_radius]
def ffiAsRadius (v : Value) : Option UInt64 := do
  let q ← v.as .radius
  let x := Numerics.roundUp q
  if 0 ≤ q ∧ FloatLib.Floats.Formats.BinaryInterchange.Model.toRat? x = some q then
    some x.toNatBits.toUInt64
  else none

/-- The mathematical value is retained until lossless foreign interchange. -/
def natToBits (n : Nat) : Except Error UInt64 :=
  if n < 18446744073709551616 then .ok n.toUInt64 else .error .overflow

@[export odp_lean_value_as_nat]
def ffiAsNat (v : Value) : Except UInt64 UInt64 :=
  (v.read .nat >>= natToBits).mapError Error.code

/-- Failure means the already-computed value does not fit signed 64 bits;
    neither sampling nor the privacy map is restricted to that range. -/
def intToBits (n : Int) : Except Error UInt64 :=
  if -9223372036854775808 ≤ n ∧ n < 9223372036854775808 then
    .ok ((if n < 0 then n + 18446744073709551616 else n).toNat.toUInt64)
  else .error .overflow

@[export odp_lean_value_as_int64_bits]
def ffiAsInt64Bits (v : Value) : Except UInt64 UInt64 :=
  (v.read .int >>= intToBits).mapError Error.code

@[export odp_lean_value_as_int64_array]
def ffiAsInt64Array (v : Value) : Except UInt64 (Array UInt64) :=
  (v.read .intList >>= fun xs => List.toArray <$> xs.mapM intToBits).mapError Error.code

@[export odp_lean_value_as_nat64_array]
def ffiAsNat64Array (v : Value) : Except UInt64 (Array UInt64) :=
  (v.read .natList >>= fun xs => List.toArray <$> xs.mapM natToBits).mapError Error.code

@[export odp_lean_value_tag]
def ffiValueTag (v : Value) : Option UInt64 := some v.code.tag

@[export odp_lean_value_array_len]
def ffiValueArrayLen (v : Value) : Option UInt64 := do
  let xs ← v.as .f64Array
  if xs.size < 18446744073709551616 then some xs.size.toUInt64 else none

@[export odp_lean_value_integer_list_len]
def ffiIntegerListLen (v : Value) : Option UInt64 := do
  let n ← match v with
    | ⟨.natList, xs⟩ => some xs.length
    | ⟨.intList, xs⟩ => some xs.length
    | _ => none
  if n < 18446744073709551616 then some n.toUInt64 else none

@[export odp_lean_value_as_bool]
def ffiAsBool (v : Value) : Option UInt64 := do
  let b ← v.as .bool
  return if b then 1 else 0

@[export odp_lean_value_as_array]
def ffiAsArray (v : Value) : Option FloatArray := v.as .f64Array


end OpenDP.Dynamic
