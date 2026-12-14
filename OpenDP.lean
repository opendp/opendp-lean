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
public import OpenDP.AdaptiveFixed
public import OpenDP.PLD.Adaptive
public import OpenDP.AdaptiveRenyi
public import OpenDP.Queryable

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
  | failedFunction
  | entropy
  | interrupted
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
  | .failedFunction => 12
  | .entropy => 13
  | .interrupted => 14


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
  | lInfNat (monotonic : Bool)
  | lInfFloat (monotonic : Bool)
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
  lower : Option (Σ c : Code, c.denote) := none
  upper : Option (Σ c : Code, c.denote) := none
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
  | .lInfNat b => registerMetric (LInfDistance Nat) .nat rfl (if b then 12 else 11) ⟨b⟩
  | .lInfFloat b => registerMetric (LInfDistance Float) .float rfl (if b then 14 else 13) ⟨b⟩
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
  | 11 => some (.lInfNat false)
  | 12 => some (.lInfNat true)
  | 13 => some (.lInfFloat false)
  | 14 => some (.lInfFloat true)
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

/-- A completed release commits its unused cursor. Foreign execution is
    outside the replayable finite-tape sampler. -/
abbrev Release := ReaderT IO.FS.Handle (StateT Compact.Cursor (EIO Error))

def Error.ofEntropyError : IO.Error → Error
  | .interrupted .. => .interrupted
  | _ => .entropy

abbrev SpaceKey.VerifiedTrans (i o : SpaceKey) :=
  @VerifiedTransformation i.D i.M o.D o.M i.domainInst i.metricInst i.spaceInst o.domainInst o.metricInst o.spaceInst

abbrev SpaceKey.VerifiedMeas (i : SpaceKey) (a : Type) :=
  @VerifiedMeasurement i.D i.M a i.domainInst i.metricInst i.spaceInst

abbrev SpaceKey.Trans (i o : SpaceKey) :=
  @Transformation i.D i.M o.D o.M (Except Error) i.domainInst i.metricInst i.spaceInst o.domainInst o.metricInst o.spaceInst

abbrev SpaceKey.Meas (i : SpaceKey) (a : Type) :=
  @Measurement i.D i.M a (Except Error) Release i.domainInst i.metricInst i.spaceInst

def DomainKey.accepts (k : DomainKey) (d : k.spec.D)
    (x : @Domain.Carrier k.spec.D k.spec.inst) : Bool :=
  @decide (@Domain.member k.spec.D k.spec.inst d x) (k.spec.memberDecidable d x)

def SpaceKey.accepts (k : SpaceKey) (d : k.D) (x : @Domain.Carrier k.D k.domainInst) : Bool :=
  k.domain.accepts d x

/-- The type indices carry the selected instances, including when a
    concrete space key is only known at runtime. Keep this dispatch local. -/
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
  private distance : Metric.Distance input.kind.M
  private reserve : PrivacyGuarantee → BaseIO (Option (BaseIO Unit))

/-- Typed data and heterogeneous releases. Input carrier codes do not
    need to describe the shape of every composite release. -/
inductive Value where
  | mk (code : Code) (data : code.denote)
  | list (values : Array Value)
  | product (left right : Value)
  | queryable (state : PackedQueryable)

def Value.as (v : Value) (c : Code) : Option c.denote :=
  match v with
  | .mk k x => if h : k = c then some (h ▸ x) else none
  | _ => none

def Value.read (v : Value) (c : Code) : Except Error c.denote :=
  match v.as c with
  | some x => .ok x
  | none => .error .type

def Value.pair (a b : Value) : Value :=
  match a,b with
  | .mk ca x,.mk cb y => .mk (.pair ca cb) (x,y)
  | _,_ => .product a b

def Value.first : Value → Option Value
  | .mk (.pair a _) (x, _) => some (.mk a x)
  | .product a _ => some a
  | _ => none

def Value.second : Value → Option Value
  | .mk (.pair _ b) (_, y) => some (.mk b y)
  | .product _ b => some b
  | _ => none

def Value.tag : Value → UInt64
  | .mk c _ => c.tag
  | .product _ _ => 8
  | .list _ => 14
  | .queryable _ => 15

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

@[export odp_lean_space_new]
def ffiSpaceNew (d : PackedDomain) (metric : UInt8) : Option PackedSpace :=
  makeSpace d.kind d.domain metric

@[export odp_lean_domain_carrier_tag]
def ffiDomainCarrierTag (d : PackedDomain) : Option UInt64 := some d.kind.spec.code.tag

@[export odp_lean_domain_member]
def ffiDomainMember (d : PackedDomain) (v : Value) : Option UInt64 := do
  let raw ← v.as d.kind.spec.code
  return if d.kind.accepts d.domain (cast d.kind.spec.carrier_eq.symm raw) then 1 else 0

def PackedSpace.info (s : PackedSpace) : DomainInfo := s.kind.domain.spec.info s.domain

@[export odp_lean_space_member]
def ffiSpaceMember (s : PackedSpace) (v : Value) : Option UInt64 := do
  ffiDomainMember ⟨s.kind.domain,s.domain⟩ v

@[export odp_lean_space_carrier_tag]
def ffiSpaceCarrierTag (s : PackedSpace) : Option UInt64 := some s.kind.code.tag

@[export odp_lean_space_distance_tag]
def ffiSpaceDistanceTag (s : PackedSpace) : Option UInt64 := some s.kind.distance.tag

@[export odp_lean_space_metric_tag]
def ffiSpaceMetricTag (s : PackedSpace) : Option UInt64 := some s.kind.metric.spec.tag

@[export odp_lean_space_lower]
def ffiSpaceLower (s : PackedSpace) : Option Value := s.info.lower.map (fun x => .mk x.1 x.2)

@[export odp_lean_space_upper]
def ffiSpaceUpper (s : PackedSpace) : Option Value := s.info.upper.map (fun x => .mk x.1 x.2)

@[export odp_lean_space_size]
def ffiSpaceSize (s : PackedSpace) : Option Value :=
  s.info.size.map (fun n => (.mk .nat n))

@[export odp_lean_space_integer_width]
def ffiSpaceIntegerWidth (s : PackedSpace) : Option UInt64 := some s.info.integerWidth

@[export odp_lean_space_nan]
def ffiSpaceNan (s : PackedSpace) : Option UInt64 := some (if s.info.nan then 1 else 0)

def PackedSpace.identity (s : PackedSpace) : s.kind.VerifiedTrans s.kind :=
  OpenDP.identity s.domain s.metric s.compatible

def PackedSpace.same (s t : PackedSpace) : Bool :=
  if h : s.kind = t.kind then
    letI := t.kind.domainEq
    letI := t.kind.metricEq
    decide ((h ▸ s.domain) = t.domain ∧ (h ▸ s.metric) = t.metric)
  else false

structure Packed where
  private mk ::
  input : SpaceKey
  output : SpaceKey
  value : input.Trans output

@[no_expose] def packTransformation (i o : SpaceKey) (t : i.VerifiedTrans o) : Packed :=
  ⟨i,o,{ inputDomain := t.inputDomain, inputMetric := t.inputMetric,
         outputDomain := t.outputDomain, outputMetric := t.outputMetric,
         eval := fun x => .ok (t.eval x), map := fun d => .ok (t.map d),
         inputCompatible := t.inputCompatible, outputCompatible := t.outputCompatible }⟩

def SpaceKey.mismatch (a b : SpaceKey) : Error :=
  if a.domain = b.domain then .metricMismatch else .domainMismatch

@[no_expose] def Packed.chain (p q : Packed) : Except Error Packed :=
  if h : p.output = q.input then
    letI := q.input.domainEq
    letI := q.input.metricEq
    let f : p.input.Trans q.input := h ▸ p.value
    if hd : f.outputDomain = q.value.inputDomain then
      if hm : f.outputMetric = q.value.inputMetric then
        .ok ⟨p.input,q.output,f.chain q.value hd hm⟩
      else .error .metricMismatch
    else .error .domainMismatch
  else .error (p.output.mismatch q.input)

def PackedSpace.readMember (s : PackedSpace) (v : Value) : Except Error (Domain.Carrier s.kind.D) := do
  let raw ← v.read s.kind.code
  let x := cast s.kind.carrier_eq.symm raw
  if !s.kind.accepts s.domain x then throw .failedFunction
  return x

def Packed.inputSpace (p : Packed) : PackedSpace :=
  ⟨p.input,p.value.inputDomain,p.value.inputMetric,p.value.inputCompatible⟩

def Packed.outputSpace (p : Packed) : PackedSpace :=
  ⟨p.output,p.value.outputDomain,p.value.outputMetric,p.value.outputCompatible⟩

def Packed.invoke (p : Packed) (v : Value) : Except Error Value := do
  let x ← p.inputSpace.readMember v
  let y ← p.value.eval x
  return .mk p.output.code (cast p.output.carrier_eq y)

def Value.validDistance : Value → Bool
  | .mk .float x => decide (0 ≤ x)
  | .mk .radius x => decide (0 ≤ x)
  | _ => true

def Value.readDistance (d : Value) (code : Code) : Except Error code.denote := do
  let raw ← d.read code
  if !d.validDistance then throw .invalidDistance
  return raw

def Packed.map (p : Packed) (d : Value) : Except Error Value := do
  let raw ← d.readDistance p.input.distance
  let y ← p.value.map (cast p.input.distance_eq.symm raw)
  let result : Value := .mk p.output.distance (cast p.output.distance_eq y)
  if !result.validDistance then throw .numericError
  return result

def Value.distanceLE (a b : Value) : Option Bool :=
  match a with
  | .mk .nat x => (b.as .nat).map (fun y => decide (x ≤ y))
  | .mk .bool x => (b.as .bool).map (fun y => !x || y)
  | .mk .radius x => (b.as .radius).map (fun y => decide (0 ≤ x ∧ x ≤ y))
  | .mk .float x => (b.as .float).map (fun y => decide (0 ≤ x ∧ x ≤ y))
  | .mk (.pair .nat .nat) x =>
    (b.as (.pair .nat .nat)).map (fun y => decide (x.1 ≤ y.1 ∧ x.2 ≤ y.2))
  | _ => none

structure PackedMeasurement where
  private mk ::
  input : SpaceKey
  value : input.Meas Value
  interactive : Bool := false

/-- Lower a verified leaf once. All subsequent composition uses the same
    executable computation type as a trusted foreign leaf. -/
@[no_expose] def packMeasurement (k : SpaceKey) (out : Code) (m : k.VerifiedMeas out.denote) :
    PackedMeasurement :=
  ⟨k,{ inputDomain := m.inputDomain, inputMetric := m.inputMetric,
           inputCompatible := m.inputCompatible,
           map := fun d => .ok (m.map d),
           eval := fun x h c => IO.toEIO Error.ofEntropyError do
             let (a,next) ← (m.eval x).runBuffered h c
             return (.mk out a,next) },false⟩

@[no_expose] def Packed.thenMeasurement (p : Packed) (q : PackedMeasurement) : Except Error PackedMeasurement :=
  if h : p.output = q.input then
    letI := q.input.domainEq
    letI := q.input.metricEq
    let f : p.input.Trans q.input := h ▸ p.value
    if hd : f.outputDomain = q.value.inputDomain then
      if hm : f.outputMetric = q.value.inputMetric then
        .ok ⟨p.input,f.thenMeasurement q.value
          (fun r k h c => do let x ← EIO.ofExcept r; k x h c) hd hm,q.interactive⟩
      else .error .metricMismatch
    else .error .domainMismatch
  else .error (p.output.mismatch q.input)

@[no_expose] def PackedMeasurement.pair (p q : PackedMeasurement) : Except Error PackedMeasurement :=
  if p.interactive || q.interactive then .error .type else
  if h : p.input = q.input then
    letI := q.input.domainEq
    letI := q.input.metricEq
    let f : q.input.Meas Value := h ▸ p.value
    if hd : f.inputDomain = q.value.inputDomain then
      if hm : f.inputMetric = q.value.inputMetric then
        .ok ⟨q.input,(f.pair q.value hd hm).postprocess (fun (a,b) => a.pair b),false⟩
      else .error .metricMismatch
    else .error .domainMismatch
  else .error (p.input.mismatch q.input)

/-- The optimized leaf must be the same sampler whose law appears in the
    verified measurement. Later composition does not discard this plan. -/
@[no_expose] def packVector {X Y : Type} (k : SpaceKey) (out : Code)
    (m : k.VerifiedMeas out.denote) (draw : X → Sampler Y)
    (xs : Domain.Carrier k.D → List X)
    (finish : List Y → out.denote)
    (_he : ∀ x, m.eval x = Sampler.map finish (Sampler.traverse draw (xs x))) :
    PackedMeasurement :=
  let p := packMeasurement k out m
  {p with value := {p.value with eval := fun x h c => IO.toEIO Error.ofEntropyError do
    let (ys,next) ← Sampler.runBufferedTraverse draw (xs x) h c
    return (.mk out (finish ys),next)}}

/-- A flat composition in the same effect as the constituent releases.
    Their optimized execution plans are preserved. -/
@[no_expose] def PackedMeasurement.compose (ps : List PackedMeasurement) :
    Except Error PackedMeasurement := do
  if ps.any (·.interactive) then throw .type
  let some first := ps.head? | throw .type
  let k := first.input
  let ms ← ps.mapM fun p =>
    if h : p.input = k then
      .ok (show k.Meas Value from h ▸ p.value)
    else .error (p.input.mismatch k)
  (letI := k.domainEq
   letI := k.metricEq
   if hd : ∀ m ∈ ms, first.value.inputDomain = m.inputDomain then
     if hm : ∀ m ∈ ms, first.value.inputMetric = m.inputMetric then
       .ok ⟨k,(Measurement.compose first.value.inputDomain first.value.inputMetric
         first.value.inputCompatible ms id (fun m h => ⟨hd m h,hm m h⟩)).postprocess
           (fun xs => Value.list xs.toArray),false⟩
     else .error .metricMismatch
   else .error .domainMismatch)

def PackedMeasurement.map (p : PackedMeasurement) (d : Value) : Except Error Value := do
  let raw ← d.readDistance p.input.distance
  let g ← p.value.map (cast p.input.distance_eq.symm raw)
  return .mk .guarantee g

def PackedMeasurement.inputSpace (p : PackedMeasurement) : PackedSpace :=
  ⟨p.input,p.value.inputDomain,p.value.inputMetric,p.value.inputCompatible⟩

def PackedSpace.packIdentity (s : PackedSpace) : Packed :=
  packTransformation s.kind s.kind s.identity

/-- Foreign code supplies an asserted function and map at construction. -/
abbrev ForeignCallback := Value → Option Value

/-- Foreign randomized execution must not be treated as a pure function. -/
abbrev ForeignIOCallback := Value → IO (Option Value)

def Packed.check (p : Packed) (dIn dOut : Value) : Except Error UInt64 := do
  let _ ← dOut.readDistance p.output.distance
  let actual ← p.map dIn
  let some ok := actual.distanceLE dOut | throw .type
  return if ok then 1 else 0

@[no_expose, export odp_lean_make_extrinsic_transformation]
def ffiMakeExtrinsicTransformation (input output : PackedSpace)
    (eval map : ForeignCallback) : Packed :=
  ⟨input.kind,output.kind,{
      inputDomain := input.domain, inputMetric := input.metric,
      outputDomain := output.domain, outputMetric := output.metric,
      inputCompatible := input.compatible, outputCompatible := output.compatible,
      eval := fun x => do
        let some y := eval (.mk input.kind.code (cast input.kind.carrier_eq x)) | throw .callback
        output.readMember y,
      map := fun d => do
        let x : Value := .mk input.kind.distance (cast input.kind.distance_eq d)
        if !x.validDistance then throw .invalidDistance
        let some r := map x | throw .callback
        let y ← r.readDistance output.kind.distance
        return cast output.kind.distance_eq.symm y
      }⟩

@[export odp_lean_dyn_input_space]
def ffiDynInputSpace (p : Packed) : PackedSpace := p.inputSpace

@[export odp_lean_dyn_output_space]
def ffiDynOutputSpace (p : Packed) : PackedSpace := p.outputSpace

@[export odp_lean_measure_input_space]
def ffiMeasureInputSpace (p : PackedMeasurement) : PackedSpace := p.inputSpace

@[export odp_lean_space_identity]
def ffiSpaceIdentity (s : PackedSpace) : Packed := s.packIdentity

@[export odp_lean_space_equal]
def ffiSpaceEqual (s t : PackedSpace) : Option UInt64 :=
  some (if s.same t then 1 else 0)

@[export odp_lean_dyn_chain]
def ffiChain (p q : Packed) : Except UInt64 Packed :=
  (p.chain q).mapError Error.code

@[export odp_lean_dyn_invoke]
def ffiInvoke (p : Packed) (v : Value) : Except UInt64 Value := (p.invoke v).mapError Error.code

@[export odp_lean_dyn_map]
def ffiMap (p : Packed) (d : Value) : Except UInt64 Value := (p.map d).mapError Error.code

@[export odp_lean_dyn_check]
def ffiCheck (p : Packed) (dIn dOut : Value) : Except UInt64 UInt64 :=
  (p.check dIn dOut).mapError Error.code

/-- Public binary64 parameters enter through their exact bit patterns. -/
@[export odp_lean_make_rr]
def ffiMakeRR (bits : UInt64) : Option PackedMeasurement := do
  let m ← makeRandomizedResponseBool (Float.ofBits bits)
  return packMeasurement ⟨.bool,.discrete⟩ .bool m

open FloatLib.Floats.Formats.BinaryInterchange

/-- Select the deterministic release before constructing a positive-scale sampler. -/
@[no_expose] def noiseAtScale {B : Type} (scale : Rat) (zero : Unit → B)
    (positive : 0 < scale → B) : Option B :=
  if h : 0 < scale then some (positive h)
  else if scale = 0 then some (zero ()) else none

@[no_expose] def integerNoiseAtScale {B : Type} (scale : Rat) (zero : Unit → B)
    (positive : (num den : Nat) → 0 < num → 0 < den → B) : Option B :=
  noiseAtScale scale zero (fun hs =>
    have hn : 0 < scale.num.toNat := by
      have h : 0 < scale.num := Rat.num_pos.mpr hs
      omega
    positive scale.num.toNat scale.den hn scale.den_pos)

def ffiMakeNoise (gaussian : Bool) (s : PackedSpace) (bits : UInt64) :
    Option PackedMeasurement := do
  let scale ← decodeFloat (Float.ofBits bits)
  match s with
  | ⟨⟨.nat,.absoluteNat⟩,d,m,_⟩ => do
    let p ← integerNoiseAtScale scale (fun _ => makeZeroInteger d m)
      (fun num den hn hd => if gaussian then makeDiscreteGaussian d m num den hn hd
        else makeDiscreteLaplace d m num den hn hd)
    return packMeasurement ⟨.nat,.absoluteNat⟩ .nat p
  | ⟨⟨.int,.absoluteNat⟩,d,m,_⟩ => do
    let p ← integerNoiseAtScale scale (fun _ => makeZeroInteger d m)
      (fun num den hn hd => if gaussian then makeDiscreteGaussian d m num den hn hd
        else makeDiscreteLaplace d m num den hn hd)
    return packMeasurement ⟨.int,.absoluteNat⟩ .int p
  | ⟨⟨.nat,.absoluteFloat⟩,d,m,_⟩ => do
    let p ← integerNoiseAtScale scale (fun _ => makeZeroInteger d .unit)
      (fun num den hn hd => if gaussian then makeDiscreteGaussian d .unit num den hn hd
        else makeDiscreteLaplace d .unit num den hn hd)
    return packMeasurement ⟨.nat,.absoluteFloat⟩ .nat
      (p.withDistance m integralFloatRadius True.intro
        (fun _ _ _ _ hr h => floatIntegralClose_of_some hr h))
  | ⟨⟨.int,.absoluteFloat⟩,d,m,_⟩ => do
    let p ← integerNoiseAtScale scale (fun _ => makeZeroInteger d .unit)
      (fun num den hn hd => if gaussian then makeDiscreteGaussian d .unit num den hn hd
        else makeDiscreteLaplace d .unit num den hn hd)
    return packMeasurement ⟨.int,.absoluteFloat⟩ .int
      (p.withDistance m integralFloatRadius True.intro
        (fun _ _ _ _ hr h => floatIntegralClose_of_some hr h))
  | ⟨⟨.natList,.l1Nat⟩,d,m,_⟩ =>
    if gaussian then none else
      integerNoiseAtScale scale
        (fun _ => packMeasurement ⟨.natList,.l1Nat⟩ .natList (makeZeroVectorLaplace d m))
        (fun num den hn hd =>
          let lap := laplaceAt num den hn hd
          packVector ⟨.natList,.l1Nat⟩ .natList
          (makeVectorLaplace d m num den hn hd) (fun a => lap (Int.ofNat a))
          id (vectorReleaseFinish d) (fun _ => rfl))
  | ⟨⟨.intList,.l1Nat⟩,d,m,_⟩ =>
    if gaussian then none else
      integerNoiseAtScale scale
        (fun _ => packMeasurement ⟨.intList,.l1Nat⟩ .intList (makeZeroVectorLaplace d m))
        (fun num den hn hd =>
          let lap := laplaceAt num den hn hd
          packVector ⟨.intList,.l1Nat⟩ .intList
          (makeVectorLaplace d m num den hn hd) lap
          id (vectorReleaseFinish d) (fun _ => rfl))
  | ⟨⟨.natList,.l1Float⟩,d,m,_⟩ =>
    if gaussian then none else
      integerNoiseAtScale scale
        (fun _ => packMeasurement ⟨.natList,.l1Float⟩ .natList
          ((makeZeroVectorLaplace d .unit).withDistance m integralFloatRadius True.intro
          (fun _ _ _ _ hr h => floatIntegralClose_of_some hr h)))
        (fun num den hn hd =>
          let lap := laplaceAt num den hn hd
          packVector ⟨.natList,.l1Float⟩ .natList
          (makeVectorLaplaceFloatDistance d m num den hn hd) (fun a => lap (Int.ofNat a))
          id (vectorReleaseFinish d) (fun _ => rfl))
  | ⟨⟨.intList,.l1Float⟩,d,m,_⟩ =>
    if gaussian then none else
      integerNoiseAtScale scale
        (fun _ => packMeasurement ⟨.intList,.l1Float⟩ .intList
          ((makeZeroVectorLaplace d .unit).withDistance m integralFloatRadius True.intro
          (fun _ _ _ _ hr h => floatIntegralClose_of_some hr h)))
        (fun num den hn hd =>
          let lap := laplaceAt num den hn hd
          packVector ⟨.intList,.l1Float⟩ .intList
          (makeVectorLaplaceFloatDistance d m num den hn hd) lap
          id (vectorReleaseFinish d) (fun _ => rfl))
  | ⟨⟨.natList,.l2Float⟩,d,m,_⟩ =>
    if !gaussian then none else
      integerNoiseAtScale scale
        (fun _ => packMeasurement ⟨.natList,.l2Float⟩ .natList
          (integerVectorGaussianFloatDistance (makeZeroVectorGaussian d .unit) m))
        (fun num den hn hd =>
          let gau := gaussianAt num den hn hd
          packVector ⟨.natList,.l2Float⟩ .natList
          (makeVectorGaussian d m num den hn hd) (fun a => gau (Int.ofNat a))
          id (vectorReleaseFinish d) (fun _ => rfl))
  | ⟨⟨.intList,.l2Float⟩,d,m,_⟩ =>
    if !gaussian then none else
      integerNoiseAtScale scale
        (fun _ => packMeasurement ⟨.intList,.l2Float⟩ .intList
          (integerVectorGaussianFloatDistance (makeZeroVectorGaussian d .unit) m))
        (fun num den hn hd =>
          let gau := gaussianAt num den hn hd
          packVector ⟨.intList,.l2Float⟩ .intList
          (makeVectorGaussian d m num den hn hd) gau
          id (vectorReleaseFinish d) (fun _ => rfl))
  | ⟨⟨.f64Array,.l1Float⟩,d,m,hc⟩ =>
    if gaussian then none else
      noiseAtScale scale
        (fun _ => packMeasurement ⟨.f64Array,.l1Float⟩ .f64Array
          (makeZeroFloatVector d m hc (fun x => x.data.toList) List.toFloatArray 1 (by decide) id
          (fun _ _ _ h => h)))
        (fun hs =>
          packVector ⟨.f64Array,.l1Float⟩ .f64Array
          (makeFloatVectorLaplace d m hc scale hs) (floatRelease false scale)
          (fun x => x.data.toList) (fun zs => (zs.map Numerics.toFloat).toFloatArray)
          (fun _ => rfl))
  | ⟨⟨.f64Array,.l2Float⟩,d,m,hc⟩ =>
    if !gaussian then none else
      noiseAtScale scale
        (fun _ => packMeasurement ⟨.f64Array,.l2Float⟩ .f64Array
          (makeZeroFloatVector d m hc (fun x => x.data.toList) List.toFloatArray 2 (by decide) id
          (fun _ _ _ h => h)))
        (fun hs =>
          packVector ⟨.f64Array,.l2Float⟩ .f64Array
          (makeFloatVectorGaussian d m hc scale hs) (floatRelease true scale)
          (fun x => x.data.toList) (fun zs => (zs.map Numerics.toFloat).toFloatArray)
          (fun _ => rfl))
  | ⟨⟨.rat,.absoluteRat⟩,d,m,_⟩ => do
    let p ← noiseAtScale scale (fun _ => makeZeroRat d m)
      (fun hs => if gaussian then makeContinuousGaussian d m scale hs
        else makeContinuousLaplace d m scale hs)
    return packMeasurement ⟨.rat,.absoluteRat⟩ .float (p.postprocess Numerics.toFloat)
  | ⟨⟨.float,.absoluteFloat⟩,d,m,hc⟩ => do
    let p ← noiseAtScale scale (fun _ => makeZeroFloat d m hc)
      (fun hs => makeFloatNoise gaussian d m hc scale hs)
    return packMeasurement ⟨.float,.absoluteFloat⟩ .float p
  | ⟨⟨.float32,.absoluteFloat⟩,d,m,hc⟩ => do
    let p ← noiseAtScale scale (fun _ => makeZeroFloat d m hc)
      (fun hs => makeFloatNoise gaussian d m hc scale hs)
    return packMeasurement ⟨.float32,.absoluteFloat⟩ .float32 p
  | ⟨⟨.f32List,.l1Float⟩,d,m,hc⟩ =>
    if gaussian then none else
      noiseAtScale scale
        (fun _ => packMeasurement ⟨.f32List,.l1Float⟩ .f32List
          (makeZeroFloatVector (A := Float32) d m hc id id 1 (by decide) id (fun _ _ _ h => h)))
        (fun hs =>
          packVector ⟨.f32List,.l1Float⟩ .f32List
          (makeFloatListLaplace d m hc scale hs) (floatRelease (A := Float32) false scale)
          id (List.map (FloatCarrier.decode (A := Float32))) (fun _ => rfl))
  | ⟨⟨.f32List,.l2Float⟩,d,m,hc⟩ =>
    if !gaussian then none else
      noiseAtScale scale
        (fun _ => packMeasurement ⟨.f32List,.l2Float⟩ .f32List
          (makeZeroFloatVector (A := Float32) d m hc id id 2 (by decide) id (fun _ _ _ h => h)))
        (fun hs =>
          packVector ⟨.f32List,.l2Float⟩ .f32List
          (makeFloatListGaussian d m hc scale hs) (floatRelease (A := Float32) true scale)
          id (List.map (FloatCarrier.decode (A := Float32))) (fun _ => rfl))
  | _ => none

@[export odp_lean_make_laplace]
def ffiMakeLaplace (s : PackedSpace) (bits : UInt64) : Option PackedMeasurement :=
  ffiMakeNoise false s bits

@[export odp_lean_make_gaussian]
def ffiMakeGaussian (s : PackedSpace) (bits : UInt64) : Option PackedMeasurement :=
  ffiMakeNoise true s bits

/-- Execute one release without discarding its native execution plan. -/
def runRelease (p : Release A) : EIO Error A := do
  let h ← IO.toEIO Error.ofEntropyError (IO.FS.Handle.mk "/dev/urandom" .read)
  let c : Compact.Cursor := ⟨ByteArray.empty,0,Nat.zero_le _⟩
  let (a,_) ← p h c
  return a

def PackedMeasurement.invoke (p : PackedMeasurement) (v : Value) : EIO Error Value := do
  let x ← EIO.ofExcept (p.inputSpace.readMember v)
  runRelease (p.value.eval x)

/-- The initial boundary supports an exact input distance. This avoids
    assuming metric monotonicity from a numeric comparison alone. -/
def distanceSame (c : Code) : c.denote → c.denote → Bool :=
  match c with
  | .nat => fun a b => decide (a = b)
  | .bool => fun a b => decide (a = b)
  | .radius => fun a b => decide (a = b)
  | .float => fun a b => a.toBits == b.toBits
  | .pair .nat .nat => fun a b => decide (a = b)
  | _ => fun _ _ => false

/-- The native driver depends only on public admission and an owned state.
    The state type is erased once, independently of the input carrier. -/
@[no_expose] def packBudgetComposition (s : PackedSpace)
    (dIn : Metric.Distance s.kind.M) (initial : R)
    (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance s.kind.M → Option PrivacyGuarantee) : PackedMeasurement :=
  ⟨s.kind,{
    inputDomain := s.domain, inputMetric := s.metric, inputCompatible := s.compatible,
    map := fun d => match privacy d with
      | some g => .ok g
      | none => .error .invalidDistance,
    eval := fun x _ cursor => do
      if !s.kind.accepts s.domain x then throw .domainMismatch
      let state ← Std.Mutex.new (some initial)
      return (.queryable ⟨s,x,dIn,reserveBudgetQuery state charge⟩,cursor)
    },true⟩

@[no_expose] def packAdaptiveComposition (s : PackedSpace)
    (dIn : Metric.Distance s.kind.M) (slots : List Rat)
    (_hs : ∀ e ∈ slots, 0 ≤ e) (concentrated : Bool) : PackedMeasurement :=
  let covers := fun d => distanceSame s.kind.distance
    (cast s.kind.distance_eq d) (cast s.kind.distance_eq dIn)
  if concentrated then
    packBudgetComposition s dIn slots (fun r g => fixedBudgetCharge r g.finiteZCDPCost)
      (fixedZCDPMap covers slots)
  else
    packBudgetComposition s dIn slots (fun r g => fixedBudgetCharge r g.finitePureCost)
      (fixedBudgetMap covers slots)

/-- Fixed pure-DP or exact zCDP allocations. -/
@[no_expose, export odp_lean_make_adaptive_composition]
def ffiMakeAdaptiveComposition (s : PackedSpace) (d budgets : Value) (concentrated : UInt8) :
    Except UInt64 PackedMeasurement := (do
  let raw ← d.readDistance s.kind.distance
  let xs ← budgets.read .f64Array
  let some slots := xs.data.toList.mapM decodeFloat | throw .invalidDistance
  if hs : ∀ e ∈ slots, 0 ≤ e then
    return packAdaptiveComposition s (cast s.kind.distance_eq.symm raw) slots hs (concentrated != 0)
  else throw .invalidDistance : Except Error PackedMeasurement).mapError Error.code

@[no_expose] def PackedQueryable.submit (q : PackedQueryable) (p : PackedMeasurement) :
    EIO Error Value := do
  if p.interactive then throw .type
  if hk : p.input = q.input.kind then
    letI := q.input.kind.domainEq
    letI := q.input.kind.metricEq
    let m : q.input.kind.Meas Value := hk ▸ p.value
    if m.inputDomain = q.input.domain then
      if m.inputMetric = q.input.metric then do
        let a ← runBudgetQuery q.reserve
          (EIO.ofExcept (m.map q.distance)) (fun _ => runRelease (m.eval q.data))
        match a with
        | some v => return v
        | none => throw .failedFunction
      else throw .metricMismatch
    else throw .domainMismatch
  else throw (p.input.mismatch q.input.kind)

@[no_expose, export odp_lean_queryable_eval]
def ffiQueryableEval (v : Value) (p : PackedMeasurement) : EIO UInt64 Value :=
  EIO.adapt Error.code (match v with
    | .queryable q => q.submit p
    | _ => throw .type)


/-- Selection uses an explicit algorithm, independent of privacy reporting. -/
@[export odp_lean_make_noisy_max]
def ffiMakeNoisyMax (s : PackedSpace) (bits : UInt64) (negate algorithm : UInt8) :
    Option PackedMeasurement := do
  let scale := Float.ofBits bits
  let neg := negate != 0
  let alg ← match algorithm with
    | 0 => some SelectionAlgorithm.exponential
    | 1 => some SelectionAlgorithm.permuteAndFlip
    | _ => none
  match s with
  | ⟨⟨.intList,.lInfNat b⟩,d,m,_⟩ =>
    let p ← makeNoisyMax d m scale neg alg
    return packMeasurement ⟨.intList,.lInfNat b⟩ .nat p
  | ⟨⟨.intList,.lInfFloat b⟩,d,m,_⟩ =>
    let p ← makeNoisyMaxFloatDistance d m scale neg alg
    return packMeasurement ⟨.intList,.lInfFloat b⟩ .nat p
  | ⟨⟨.natList,.lInfNat b⟩,d,m,_⟩ =>
    let p ← makeNatNoisyMax d m scale neg alg
    return packMeasurement ⟨.natList,.lInfNat b⟩ .nat p
  | ⟨⟨.natList,.lInfFloat b⟩,d,m,_⟩ =>
    let p ← makeNatNoisyMaxFloatDistance d m scale neg alg
    return packMeasurement ⟨.natList,.lInfFloat b⟩ .nat p
  | ⟨⟨.f64Array,.lInfFloat b⟩,d,m,_⟩ =>
    let p ← makeFloatArrayNoisyMax d m scale neg alg
    return packMeasurement ⟨.f64Array,.lInfFloat b⟩ .nat p
  | ⟨⟨.f32List,.lInfFloat b⟩,d,m,_⟩ =>
    let p ← makeFloat32NoisyMax d m scale neg alg
    return packMeasurement ⟨.f32List,.lInfFloat b⟩ .nat p
  | _ => none

/-- A foreign leaf shares the executable measurement and composition
    of a native leaf, without consuming the native entropy cursor. -/
@[no_expose, export odp_lean_make_extrinsic_measurement]
def ffiMakeExtrinsicMeasurement (input : PackedSpace) (eval : ForeignIOCallback)
    (map : ForeignCallback) : PackedMeasurement :=
  ⟨input.kind,{
    inputDomain := input.domain, inputMetric := input.metric,
    inputCompatible := input.compatible,
    eval := fun x _ c => do
      let v ← IO.toEIO (fun _ => Error.callback) (eval (.mk input.kind.code (cast input.kind.carrier_eq x)))
      let some y := v | throw .callback
      return (y,c),
    map := fun d => do
      let x : Value := .mk input.kind.distance (cast input.kind.distance_eq d)
      if !x.validDistance then throw .invalidDistance
      let some g := map x | throw .callback
      g.read .guarantee
    },false⟩

/-- Peeling retains the original indices of selected candidates. -/
@[export odp_lean_make_noisy_top_k]
def ffiMakeNoisyTopK (s : PackedSpace) (bits k : UInt64) (negate algorithm : UInt8) :
    Option PackedMeasurement := do
  let scale := Float.ofBits bits
  let neg := negate != 0
  let alg ← match algorithm with
    | 0 => some SelectionAlgorithm.exponential
    | 1 => some SelectionAlgorithm.permuteAndFlip
    | _ => none
  match s with
  | ⟨⟨.intList,.lInfNat b⟩,d,m,_⟩ =>
    let p ← makeNoisyTopK d m scale k.toNat neg alg
    return packMeasurement ⟨.intList,.lInfNat b⟩ .natList p
  | ⟨⟨.intList,.lInfFloat b⟩,d,m,_⟩ =>
    let p ← makeNoisyTopKFloatDistance d m scale k.toNat neg alg
    return packMeasurement ⟨.intList,.lInfFloat b⟩ .natList p
  | ⟨⟨.natList,.lInfNat b⟩,d,m,_⟩ =>
    let p ← makeNatNoisyTopK d m scale k.toNat neg alg
    return packMeasurement ⟨.natList,.lInfNat b⟩ .natList p
  | ⟨⟨.natList,.lInfFloat b⟩,d,m,_⟩ =>
    let p ← makeNatNoisyTopKFloatDistance d m scale k.toNat neg alg
    return packMeasurement ⟨.natList,.lInfFloat b⟩ .natList p
  | ⟨⟨.f64Array,.lInfFloat b⟩,d,m,_⟩ =>
    let p ← makeFloatArrayNoisyTopK d m scale k.toNat neg alg
    return packMeasurement ⟨.f64Array,.lInfFloat b⟩ .natList p
  | ⟨⟨.f32List,.lInfFloat b⟩,d,m,_⟩ =>
    let p ← makeFloat32NoisyTopK d m scale k.toNat neg alg
    return packMeasurement ⟨.f32List,.lInfFloat b⟩ .natList p
  | _ => none

@[export odp_lean_then_measurement]
def ffiThenMeasurement (p : Packed) (q : PackedMeasurement) :
    Except UInt64 PackedMeasurement := (p.thenMeasurement q).mapError Error.code

@[export odp_lean_measure_compose]
def ffiMeasureCompose (ps : Array PackedMeasurement) : Except UInt64 PackedMeasurement :=
  (PackedMeasurement.compose ps.toList).mapError Error.code

@[export odp_lean_measure_pair]
def ffiMeasurePair (p q : PackedMeasurement) : Except UInt64 PackedMeasurement :=
  (p.pair q).mapError Error.code

@[export odp_lean_measure_invoke]
def ffiMeasureInvoke (p : PackedMeasurement) (v : Value) : EIO UInt64 Value :=
  EIO.adapt Error.code (p.invoke v)

@[export odp_lean_measure_map]
def ffiMeasureMap (p : PackedMeasurement) (d : Value) : Except UInt64 Value := (p.map d).mapError Error.code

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
  else some (.mk .accountant ⟨orders,g.accountant orders⟩)

/-- Functional update; the previous accountant remains available. -/
@[export odp_lean_accountant_add]
def ffiAccountantAdd (state v : Value) : Option Value := do
  let ⟨orders,a⟩ ← state.as .accountant
  let g ← v.as .guarantee
  return .mk .accountant ⟨orders,a.add g⟩

/-- A snapshot uses the ordinary guarantee reporting ABI. -/
@[export odp_lean_accountant_guarantee]
def ffiAccountantGuarantee (state : Value) : Option Value := do
  let ⟨_,a⟩ ← state.as .accountant
  return .mk .guarantee a.representation

/-- Validate the interchange before constructing the dependent curve result. -/
def foreignCurve (callback : ForeignCallback) (profile : Bool) : Curve := fun xs => do
  if !(xs.all fun x =>
    if profile then !Model.isNaN x && decide (0 ≤ Numerics.toFloat x)
    else match Model.toRat? x with
      | some a => decide (1 < a)
      | none => false) then none else
  let v ← callback (.mk .f64Array ⟨xs.map Numerics.toFloat⟩)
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
    some (.mk .guarantee ⟨{ g.forward with renyi := some b }, { g.reverse with renyi := some b }⟩)
  | 1 =>
    let b : Profile := ⟨foreignCurve callback true,d⟩
    some (.mk .guarantee ⟨{ g.forward with profile := some b }, { g.reverse with profile := some b }⟩)
  | _ => none

/-- Standalone asserted bounds. These values are not measurement constructors:
    they cannot construct a verified measurement. -/
@[export odp_lean_guarantee_new]
def ffiGuaranteeNew (_ : Unit) : Value :=
  .mk .guarantee (PrivacyGuarantee.symmetric {})

@[export odp_lean_guarantee_with_approx_dp]
def ffiGuaranteeWithApproxDP (v : Value) (epsilon delta : UInt64) : Option Value := do
  let g ← v.as .guarantee
  let eps := Numerics.ofFloat (Float.ofBits epsilon)
  let e ← Model.toRat? eps
  let d ← Model.toRat? (Numerics.ofFloat (Float.ofBits delta))
  if e < 0 ∨ d < 0 ∨ 1 < d then none else
    let b : ApproxDP := ⟨eps,d⟩
    return .mk .guarantee ⟨{ g.forward with approxDP := some b },
      { g.reverse with approxDP := some b }⟩

@[export odp_lean_guarantee_with_zcdp]
def ffiGuaranteeWithZCDP (v : Value) (rho delta : UInt64) : Option Value := do
  let g ← v.as .guarantee
  let r ← Model.toRat? (Numerics.ofFloat (Float.ofBits rho))
  let d ← Model.toRat? (Numerics.ofFloat (Float.ofBits delta))
  if r < 0 ∨ d < 0 ∨ 1 < d then none else
    let b : ZCDPRepresentation := ⟨r,d⟩
    return .mk .guarantee ⟨{ g.forward with zcdp := some b },
      { g.reverse with zcdp := some b }⟩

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
  return .mk .f64Array ⟨ys.toArray.map Numerics.toFloat⟩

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
  return .mk .f64Array ⟨ys.toArray.map Numerics.toFloat⟩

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
  return .mk .f64Array ⟨(inputs.zip ys.toArray).map fun (l, e) =>
    Numerics.toFloat (if l = negInf then pureEpsilon else e)⟩

@[export odp_lean_guarantee_epsilon_probability_batch]
def ffiGuaranteeEpsilonProbabilityBatch (v deltas : Value) (direction : UInt8) : Option Value := do
  let g ← v.as .guarantee
  let xs ← deltas.as .f64Array
  let logs ← xs.data.mapM fun x => do
    let d ← Model.toRat? (Numerics.ofFloat x)
    if d < 0 ∨ 1 < d then none
    else some (Numerics.toFloat (if d = 0 then Model.negInf FloatFormat.binary64
      else if d = 1 then Model.posZero FloatFormat.binary64 else Numerics.probabilityLogLower d))
  let result ← ffiGuaranteeEpsilonBatch v (.mk .f64Array ⟨logs⟩) direction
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
  return .mk .f64Array ⟨bounds⟩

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
  return .mk .f64Array ⟨ys⟩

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
def ffiNat (n : UInt64) : Value := .mk .nat n.toNat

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

@[export odp_lean_domain_nat]
def ffiDomainNat (width flags : UInt8) (lo hi : UInt64) : Option PackedDomain := do
  if flags.toNat ≥ 4 then none else
  let d ← publicUnsignedDomain width flags.toNat lo hi
  return ⟨.nat,d⟩

@[export odp_lean_space_nat]
def ffiSpaceNat (metric width flags : UInt8) (lo hi : UInt64) : Option PackedSpace := do
  ffiSpaceNew (← ffiDomainNat width flags lo hi) metric

def publicSignedDomain (width : UInt8) (flags : Nat) (lo hi : UInt64) :
    Option (IntDomain Int) := do
  if !supportedSignedWidth width then none else
  let b ← publicBounds flags (intOfBits lo) (intOfBits hi)
  let d : IntDomain Int := {carrierBounds := signedCarrierBounds width.toNat}
  if (match b.lower with | none => true | some x => acceptsInt d x) &&
      (match b.upper with | none => true | some x => acceptsInt d x) then
    some {d with bounds := b}
  else none

@[export odp_lean_domain_int]
def ffiDomainInt (width flags : UInt8) (lo hi : UInt64) : Option PackedDomain := do
  if flags.toNat ≥ 4 then none else
  let d ← publicSignedDomain width flags.toNat lo hi
  return ⟨.int,d⟩

@[export odp_lean_space_int]
def ffiSpaceInt (metric width flags : UInt8) (lo hi : UInt64) : Option PackedSpace := do
  ffiSpaceNew (← ffiDomainInt width flags lo hi) metric

@[export odp_lean_domain_nat_vector]
def ffiDomainNatVector (width flags : UInt8) (lo hi size : UInt64) : Option PackedDomain := do
  if flags.toNat ≥ 8 then none else
  let element ← publicUnsignedDomain width flags.toNat lo hi
  let d : VectorDomain (IntDomain Nat) := ⟨element,if flags.toNat ≥ 4 then some size.toNat else none⟩
  return ⟨.natList,d⟩

@[export odp_lean_space_nat_vector]
def ffiSpaceNatVector (metric width flags : UInt8) (lo hi size : UInt64) : Option PackedSpace := do
  ffiSpaceNew (← ffiDomainNatVector width flags lo hi size) metric

@[export odp_lean_domain_int_vector]
def ffiDomainIntVector (width flags : UInt8) (lo hi size : UInt64) : Option PackedDomain := do
  if flags.toNat ≥ 8 then none else
  let element ← publicSignedDomain width flags.toNat lo hi
  let d : VectorDomain (IntDomain Int) :=
    ⟨element,if flags.toNat ≥ 4 then some size.toNat else none⟩
  return ⟨.intList,d⟩

@[export odp_lean_space_int_vector]
def ffiSpaceIntVector (metric width flags : UInt8) (lo hi size : UInt64) : Option PackedSpace := do
  ffiSpaceNew (← ffiDomainIntVector width flags lo hi size) metric

/-- Exact-rational intermediate space for noise addition. -/
@[export odp_lean_space_rat]
def ffiSpaceRat (metric : UInt8) : Option PackedSpace := makeSpace .rat {} metric

@[export odp_lean_value_rat_from_f64_bits]
def ffiRatFromF64Bits (bits : UInt64) : Option Value := do
  let q ← Model.toRat? (Numerics.ofFloat (Float.ofBits bits))
  return (.mk .rat q)

@[export odp_lean_domain_bool]
def ffiDomainBool (_ : Unit) : PackedDomain := ⟨.bool,.all⟩

@[export odp_lean_space_bool]
def ffiSpaceBool (metric : UInt8) : Option PackedSpace := ffiSpaceNew (ffiDomainBool ()) metric

@[export odp_lean_domain_f64_array]
def ffiDomainFloatArray (flags nan : UInt8) (lo hi size : UInt64) : Option PackedDomain := do
  if flags.toNat ≥ 8 || nan > 1 then none else
  let l := Float.ofBits lo
  let u := Float.ofBits hi
  if (flags.toNat % 2 = 1 && l.isNaN) || (flags.toNat / 2 % 2 = 1 && u.isNaN) then none else
  let b ← publicBounds flags.toNat l u
  let d : FloatArrayDomain := ⟨⟨b, nan == 1⟩, if flags.toNat ≥ 4 then some size.toNat else none⟩
  return ⟨.f64Array,d⟩

@[export odp_lean_space_f64_array]
def ffiSpaceFloatArray (metric flags nan : UInt8) (lo hi size : UInt64) : Option PackedSpace := do
  ffiSpaceNew (← ffiDomainFloatArray flags nan lo hi size) metric

@[export odp_lean_domain_float]
def ffiDomainFloat (flags nan : UInt8) (lo hi : UInt64) : Option PackedDomain := do
  if flags.toNat ≥ 4 || nan > 1 then none else
  let l := Float.ofBits lo
  let u := Float.ofBits hi
  if (flags.toNat % 2 = 1 && l.isNaN) || (flags.toNat / 2 % 2 = 1 && u.isNaN) then none else
  let b ← publicBounds flags.toNat l u
  return ⟨.float,⟨b,nan == 1⟩⟩

@[export odp_lean_space_float]
def ffiSpaceFloat (metric flags nan : UInt8) (lo hi : UInt64) : Option PackedSpace := do
  ffiSpaceNew (← ffiDomainFloat flags nan lo hi) metric

def publicFloat32Domain (flags nan : UInt8) (lo hi : UInt64) :
    Option (FloatDomain Float32) := do
  if nan > 1 || lo > 0xffffffff || hi > 0xffffffff then none else
  let l := Float32.ofBits lo.toUInt32
  let u := Float32.ofBits hi.toUInt32
  if (flags.toNat % 2 = 1 && l.isNaN) || (flags.toNat / 2 % 2 = 1 && u.isNaN) then none else
  let b ← publicBounds flags.toNat l u
  return ⟨b,nan == 1⟩

@[export odp_lean_domain_float32]
def ffiDomainFloat32 (flags nan : UInt8) (lo hi : UInt64) : Option PackedDomain := do
  if flags.toNat ≥ 4 then none else
  let d ← publicFloat32Domain flags nan lo hi
  return ⟨.float32,d⟩

@[export odp_lean_space_float32]
def ffiSpaceFloat32 (metric flags nan : UInt8) (lo hi : UInt64) : Option PackedSpace := do
  ffiSpaceNew (← ffiDomainFloat32 flags nan lo hi) metric

@[export odp_lean_domain_f32_list]
def ffiDomainF32List (flags nan : UInt8) (lo hi size : UInt64) : Option PackedDomain := do
  if flags.toNat ≥ 8 then none else
  let element ← publicFloat32Domain flags nan lo hi
  return ⟨.f32List,⟨element,if flags.toNat ≥ 4 then some size.toNat else none⟩⟩

@[export odp_lean_space_f32_list]
def ffiSpaceF32List (metric flags nan : UInt8) (lo hi size : UInt64) : Option PackedSpace := do
  ffiSpaceNew (← ffiDomainF32List flags nan lo hi size) metric

@[export odp_lean_value_float32_bits]
def ffiFloat32Bits (bits : UInt64) : Option Value :=
  if bits > 0xffffffff then none else some (.mk .float32 (Float32.ofBits bits.toUInt32))

@[export odp_lean_value_as_float32_bits]
def ffiAsFloat32Bits (v : Value) : Option UInt64 := do
  return (← v.as .float32).toBits.toUInt64

@[export odp_lean_value_f32_array]
def ffiF32List (xs : Array UInt64) : Option Value :=
  if xs.any (· > 0xffffffff) then none
  else some (.mk .f32List (xs.toList.map (fun x => Float32.ofBits x.toUInt32)))

@[export odp_lean_value_as_f32_array]
def ffiAsF32List (v : Value) : Except UInt64 (Array UInt64) := do
  let xs ← (v.read .f32List).mapError Error.code
  return (xs.map (fun x => x.toBits.toUInt64)).toArray

@[export odp_lean_value_f32_array_len]
def ffiF32ArrayLen (v : Value) : Option UInt64 := do
  let xs ← v.as .f32List
  if xs.length < 18446744073709551616 then some xs.length.toUInt64 else none

@[export odp_lean_value_float_bits]
def ffiFloatBits (bits : UInt64) : Value := .mk .float (Float.ofBits bits)

@[export odp_lean_value_as_float_bits]
def ffiAsFloatBits (v : Value) : Option UInt64 := do
  return (← v.as .float).toBits

@[export odp_lean_value_int64_bits]
def ffiInt64Bits (bits : UInt64) : Value := .mk .int (intOfBits bits)

/-- Bulk interchange uses words, while the internal carrier is mathematical Int. -/
@[export odp_lean_value_int64_array]
def ffiInt64Array (xs : Array UInt64) : Value :=
  .mk .intList (xs.toList.map intOfBits)

@[export odp_lean_value_nat64_array]
def ffiNat64Array (xs : Array UInt64) : Value :=
  .mk .natList (xs.toList.map UInt64.toNat)

@[export odp_lean_value_bool]
def ffiBool (n : UInt8) : Value := .mk .bool (n != 0)

@[export odp_lean_value_pair]
def ffiPair (a b : Value) : Value := a.pair b

@[export odp_lean_value_first]
def ffiFirst (v : Value) : Option Value := v.first

@[export odp_lean_value_second]
def ffiSecond (v : Value) : Option Value := v.second

@[export odp_lean_value_array]
def ffiArray (xs : FloatArray) : Value := .mk .f64Array xs

/-- Binary64 radius interchange is exact, including subnormals.
    Reject nonfinite and negative radii rather than silently changing the budget. -/
@[export odp_lean_value_radius]
def ffiRadius (bits : UInt64) : Option Value := do
  let q ← FloatLib.Floats.Formats.BinaryInterchange.Model.toRat?
    (Numerics.ofFloat (Float.ofBits bits))
  if 0 ≤ q then some (.mk .radius q) else none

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

@[export odp_lean_value_list_len]
def ffiValueListLen : Value → Option UInt64
  | .list xs => some xs.size.toUInt64
  | _ => none

@[export odp_lean_value_list_get]
def ffiValueListGet (v : Value) (i : UInt64) : Option Value :=
  match v with
  | .list xs => xs[i.toNat]?
  | _ => none

@[export odp_lean_value_tag]
def ffiValueTag (v : Value) : Option UInt64 := some v.tag

@[export odp_lean_value_array_len]
def ffiValueArrayLen (v : Value) : Option UInt64 := do
  let xs ← v.as .f64Array
  if xs.size < 18446744073709551616 then some xs.size.toUInt64 else none

@[export odp_lean_value_integer_list_len]
def ffiIntegerListLen (v : Value) : Option UInt64 := do
  let n ← match v with
    | .mk .natList xs => some xs.length
    | .mk .intList xs => some xs.length
    | _ => none
  if n < 18446744073709551616 then some n.toUInt64 else none

@[export odp_lean_value_as_bool]
def ffiAsBool (v : Value) : Option UInt64 := do
  let b ← v.as .bool
  return if b then 1 else 0

@[export odp_lean_value_as_array]
def ffiAsArray (v : Value) : Option FloatArray := v.as .f64Array


end OpenDP.Dynamic
