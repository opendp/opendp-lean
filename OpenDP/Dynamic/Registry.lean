module

public import OpenDP.Metrics
public import OpenDP.Accounting
public import OpenDP.Transformations.MomentBlocks
public import OpenDP.Transformations.MomentGroupedCalendar
public import OpenDP.Transformations.MomentGroupedProgram
public import OpenDP.Transformations.MomentBatchReference
public import OpenDP.Transformations.MomentTable

@[expose] public section

set_option warningAsError true

namespace OpenDP.Dynamic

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
def Error.codeNat : Error → Nat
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

def Error.code (e : Error) : UInt64 := e.codeNat.toUInt64


/-- An immutable foreign object identity. Its closure owns the foreign
    reference; evaluation only returns its token, not user code. -/
abbrev HostReference := Unit → UInt64
abbrev HostObject := UInt8 × HostReference

def HostObject.same (a b : HostObject) : Bool :=
  a.1 == b.1 && a.2 () == b.2 ()

/-- An extrinsic descriptor owns its identity and membership callback.
    Equality of foreign functions is not decidable. Runtime compatibility
    instead requires the same live descriptor identity. -/
structure HostDomain where
  descriptor : HostObject
  accepts : HostObject → Bool

@[reducible] instance : Domain HostDomain :=
  ⟨HostObject, fun d x => d.accepts x = true⟩

structure HostMetric where
  descriptor : HostObject
  le : HostObject → HostObject → Option Bool

@[reducible] instance : Metric HostMetric := ⟨HostObject⟩

/-- The typed model makes no verified claim about a foreign metric.
    Runtime weakening tests use the explicitly trusted comparator below
    the proof-bearing interface. No native noise constructor uses this
    conservative relation. -/
instance [Domain D] : MetricSpace D HostMetric where
  close _ _ _ _ _ := True

/-- A foreign carrier may use a standard distance representation under
    the user's asserted relation; it is not a registered numerical carrier. -/
instance (priority := low) [Metric M] : MetricSpace HostDomain M where
  close _ _ _ _ _ := True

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
  | map (key value : Code)
  | partition (radius : Code)
  | host
  | hostQueryable
  | hostMetric
  | momentRows
  | momentCalendar
  | momentGroupedCalendar
  | momentSharedGroups
  | momentBatch
  | bytes
  | momentBounds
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
  | .map k v => List (k.denote × v.denote)
  | .partition q => Nat × q.denote × q.denote
  | .host => HostObject
  | .hostQueryable => HostObject → IO (Option HostObject)
  | .hostMetric => HostMetric
  | .momentRows => List (Array FloatArray)
  | .momentCalendar => List (List (Nat × Array FloatArray))
  | .momentGroupedCalendar => List (Nat × (Nat × Array FloatArray))
  | .momentSharedGroups => List (List (List Nat × Array FloatArray))
  | .momentBatch => MomentBatch
  | .bytes => ByteArray
  | .momentBounds => List MomentBound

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
  | .map _ _ => 18
  | .partition _ => 19
  | .host => 20
  | .hostQueryable => 21
  | .hostMetric => 22
  | .momentRows => 24
  | .momentCalendar => 25
  | .momentGroupedCalendar => 26
  | .momentSharedGroups => 27
  | .momentBatch => 28
  | .bytes => 29
  | .momentBounds => 30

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
  | natNatMap
  | natIntMap
  | intNatMap
  | intIntMap
  | natFloatMap
  | natFloat32Map
  | intFloatMap
  | intFloat32Map
  | host
  | momentRows
  | momentCalendar
  | momentGroupedCalendar
  | momentGrouped
  | momentShared
  | momentBatch
  | momentTable
  deriving DecidableEq

/-- Public numerical distance dtypes, independent of metric geometry. -/
inductive NumericDType where
  | nat
  | f64
  | f32
  | i8
  | i16
  | i32
  | i64
  | u8
  | u16
  | u32
  deriving DecidableEq

abbrev NumericDType.code : NumericDType → Code
  | .nat => .nat
  | .f64 => .float
  | .f32 => .float32
  | .i8 | .i16 | .i32 | .i64 => .int
  | .u8 | .u16 | .u32 => .nat

/-- Foreign integer distances use mathematical Int/Nat, with a range
    check at the interchange boundary. Existing Nat remains unbounded. -/
def NumericDType.upperExclusive : NumericDType → Option Nat
  | .i8 => some (2^7)
  | .i16 => some (2^15)
  | .i32 => some (2^31)
  | .i64 => some (2^63)
  | .u8 => some (2^8)
  | .u16 => some (2^16)
  | .u32 => some (2^32)
  | _ => none

@[reducible] instance (q : NumericDType) : ExactRatCast q.code.denote := by
  cases q <;> infer_instance

inductive MetricKey where
  | absolute (q : NumericDType)
  | absoluteRat
  | l2Rat
  | directional
  | length
  | symmetric
  | l1 (q : NumericDType)
  | l2 (q : NumericDType)
  | lInf (q : NumericDType) (monotonic : Bool)
  | l0pInf (q : NumericDType) (squared : Bool)
  | discrete
  | momentBounds
  | host
  deriving DecidableEq

@[match_pattern] abbrev MetricKey.l01Inf (q : NumericDType) := MetricKey.l0pInf q false
@[match_pattern] abbrev MetricKey.l02Inf (q : NumericDType) := MetricKey.l0pInf q true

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
  same : D → D → Bool
  code : Code
  carrier_eq : @Domain.Carrier D inst = code.denote
  memberDecidable : (d : D) → (x : @Domain.Carrier D inst) →
    Decidable (@Domain.member D inst d x)
  info : D → DomainInfo

abbrev registerDomain (D : Type) [di : Domain D] [de : DecidableEq D]
    (code : Code) (hc : Domain.Carrier D = code.denote)
    (memberDecidable : (d : D) → (x : Domain.Carrier D) → Decidable (Domain.member d x))
    (info : D → DomainInfo) : DomainSpec :=
  ⟨D,di,(fun a b => decide (a = b)),code,hc,memberDecidable,info⟩

abbrev DomainKey.spec : DomainKey → DomainSpec
  | .host => ⟨HostDomain,inferInstance,(fun a b => a.descriptor.same b.descriptor),
      .host,rfl,(fun d x => inferInstanceAs (Decidable (d.accepts x = true))),fun _ => {}⟩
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

  | .natNatMap => registerDomain (MapDomain (IntDomain Nat) (IntDomain Nat))
      (.map .nat .nat) rfl
      (fun d xs =>
        letI : DecidableEq (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (DecidableEq Nat)
        d.memberDecidable (IntDomain.memberDecidable d.keyDomain)
        (IntDomain.memberDecidable d.valueDomain) xs) (fun _ => {})
  | .natIntMap => registerDomain (MapDomain (IntDomain Nat) (IntDomain Int))
      (.map .nat .int) rfl
      (fun d xs =>
        letI : DecidableEq (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (DecidableEq Nat)
        d.memberDecidable (IntDomain.memberDecidable d.keyDomain)
        (IntDomain.memberDecidable d.valueDomain) xs) (fun _ => {})
  | .intNatMap => registerDomain (MapDomain (IntDomain Int) (IntDomain Nat))
      (.map .int .nat) rfl
      (fun d xs =>
        letI : DecidableEq (Domain.Carrier (IntDomain Int)) := inferInstanceAs (DecidableEq Int)
        d.memberDecidable (IntDomain.memberDecidable d.keyDomain)
        (IntDomain.memberDecidable d.valueDomain) xs) (fun _ => {})
  | .intIntMap => registerDomain (MapDomain (IntDomain Int) (IntDomain Int))
      (.map .int .int) rfl
      (fun d xs =>
        letI : DecidableEq (Domain.Carrier (IntDomain Int)) := inferInstanceAs (DecidableEq Int)
        d.memberDecidable (IntDomain.memberDecidable d.keyDomain)
        (IntDomain.memberDecidable d.valueDomain) xs) (fun _ => {})

  | .natFloatMap => registerDomain (MapDomain (IntDomain Nat) (FloatDomain Float))
      (.map .nat .float) rfl
      (fun d xs =>
        letI : DecidableEq (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (DecidableEq Nat)
        d.memberDecidable (IntDomain.memberDecidable d.keyDomain)
          (FloatDomain.memberDecidable Float.isNaN d.valueDomain) xs) (fun _ => {})
  | .natFloat32Map => registerDomain (MapDomain (IntDomain Nat) (FloatDomain Float32))
      (.map .nat .float32) rfl
      (fun d xs =>
        letI : DecidableEq (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (DecidableEq Nat)
        d.memberDecidable (IntDomain.memberDecidable d.keyDomain)
          (FloatDomain.memberDecidable Float32.isNaN d.valueDomain) xs) (fun _ => {})
  | .intFloatMap => registerDomain (MapDomain (IntDomain Int) (FloatDomain Float))
      (.map .int .float) rfl
      (fun d xs =>
        letI : DecidableEq (Domain.Carrier (IntDomain Int)) := inferInstanceAs (DecidableEq Int)
        d.memberDecidable (IntDomain.memberDecidable d.keyDomain)
          (FloatDomain.memberDecidable Float.isNaN d.valueDomain) xs) (fun _ => {})
  | .intFloat32Map => registerDomain (MapDomain (IntDomain Int) (FloatDomain Float32))
      (.map .int .float32) rfl
      (fun d xs =>
        letI : DecidableEq (Domain.Carrier (IntDomain Int)) := inferInstanceAs (DecidableEq Int)
        d.memberDecidable (IntDomain.memberDecidable d.keyDomain)
          (FloatDomain.memberDecidable Float32.isNaN d.valueDomain) xs) (fun _ => {})

  | .momentRows => registerDomain (MomentDatasetDomain MomentFieldDomain) .momentRows rfl
      (fun d xs => d.memberDecidable d.vector.elementDomain.memberDecidable xs)
      (fun d => {size := d.vector.size})
  | .momentCalendar => registerDomain (MomentDatasetDomain MomentCalendarDomain) .momentCalendar rfl
      (fun d xs => d.memberDecidable d.vector.elementDomain.memberDecidable xs)
      (fun d => {size := d.vector.size})
  | .momentGroupedCalendar => registerDomain (MomentDatasetDomain MomentGroupedCalendarDomain) .momentGroupedCalendar rfl
      (fun d xs => d.memberDecidable d.vector.elementDomain.memberDecidable xs)
      (fun d => {size := d.vector.size})
  | .momentGrouped => registerDomain MomentGroupedDomain .momentCalendar rfl
      (fun d xs => d.memberDecidable
        (d.vector.elementDomain.memberDecidable d.vector.elementDomain.vector.elementDomain.memberDecidable) xs)
      (fun d => {size := d.vector.size})
  | .momentShared => registerDomain (MomentGroupedDomain (List Nat)) .momentSharedGroups rfl
      (fun d xs => d.memberDecidable
        (d.vector.elementDomain.memberDecidable d.vector.elementDomain.vector.elementDomain.memberDecidable) xs)
      (fun d => {size := d.vector.size})
  | .momentBatch => registerDomain MomentBatchDomain .momentBatch rfl
      MomentBatchDomain.memberDecidable (fun
        | .rows d _ => {size := d.vector.size}
        | .units d _ => {size := d.vector.size})
  | .momentTable => registerDomain MomentTableDomain .momentBatch rfl
      MomentTableDomain.memberDecidable (fun d => {size := d.rowCount})

structure MetricSpec where
  M : Type
  inst : Metric M
  same : M → M → Bool
  distance : Code
  distance_eq : @Metric.Distance M inst = distance.denote
  tag : UInt64
  value : Option M

abbrev registerMetric (M : Type) [mi : Metric M] [me : DecidableEq M]
    (distance : Code) (hd : Metric.Distance M = distance.denote) (tag : UInt64)
    (value : M) : MetricSpec :=
  ⟨M,mi,(fun a b => decide (a = b)),distance,hd,tag,some value⟩

/-- Additional integer selectors reserve three consecutive slots per dtype,
    in absolute/L1/L2 order. Earlier ABI values stay unchanged. -/
def NumericDType.integerSelectorBase : NumericDType → UInt64
  | .i8 => 19
  | .i16 => 22
  | .i32 => 25
  | .i64 => 28
  | .u8 => 31
  | .u16 => 34
  | .u32 => 37
  | _ => 0

def NumericDType.partitionSelectorBase : NumericDType → UInt64
  | .nat => 56
  | .f64 => 58
  | .f32 => 60
  | q => 62 + 2 * ((q.integerSelectorBase - 19) / 3)

abbrev MetricKey.spec : MetricKey → MetricSpec
  | .host => ⟨HostMetric,inferInstance,(fun a b => a.descriptor.same b.descriptor),
      .host,rfl,255,none⟩
  | .absolute q => registerMetric (AbsoluteDistance q.code.denote) q.code rfl
      (match q with | .nat => 0 | .f64 => 8 | .f32 => 15 | _ => q.integerSelectorBase) .unit
  | .absoluteRat => registerMetric (AbsoluteDistance Rat) .radius rfl 10 .unit
  | .l2Rat => registerMetric (L2Distance Rat) .radius rfl 80 .unit
  | .directional => registerMetric DirectionalDistance (.pair .nat .nat) rfl 1 .unit
  | .length => registerMetric LengthDistance .nat rfl 2 .unit
  | .symmetric => registerMetric SymmetricDistance .nat rfl 7 .unit
  | .l1 q => registerMetric (L1Distance q.code.denote) q.code rfl
      (match q with | .nat => 4 | .f64 => 9 | .f32 => 16 | _ => q.integerSelectorBase + 1) .unit
  | .l2 q => registerMetric (L2Distance q.code.denote) q.code rfl
      (match q with | .nat => 17 | .f64 => 5 | .f32 => 18 | _ => q.integerSelectorBase + 2) .unit
  | .lInf q b => registerMetric (LInfDistance q.code.denote) q.code rfl
      ((match q with | .nat => 11 | .f64 => 13 | .f32 => 40 | _ => 42 + 2 * ((q.integerSelectorBase - 19) / 3)) + if b then 1 else 0) ⟨b⟩
  | .l0pInf q squared => registerMetric
      (L0PInfDistance (if squared then 2 else 1) (AbsoluteDistance q.code.denote))
      (.partition q.code) rfl (q.partitionSelectorBase + if squared then 1 else 0) ⟨.unit⟩
  | .discrete => registerMetric DiscreteDistance .bool rfl 6 .unit
  | .momentBounds => registerMetric MomentBoundsDistance .momentBounds rfl 81 .unit

/-- The finite registry is the source for selector decoding and ABI metadata. -/
def MetricKey.all : List MetricKey :=
  [.absoluteRat, .l2Rat, .directional, .length, .symmetric, .discrete, .momentBounds] ++
    ([.nat, .f64, .f32, .i8, .i16, .i32, .i64, .u8, .u16, .u32] : List NumericDType).flatMap
      (fun q => [.absolute q, .l1 q, .l2 q, .lInf q false, .lInf q true, .l01Inf q, .l02Inf q])

def metricSelectors : Array (Option MetricKey) :=
  MetricKey.all.foldl (fun table key => table.set! key.spec.tag.toNat (some key))
    (Array.replicate 256 none)

/-- A single metric selector namespace for every foreign domain constructor. -/
def MetricKey.ofSelector (n : UInt8) : Option MetricKey :=
  metricSelectors[n.toNat]!

def MetricKey.upperExclusive : MetricKey → Option Nat
  | .absolute q | .l1 q | .l2 q | .lInf q _ | .l0pInf q _ => q.upperExclusive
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

def SpaceKey.sameDomain (k : SpaceKey) : k.D → k.D → Bool := k.domain.spec.same
def SpaceKey.sameMetric (k : SpaceKey) : k.M → k.M → Bool := k.metric.spec.same

/-- Built-in descriptor comparisons are decidable equality. Foreign identity
    comparison deliberately carries no equality claim about callbacks. -/
theorem SpaceKey.sameDomain_sound (k : SpaceKey) (hn : k.domain ≠ .host)
    (a b : k.D) (h : k.sameDomain a b = true) : a = b := by
  rcases k with ⟨d,m⟩
  cases d <;> first
    | exact False.elim (hn rfl)
    | exact of_decide_eq_true h

theorem SpaceKey.sameMetric_sound (k : SpaceKey) (hn : k.metric ≠ .host)
    (a b : k.M) (h : k.sameMetric a b = true) : a = b := by
  rcases k with ⟨d,m⟩
  cases m <;> first
    | exact False.elim (hn rfl)
    | exact of_decide_eq_true h

abbrev SpaceKey.code (k : SpaceKey) : Code := k.domain.spec.code
abbrev SpaceKey.distance (k : SpaceKey) : Code := k.metric.spec.distance

theorem SpaceKey.carrier_eq (k : SpaceKey) :
    @Domain.Carrier k.D k.domainInst = k.code.denote := k.domain.spec.carrier_eq

theorem SpaceKey.distance_eq (k : SpaceKey) :
    @Metric.Distance k.M k.metricInst = k.distance.denote := k.metric.spec.distance_eq

end OpenDP.Dynamic
