module

public import OpenDP.Transformations
public import OpenDP.Measurements
public import OpenDP.Measurements.Laplace
public import OpenDP.Measurements.Gaussian
public import OpenDP.Measurements.Vector
public import OpenDP.Measurements.Unsigned
public import OpenDP.Measurements.Continuous
public import OpenDP.Accounting
public import OpenDP.PLD.Convolution

@[expose] public section

set_option warningAsError true

namespace OpenDP.Dynamic

open Compact (Sampler)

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

structure Value where
  code : Code
  data : code.denote

def Value.as (v : Value) (c : Code) : Option c.denote :=
  if h : v.code = c then some (h ▸ v.data) else none

def Value.pair (a b : Value) : Value :=
  ⟨.pair a.code b.code, (a.data, b.data)⟩

def Value.first : Value → Option Value
  | ⟨.pair a _, (x, _)⟩ => some ⟨a, x⟩
  | _ => none

def Value.second : Value → Option Value
  | ⟨.pair _ b, (_, y)⟩ => some ⟨b, y⟩
  | _ => none


/-- A closed dispatch table of supported descriptor TYPE pairs, not a
    second representation of their values or semantics. -/
inductive Kind where
  | natDirectional
  | natAbsolute
  | natAbsoluteFloat
  | natListL1
  | natListL1Float
  | natListL2
  | intAbsolute
  | intAbsoluteFloat
  | f64ArrayLength
  | f64ArrayL1
  | f64ArrayL2
  | natListSymmetric
  | intListL1
  | intListL1Float
  | intListL2
  | boolDiscrete
  | intListSymmetric
  | ratAbsolute
  | floatAbsolute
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

/-- All dynamic information for one typed metric space. The equality
    witnesses connect interchange types to the actual typed instances. -/
structure SpaceSpec where
  D : Type
  M : Type
  domainInst : Domain D
  metricInst : Metric M
  spaceInst : @MetricSpace D M domainInst metricInst
  domainEq : DecidableEq D
  metricEq : DecidableEq M
  code : Code
  distance : Code
  carrier_eq : @Domain.Carrier D domainInst = code.denote
  distance_eq : @Metric.Distance M metricInst = distance.denote
  memberDecidable : (d : D) → (x : @Domain.Carrier D domainInst) →
    Decidable (@Domain.member D domainInst d x)
  metricTag : UInt64
  info : D → DomainInfo

abbrev registerSpace (D M : Type) [di : Domain D] [mi : Metric M]
    [si : MetricSpace D M] [de : DecidableEq D] [me : DecidableEq M]
    (code distance : Code)
    (hc : Domain.Carrier D = code.denote) (hd : Metric.Distance M = distance.denote)
    (memberDecidable : (d : D) → (x : Domain.Carrier D) → Decidable (Domain.member d x))
    (metricTag : UInt64) (info : D → DomainInfo) : SpaceSpec :=
  ⟨D,M,di,mi,si,de,me,code,distance,hc,hd,memberDecidable,metricTag,info⟩

/-- One registration per supported descriptor type pair. -/
abbrev Kind.spec : Kind → SpaceSpec
  | .natDirectional => registerSpace (IntDomain Nat) DirectionalDistance .nat (.pair .nat .nat)
      rfl rfl IntDomain.memberDecidable 1 unsignedInfo
  | .natAbsolute => registerSpace (IntDomain Nat) AbsoluteDistance .nat .nat
      rfl rfl IntDomain.memberDecidable 0 unsignedInfo
  | .natAbsoluteFloat => registerSpace (IntDomain Nat) (AbsoluteDistance Float) .nat .float
      rfl rfl IntDomain.memberDecidable 0 unsignedInfo
  | .natListL1 => registerSpace (VectorDomain (IntDomain Nat)) L1Distance .natList .nat
      rfl rfl intListMemberDecidable 4 unsignedVectorInfo
  | .natListL1Float => registerSpace (VectorDomain (IntDomain Nat)) (L1Distance Float) .natList .float
      rfl rfl intListMemberDecidable 4 unsignedVectorInfo
  | .natListL2 => registerSpace (VectorDomain (IntDomain Nat)) (L2Distance Float) .natList .float
      rfl rfl intListMemberDecidable 5 unsignedVectorInfo
  | .intAbsolute => registerSpace (IntDomain Int) AbsoluteDistance .int .nat
      rfl rfl IntDomain.memberDecidable 0 signedInfo
  | .intAbsoluteFloat => registerSpace (IntDomain Int) (AbsoluteDistance Float) .int .float
      rfl rfl IntDomain.memberDecidable 0 signedInfo
  | .f64ArrayLength => registerSpace FloatArrayDomain LengthDistance .f64Array .nat
      rfl rfl FloatArrayDomain.memberDecidable 2 floatArrayInfo
  | .f64ArrayL1 => registerSpace FloatArrayDomain (L1Distance Float) .f64Array .float
      rfl rfl FloatArrayDomain.memberDecidable 4 floatArrayInfo
  | .f64ArrayL2 => registerSpace FloatArrayDomain (L2Distance Float) .f64Array .float
      rfl rfl FloatArrayDomain.memberDecidable 5 floatArrayInfo
  | .natListSymmetric => registerSpace (VectorDomain (IntDomain Nat)) SymmetricDistance .natList .nat
      rfl rfl intListMemberDecidable 7 unsignedVectorInfo
  | .intListSymmetric => registerSpace (VectorDomain (IntDomain Int)) SymmetricDistance .intList .nat
      rfl rfl intListMemberDecidable 7 signedVectorInfo
  | .intListL1 => registerSpace (VectorDomain (IntDomain Int)) L1Distance .intList .nat
      rfl rfl intListMemberDecidable 4 signedVectorInfo
  | .intListL1Float => registerSpace (VectorDomain (IntDomain Int)) (L1Distance Float) .intList .float
      rfl rfl intListMemberDecidable 4 signedVectorInfo
  | .intListL2 => registerSpace (VectorDomain (IntDomain Int)) (L2Distance Float) .intList .float
      rfl rfl intListMemberDecidable 5 signedVectorInfo
  | .boolDiscrete => registerSpace BoolDomain DiscreteDistance .bool .bool
      rfl rfl (fun _ _ => isTrue True.intro) 6 (fun _ => {})
  | .ratAbsolute => registerSpace RatDomain RatAbsoluteDistance .rat .radius
      rfl rfl RatDomain.memberDecidable 0 (fun d => {
        lower := d.bounds.lower.map (fun q => ⟨.rat,q⟩)
        upper := d.bounds.upper.map (fun q => ⟨.rat,q⟩) })

  | .floatAbsolute => registerSpace (FloatDomain Float) (AbsoluteDistance Float) .float .float
      rfl rfl (FloatDomain.memberDecidable Float.isNaN · ·) 0 (fun d => {
        lower := d.bounds.lower.map (fun x => ⟨.float,x⟩)
        upper := d.bounds.upper.map (fun x => ⟨.float,x⟩)
        nan := d.nan })

abbrev Kind.D (k : Kind) : Type := k.spec.D
abbrev Kind.M (k : Kind) : Type := k.spec.M
abbrev Kind.domainInst (k : Kind) : Domain k.D := k.spec.domainInst
abbrev Kind.metricInst (k : Kind) : Metric k.M := k.spec.metricInst
abbrev Kind.spaceInst (k : Kind) : @MetricSpace k.D k.M k.domainInst k.metricInst :=
  k.spec.spaceInst
def Kind.domainEq (k : Kind) : DecidableEq k.D := k.spec.domainEq
def Kind.metricEq (k : Kind) : DecidableEq k.M := k.spec.metricEq
abbrev Kind.code (k : Kind) : Code := k.spec.code
abbrev Kind.distance (k : Kind) : Code := k.spec.distance

theorem Kind.carrier_eq (k : Kind) :
    @Domain.Carrier k.D k.domainInst = k.code.denote := k.spec.carrier_eq

theorem Kind.distance_eq (k : Kind) :
    @Metric.Distance k.M k.metricInst = k.distance.denote := k.spec.distance_eq

abbrev Kind.Trans (i o : Kind) :=
  @Transformation i.D i.M o.D o.M i.domainInst i.metricInst i.spaceInst o.domainInst o.metricInst o.spaceInst

abbrev Kind.Meas (i : Kind) (a : Type) :=
  @Measurement i.D i.M a i.domainInst i.metricInst i.spaceInst

def Kind.accepts (k : Kind) (d : k.D) (x : @Domain.Carrier k.D k.domainInst) : Bool :=
  @decide (@Domain.member k.D k.domainInst d x) (k.spec.memberDecidable d x)

/-- The type indices carry the selected instances, including when a
    concrete Kind is only known at runtime. Keep this dispatch local. -/
local instance (k : Kind) : Domain k.D := k.domainInst
local instance (k : Kind) : Metric k.M := k.metricInst
local instance (k : Kind) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

/-- A runtime space carries the actual descriptors and their compatibility,
    independently of any transformation or measurement. -/
structure PackedSpace where
  kind : Kind
  domain : kind.D
  metric : kind.M
  compatible : MetricSpace.compatible domain metric

def PackedSpace.info (s : PackedSpace) : DomainInfo := s.kind.spec.info s.domain

@[export odp_lean_space_member]
def ffiSpaceMember (s : PackedSpace) (v : Value) : Option UInt64 := do
  let raw ← v.as s.kind.code
  return if s.kind.accepts s.domain (cast s.kind.carrier_eq.symm raw) then 1 else 0

@[export odp_lean_space_carrier_tag]
def ffiSpaceCarrierTag (s : PackedSpace) : Option UInt64 := some s.kind.code.tag

@[export odp_lean_space_distance_tag]
def ffiSpaceDistanceTag (s : PackedSpace) : Option UInt64 := some s.kind.distance.tag

@[export odp_lean_space_metric_tag]
def ffiSpaceMetricTag (s : PackedSpace) : Option UInt64 := some s.kind.spec.metricTag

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
  input : Kind
  output : Kind
  value : input.Trans output

def Packed.chain (p q : Packed) : Option Packed :=
  if h : p.output = q.input then
    letI := q.input.domainEq
    letI := q.input.metricEq
    let f : p.input.Trans q.input := h ▸ p.value
    (OpenDP.chain f q.value).map fun v => ⟨p.input,q.output,v⟩
  else none

def Packed.invoke (p : Packed) (v : Value) : Option Value := do
  let raw ← v.as p.input.code
  let x := cast p.input.carrier_eq.symm raw
  if p.input.accepts p.value.inputDomain x then
    some ⟨p.output.code, cast p.output.carrier_eq (p.value.eval x)⟩
  else none

def Value.validDistance : Value → Bool
  | ⟨.float,x⟩ => decide (0 ≤ x)
  | _ => true

def Packed.map (p : Packed) (d : Value) : Option Value := do
  if !d.validDistance then none else
  let raw ← d.as p.input.distance
  return ⟨p.output.distance, cast p.output.distance_eq (p.value.map (cast p.input.distance_eq.symm raw))⟩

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
  | int
  | float
  | binary64

abbrev BulkCarrier.denote : BulkCarrier → Type
  | .int => Int
  | .float => Float
  | .binary64 => Numerics.Binary64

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
  input : Kind
  output : Code
  value : input.Meas output.denote
  bulk : Option {plan : Domain.Carrier input.D → BulkRelease output.denote //
    ∀ x, (plan x).eval = value.eval x} := none

def Packed.thenMeasurement (p : Packed) (q : PackedMeasurement) : Option PackedMeasurement :=
  if h : p.output = q.input then
    letI := q.input.domainEq
    letI := q.input.metricEq
    let f : p.input.Trans q.input := h ▸ p.value
    match hv : OpenDP.thenMeasurement f q.value with
    | none => none
    | some v =>
      some { input := p.input, output := q.output, value := v
             bulk := q.bulk.map fun b =>
               ⟨fun x => b.val (f.eval x), fun x =>
                 (b.property (f.eval x)).trans
                   (thenMeasurement_eval f q.value v hv x).symm⟩ }
  else none

def PackedMeasurement.pair (p q : PackedMeasurement) : Option PackedMeasurement :=
  if h : p.input = q.input then
    letI := q.input.domainEq
    letI := q.input.metricEq
    let f : q.input.Meas p.output.denote := h ▸ p.value
    (pairMeasurement f q.value).map
      fun v => { input := q.input, output := .pair p.output q.output, value := v }
  else none

def PackedMeasurement.prepare (p : PackedMeasurement) (v : Value) :
    Option (Domain.Carrier p.input.D) := do
  let raw ← v.as p.input.code
  let x := cast p.input.carrier_eq.symm raw
  if p.input.accepts p.value.inputDomain x then some x else none

/-- The equality witness ensures the optimized execution cannot change the
    sampler whose law is used by the measurement's privacy proof. -/
def packVector (k : Kind) (m : k.Meas (List Int))
    (draw : Int → Sampler Int) (xs : Domain.Carrier k.D → List Int)
    (finish : List Int → List Int)
    (he : ∀ x, m.eval x = Sampler.map finish (Sampler.traverse draw (xs x))) :
    PackedMeasurement :=
  { input := k, output := .intList, value := m
    bulk := some ⟨fun x => ⟨.int,.int,draw,xs x,finish⟩, fun x => (he x).symm⟩ }

def PackedMeasurement.map (p : PackedMeasurement) (d : Value) : Option Value := do
  if !d.validDistance then none else
  let raw ← d.as p.input.distance
  return ⟨.guarantee, p.value.map (cast p.input.distance_eq.symm raw)⟩

def Packed.inputSpace (p : Packed) : PackedSpace :=
  ⟨p.input,p.value.inputDomain,p.value.inputMetric,p.value.inputCompatible⟩

def Packed.outputSpace (p : Packed) : PackedSpace :=
  ⟨p.output,p.value.outputDomain,p.value.outputMetric,p.value.outputCompatible⟩

def PackedMeasurement.inputSpace (p : PackedMeasurement) : PackedSpace :=
  ⟨p.input,p.value.inputDomain,p.value.inputMetric,p.value.inputCompatible⟩

def PackedSpace.packIdentity (s : PackedSpace) : Packed :=
  ⟨s.kind,s.kind,s.identity⟩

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
def ffiChain (p q : Packed) : Option Packed := p.chain q

@[export odp_lean_dyn_invoke]
def ffiInvoke (p : Packed) (v : Value) : Option Value := p.invoke v

@[export odp_lean_dyn_map]
def ffiMap (p : Packed) (d : Value) : Option Value := p.map d

@[export odp_lean_dyn_check]
def ffiCheck (p : Packed) (dIn dOut : Value) : Option UInt64 := do
  let actual ← p.map dIn
  let ok ← actual.distanceLE dOut
  return if ok then 1 else 0

/-- Public binary64 parameters enter through their exact bit patterns. -/
@[export odp_lean_make_rr]
def ffiMakeRR (bits : UInt64) : Option PackedMeasurement := do
  let m ← makeRandomizedResponseBool (Float.ofBits bits)
  return ⟨.boolDiscrete, .bool, m, none⟩

open FloatLib.Floats.Formats.BinaryInterchange

def packVectorLaplace (d : VectorDomain (IntDomain Int)) (m : L1Distance)
    (scale : Float) : Option PackedMeasurement := do
  let s ← Model.toRat? (Numerics.ofFloat scale)
  if hn : 0 < s.num.toNat then
    let p := makeVectorLaplace d m s.num.toNat s.den hn s.den_pos
    some (packVector .intListL1 p (laplaceAt s.num.toNat s.den hn s.den_pos)
      id (vectorReleaseFinish d) (fun _ => rfl))
  else none

def packVectorLaplaceFloatDistance (d : VectorDomain (IntDomain Int)) (m : L1Distance Float)
    (scale : Float) : Option PackedMeasurement := do
  let s ← Model.toRat? (Numerics.ofFloat scale)
  if hn : 0 < s.num.toNat then
    let p := makeVectorLaplaceFloatDistance d m s.num.toNat s.den hn s.den_pos
    some (packVector .intListL1Float p (laplaceAt s.num.toNat s.den hn s.den_pos)
      id (vectorReleaseFinish d) (fun _ => rfl))
  else none

def packVectorGaussian (d : VectorDomain (IntDomain Int)) (m : L2Distance Float)
    (scale : Float) : Option PackedMeasurement := do
  let s ← Model.toRat? (Numerics.ofFloat scale)
  if hn : 0 < s.num.toNat then
    let p := makeVectorGaussian d m s.num.toNat s.den hn s.den_pos
    some (packVector .intListL2 p (gaussianAt s.num.toNat s.den hn s.den_pos)
      id (vectorReleaseFinish d) (fun _ => rfl))
  else none

def packNatVector (k : Kind) (m : k.Meas (List Nat))
    (draw : Int → Sampler Int) (xs : Domain.Carrier k.D → List Nat)
    (finish : List Int → List Nat)
    (he : ∀ x, m.eval x = Sampler.map finish (Sampler.traverse draw ((xs x).map Int.ofNat))) :
    PackedMeasurement :=
  { input := k, output := .natList, value := m
    bulk := some ⟨fun x => ⟨.int,.int,draw,(xs x).map Int.ofNat,finish⟩, fun x => (he x).symm⟩ }

def packFloatVector (k : Kind) (m : k.Meas FloatArray)
    (gaussian : Bool) (scale : Rat)
    (xs : Domain.Carrier k.D → FloatArray)
    (he : ∀ x, m.eval x = floatVectorRelease gaussian scale (xs x)) :
    PackedMeasurement :=
  { input := k, output := .f64Array, value := m
    bulk := some ⟨fun x => ⟨.float,.binary64,floatRelease gaussian scale,
      (xs x).data.toList, fun zs => (zs.map Numerics.toFloat).toFloatArray⟩,
      fun x => (he x).symm⟩ }

@[export odp_lean_make_laplace]
def ffiMakeLaplace (s : PackedSpace) (bits : UInt64) : Option PackedMeasurement :=
  match s with
  | ⟨.natAbsolute,d,m,_⟩ => do
    let scale ← decodeFloat (Float.ofBits bits)
    if hn : 0 < scale.num.toNat then
      some ⟨.natAbsolute,.nat,makeNatLaplace d m scale.num.toNat scale.den hn scale.den_pos,none⟩
    else none
  | ⟨.natAbsoluteFloat,d,m,_⟩ => do
    let scale ← decodeFloat (Float.ofBits bits)
    if hn : 0 < scale.num.toNat then
      some ⟨.natAbsoluteFloat,.nat,makeNatLaplaceFloatDistance d m scale.num.toNat scale.den hn scale.den_pos,none⟩
    else none
  | ⟨.natListL1,d,m,_⟩ => do
    let scale ← decodeFloat (Float.ofBits bits)
    if hn : 0 < scale.num.toNat then
      let p := makeNatVectorLaplace d m scale.num.toNat scale.den hn scale.den_pos
      some (packNatVector .natListL1 p (laplaceAt scale.num.toNat scale.den hn scale.den_pos)
        id (List.map (unsignedRelease d.elementDomain)) (fun _ => rfl))
    else none
  | ⟨.natListL1Float,d,m,_⟩ => do
    let scale ← decodeFloat (Float.ofBits bits)
    if hn : 0 < scale.num.toNat then
      let p := makeNatVectorLaplaceFloatDistance d m scale.num.toNat scale.den hn scale.den_pos
      some (packNatVector .natListL1Float p (laplaceAt scale.num.toNat scale.den hn scale.den_pos)
        id (List.map (unsignedRelease d.elementDomain)) (fun _ => rfl))
    else none
  | ⟨.intAbsolute,d,m,_⟩ => do
    let p ← makeDiscreteLaplaceFloat d m (Float.ofBits bits)
    return ⟨.intAbsolute,.int,p,none⟩
  | ⟨.intAbsoluteFloat,d,m,_⟩ => do
    let p ← makeDiscreteLaplaceFloatDistance d m (Float.ofBits bits)
    return ⟨.intAbsoluteFloat,.int,p,none⟩
  | ⟨.intListL1,d,m,_⟩ =>
    packVectorLaplace d m (Float.ofBits bits)
  | ⟨.intListL1Float,d,m,_⟩ =>
    packVectorLaplaceFloatDistance d m (Float.ofBits bits)
  | ⟨.f64ArrayL1,d,m,hc⟩ => do
    let scale ← decodeFloat (Float.ofBits bits)
    if hs : 0 < scale then
      some (packFloatVector .f64ArrayL1 (makeFloatVectorLaplace d m hc scale hs)
        false scale id (fun _ => rfl))
    else none
  | ⟨.ratAbsolute,d,m,_⟩ => do
    let p ← makeContinuousLaplaceFloat d m (Float.ofBits bits)
    return ⟨.ratAbsolute,.float,p.postprocess (fun x => Float.ofBits x.toNatBits.toUInt64),none⟩
  | ⟨.floatAbsolute,d,m,_⟩ => do
    let p ← makeFloatNoiseFloat false d m (Float.ofBits bits)
    return ⟨.floatAbsolute,.float,p,none⟩
  | _ => none

@[export odp_lean_make_gaussian]
def ffiMakeGaussian (s : PackedSpace) (bits : UInt64) : Option PackedMeasurement :=
  match s with
  | ⟨.natAbsolute,d,m,_⟩ => do
    let scale ← decodeFloat (Float.ofBits bits)
    if hn : 0 < scale.num.toNat then
      some ⟨.natAbsolute,.nat,makeNatGaussian d m scale.num.toNat scale.den hn scale.den_pos,none⟩
    else none
  | ⟨.natAbsoluteFloat,d,m,_⟩ => do
    let scale ← decodeFloat (Float.ofBits bits)
    if hn : 0 < scale.num.toNat then
      some ⟨.natAbsoluteFloat,.nat,makeNatGaussianFloatDistance d m scale.num.toNat scale.den hn scale.den_pos,none⟩
    else none
  | ⟨.natListL2,d,m,_⟩ => do
    let scale ← decodeFloat (Float.ofBits bits)
    if hn : 0 < scale.num.toNat then
      let p := makeNatVectorGaussian d m scale.num.toNat scale.den hn scale.den_pos
      some (packNatVector .natListL2 p (gaussianAt scale.num.toNat scale.den hn scale.den_pos)
        id (List.map (unsignedRelease d.elementDomain)) (fun _ => rfl))
    else none
  | ⟨.intAbsolute,d,m,_⟩ => do
    let p ← makeDiscreteGaussianFloat d m (Float.ofBits bits)
    return ⟨.intAbsolute,.int,p,none⟩
  | ⟨.intAbsoluteFloat,d,m,_⟩ => do
    let p ← makeDiscreteGaussianFloatDistance d m (Float.ofBits bits)
    return ⟨.intAbsoluteFloat,.int,p,none⟩
  | ⟨.intListL2,d,m,_⟩ =>
    packVectorGaussian d m (Float.ofBits bits)
  | ⟨.f64ArrayL2,d,m,hc⟩ => do
    let scale ← decodeFloat (Float.ofBits bits)
    if hs : 0 < scale then
      some (packFloatVector .f64ArrayL2 (makeFloatVectorGaussian d m hc scale hs)
        true scale id (fun _ => rfl))
    else none
  | ⟨.ratAbsolute,d,m,_⟩ => do
    let p ← makeContinuousGaussianFloat d m (Float.ofBits bits)
    return ⟨.ratAbsolute,.float,p.postprocess (fun x => Float.ofBits x.toNatBits.toUInt64),none⟩
  | ⟨.floatAbsolute,d,m,_⟩ => do
    let p ← makeFloatNoiseFloat true d m (Float.ofBits bits)
    return ⟨.floatAbsolute,.float,p,none⟩
  | _ => none

@[export odp_lean_then_measurement]
def ffiThenMeasurement (p : Packed) (q : PackedMeasurement) : Option PackedMeasurement :=
  p.thenMeasurement q

@[export odp_lean_measure_pair]
def ffiMeasurePair (p q : PackedMeasurement) : Option PackedMeasurement := p.pair q

/-- Both paths use the same cursor semantics; bulk releases commit each
    completed coordinate before refilling for the next. -/
@[export odp_lean_measure_invoke]
def ffiMeasureInvoke (p : PackedMeasurement) (v : Value) : IO (Option Value) := do
  match p.prepare v with
  | none => pure none
  | some x =>
    let h ← IO.FS.Handle.mk "/dev/urandom" .read
    let c : Compact.Cursor := ⟨ByteArray.empty,0,Nat.zero_le _⟩
    let (a,_) ← match p.bulk with
      | none => (p.value.eval x).runBuffered h c
      | some b => (b.val x).runBuffered h c
    return some ⟨p.output,a⟩

@[export odp_lean_measure_map]
def ffiMeasureMap (p : PackedMeasurement) (d : Value) : Option Value := p.map d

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

/-- The epsilon budget is supplied as its exact binary64 bits, and slack
    as a public rational numerator and denominator. -/
@[export odp_lean_guarantee_allows]
def ffiGuaranteeAllows (v : Value) (eps num den : UInt64) : Option UInt64 := do
  let g ← v.as .guarantee
  if den == 0 then none else
    let b : ApproxDP := ⟨Numerics.ofFloat (Float.ofBits eps), (num.toNat : Rat) / (den.toNat : Rat)⟩
    some (if g.allows b then 1 else 0)

@[export odp_lean_guarantee_log_delta_batch]
def ffiGuaranteeLogDeltaBatch (v eps : Value) : Option Value := do
  let g ← v.as .guarantee
  let xs ← eps.as .f64Array
  let ys ← g.logDeltaBatch (xs.data.map Numerics.ofFloat)
  return ⟨.f64Array, ⟨ys.toArray.map Numerics.toFloat⟩⟩

@[export odp_lean_guarantee_tradeoff_batch]
def ffiGuaranteeTradeoffBatch (v alphas : Value) : Option Value := do
  let g ← v.as .guarantee
  let xs ← alphas.as .f64Array
  let ys ← g.tradeoffBatch (xs.data.map Numerics.ofFloat)
  return ⟨.f64Array, ⟨ys.toArray.map Numerics.toFloat⟩⟩

@[export odp_lean_guarantee_epsilon_batch]
def ffiGuaranteeEpsilonBatch (v logs : Value) : Option Value := do
  let g ← v.as .guarantee
  let xs ← logs.as .f64Array
  let ys ← g.epsilonBatch (xs.data.map Numerics.ofFloat)
  return ⟨.f64Array, ⟨ys.toArray.map Numerics.toFloat⟩⟩

@[export odp_lean_guarantee_allows_zcdp]
def ffiGuaranteeAllowsZCDP (v : Value) (num den : UInt64) : Option UInt64 := do
  let g ← v.as .guarantee
  if den == 0 then none else
    some (if g.allowsZCDP ((num.toNat : Rat)/(den.toNat : Rat)) then 1 else 0)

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
  match metric with
  | 0 => some ⟨.natAbsolute,d,.unit,True.intro⟩
  | 1 => some ⟨.natDirectional,d,.unit,True.intro⟩
  | 2 => some ⟨.natAbsoluteFloat,d,.unit,True.intro⟩
  | _ => none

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
  match metric with
  | 0 => some ⟨.intAbsolute,d,.unit,True.intro⟩
  | 1 => some ⟨.intAbsoluteFloat,d,.unit,True.intro⟩
  | _ => none

@[export odp_lean_space_nat_vector]
def ffiSpaceNatVector (metric width flags : UInt8) (lo hi size : UInt64) : Option PackedSpace := do
  if flags.toNat ≥ 8 then none else
  let element ← publicUnsignedDomain width flags.toNat lo hi
  let d : VectorDomain (IntDomain Nat) := ⟨element,if flags.toNat ≥ 4 then some size.toNat else none⟩
  match metric with
  | 0 => some ⟨.natListL1,d,.unit,True.intro⟩
  | 1 => some ⟨.natListL2,d,.unit,True.intro⟩
  | 2 => some ⟨.natListSymmetric,d,.unit,True.intro⟩
  | 3 => some ⟨.natListL1Float,d,.unit,True.intro⟩
  | _ => none

@[export odp_lean_space_int_vector]
def ffiSpaceIntVector (metric width flags : UInt8) (lo hi size : UInt64) : Option PackedSpace := do
  if flags.toNat ≥ 8 then none else
  let element ← publicSignedDomain width flags.toNat lo hi
  let d : VectorDomain (IntDomain Int) :=
    ⟨element,if flags.toNat ≥ 4 then some size.toNat else none⟩
  match metric with
  | 0 => some ⟨.intListL1,d,.unit,True.intro⟩
  | 1 => some ⟨.intListL2,d,.unit,True.intro⟩
  | 2 => some ⟨.intListSymmetric,d,.unit,True.intro⟩
  | 3 => some ⟨.intListL1Float,d,.unit,True.intro⟩
  | _ => none

/-- Exact-rational intermediate space for noise addition. -/
@[export odp_lean_space_rat]
def ffiSpaceRat : Unit → PackedSpace := fun _ =>
  ⟨.ratAbsolute,{},.unit,True.intro⟩

@[export odp_lean_value_rat_from_f64_bits]
def ffiRatFromF64Bits (bits : UInt64) : Option Value := do
  let q ← Model.toRat? (Numerics.ofFloat (Float.ofBits bits))
  return ⟨.rat,q⟩

@[export odp_lean_space_bool]
def ffiSpaceBool : Unit → PackedSpace := fun _ => ⟨.boolDiscrete,.all,.unit,True.intro⟩

@[export odp_lean_space_f64_array]
def ffiSpaceFloatArray (metric flags nan : UInt8) (lo hi size : UInt64) : Option PackedSpace := do
  if flags.toNat ≥ 8 || nan > 1 then none else
  let l := Float.ofBits lo
  let u := Float.ofBits hi
  if (flags.toNat % 2 = 1 && l.isNaN) || (flags.toNat / 2 % 2 = 1 && u.isNaN) then none else
  let b ← publicBounds flags.toNat l u
  let d : FloatArrayDomain := ⟨⟨b, nan == 1⟩, if flags.toNat ≥ 4 then some size.toNat else none⟩
  match metric with
  | 0 => some ⟨.f64ArrayLength,d,.unit,True.intro⟩
  | 1 => if hc : d.elementDomain.nan = false then some ⟨.f64ArrayL1,d,.unit,hc⟩ else none
  | 2 => if hc : d.elementDomain.nan = false then some ⟨.f64ArrayL2,d,.unit,hc⟩ else none
  | _ => none

@[export odp_lean_space_float]
def ffiSpaceFloat (flags nan : UInt8) (lo hi : UInt64) : Option PackedSpace := do
  if flags.toNat ≥ 4 || nan != 0 then none else
  let l := Float.ofBits lo
  let u := Float.ofBits hi
  if (flags.toNat % 2 = 1 && l.isNaN) || (flags.toNat / 2 % 2 = 1 && u.isNaN) then none else
  let b ← publicBounds flags.toNat l u
  some ⟨.floatAbsolute,⟨b,false⟩,.unit,rfl⟩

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

@[export odp_lean_value_as_nat]
def ffiAsNat (v : Value) : Option UInt64 := do
  let n ← v.as .nat
  if n < 18446744073709551616 then some n.toUInt64 else none

/-- Failure means the already-computed value does not fit signed 64 bits;
    neither sampling nor the privacy map is restricted to that range. -/
def intToBits (n : Int) : Option UInt64 :=
  if -9223372036854775808 ≤ n ∧ n < 9223372036854775808 then
    some ((if n < 0 then n + 18446744073709551616 else n).toNat.toUInt64)
  else none

@[export odp_lean_value_as_int64_bits]
def ffiAsInt64Bits (v : Value) : Option UInt64 := do
  intToBits (← v.as .int)

@[export odp_lean_value_as_int64_array]
def ffiAsInt64Array (v : Value) : Option (Array UInt64) := do
  let xs ← v.as .intList
  return (← xs.mapM intToBits).toArray

@[export odp_lean_value_as_nat64_array]
def ffiAsNat64Array (v : Value) : Option (Array UInt64) := do
  let xs ← v.as .natList
  return (← xs.mapM (fun n =>
    if n < 18446744073709551616 then some n.toUInt64 else none)).toArray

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
