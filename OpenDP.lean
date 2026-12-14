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
public import OpenDP.Dynamic.Registry

@[expose] public section

set_option warningAsError true

namespace OpenDP.Dynamic

open Compact (Sampler)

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
  private reserve : (Metric.Distance input.kind.M → Except Error PrivacyGuarantee) →
    EIO Error (Option (BaseIO Unit))
  private privacyLoss : Option (Metric.Distance input.kind.M → EIO Error PrivacyGuarantee) := none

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
  | .odometer _ => 16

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

def Value.validDistance (metric : MetricKey) : Value → Bool
  | .mk .nat x => (metric.upperExclusive.map (fun hi => decide (x < hi))).getD true
  | .mk .int x => decide (0 ≤ x) &&
      (metric.upperExclusive.map (fun hi => decide (x.toNat < hi))).getD true
  | .mk .float x => decide (0 ≤ x)
  | .mk .float32 x => decide (0 ≤ x)
  | .mk .radius x => decide (0 ≤ x)
  | _ => true

def Value.readDistance (d : Value) (k : SpaceKey) : Except Error k.distance.denote := do
  let raw ← d.read k.distance
  if !d.validDistance k.metric then throw .invalidDistance
  return raw

def Packed.map (p : Packed) (d : Value) : Except Error Value := do
  let raw ← d.readDistance p.input
  let y ← p.value.map (cast p.input.distance_eq.symm raw)
  let result : Value := .mk p.output.distance (cast p.output.distance_eq y)
  if !result.validDistance p.output.metric then throw .numericError
  return result

def Value.distanceLE (a b : Value) : Option Bool :=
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
  let raw ← d.readDistance p.input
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
  let _ ← dOut.readDistance p.output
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
        if !x.validDistance input.kind.metric then throw .invalidDistance
        let some r := map x | throw .callback
        let y ← r.readDistance output.kind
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

def ffiMakeNoise (gaussian : Bool) (s : PackedSpace) (bits : UInt64) :
    Option PackedMeasurement := do
  let scale ← decodeFloat (Float.ofBits bits)
  match s with
  | ⟨⟨.nat,.absolute q⟩,d,m,_⟩ => do
    let p ← integerNoiseAtScale scale (fun _ => makeZeroInteger d m)
      (fun num den hn hd => if gaussian then makeDiscreteGaussian d m num den hn hd
        else makeDiscreteLaplace d m num den hn hd)
    return packMeasurement ⟨.nat,.absolute q⟩ .nat p
  | ⟨⟨.int,.absolute q⟩,d,m,_⟩ => do
    let p ← integerNoiseAtScale scale (fun _ => makeZeroInteger d m)
      (fun num den hn hd => if gaussian then makeDiscreteGaussian d m num den hn hd
        else makeDiscreteLaplace d m num den hn hd)
    return packMeasurement ⟨.int,.absolute q⟩ .int p
  | ⟨⟨.natList,.l1 q⟩,d,m,_⟩ =>
    if gaussian then none else
      integerNoiseAtScale scale
        (fun _ => packMeasurement ⟨.natList,.l1 q⟩ .natList (makeZeroVectorLaplace d m))
        (fun num den hn hd =>
          let lap := laplaceAt num den hn hd
          packVector ⟨.natList,.l1 q⟩ .natList
          (makeVectorLaplace d m num den hn hd) (fun a => lap (Int.ofNat a))
          id (vectorReleaseFinish d) (fun _ => rfl))
  | ⟨⟨.intList,.l1 q⟩,d,m,_⟩ =>
    if gaussian then none else
      integerNoiseAtScale scale
        (fun _ => packMeasurement ⟨.intList,.l1 q⟩ .intList (makeZeroVectorLaplace d m))
        (fun num den hn hd =>
          let lap := laplaceAt num den hn hd
          packVector ⟨.intList,.l1 q⟩ .intList
          (makeVectorLaplace d m num den hn hd) lap
          id (vectorReleaseFinish d) (fun _ => rfl))
  | ⟨⟨.natList,.l2 q⟩,d,m,_⟩ =>
    if !gaussian then none else
      integerNoiseAtScale scale
        (fun _ => packMeasurement ⟨.natList,.l2 q⟩ .natList
          (makeZeroVectorGaussian d m))
        (fun num den hn hd =>
          let gau := gaussianAt num den hn hd
          packVector ⟨.natList,.l2 q⟩ .natList
          (makeVectorGaussian d m num den hn hd) (fun a => gau (Int.ofNat a))
          id (vectorReleaseFinish d) (fun _ => rfl))
  | ⟨⟨.intList,.l2 q⟩,d,m,_⟩ =>
    if !gaussian then none else
      integerNoiseAtScale scale
        (fun _ => packMeasurement ⟨.intList,.l2 q⟩ .intList
          (makeZeroVectorGaussian d m))
        (fun num den hn hd =>
          let gau := gaussianAt num den hn hd
          packVector ⟨.intList,.l2 q⟩ .intList
          (makeVectorGaussian d m num den hn hd) gau
          id (vectorReleaseFinish d) (fun _ => rfl))
  | ⟨⟨.f64Array,.l1 q⟩,d,m,hc⟩ =>
    if gaussian then none else
      noiseAtScale scale
        (fun _ => packMeasurement ⟨.f64Array,.l1 q⟩ .f64Array
          (makeZeroFloatVector (Q := q.code.denote) d m hc (fun x => x.data.toList) List.toFloatArray 1 (by decide) id
          (fun _ _ _ h => h)))
        (fun hs =>
          packVector ⟨.f64Array,.l1 q⟩ .f64Array
          (makeFloatVectorLaplace d m hc scale hs) (floatRelease false scale)
          (fun x => x.data.toList) (fun zs => (zs.map Numerics.toFloat).toFloatArray)
          (fun _ => rfl))
  | ⟨⟨.f64Array,.l2 q⟩,d,m,hc⟩ =>
    if !gaussian then none else
      noiseAtScale scale
        (fun _ => packMeasurement ⟨.f64Array,.l2 q⟩ .f64Array
          (makeZeroFloatVector (Q := q.code.denote) d m hc (fun x => x.data.toList) List.toFloatArray 2 (by decide) id
          (fun _ _ _ h => h)))
        (fun hs =>
          packVector ⟨.f64Array,.l2 q⟩ .f64Array
          (makeFloatVectorGaussian d m hc scale hs) (floatRelease true scale)
          (fun x => x.data.toList) (fun zs => (zs.map Numerics.toFloat).toFloatArray)
          (fun _ => rfl))
  | ⟨⟨.rat,.absoluteRat⟩,d,m,_⟩ => do
    let p ← noiseAtScale scale (fun _ => makeZeroRat d m)
      (fun hs => if gaussian then makeContinuousGaussian d m scale hs
        else makeContinuousLaplace d m scale hs)
    return packMeasurement ⟨.rat,.absoluteRat⟩ .float (p.postprocess Numerics.toFloat)
  | ⟨⟨.float,.absolute q⟩,d,m,hc⟩ => do
    let p ← noiseAtScale scale (fun _ => makeZeroFloat d m hc)
      (fun hs => makeFloatNoise gaussian d m hc scale hs)
    return packMeasurement ⟨.float,.absolute q⟩ .float p
  | ⟨⟨.float32,.absolute q⟩,d,m,hc⟩ => do
    let p ← noiseAtScale scale (fun _ => makeZeroFloat d m hc)
      (fun hs => makeFloatNoise gaussian d m hc scale hs)
    return packMeasurement ⟨.float32,.absolute q⟩ .float32 p
  | ⟨⟨.f32List,.l1 q⟩,d,m,hc⟩ =>
    if gaussian then none else
      noiseAtScale scale
        (fun _ => packMeasurement ⟨.f32List,.l1 q⟩ .f32List
          (makeZeroFloatVector (A := Float32) (Q := q.code.denote) d m hc id id 1 (by decide) id (fun _ _ _ h => h)))
        (fun hs =>
          packVector ⟨.f32List,.l1 q⟩ .f32List
          (makeFloatListLaplace d m hc scale hs) (floatRelease (A := Float32) false scale)
          id (List.map (FloatCarrier.decode (A := Float32))) (fun _ => rfl))
  | ⟨⟨.f32List,.l2 q⟩,d,m,hc⟩ =>
    if !gaussian then none else
      noiseAtScale scale
        (fun _ => packMeasurement ⟨.f32List,.l2 q⟩ .f32List
          (makeZeroFloatVector (A := Float32) (Q := q.code.denote) d m hc id id 2 (by decide) id (fun _ _ _ h => h)))
        (fun hs =>
          packVector ⟨.f32List,.l2 q⟩ .f32List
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
      let reserve := fun map => do
        let g ← EIO.ofExcept (map dIn)
        reserveBudgetQuery state charge g
      return (.queryable ⟨s,x,reserve,none⟩,cursor)
    },true⟩

@[no_expose] def packAdaptiveComposition (s : PackedSpace)
    (dIn : Metric.Distance s.kind.M) (slots : List Rat)
    (_hs : ∀ e ∈ slots, 0 ≤ e) (concentrated : Bool) : PackedMeasurement :=
  let covers := fun d => (s.kind.spaceInst.covers d dIn).val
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
  let raw ← d.readDistance s.kind
  let xs ← budgets.read .f64Array
  let some slots := xs.data.toList.mapM decodeFloat | throw .invalidDistance
  if hs : ∀ e ∈ slots, 0 ≤ e then
    return packAdaptiveComposition s (cast s.kind.distance_eq.symm raw) slots hs (concentrated != 0)
  else throw .invalidDistance : Except Error PackedMeasurement).mapError Error.code

/-- Fixed allocations at one public Rényi order. -/
@[no_expose, export odp_lean_make_adaptive_renyi]
def ffiMakeAdaptiveRenyi (s : PackedSpace) (d budgets : Value) (orderBits : UInt64) :
    Except UInt64 PackedMeasurement := (do
  let raw ← d.readDistance s.kind
  let xs ← budgets.read .f64Array
  let some slots := xs.data.toList.mapM decodeFloat | throw .invalidDistance
  let order := Numerics.ofFloat (Float.ofBits orderBits)
  let some alpha := Model.toRat? order | throw .invalidDistance
  if 1 < alpha ∧ (∀ e ∈ slots, 0 ≤ e) then
    let dIn := cast s.kind.distance_eq.symm raw
    let covers := fun e => (s.kind.spaceInst.covers e dIn).val
    return packBudgetComposition s dIn slots (fixedSlotCharge (fixedRenyiAllows order))
      (fixedRenyiMap order covers slots)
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
        let a ← runReservedQuery (q.reserve m.map) (fun _ => runRelease (m.eval q.data))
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


/-- Construct an uncapped odometer. Its queryable records public maps before
    invoking any one-shot child, including children whose release fails. -/
@[no_expose, export odp_lean_make_odometer]
def ffiMakeOdometer (s : PackedSpace) : Value :=
  .odometer ⟨s,none⟩

@[no_expose, export odp_lean_make_odometer_at]
def ffiMakeOdometerAt (s : PackedSpace) (d : Value) : Except UInt64 Value := (do
  let raw ← d.readDistance s.kind
  return .odometer ⟨s,some (cast s.kind.distance_eq.symm raw)⟩ :
    Except Error Value).mapError Error.code

/-- Realized exact per-query accounting. In particular, no approximate
    mixture or independent-product profile is treated as an adaptive bound. -/
@[no_expose] def realizedExactCosts (gs : List PrivacyGuarantee) : PrivacyGuarantee :=
  let gs := gs.map PrivacyGuarantee.withPureZCDP
  let sumCosts (cost : PrivacyGuarantee → Option Rat) : Option Rat := do
    let es ← gs.mapM fun g => do
      let e ← cost g
      if 0 ≤ e then some e else none
    return es.sum
  let pureCost := sumCosts PrivacyGuarantee.finitePureCost
  let zCost := sumCosts PrivacyGuarantee.finiteZCDPCost
  let renyi (direction : PrivacyGuarantee → DirectionalGuarantee) : Option RenyiRepresentation := do
    let cs ← gs.mapM fun g => (direction g).exactRenyi
    return ⟨cs.foldl productRenyi (linearRenyi 0 0),0,none⟩
  let direct : DirectionalGuarantee := {
    approxDP := pureCost.map fun e => ⟨Numerics.roundUp e,0⟩
    zcdp := zCost.map fun e => ⟨e,0⟩ }
  ⟨{direct with renyi := renyi (·.forward)}, {direct with renyi := renyi (·.reverse)}⟩

/-- One odometer execution path, optionally constrained by a verified
    public admission rule. The accounting state and map history are
    reserved together, before invoking the private computation. -/
@[no_expose] def PackedOdometer.spawn (o : PackedOdometer)
    (x : Domain.Carrier o.input.kind.D) (initial : R)
    (prepare : (Metric.Distance o.input.kind.M → Except Error PrivacyGuarantee) → Except Error C)
    (charge : R → C → Option R) : EIO Error PackedQueryable := do
  let s := o.input
  let state ← Std.Mutex.new (some (initial,
    ([] : List (Metric.Distance s.kind.M → Except Error PrivacyGuarantee))))
  let reserve := fun m => do
    let c ← EIO.ofExcept (prepare m)
    reserveBudgetQuery state (fun (r,maps) (cost,map) =>
      (charge r cost).map fun next => (next,map::maps)) (c,m)
  let report := fun d => do
    if let some limit := o.distance then
      if !(s.kind.spaceInst.covers d limit).val then throw .invalidDistance
    let current ← state.atomically (m := BaseIO) get
    let some (_,maps) := current | throw .failedFunction
    let gs ← EIO.ofExcept (maps.reverse.mapM fun m => m d)
    return realizedExactCosts gs
  return ⟨s,x,reserve,some report⟩

@[no_expose] def PackedOdometer.invoke (o : PackedOdometer) (v : Value) : EIO Error Value := do
  let x ← EIO.ofExcept (o.input.readMember v)
  return .queryable (← o.spawn x () (fun _ => .ok ()) (fun _ _ => some ()))

@[no_expose, export odp_lean_odometer_invoke]
def ffiOdometerInvoke (o v : Value) : EIO UInt64 Value :=
  EIO.adapt Error.code (match o with
    | .odometer meter => meter.invoke v
    | _ => throw .type)

/-- The returned bound is realized exact accounting, not a uniform
    privacy guarantee for the adaptively selected transcript. -/
@[no_expose, export odp_lean_odometer_privacy_loss]
def ffiOdometerPrivacyLoss (v d : Value) : EIO UInt64 Value := EIO.adapt Error.code (do
  let .queryable q := v | throw .type
  let some report := q.privacyLoss | throw .type
  let raw ← EIO.ofExcept (d.readDistance q.input.kind)
  let g ← report (cast q.input.kind.distance_eq.symm raw)
  return .mk .guarantee g)

/-- A filter may only restrict the odometer's configured radius. -/
@[no_expose] def PackedOdometer.filterDistance (o : PackedOdometer) (d : Value) :
    Except Error (Metric.Distance o.input.kind.M) := do
  let raw ← d.readDistance o.input.kind
  let dIn := cast o.input.kind.distance_eq.symm raw
  if let some limit := o.distance then
    if !(o.input.kind.spaceInst.covers dIn limit).val then throw .invalidDistance
  return dIn

/-- Attach a certified cap to an odometer's admission transition.
    The queryable still owns and reports its actual accepted map history. -/
@[no_expose] def packOdometerFilter (o : PackedOdometer)
    (dIn : Metric.Distance o.input.kind.M) (initial : R)
    (charge : R → PrivacyGuarantee → Option R)
    (privacy : Metric.Distance o.input.kind.M → Option PrivacyGuarantee) : PackedMeasurement :=
  let s := o.input
  ⟨s.kind,{
    inputDomain := s.domain, inputMetric := s.metric, inputCompatible := s.compatible,
    map := fun d => match privacy d with
      | some g => .ok g
      | none => .error .invalidDistance,
    eval := fun x _ cursor => do
      if !s.kind.accepts s.domain x then throw .domainMismatch
      let q ← ({o with distance := some dIn}).spawn x initial (fun m => m dIn) charge
      return (.queryable q,cursor)
    },true⟩

/-- Fixed total pure-DP or zCDP cap. Admission spends actual certified cost. -/
@[no_expose, export odp_lean_make_scalar_privacy_filter]
def ffiMakeScalarPrivacyFilter (v d : Value) (bits : UInt64)
    (concentrated : UInt8) : Except UInt64 PackedMeasurement := (do
  let .odometer o := v | throw .type
  let dIn ← o.filterDistance d
  let s := o.input
  let some budget := decodeFloat (Float.ofBits bits) | throw .invalidDistance
  if 0 ≤ budget then
    let covers := fun e => (s.kind.spaceInst.covers e dIn).val
    if concentrated != 0 then
      return packOdometerFilter o dIn budget (fun r g => pureDPCharge r g.finiteZCDPCost)
        (fixedZCDPMap covers [budget])
    else
      return packOdometerFilter o dIn budget (fun r g => pureDPCharge r g.finitePureCost)
        (fixedBudgetMap covers [budget])
  else throw .invalidDistance : Except Error PackedMeasurement).mapError Error.code

/-- Native exact-RDP filter. Keep grid validation, admission and the
    declared-cap privacy map in the same verified accounting module. -/
@[no_expose, export odp_lean_make_exact_rdp_filter]
def ffiMakeExactRDPFilter (v d grid bounds : Value) :
    Except UInt64 PackedMeasurement := (do
  let .odometer o := v | throw .type
  let dIn ← o.filterDistance d
  let s := o.input
  let xs ← grid.read .f64Array
  let ys ← bounds.read .f64Array
  let orders := xs.data.map Numerics.ofFloat
  let some rs := ys.data.toList.mapM decodeFloat | throw .invalidDistance
  let values := rs.toArray
  if h : values.size = orders.size then
    let caps : Vector Rat orders.size := ⟨values,h⟩
    let some initial := exactRDPInitial orders caps | throw .invalidDistance
    let covers := fun e => (s.kind.spaceInst.covers e dIn).val
    return packOdometerFilter o dIn initial (fun state g => state.addExactRDPWithin g caps)
      (exactRDPFilterMap orders caps covers)
  else throw .invalidDistance : Except Error PackedMeasurement).mapError Error.code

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
  | ⟨⟨.intList,.lInf q b⟩,d,m,_⟩ =>
    let p ← makeNoisyMaxFloatDistance d m scale neg alg
    return packMeasurement ⟨.intList,.lInf q b⟩ .nat p
  | ⟨⟨.natList,.lInf q b⟩,d,m,_⟩ =>
    let p ← makeNatNoisyMaxFloatDistance d m scale neg alg
    return packMeasurement ⟨.natList,.lInf q b⟩ .nat p
  | ⟨⟨.f64Array,.lInf q b⟩,d,m,_⟩ =>
    let p ← makeFloatArrayNoisyMax d m scale neg alg
    return packMeasurement ⟨.f64Array,.lInf q b⟩ .nat p
  | ⟨⟨.f32List,.lInf q b⟩,d,m,_⟩ =>
    let p ← makeFloat32NoisyMax d m scale neg alg
    return packMeasurement ⟨.f32List,.lInf q b⟩ .nat p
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
      if !x.validDistance input.kind.metric then throw .invalidDistance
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
  | ⟨⟨.intList,.lInf q b⟩,d,m,_⟩ =>
    let p ← makeNoisyTopKFloatDistance d m scale k.toNat neg alg
    return packMeasurement ⟨.intList,.lInf q b⟩ .natList p
  | ⟨⟨.natList,.lInf q b⟩,d,m,_⟩ =>
    let p ← makeNatNoisyTopKFloatDistance d m scale k.toNat neg alg
    return packMeasurement ⟨.natList,.lInf q b⟩ .natList p
  | ⟨⟨.f64Array,.lInf q b⟩,d,m,_⟩ =>
    let p ← makeFloatArrayNoisyTopK d m scale k.toNat neg alg
    return packMeasurement ⟨.f64Array,.lInf q b⟩ .natList p
  | ⟨⟨.f32List,.lInf q b⟩,d,m,_⟩ =>
    let p ← makeFloat32NoisyTopK d m scale k.toNat neg alg
    return packMeasurement ⟨.f32List,.lInf q b⟩ .natList p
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
