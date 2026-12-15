module

public import OpenDP.Transformations
public import OpenDP.Measurements
public import OpenDP.Measurements.Laplace
public import OpenDP.Measurements.Gaussian
public import OpenDP.Measurements.Vector
public import OpenDP.Measurements.StaircaseLInf
public import OpenDP.Measurements.StaircaseContinuousLInf
public import OpenDP.Measurements.StaircaseContinuousL1Privacy
public import OpenDP.Measurements.Continuous
public import OpenDP.Accounting
public import OpenDP.Accounting.Budget
public import OpenDP.Protocols
public import OpenDP.Concurrent
public import OpenDP.InteractivePotentials
public import OpenDP.ConcurrentRenyi
public import OpenDP.ConcurrentAccounting
public import OpenDP.ConcurrentDP
public import OpenDP.ConcurrentOdometer
public import OpenDP.ConcurrentMeasurements
public import OpenDP.ConcurrentRDP
public import OpenDP.InteractiveLeaves
public import OpenDP.ConcurrentProduct
public import OpenDP.Adaptive
public import OpenDP.AdaptiveMeasurements
public import OpenDP.AdaptiveFixed
public import OpenDP.PLD.Adaptive
public import OpenDP.AdaptiveRenyi
public import OpenDP.Queryable
public import OpenDP.QueryableRefinement
public import OpenDP.Dynamic.Core
public import OpenDP.Dynamic.Reporting
public import OpenDP.Dynamic.Interchange

@[expose] public section

set_option warningAsError true

namespace OpenDP.Dynamic

local instance (k : SpaceKey) : Domain k.D := k.domainInst
local instance (k : SpaceKey) : Metric k.M := k.metricInst
local instance (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

/-- Public binary64 parameters enter through their exact bit patterns. -/
@[export odp_lean_make_rr]
def ffiMakeRR (bits : UInt64) : Option PackedMeasurement := do
  let some m := makeRandomizedResponseBool (Float.ofBits bits)
    | none
  return packMeasurement ⟨.bool,.discrete⟩ .bool m

open FloatLib.Floats.Formats.BinaryInterchange

def ffiMakeNoise (gaussian : Bool) (s : PackedSpace) (bits : UInt64) :
    Option PackedMeasurement := do
  let scale ← decodeFloat (Float.ofBits bits)
  match s with
  | ⟨⟨.nat,.absolute q⟩,d,m,_⟩ => do
    let some p := integerNoiseAtScale scale (fun _ => makeZeroInteger d m)
      (fun num den hn hd => if gaussian then makeDiscreteGaussian d m num den hn hd
        else makeDiscreteLaplace d m num den hn hd)
      | none
    return packMeasurement ⟨.nat,.absolute q⟩ .nat p
  | ⟨⟨.int,.absolute q⟩,d,m,_⟩ => do
    let some p := integerNoiseAtScale scale (fun _ => makeZeroInteger d m)
      (fun num den hn hd => if gaussian then makeDiscreteGaussian d m num den hn hd
        else makeDiscreteLaplace d m num den hn hd)
      | none
    return packMeasurement ⟨.int,.absolute q⟩ .int p
  | ⟨⟨.natList,.l1 q⟩,d,m,_⟩ =>
    if gaussian then none else
      integerNoiseAtScale scale
        (fun _ => packMeasurement ⟨.natList,.l1 q⟩ .natList (makeZeroVectorLaplace d m))
        (fun num den hn hd =>
          packMeasurement ⟨.natList,.l1 q⟩ .natList
          (makeVectorLaplace d m num den hn hd))
  | ⟨⟨.intList,.l1 q⟩,d,m,_⟩ =>
    if gaussian then none else
      integerNoiseAtScale scale
        (fun _ => packMeasurement ⟨.intList,.l1 q⟩ .intList (makeZeroVectorLaplace d m))
        (fun num den hn hd =>
          packMeasurement ⟨.intList,.l1 q⟩ .intList
          (makeVectorLaplace d m num den hn hd))
  | ⟨⟨.natList,.l2 q⟩,d,m,_⟩ =>
    if !gaussian then none else
      integerNoiseAtScale scale
        (fun _ => packMeasurement ⟨.natList,.l2 q⟩ .natList
          (makeZeroVectorGaussian d m))
        (fun num den hn hd =>
          packMeasurement ⟨.natList,.l2 q⟩ .natList
          (makeVectorGaussian d m num den hn hd))
  | ⟨⟨.intList,.l2 q⟩,d,m,_⟩ =>
    if !gaussian then none else
      integerNoiseAtScale scale
        (fun _ => packMeasurement ⟨.intList,.l2 q⟩ .intList
          (makeZeroVectorGaussian d m))
        (fun num den hn hd =>
          packMeasurement ⟨.intList,.l2 q⟩ .intList
          (makeVectorGaussian d m num den hn hd))
  | ⟨⟨.f64Array,.l1 q⟩,d,m,hc⟩ =>
    if gaussian then none else
      noiseAtScale scale
        (fun _ => packMeasurement ⟨.f64Array,.l1 q⟩ .f64Array
          (makeZeroFloatVector (Q := q.code.denote) d m hc (fun x => x.data.toList) List.toFloatArray 1 (by decide) id
          (fun _ _ _ h => h)))
        (fun hs =>
          packMeasurement ⟨.f64Array,.l1 q⟩ .f64Array
          (makeFloatVectorLaplace d m hc scale hs))
  | ⟨⟨.f64Array,.l2 q⟩,d,m,hc⟩ =>
    if !gaussian then none else
      noiseAtScale scale
        (fun _ => packMeasurement ⟨.f64Array,.l2 q⟩ .f64Array
          (makeZeroFloatVector (Q := q.code.denote) d m hc (fun x => x.data.toList) List.toFloatArray 2 (by decide) id
          (fun _ _ _ h => h)))
        (fun hs =>
          packMeasurement ⟨.f64Array,.l2 q⟩ .f64Array
          (makeFloatVectorGaussian d m hc scale hs))
  | ⟨⟨.f64Array,.l2Rat⟩,d,m,hc⟩ =>
    if !gaussian then none else
      noiseAtScale scale
        (fun _ => packMeasurement ⟨.f64Array,.l2Rat⟩ .f64Array
          (makeZeroFloatVector (Q := Rat) d m hc (fun x => x.data.toList) List.toFloatArray 2 (by decide) id
            (fun _ _ _ h => h)))
        (fun hs => packMeasurement ⟨.f64Array,.l2Rat⟩ .f64Array
          (makeFloatVectorGaussian d m hc scale hs))
  | ⟨⟨.rat,.absoluteRat⟩,d,m,_⟩ => do
    let some p := noiseAtScale scale (fun _ => makeZeroRat d m)
      (fun hs => if gaussian then makeContinuousGaussian d m scale hs
        else makeContinuousLaplace d m scale hs)
      | none
    return packMeasurement ⟨.rat,.absoluteRat⟩ .float (p.postprocess Numerics.toFloat)
  | ⟨⟨.float,.absolute q⟩,d,m,hc⟩ => do
    let some p := noiseAtScale scale (fun _ => makeZeroFloat d m hc)
      (fun hs => makeFloatNoise gaussian d m hc scale hs)
      | none
    return packMeasurement ⟨.float,.absolute q⟩ .float p
  | ⟨⟨.float32,.absolute q⟩,d,m,hc⟩ => do
    let some p := noiseAtScale scale (fun _ => makeZeroFloat d m hc)
      (fun hs => makeFloatNoise gaussian d m hc scale hs)
      | none
    return packMeasurement ⟨.float32,.absolute q⟩ .float32 p
  | ⟨⟨.f32List,.l1 q⟩,d,m,hc⟩ =>
    if gaussian then none else
      noiseAtScale scale
        (fun _ => packMeasurement ⟨.f32List,.l1 q⟩ .f32List
          (makeZeroFloatVector (A := Float32) (Q := q.code.denote) d m hc id id 1 (by decide) id (fun _ _ _ h => h)))
        (fun hs =>
          packMeasurement ⟨.f32List,.l1 q⟩ .f32List
          (makeFloatListLaplace d m hc scale hs))
  | ⟨⟨.f32List,.l2 q⟩,d,m,hc⟩ =>
    if !gaussian then none else
      noiseAtScale scale
        (fun _ => packMeasurement ⟨.f32List,.l2 q⟩ .f32List
          (makeZeroFloatVector (A := Float32) (Q := q.code.denote) d m hc id id 2 (by decide) id (fun _ _ _ h => h)))
        (fun hs =>
          packMeasurement ⟨.f32List,.l2 q⟩ .f32List
          (makeFloatListGaussian d m hc scale hs))
  | _ => none

@[export odp_lean_make_laplace]
def ffiMakeLaplace (s : PackedSpace) (bits : UInt64) : Option PackedMeasurement :=
  ffiMakeNoise false s bits

/-- The supplied guarantee specifies the desired tradeoff; it is never
    used as evidence of the resulting measurement's privacy. -/
@[export odp_lean_make_canonical_noise]
def ffiMakeCanonicalNoise (s : PackedSpace) (bits : UInt64) (specification : Value) :
    Option PackedMeasurement := do
  let g ← specification.as .guarantee
  match s with
  | ⟨⟨.float,.absolute q⟩,d,m,_⟩ =>
    (makeCanonicalNoiseFloat d m (Float.ofBits bits) g).map
      (packMeasurement ⟨.float,.absolute q⟩ .float)
  | ⟨⟨.float32,.absolute q⟩,d,m,_⟩ =>
    (makeCanonicalNoiseFloat d m (Float.ofBits bits) g).map
      (packMeasurement ⟨.float32,.absolute q⟩ .float32)
  | _ => none

@[export odp_lean_make_gaussian]
def ffiMakeGaussian (s : PackedSpace) (bits : UInt64) : Option PackedMeasurement :=
  ffiMakeNoise true s bits

/-- Exact public staircase parameters: positive epsilon, shell width and
    first shell radius. Discrete kernels require integral widths and radii;
    continuous kernels use the exact common denominator of the public floats. -/
@[export odp_lean_make_k_norm_staircase]
def ffiMakeKNormStaircase (s : PackedSpace) (epsBits deltaBits rBits : UInt64) :
    Option PackedMeasurement := do
  let eps ← decodeFloat (Float.ofBits epsBits)
  let width ← decodeFloat (Float.ofBits deltaBits)
  let radius ← decodeFloat (Float.ofBits rBits)
  let en := eps.num.toNat
  let ed := eps.den
  let rd := width.den * radius.den
  let delta := width.num.toNat * radius.den
  let r := radius.num.toNat * width.den
  if he : 0 < en then
    if h : 0 < delta ∧ 0 < r ∧ r ≤ delta then
      let hed := eps.den_pos
      let hrd := Nat.mul_pos width.den_pos radius.den_pos
      let integral := width.den = 1 && radius.den = 1
      match s with
      | ⟨⟨.natList,.l1 q⟩,d,m,_⟩ =>
        if integral then
          some (packMeasurement ⟨.natList,.l1 q⟩ .natList
            (makeVectorL1Staircase d m delta r en ed h.1 h.2 he hed))
        else none
      | ⟨⟨.intList,.l1 q⟩,d,m,_⟩ =>
        if integral then
          some (packMeasurement ⟨.intList,.l1 q⟩ .intList
            (makeVectorL1Staircase d m delta r en ed h.1 h.2 he hed))
        else none
      | ⟨⟨.natList,.lInf q mono⟩,d,m,_⟩ =>
        if integral then
          some (packMeasurement ⟨.natList,.lInf q mono⟩ .natList
            (makeVectorNatLInfStaircase d m delta r en ed h.1 h.2 he hed))
        else none
      | ⟨⟨.intList,.lInf q mono⟩,d,m,_⟩ =>
        if integral then
          some (packMeasurement ⟨.intList,.lInf q mono⟩ .intList
            (makeVectorIntLInfStaircase d m delta r en ed h.1 h.2 he hed))
        else none
      | ⟨⟨.f64Array,.l1 q⟩,d,m,hc⟩ =>
        some (packMeasurement ⟨.f64Array,.l1 q⟩ .f64Array
          (makeFloatVectorL1Staircase d m hc delta r rd en ed h.1 h.2 hrd he hed))
      | ⟨⟨.f32List,.l1 q⟩,d,m,hc⟩ =>
        some (packMeasurement ⟨.f32List,.l1 q⟩ .f32List
          (makeFloatListL1Staircase d m hc delta r rd en ed h.1 h.2 hrd he hed))
      | ⟨⟨.f64Array,.lInf q mono⟩,d,m,hc⟩ =>
        some (packMeasurement ⟨.f64Array,.lInf q mono⟩ .f64Array
          (makeFloatVectorLInfStaircase d m hc delta r rd en ed h.1 h.2 hrd he hed))
      | ⟨⟨.f32List,.lInf q mono⟩,d,m,hc⟩ =>
        some (packMeasurement ⟨.f32List,.lInf q mono⟩ .f32List
          (makeFloatListLInfStaircase d m hc delta r rd en ed h.1 h.2 hrd he hed))
      | _ => none
    else none
  else none

/-- Thresholds preserve the input value carrier: exact integers or a finite float. -/
@[export odp_lean_make_laplace_threshold]
def ffiMakeLaplaceThreshold (s : PackedSpace) (bits : UInt64) (t : Value) :
    Option PackedMeasurement := do
  let integerThreshold := match t.as .int with
    | some x => some x
    | none => (t.as .nat).map Int.ofNat
  let scale := Float.ofBits bits
  match s with
  | ⟨⟨.natNatMap,.l01Inf q⟩,d,m,_⟩ =>
    let threshold ← integerThreshold
    letI : LinearOrder (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (LinearOrder Nat)
    (makeIntegerLaplaceThresholdFloat (K := IntDomain Nat) (A := Nat)
      (Q := q.code.denote) d m scale threshold).map (packMeasurement ⟨.natNatMap,.l01Inf q⟩ (.map .nat .nat))
  | ⟨⟨.natIntMap,.l01Inf q⟩,d,m,_⟩ =>
    let threshold ← integerThreshold
    letI : LinearOrder (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (LinearOrder Nat)
    (makeIntegerLaplaceThresholdFloat (K := IntDomain Nat) (A := Int)
      (Q := q.code.denote) d m scale threshold).map (packMeasurement ⟨.natIntMap,.l01Inf q⟩ (.map .nat .int))
  | ⟨⟨.intNatMap,.l01Inf q⟩,d,m,_⟩ =>
    let threshold ← integerThreshold
    letI : LinearOrder (Domain.Carrier (IntDomain Int)) := inferInstanceAs (LinearOrder Int)
    (makeIntegerLaplaceThresholdFloat (K := IntDomain Int) (A := Nat)
      (Q := q.code.denote) d m scale threshold).map (packMeasurement ⟨.intNatMap,.l01Inf q⟩ (.map .int .nat))
  | ⟨⟨.intIntMap,.l01Inf q⟩,d,m,_⟩ =>
    let threshold ← integerThreshold
    letI : LinearOrder (Domain.Carrier (IntDomain Int)) := inferInstanceAs (LinearOrder Int)
    (makeIntegerLaplaceThresholdFloat (K := IntDomain Int) (A := Int)
      (Q := q.code.denote) d m scale threshold).map (packMeasurement ⟨.intIntMap,.l01Inf q⟩ (.map .int .int))
  | ⟨⟨.natFloatMap,.l01Inf q⟩,d,m,_⟩ =>
    let threshold ← (t.as .float).bind decodeLocation
    letI : LinearOrder (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (LinearOrder Nat)
    (makeFloatThresholdFloat (K := IntDomain Nat) (A := Float)
      (Q := q.code.denote) false (by decide) d m scale threshold).map
      (packMeasurement ⟨.natFloatMap,.l01Inf q⟩ (.map .nat .float))
  | ⟨⟨.natFloat32Map,.l01Inf q⟩,d,m,_⟩ =>
    let threshold ← (t.as .float32).bind decodeLocation
    letI : LinearOrder (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (LinearOrder Nat)
    (makeFloatThresholdFloat (K := IntDomain Nat) (A := Float32)
      (Q := q.code.denote) false (by decide) d m scale threshold).map
      (packMeasurement ⟨.natFloat32Map,.l01Inf q⟩ (.map .nat .float32))
  | ⟨⟨.intFloatMap,.l01Inf q⟩,d,m,_⟩ =>
    let threshold ← (t.as .float).bind decodeLocation
    letI : LinearOrder (Domain.Carrier (IntDomain Int)) := inferInstanceAs (LinearOrder Int)
    (makeFloatThresholdFloat (K := IntDomain Int) (A := Float)
      (Q := q.code.denote) false (by decide) d m scale threshold).map
      (packMeasurement ⟨.intFloatMap,.l01Inf q⟩ (.map .int .float))
  | ⟨⟨.intFloat32Map,.l01Inf q⟩,d,m,_⟩ =>
    let threshold ← (t.as .float32).bind decodeLocation
    letI : LinearOrder (Domain.Carrier (IntDomain Int)) := inferInstanceAs (LinearOrder Int)
    (makeFloatThresholdFloat (K := IntDomain Int) (A := Float32)
      (Q := q.code.denote) false (by decide) d m scale threshold).map
      (packMeasurement ⟨.intFloat32Map,.l01Inf q⟩ (.map .int .float32))
  | _ => none

@[export odp_lean_make_gaussian_threshold]
def ffiMakeGaussianThreshold (s : PackedSpace) (bits : UInt64) (t : Value) :
    Option PackedMeasurement := do
  let integerThreshold := match t.as .int with
    | some x => some x
    | none => (t.as .nat).map Int.ofNat
  let scale := Float.ofBits bits
  match s with
  | ⟨⟨.natNatMap,.l02Inf q⟩,d,m,_⟩ =>
    let threshold ← integerThreshold
    letI : LinearOrder (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (LinearOrder Nat)
    (makeIntegerGaussianThresholdFloat (K := IntDomain Nat) (A := Nat)
      (Q := q.code.denote) d m scale threshold).map (packMeasurement ⟨.natNatMap,.l02Inf q⟩ (.map .nat .nat))
  | ⟨⟨.natIntMap,.l02Inf q⟩,d,m,_⟩ =>
    let threshold ← integerThreshold
    letI : LinearOrder (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (LinearOrder Nat)
    (makeIntegerGaussianThresholdFloat (K := IntDomain Nat) (A := Int)
      (Q := q.code.denote) d m scale threshold).map (packMeasurement ⟨.natIntMap,.l02Inf q⟩ (.map .nat .int))
  | ⟨⟨.intNatMap,.l02Inf q⟩,d,m,_⟩ =>
    let threshold ← integerThreshold
    letI : LinearOrder (Domain.Carrier (IntDomain Int)) := inferInstanceAs (LinearOrder Int)
    (makeIntegerGaussianThresholdFloat (K := IntDomain Int) (A := Nat)
      (Q := q.code.denote) d m scale threshold).map (packMeasurement ⟨.intNatMap,.l02Inf q⟩ (.map .int .nat))
  | ⟨⟨.intIntMap,.l02Inf q⟩,d,m,_⟩ =>
    let threshold ← integerThreshold
    letI : LinearOrder (Domain.Carrier (IntDomain Int)) := inferInstanceAs (LinearOrder Int)
    (makeIntegerGaussianThresholdFloat (K := IntDomain Int) (A := Int)
      (Q := q.code.denote) d m scale threshold).map (packMeasurement ⟨.intIntMap,.l02Inf q⟩ (.map .int .int))
  | ⟨⟨.natNatMap,.l01Inf q⟩,d,m,_⟩ =>
    let threshold ← integerThreshold
    letI : LinearOrder (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (LinearOrder Nat)
    (makeIntegerThresholdFloat (K := IntDomain Nat) (A := Nat)
      (Q := q.code.denote) true (by decide) d m scale threshold).map (packMeasurement ⟨.natNatMap,.l01Inf q⟩ (.map .nat .nat))
  | ⟨⟨.natIntMap,.l01Inf q⟩,d,m,_⟩ =>
    let threshold ← integerThreshold
    letI : LinearOrder (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (LinearOrder Nat)
    (makeIntegerThresholdFloat (K := IntDomain Nat) (A := Int)
      (Q := q.code.denote) true (by decide) d m scale threshold).map (packMeasurement ⟨.natIntMap,.l01Inf q⟩ (.map .nat .int))
  | ⟨⟨.intNatMap,.l01Inf q⟩,d,m,_⟩ =>
    let threshold ← integerThreshold
    letI : LinearOrder (Domain.Carrier (IntDomain Int)) := inferInstanceAs (LinearOrder Int)
    (makeIntegerThresholdFloat (K := IntDomain Int) (A := Nat)
      (Q := q.code.denote) true (by decide) d m scale threshold).map (packMeasurement ⟨.intNatMap,.l01Inf q⟩ (.map .int .nat))
  | ⟨⟨.intIntMap,.l01Inf q⟩,d,m,_⟩ =>
    let threshold ← integerThreshold
    letI : LinearOrder (Domain.Carrier (IntDomain Int)) := inferInstanceAs (LinearOrder Int)
    (makeIntegerThresholdFloat (K := IntDomain Int) (A := Int)
      (Q := q.code.denote) true (by decide) d m scale threshold).map (packMeasurement ⟨.intIntMap,.l01Inf q⟩ (.map .int .int))
  | ⟨⟨.natFloatMap,.l02Inf q⟩,d,m,_⟩ =>
    let threshold ← (t.as .float).bind decodeLocation
    letI : LinearOrder (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (LinearOrder Nat)
    (makeFloatThresholdFloat (K := IntDomain Nat) (A := Float)
      (Q := q.code.denote) true (by decide) d m scale threshold).map
      (packMeasurement ⟨.natFloatMap,.l02Inf q⟩ (.map .nat .float))
  | ⟨⟨.natFloat32Map,.l02Inf q⟩,d,m,_⟩ =>
    let threshold ← (t.as .float32).bind decodeLocation
    letI : LinearOrder (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (LinearOrder Nat)
    (makeFloatThresholdFloat (K := IntDomain Nat) (A := Float32)
      (Q := q.code.denote) true (by decide) d m scale threshold).map
      (packMeasurement ⟨.natFloat32Map,.l02Inf q⟩ (.map .nat .float32))
  | ⟨⟨.intFloatMap,.l02Inf q⟩,d,m,_⟩ =>
    let threshold ← (t.as .float).bind decodeLocation
    letI : LinearOrder (Domain.Carrier (IntDomain Int)) := inferInstanceAs (LinearOrder Int)
    (makeFloatThresholdFloat (K := IntDomain Int) (A := Float)
      (Q := q.code.denote) true (by decide) d m scale threshold).map
      (packMeasurement ⟨.intFloatMap,.l02Inf q⟩ (.map .int .float))
  | ⟨⟨.intFloat32Map,.l02Inf q⟩,d,m,_⟩ =>
    let threshold ← (t.as .float32).bind decodeLocation
    letI : LinearOrder (Domain.Carrier (IntDomain Int)) := inferInstanceAs (LinearOrder Int)
    (makeFloatThresholdFloat (K := IntDomain Int) (A := Float32)
      (Q := q.code.denote) true (by decide) d m scale threshold).map
      (packMeasurement ⟨.intFloat32Map,.l02Inf q⟩ (.map .int .float32))
  | ⟨⟨.natFloatMap,.l01Inf q⟩,d,m,_⟩ =>
    let threshold ← (t.as .float).bind decodeLocation
    letI : LinearOrder (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (LinearOrder Nat)
    (makeFloatThresholdFloat (K := IntDomain Nat) (A := Float)
      (Q := q.code.denote) true (by decide) d m scale threshold).map
      (packMeasurement ⟨.natFloatMap,.l01Inf q⟩ (.map .nat .float))
  | ⟨⟨.natFloat32Map,.l01Inf q⟩,d,m,_⟩ =>
    let threshold ← (t.as .float32).bind decodeLocation
    letI : LinearOrder (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (LinearOrder Nat)
    (makeFloatThresholdFloat (K := IntDomain Nat) (A := Float32)
      (Q := q.code.denote) true (by decide) d m scale threshold).map
      (packMeasurement ⟨.natFloat32Map,.l01Inf q⟩ (.map .nat .float32))
  | ⟨⟨.intFloatMap,.l01Inf q⟩,d,m,_⟩ =>
    let threshold ← (t.as .float).bind decodeLocation
    letI : LinearOrder (Domain.Carrier (IntDomain Int)) := inferInstanceAs (LinearOrder Int)
    (makeFloatThresholdFloat (K := IntDomain Int) (A := Float)
      (Q := q.code.denote) true (by decide) d m scale threshold).map
      (packMeasurement ⟨.intFloatMap,.l01Inf q⟩ (.map .int .float))
  | ⟨⟨.intFloat32Map,.l01Inf q⟩,d,m,_⟩ =>
    let threshold ← (t.as .float32).bind decodeLocation
    letI : LinearOrder (Domain.Carrier (IntDomain Int)) := inferInstanceAs (LinearOrder Int)
    (makeFloatThresholdFloat (K := IntDomain Int) (A := Float32)
      (Q := q.code.denote) true (by decide) d m scale threshold).map
      (packMeasurement ⟨.intFloat32Map,.l01Inf q⟩ (.map .int .float32))
  | _ => none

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
    let some p := makeNoisyMaxFloatDistance d m scale neg alg
      | none
    return packMeasurement ⟨.intList,.lInf q b⟩ .nat p
  | ⟨⟨.natList,.lInf q b⟩,d,m,_⟩ =>
    let some p := makeNatNoisyMaxFloatDistance d m scale neg alg
      | none
    return packMeasurement ⟨.natList,.lInf q b⟩ .nat p
  | ⟨⟨.f64Array,.lInf q b⟩,d,m,_⟩ =>
    let some p := makeFloatArrayNoisyMax d m scale neg alg
      | none
    return packMeasurement ⟨.f64Array,.lInf q b⟩ .nat p
  | ⟨⟨.f32List,.lInf q b⟩,d,m,_⟩ =>
    let some p := makeFloat32NoisyMax d m scale neg alg
      | none
    return packMeasurement ⟨.f32List,.lInf q b⟩ .nat p
  | _ => none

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
    let some p := makeNoisyTopKFloatDistance d m scale k.toNat neg alg
      | none
    return packMeasurement ⟨.intList,.lInf q b⟩ .natList p
  | ⟨⟨.natList,.lInf q b⟩,d,m,_⟩ =>
    let some p := makeNatNoisyTopKFloatDistance d m scale k.toNat neg alg
      | none
    return packMeasurement ⟨.natList,.lInf q b⟩ .natList p
  | ⟨⟨.f64Array,.lInf q b⟩,d,m,_⟩ =>
    let some p := makeFloatArrayNoisyTopK d m scale k.toNat neg alg
      | none
    return packMeasurement ⟨.f64Array,.lInf q b⟩ .natList p
  | ⟨⟨.f32List,.lInf q b⟩,d,m,_⟩ =>
    let some p := makeFloat32NoisyTopK d m scale k.toNat neg alg
      | none
    return packMeasurement ⟨.f32List,.lInf q b⟩ .natList p
  | _ => none


/-- Decode a bounded public tuple using the existing pair interchange. -/
def momentArgs? (n : Nat) (v : Value) : Option (List Value) := do
  let mut rest := v
  let mut args := []
  for _ in [:n] do
    args := args ++ [← rest.first]
    rest ← rest.second
  if rest.as .nat == some 0 then some args else none

def compileFieldMoments? (domain : MomentFieldDomain)
    (scales lengths indices kinds offScales traceScales traceOffsets : Value) :
    Option (List (CertifiedMomentBlock domain)) := do
  let sc ← scales.as .f64Array
  let ls ← lengths.as .natList
  let ids ← indices.as .natList
  let ks ← kinds.as .natList
  let os ← offScales.as .f64Array
  let ts ← traceScales.as .f64Array
  let cs ← traceOffsets.as .f64Array
  if sc.size != ls.length || ids.length != ls.sum || ks.length != ls.length ||
      os.size != ls.length || ts.size != ls.length || cs.size != ls.length then none else
  let mut rest := ids
  let mut blocks : Array (AngularMomentBlock domain) := #[]
  let specs := ((sc.data.toList.zip ls).zip ks).zip os.data.toList
  for ((((scale,len),kind),off),(trace,offset)) in specs.zip (ts.data.toList.zip cs.data.toList) do
    if !(decodeFloat scale).isSome then none else
    let fields ← (rest.take len).mapM fun i =>
      if h : i < domain.fields.size then some ⟨i,h⟩ else none
    rest := rest.drop len
    let block ← if kind == 0 then
        some (MomentProductBlock.angular ⟨scale,fields⟩)
      else if kind == 3 then
        match fields with
        | i :: product =>
          makeAngularTraceBlock? (MomentProductBlock.encoding ⟨scale,product⟩)
            i trace offset
        | [] => none
      else if kind == 1 || kind == 2 then
        match fields.reverse with
        | i :: preFields => do
          let e ← makeCompactGramEncoding? domain i scale off preFields.reverse
          if kind == 2 then makeAngularTraceBlock? e i trace offset preFields.reverse
          else some e.angular
        | [] => none
      else none
    blocks := blocks.push block
  return certifyJointAngularMomentProducts domain blocks.toList

def compilePolynomialMoments? (domain : MomentFieldDomain)
    (counts scales lengths indices : Value) :
    Option (List (CertifiedMomentBlock domain)) := do
  let cs ← counts.as .natList
  let sc ← scales.as .f64Array
  let ls ← lengths.as .natList
  let ids ← indices.as .natList
  if cs.sum != sc.size || sc.size != ls.length || ids.length != 2*ls.sum then none else
  let mut rest := ids
  let mut terms : Array (MomentTerm (MomentFieldIndex domain)) := #[]
  for (scale,len) in sc.data.toList.zip ls do
    if !(decodeFloat scale).isSome then none else
    let mut factors : Array (MomentFieldIndex domain) := #[]
    for _ in [:len] do
      match rest with
      | a :: b :: tail =>
        if ha : a < domain.fields.size then
          if hb : b < (domain.fields[a]'ha).width then
            factors := factors.push ⟨⟨a,ha⟩,⟨b,hb⟩⟩
            rest := tail
          else none
        else none
      | _ => none
    terms := terms.push ⟨scale,factors.toList⟩
  let mut remaining := terms.toList
  let mut polys : Array (MomentCoordinate (MomentFieldIndex domain)) := #[]
  for count in cs do
    polys := polys.push (MomentCoordinate.sum (remaining.take count))
    remaining := remaining.drop count
  polys.toList.mapM (certifyPolynomialCoordinate? domain)

def compileAlignedMoments? (domain : MomentFieldDomain)
    (counts widths scales lengths indices : Value) :
    Option (List (CertifiedMomentBlock domain)) := do
  let cs ← counts.as .natList
  let ws ← widths.as .natList
  let sc ← scales.as .f64Array
  let ls ← lengths.as .natList
  let ids ← indices.as .natList
  if cs.length != ws.length || cs.sum != sc.size || sc.size != ls.length ||
      ids.length != ls.sum then none else
  let mut rest := ids
  let mut products : Array (MomentProductBlock domain) := #[]
  for (scale,len) in sc.data.toList.zip ls do
    if !(decodeFloat scale).isSome then none else
    let fields ← (rest.take len).mapM fun i =>
      if h : i < domain.fields.size then some ⟨i,h⟩ else none
    rest := rest.drop len
    products := products.push ⟨scale,fields⟩
  let mut remaining := products.toList
  let mut blocks : Array (CertifiedMomentBlock domain) := #[]
  for (count,width) in cs.zip ws do
    let block ← certifyAlignedProductSum? domain width (remaining.take count)
    remaining := remaining.drop count
    blocks := blocks.push block
  return blocks.toList

def compileScatterMoments? (domain : MomentFieldDomain)
    (shape indices scales numerators denominators : Value) :
    Option (List (CertifiedMomentBlock domain)) := do
  let dims ← shape.as .natList
  let m :: l :: selected := dims | none
  if !selected.isEmpty && (selected.length != m || selected.any (· > 1)) then none else
  let ids ← indices.as .natList
  let sc ← scales.as .f64Array
  let ns ← numerators.as .intList
  let ds ← denominators.as .natList
  if ns.length != ds.length || ds.any (· == 0) then none else
  let fs ← ids.mapM fun i =>
    if h : i < domain.fields.size then some (⟨i,h⟩ : Fin domain.fields.size) else none
  let fields := fs.toArray
  let n := fields.size
  let first ← fields[0]?
  let p := (domain.fields[first.val]'first.isLt).width
  let paired := ns.length == 1+m*l*(1+n)
  let stride := if paired then 1+n else 1+2*n
  if sc.size != m*n*n || ns.length != 1+m*l*stride then none else
  let q := (ns.zipWith (fun a b => (a : Rat)/(b : Rat)) ds).toArray
  let field (i : Fin n) := fields[i.val]'i.isLt
  let w (k : Fin m) (i : Fin l) := (q[1+(k.val*l+i.val)*stride]?).getD 0
  let u (k : Fin m) (i : Fin l) (j : Fin n) :=
    (q[2+(k.val*l+i.val)*stride+j.val]?).getD 0
  let v (k : Fin m) (i : Fin l) (j : Fin n) :=
    if paired then u k i j else (q[2+(k.val*l+i.val)*stride+n+j.val]?).getD 0
  if hp : ∀ i : Fin n, (domain.fields[(field i).val]'(field i).isLt).width = p then
    let block ← certifyScatterModes? domain field hp
      (fun (k : Fin m) i j => momentRowCoordinate sc ((k.val*n+i.val)*n+j.val))
      w u (q[0]?.getD 0) (fun k => selected.isEmpty || selected[k.val]? == some 1) v
    return [block]
  else none

def compileMomentRequest? (domain : MomentFieldDomain) (request : Value) :
    Option (List (CertifiedMomentBlock domain)) := do
  let kind ← (← request.first).as .nat
  let args ← request.second
  match kind with
  | 0 =>
    let [s,l,i,k,o,t,c] ← momentArgs? 7 args | none
    compileFieldMoments? domain s l i k o t c
  | 1 =>
    let [c,s,l,i] ← momentArgs? 4 args | none
    compilePolynomialMoments? domain c s l i
  | 2 =>
    let [c,w,s,l,i] ← momentArgs? 5 args | none
    compileAlignedMoments? domain c w s l i
  | 3 =>
    let [s,i,c,n,d] ← momentArgs? 5 args | none
    compileScatterMoments? domain s i c n d
  | _ => none

/-- Preserve request boundaries around the common native block compiler. -/
def compileMomentRequests? (domain : MomentFieldDomain) (requests : Value) :
    Option (List (List (CertifiedMomentBlock domain))) := do
  let count ← (← requests.first).as .nat
  if count == 0 then none else
  let rs ← momentArgs? count (← requests.second)
  rs.mapM (compileMomentRequest? domain)

/-- Public request widths are read from the same certified blocks that
    determine the transformation's physical output. -/
@[export odp_lean_moment_request_widths]
def ffiMomentRequestWidths (s : PackedSpace) (requests : Value) : Option Value := do
  match s with
  | ⟨⟨.momentRows,.symmetric⟩,d,_,_⟩ =>
    let blocks ← compileMomentRequests? d.vector.elementDomain requests
    return .mk .natList (blocks.map fun bs => (bs.map fun b => b.terms.length).sum)
  | _ => none

/-- All requests compile to the same certified block representation.
    Compose before numerical error accounting and noise calibration. -/
@[export odp_lean_make_moments]
def ffiMakeMoments (s : PackedSpace) (requests : Value) : Option Packed := do
  match s with
  | ⟨⟨.momentRows,.symmetric⟩,d,_,_⟩ =>
    if d.vector.size.isSome && d.vector.size != some d.maxRows then none else
    let domain := d.vector.elementDomain
    let blocks ← compileMomentRequests? domain requests
    let t ← makeCertifiedFieldBlocks? domain d.maxRows (blocks.flatMap id) d.vector.size.isSome
    return packTransformation ⟨.momentRows,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t
  | _ => none

/-- Verified whole-unit packing feeds the ordinary moment compiler. -/
@[export odp_lean_make_calendar_pack]
def ffiMakeCalendarPack (s : PackedSpace) : Option Packed := do
  match s with
  | ⟨⟨.momentCalendar,.symmetric⟩,d,_,_⟩ =>
    if d.vector.size.isSome && d.vector.size != some d.maxRows then none else
    let t ← makeMomentCalendar? d.vector.elementDomain d.maxRows d.vector.size.isSome
    return packTransformation ⟨.momentCalendar,.symmetric⟩ ⟨.momentRows,.symmetric⟩ t
  | ⟨⟨.momentGroupedCalendar,.symmetric⟩,d,_,_⟩ =>
    if d.vector.size.isSome then none else
    let t ← makeGroupedMomentCalendar? d.vector.elementDomain d.maxRows
    return packTransformation ⟨.momentGroupedCalendar,.symmetric⟩ ⟨.momentRows,.symmetric⟩ t
  | _ => none

end OpenDP.Dynamic
