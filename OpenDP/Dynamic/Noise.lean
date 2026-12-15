module

public import OpenDP.Dynamic.Core
public import OpenDP.Measurements.RandomizedResponse
public import OpenDP.Measurements.Laplace
public import OpenDP.Measurements.Gaussian
public import OpenDP.Measurements.Vector
public import OpenDP.Measurements.StaircaseLInf
public import OpenDP.Measurements.StaircaseContinuousLInf
public import OpenDP.Measurements.StaircaseContinuousL1Privacy
public import OpenDP.Measurements.Continuous
public import OpenDP.Measurements.Canonical
public import OpenDP.Measurements.Threshold
public import OpenDP.Measurements.ContinuousThreshold
public import OpenDP.Measurements.Selection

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
  let scale := Float.ofBits bits
  match s with
  | ⟨⟨.nat,.absolute q⟩,d,m,_⟩ =>
    (if gaussian then makeDiscreteGaussianFloat d m scale else makeDiscreteLaplaceFloat d m scale).map
      (packMeasurement ⟨.nat,.absolute q⟩ .nat)
  | ⟨⟨.int,.absolute q⟩,d,m,_⟩ =>
    (if gaussian then makeDiscreteGaussianFloat d m scale else makeDiscreteLaplaceFloat d m scale).map
      (packMeasurement ⟨.int,.absolute q⟩ .int)
  | ⟨⟨.natList,.l1 q⟩,d,m,_⟩ =>
    if gaussian then none else
      (makeVectorLaplaceFloat d m scale).map (packMeasurement ⟨.natList,.l1 q⟩ .natList)
  | ⟨⟨.intList,.l1 q⟩,d,m,_⟩ =>
    if gaussian then none else
      (makeVectorLaplaceFloat d m scale).map (packMeasurement ⟨.intList,.l1 q⟩ .intList)
  | ⟨⟨.natList,.l2 q⟩,d,m,_⟩ =>
    if !gaussian then none else
      (makeVectorGaussianFloat d m scale).map (packMeasurement ⟨.natList,.l2 q⟩ .natList)
  | ⟨⟨.intList,.l2 q⟩,d,m,_⟩ =>
    if !gaussian then none else
      (makeVectorGaussianFloat d m scale).map (packMeasurement ⟨.intList,.l2 q⟩ .intList)
  | ⟨⟨.f64Array,.l1 q⟩,d,m,hc⟩ =>
    if gaussian then none else
      (makeFloatVectorNoiseFromFloat (A := Float) (Q := q.code.denote) false d m hc
        (fun x => x.data.toList) List.toFloatArray id (fun _ _ _ h => h) scale).map
        (packMeasurement ⟨.f64Array,.l1 q⟩ .f64Array)
  | ⟨⟨.f64Array,.l2 q⟩,d,m,hc⟩ =>
    if !gaussian then none else
      (makeFloatVectorNoiseFromFloat (A := Float) (Q := q.code.denote) true d m hc
        (fun x => x.data.toList) List.toFloatArray id (fun _ _ _ h => h) scale).map
        (packMeasurement ⟨.f64Array,.l2 q⟩ .f64Array)
  | ⟨⟨.f64Array,.l2Rat⟩,d,m,hc⟩ =>
    if !gaussian then none else
      (makeFloatVectorNoiseFromFloat (A := Float) (Q := Rat) true d m hc
        (fun x => x.data.toList) List.toFloatArray id (fun _ _ _ h => h) scale).map
        (packMeasurement ⟨.f64Array,.l2Rat⟩ .f64Array)
  | ⟨⟨.f32List,.l1 q⟩,d,m,hc⟩ =>
    if gaussian then none else
      (makeFloatVectorNoiseFromFloat (A := Float32) (Q := q.code.denote) false d m hc
        id id id (fun _ _ _ h => h) scale).map
        (packMeasurement ⟨.f32List,.l1 q⟩ .f32List)
  | ⟨⟨.f32List,.l2 q⟩,d,m,hc⟩ =>
    if !gaussian then none else
      (makeFloatVectorNoiseFromFloat (A := Float32) (Q := q.code.denote) true d m hc
        id id id (fun _ _ _ h => h) scale).map
        (packMeasurement ⟨.f32List,.l2 q⟩ .f32List)
  | ⟨⟨.rat,.absoluteRat⟩,d,m,_⟩ =>
    (if gaussian then makeContinuousGaussianFloat d m scale
      else makeContinuousLaplaceFloat d m scale).map
      (fun p => packMeasurement ⟨.rat,.absoluteRat⟩ .float (p.postprocess Numerics.toFloat))
  | ⟨⟨.float,.absolute q⟩,d,m,_⟩ =>
    (makeFloatNoiseFloat gaussian d m scale).map (packMeasurement ⟨.float,.absolute q⟩ .float)
  | ⟨⟨.float32,.absolute q⟩,d,m,_⟩ =>
    (makeFloatNoiseFloat gaussian d m scale).map (packMeasurement ⟨.float32,.absolute q⟩ .float32)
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

/-- Thresholds preserve the input value carrier: exact integers or a finite float.
    Laplace supports L01Inf; Gaussian supports both L01Inf and L02Inf. -/
def ffiMakeThreshold (gaussian : Bool) (s : PackedSpace) (bits : UInt64) (t : Value) :
    Option PackedMeasurement := do
  let integerThreshold := match t.as .int with
    | some x => some x
    | none => (t.as .nat).map Int.ofNat
  let scale := Float.ofBits bits
  match s with
  | ⟨⟨dk,.l0pInf q squared⟩,d,m,_⟩ =>
    if h : (if squared then 2 else 1 : Nat) = 1 ∨
        (gaussian = true ∧ (if squared then 2 else 1 : Nat) = 2) then
      match dk,d with
      | .natNatMap,d => do
        let threshold ← integerThreshold
        letI : LinearOrder (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (LinearOrder Nat)
        (makeIntegerThresholdFloat (K := IntDomain Nat) (A := Nat)
          (Q := q.code.denote) gaussian (h.imp id And.right) d m scale threshold).map
          (packMeasurement ⟨.natNatMap,.l0pInf q squared⟩ (.map .nat .nat))
      | .natIntMap,d => do
        let threshold ← integerThreshold
        letI : LinearOrder (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (LinearOrder Nat)
        (makeIntegerThresholdFloat (K := IntDomain Nat) (A := Int)
          (Q := q.code.denote) gaussian (h.imp id And.right) d m scale threshold).map
          (packMeasurement ⟨.natIntMap,.l0pInf q squared⟩ (.map .nat .int))
      | .natFloatMap,d => do
        let threshold ← (t.as .float).bind decodeLocation
        letI : LinearOrder (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (LinearOrder Nat)
        (makeFloatThresholdFloat (K := IntDomain Nat) (A := Float)
          (Q := q.code.denote) gaussian h d m scale threshold).map
          (packMeasurement ⟨.natFloatMap,.l0pInf q squared⟩ (.map .nat .float))
      | .natFloat32Map,d => do
        let threshold ← (t.as .float32).bind decodeLocation
        letI : LinearOrder (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (LinearOrder Nat)
        (makeFloatThresholdFloat (K := IntDomain Nat) (A := Float32)
          (Q := q.code.denote) gaussian h d m scale threshold).map
          (packMeasurement ⟨.natFloat32Map,.l0pInf q squared⟩ (.map .nat .float32))
      | .intNatMap,d => do
        let threshold ← integerThreshold
        letI : LinearOrder (Domain.Carrier (IntDomain Int)) := inferInstanceAs (LinearOrder Int)
        (makeIntegerThresholdFloat (K := IntDomain Int) (A := Nat)
          (Q := q.code.denote) gaussian (h.imp id And.right) d m scale threshold).map
          (packMeasurement ⟨.intNatMap,.l0pInf q squared⟩ (.map .int .nat))
      | .intIntMap,d => do
        let threshold ← integerThreshold
        letI : LinearOrder (Domain.Carrier (IntDomain Int)) := inferInstanceAs (LinearOrder Int)
        (makeIntegerThresholdFloat (K := IntDomain Int) (A := Int)
          (Q := q.code.denote) gaussian (h.imp id And.right) d m scale threshold).map
          (packMeasurement ⟨.intIntMap,.l0pInf q squared⟩ (.map .int .int))
      | .intFloatMap,d => do
        let threshold ← (t.as .float).bind decodeLocation
        letI : LinearOrder (Domain.Carrier (IntDomain Int)) := inferInstanceAs (LinearOrder Int)
        (makeFloatThresholdFloat (K := IntDomain Int) (A := Float)
          (Q := q.code.denote) gaussian h d m scale threshold).map
          (packMeasurement ⟨.intFloatMap,.l0pInf q squared⟩ (.map .int .float))
      | .intFloat32Map,d => do
        let threshold ← (t.as .float32).bind decodeLocation
        letI : LinearOrder (Domain.Carrier (IntDomain Int)) := inferInstanceAs (LinearOrder Int)
        (makeFloatThresholdFloat (K := IntDomain Int) (A := Float32)
          (Q := q.code.denote) gaussian h d m scale threshold).map
          (packMeasurement ⟨.intFloat32Map,.l0pInf q squared⟩ (.map .int .float32))
      | _,_ => none
    else none
  | _ => none

@[export odp_lean_make_laplace_threshold]
def ffiMakeLaplaceThreshold (s : PackedSpace) (bits : UInt64) (t : Value) :
    Option PackedMeasurement :=
  ffiMakeThreshold false s bits t

@[export odp_lean_make_gaussian_threshold]
def ffiMakeGaussianThreshold (s : PackedSpace) (bits : UInt64) (t : Value) :
    Option PackedMeasurement :=
  ffiMakeThreshold true s bits t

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

end OpenDP.Dynamic
