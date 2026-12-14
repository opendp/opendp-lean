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

@[export odp_lean_make_gaussian]
def ffiMakeGaussian (s : PackedSpace) (bits : UInt64) : Option PackedMeasurement :=
  ffiMakeNoise true s bits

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


/-- A complete product-block workload; lengths delimit the public field
    indices for each scale. No data or foreign callback enters construction. -/
@[export odp_lean_make_field_moments]
def ffiMakeFieldMoments (s : PackedSpace)
    (scales lengths indices kinds offScales traceScales traceOffsets : Value) :
    Option Packed := do
  match s with
  | ⟨⟨.momentRows,.symmetric⟩,d,_,_⟩ =>
    let sc ← scales.as .f64Array
    let ls ← lengths.as .natList
    let ids ← indices.as .natList
    let ks ← kinds.as .natList
    let os ← offScales.as .f64Array
    let ts ← traceScales.as .f64Array
    let cs ← traceOffsets.as .f64Array
    if sc.size != ls.length || ids.length != ls.sum || ks.length != ls.length ||
        os.size != ls.length || ts.size != ls.length || cs.size != ls.length then none else
    if d.vector.size.isSome && d.vector.size != some d.maxRows then none else
    let domain := d.vector.elementDomain
    let mut rest := ids
    let mut blocks : Array (Sum (MomentProductEncoding domain) (CertifiedMomentBlock domain)) := #[]
    let specs := ((sc.data.toList.zip ls).zip ks).zip os.data.toList
    for ((((scale,len),kind),off),(trace,offset)) in specs.zip (ts.data.toList.zip cs.data.toList) do
      if !(decodeFloat scale).isSome then none else
      let fields ← (rest.take len).mapM fun i =>
        if h : i < domain.fields.size then some ⟨i,h⟩ else none
      rest := rest.drop len
      let block ← if kind == 0 then
          some (.inl (MomentProductBlock.encoding ⟨scale,fields⟩))
        else if kind == 1 || kind == 2 then
          match fields.reverse with
          | i :: preFields => do
            let e ← makeCompactGramEncoding? domain i scale off preFields.reverse
            if kind == 2 then
              (makeTraceGramBlock? domain i e trace offset).map Sum.inr
            else some (.inl e)
          | [] => none
        else none
      blocks := blocks.push block
    let ordinary : Option (List (MomentProductEncoding domain)) :=
      blocks.toList.mapM (fun b => match b with | .inl e => some e | .inr _ => none)
    let certified := match ordinary with
      | some es => certifyJointMomentProducts domain es
      | none => blocks.toList.map (fun b => match b with
          | .inl e => e.certify
          | .inr c => c)
    let t ← makeCertifiedFieldBlocks? domain d.maxRows certified d.vector.size.isSome
    return packTransformation ⟨.momentRows,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t
  | _ => none


end OpenDP.Dynamic
