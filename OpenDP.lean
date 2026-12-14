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
