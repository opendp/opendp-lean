module

public import OpenDP.Dynamic.Core

@[expose] public section

set_option warningAsError true

namespace OpenDP.Dynamic

open FloatLib.Floats.Formats.BinaryInterchange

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

/-- Compare realized accounting parameters without converting the
    adaptive transcript's random cost into a distributional guarantee. -/
@[export odp_lean_realized_loss_fits]
def ffiRealizedLossFits (v : Value) (kind : UInt8) (order bound delta : UInt64) : Option UInt64 := do
  let .realizedLoss g := v | none
  let e ← Model.toRat? (Numerics.ofFloat (Float.ofBits bound))
  let d ← Model.toRat? (Numerics.ofFloat (Float.ofBits delta))
  if e < 0 ∨ d < 0 ∨ 1 < d then none else
    let fits ← match kind with
      | 0 => some (scalarSlotAllows (e,d) g.approxDP)
      | 1 => some (scalarSlotAllows (e,d) g.approxZCDP)
      | 2 => do
        let a := Numerics.ofFloat (Float.ofBits order)
        let r ← Model.toRat? a
        if r ≤ 1 then none else
          some (scalarSlotAllows (e,d) (g.approxRenyiCost a))
      | _ => none
    return if fits then 1 else 0

/-- Read one raw realized cost, rounded upward for binary64 interchange.
    Missing finite certificates are represented by positive infinity. -/
@[export odp_lean_realized_loss_cost]
def ffiRealizedLossCost (v : Value) (kind : UInt8) (order : UInt64) : Option UInt64 := do
  let .realizedLoss g := v | none
  let cost ← match kind with
    | 0 => some g.pureDP
    | 1 => some g.zCDP
    | 2 => do
      let a := Numerics.ofFloat (Float.ofBits order)
      let r ← Model.toRat? a
      if r ≤ 1 then none else some (g.renyiCost a)
    | 3 => some (g.approxDP.map Prod.fst)
    | 4 => some (g.approxDP.map Prod.snd)
    | 5 => some (g.approxZCDP.map Prod.fst)
    | 6 => some (g.approxZCDP.map Prod.snd)
    | 7 => do
      let a := Numerics.ofFloat (Float.ofBits order)
      let r ← Model.toRat? a
      if r ≤ 1 then none else some ((g.approxRenyiCost a).map Prod.fst)
    | 8 => some g.renyiDelta
    | _ => none
  return (Numerics.toFloat ((cost.map Numerics.roundUp).getD
    (Model.posInf FloatFormat.binary64))).toBits

end OpenDP.Dynamic
