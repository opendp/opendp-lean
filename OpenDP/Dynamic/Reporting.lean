module

public import OpenDP.Dynamic.Core
public import OpenDP.Numerics.Interchange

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

def reportLogDeltaBatch (g : PrivacyGuarantee) (direction : UInt8) : Curve := fun inputs => do
  let curve ← reportCurve g direction DirectionalGuarantee.logDeltaBatch
  curve inputs

/-- All reporting exports use the same typed input and output interchange. -/
@[inline] def ffiReportBatch (report : PrivacyGuarantee → UInt8 → Curve)
    (v query : Value) (direction : UInt8) : Option Value := do
  let g ← v.as .guarantee
  let xs ← query.as .f64Array
  let ys ← report g direction (xs.data.map Numerics.ofFloat)
  return .mk .f64Array ⟨ys.toArray.map Numerics.toFloat⟩

@[export odp_lean_guarantee_log_delta_batch]
def ffiGuaranteeLogDeltaBatch (v eps : Value) (direction : UInt8) : Option Value :=
  ffiReportBatch reportLogDeltaBatch v eps direction

/-- Tradeoff reports are lower bounds, so the symmetric report takes the minimum. -/
def reportTradeoffBatch (g : PrivacyGuarantee) (direction : UInt8) : Curve := fun inputs =>
  let reverse : PrivacyGuarantee := ⟨g.reverse,g.forward⟩
  match direction with
  | 0 => do
    let u ← g.tradeoffBatch inputs
    let w ← reverse.tradeoffBatch inputs
    some (Vector.ofFn fun i => Model.minimum u[i.val] w[i.val])
  | 1 => g.tradeoffBatch inputs
  | 2 => reverse.tradeoffBatch inputs
  | _ => none

@[export odp_lean_guarantee_tradeoff_batch]
def ffiGuaranteeTradeoffBatch (v alphas : Value) (direction : UInt8) : Option Value :=
  ffiReportBatch reportTradeoffBatch v alphas direction

/-- Pure DP is the zero-probability endpoint of log-delta inversion. -/
def reportPureEpsilon (g : PrivacyGuarantee) (direction : UInt8) : Numerics.Binary64 :=
  let pureBound := match direction with
    | 1 => g.forward.pureBound
    | 2 => g.reverse.pureBound
    | _ => do
      let e ← g.forward.pureBound
      let f ← g.reverse.pureBound
      some (max e f)
  (pureBound.map Numerics.roundUp).getD (Model.posInf FloatFormat.binary64)

def reportEpsilonBatch (g : PrivacyGuarantee) (direction : UInt8) : Curve := fun inputs => do
  let curve ← reportCurve g direction DirectionalGuarantee.epsilonBatch
  let negInf := Model.negInf FloatFormat.binary64
  let ys ← curve (inputs.map fun l =>
    if l = negInf then Model.posZero FloatFormat.binary64 else l)
  let pureEpsilon := reportPureEpsilon g direction
  return Vector.ofFn fun i =>
    if inputs[i.val] = negInf then pureEpsilon else ys[i.val]'(by simp)

@[export odp_lean_guarantee_epsilon_batch]
def ffiGuaranteeEpsilonBatch (v logs : Value) (direction : UInt8) : Option Value :=
  ffiReportBatch reportEpsilonBatch v logs direction

/-- Validate and decode probability budgets exactly once. -/
def decodeProbability (x : Numerics.Binary64) : Option Rat := do
  let d ← Model.toRat? x
  if d < 0 ∨ 1 < d then none else some d

def probabilityLogBudget (d : Rat) : Numerics.Binary64 :=
  if d = 0 then Model.negInf FloatFormat.binary64
  else if d = 1 then Model.posZero FloatFormat.binary64
  else Numerics.probabilityLogLower d

def reportDirectEpsilon (g : PrivacyGuarantee) (direction : UInt8) (d : Rat) :
    Numerics.Binary64 :=
  let direct := match direction with
    | 1 => g.forward.epsilonAtProbabilityDirect d
    | 2 => g.reverse.epsilonAtProbabilityDirect d
    | _ => do
      let a ← g.forward.epsilonAtProbabilityDirect d
      let b ← g.reverse.epsilonAtProbabilityDirect d
      return Model.maximum a b
  direct.getD (Model.posInf FloatFormat.binary64)

def reportEpsilonProbabilityBatch (g : PrivacyGuarantee) (direction : UInt8) : Curve :=
  fun inputs => do
    let ds ← (Vector.mk inputs rfl).mapM decodeProbability
    let logs := ds.map probabilityLogBudget
    let ys ← reportEpsilonBatch g direction logs.toArray
    return Vector.ofFn fun i =>
      tighterBound (ys[i.val]'(by simp)) (reportDirectEpsilon g direction ds[i.val])

@[export odp_lean_guarantee_epsilon_probability_batch]
def ffiGuaranteeEpsilonProbabilityBatch (v deltas : Value) (direction : UInt8) : Option Value :=
  ffiReportBatch reportEpsilonProbabilityBatch v deltas direction

/-- Convert an upper log-delta bound to an upper probability bound. -/
def probabilityOfLogBound (l : Numerics.Binary64) : Option Numerics.Binary64 := do
  if l = Model.negInf FloatFormat.binary64 then
    some (Model.posZero FloatFormat.binary64)
  else
    let q ← Model.toRat? l
    return if 0 ≤ q then Model.posOne FloatFormat.binary64 else Numerics.probabilityUpper q

def reportDeltaBatch (g : PrivacyGuarantee) (direction : UInt8) : Curve := fun inputs => do
  let ys ← reportLogDeltaBatch g direction inputs
  ys.mapM probabilityOfLogBound

@[export odp_lean_guarantee_delta_batch]
def ffiGuaranteeDeltaBatch (v eps : Value) (direction : UInt8) : Option Value :=
  ffiReportBatch reportDeltaBatch v eps direction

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

/-! Soundness of the exported checks, conditional on the decoded guarantee.
    The scalar status is 1 on acceptance, not merely a successful Option. -/

private theorem acceptedFlag (b : Bool)
    (h : some (if b then (1 : UInt64) else 0) = some 1) : b = true := by
  cases b with
  | false => exact False.elim ((by decide : (0 : UInt64) ≠ 1) (Option.some.inj h))
  | true => rfl

theorem ffiGuaranteeAllows_sound (v : Value) (eps num den : UInt64)
    (g : PrivacyGuarantee) (hv : v.as .guarantee = some g)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (h : ffiGuaranteeAllows v eps num den = some 1) :
    let b : ApproxDP := ⟨Numerics.ofFloat (Float.ofBits eps), (num.toNat : Rat)/(den.toNat : Rat)⟩
    b.Holds p q ∧ b.Holds q p := by
  cases hd : den == 0 with
  | true => simp [ffiGuaranteeAllows,hv,hd] at h
  | false =>
    apply g.allows_sound _ p q hg hp hq
    apply acceptedFlag
    simpa [ffiGuaranteeAllows,hv,hd] using h

theorem ffiGuaranteeAllowsF64_sound (v : Value) (eps delta : UInt64)
    (g : PrivacyGuarantee) (hv : v.as .guarantee = some g)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (h : ffiGuaranteeAllowsF64 v eps delta = some 1) :
    ∃ d : Rat, Model.toRat? (Numerics.ofFloat (Float.ofBits delta)) = some d ∧
      (ApproxDP.mk (Numerics.ofFloat (Float.ofBits eps)) d).Holds p q ∧
      (ApproxDP.mk (Numerics.ofFloat (Float.ofBits eps)) d).Holds q p := by
  cases hd : Model.toRat? (Numerics.ofFloat (Float.ofBits delta)) with
  | none => simp [ffiGuaranteeAllowsF64,hv,hd] at h
  | some d =>
    refine ⟨d,rfl,g.allows_sound _ p q hg hp hq ?_⟩
    apply acceptedFlag
    simpa [ffiGuaranteeAllowsF64,hv,hd] using h

theorem ffiGuaranteeAllowsZCDP_sound (v : Value) (num den : UInt64)
    (g : PrivacyGuarantee) (hv : v.as .guarantee = some g)
    (p q : Law A) (hg : g.Holds p q)
    (h : ffiGuaranteeAllowsZCDP v num den = some 1) :
    ZCDP.Holds ((num.toNat : Rat)/(den.toNat : Rat)) p q ∧
      ZCDP.Holds ((num.toNat : Rat)/(den.toNat : Rat)) q p := by
  cases hd : den == 0 with
  | true => simp [ffiGuaranteeAllowsZCDP,hv,hd] at h
  | false =>
    apply g.allowsZCDP_sound _ p q hg
    apply acceptedFlag
    simpa [ffiGuaranteeAllowsZCDP,hv,hd] using h

theorem ffiGuaranteeAllowsApproxZCDP_sound (v : Value) (rho delta : UInt64)
    (g : PrivacyGuarantee) (hv : v.as .guarantee = some g)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (h : ffiGuaranteeAllowsApproxZCDP v rho delta = some 1) :
    ∃ r d : Rat, Model.toRat? (Numerics.ofFloat (Float.ofBits rho)) = some r ∧
      Model.toRat? (Numerics.ofFloat (Float.ofBits delta)) = some d ∧
      (ZCDPRepresentation.mk r d).Holds p q ∧ (ZCDPRepresentation.mk r d).Holds q p := by
  cases hr : Model.toRat? (Numerics.ofFloat (Float.ofBits rho)) with
  | none => simp [ffiGuaranteeAllowsApproxZCDP,hv,hr] at h
  | some r =>
    cases hd : Model.toRat? (Numerics.ofFloat (Float.ofBits delta)) with
    | none => simp [ffiGuaranteeAllowsApproxZCDP,hv,hr,hd] at h
    | some d =>
      have hb : (g.forward.allowsApproxZCDP r d && g.reverse.allowsApproxZCDP r d) = true := by
        apply acceptedFlag
        simpa [ffiGuaranteeAllowsApproxZCDP,hv,hr,hd] using h
      have hf := Bool.and_eq_true_iff.mp hb
      exact ⟨r,d,rfl,rfl,g.forward.allowsApproxZCDP_sound r d p q hg.1 hp hq hf.1,
        g.reverse.allowsApproxZCDP_sound r d q p hg.2 hq hp hf.2⟩

theorem ffiGuaranteeAllowsRenyi_sound (v : Value) (order eps delta : UInt64)
    (g : PrivacyGuarantee) (hv : v.as .guarantee = some g)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (h : ffiGuaranteeAllowsRenyi v order eps delta = some 1) :
    ∃ a e d : Rat, Model.toRat? (Numerics.ofFloat (Float.ofBits order)) = some a ∧
      Model.toRat? (Numerics.ofFloat (Float.ofBits eps)) = some e ∧
      Model.toRat? (Numerics.ofFloat (Float.ofBits delta)) = some d ∧
      1 < a ∧ 0 ≤ e ∧ 0 ≤ d ∧ d ≤ 1 ∧
      WithMixture d p q (RenyiAt a e) ∧ WithMixture d q p (RenyiAt a e) := by
  cases ha : Model.toRat? (Numerics.ofFloat (Float.ofBits order)) with
  | none => simp [ffiGuaranteeAllowsRenyi,hv,ha] at h
  | some a =>
    cases he : Model.toRat? (Numerics.ofFloat (Float.ofBits eps)) with
    | none => simp [ffiGuaranteeAllowsRenyi,hv,ha,he] at h
    | some e =>
      cases hd : Model.toRat? (Numerics.ofFloat (Float.ofBits delta)) with
      | none => simp [ffiGuaranteeAllowsRenyi,hv,ha,he,hd] at h
      | some d =>
        by_cases hi : a ≤ 1 ∨ e < 0 ∨ d < 0 ∨ 1 < d
        · simp [ffiGuaranteeAllowsRenyi,hv,ha,he,hd,hi] at h
        have ha1 : 1 < a := lt_of_not_ge (fun h' => hi (.inl h'))
        have he0 : 0 ≤ e := le_of_not_gt (fun h' => hi (.inr (.inl h')))
        have hd0 : 0 ≤ d := le_of_not_gt (fun h' => hi (.inr (.inr (.inl h'))))
        have hd1 : d ≤ 1 := le_of_not_gt (fun h' => hi (.inr (.inr (.inr h'))))
        have hb : (g.forward.allowsRenyiAt (Numerics.ofFloat (Float.ofBits order)) e d &&
            g.reverse.allowsRenyiAt (Numerics.ofFloat (Float.ofBits order)) e d) = true := by
          apply acceptedFlag
          simpa [ffiGuaranteeAllowsRenyi,hv,ha,he,hd,hi] using h
        obtain ⟨hf,hr⟩ := Bool.and_eq_true_iff.mp hb
        exact ⟨a,e,d,rfl,rfl,rfl,ha1,he0,hd0,hd1,
          g.forward.allowsRenyiAt_sound _ a e d p q hg.1 hp hq ha ha1 hf,
          g.reverse.allowsRenyiAt_sound _ a e d q p hg.2 hq hp ha ha1 hr⟩

/-- Extracted guarantees preserve the accountant's retained certificates. -/
theorem ffiAccountantGuarantee_sound (state out : Value)
    {orders : Array Numerics.Binary64} (a : MultiDPAccountant orders)
    (hs : state.as .accountant = some ⟨orders,a⟩)
    (p q : Law A) (ha : a.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (h : ffiAccountantGuarantee state = some out) :
    ∃ g : PrivacyGuarantee, out.as .guarantee = some g ∧ g.Holds p q := by
  have ho : Value.mk .guarantee a.representation = out := by
    simpa [ffiAccountantGuarantee,hs] using h
  exact ⟨a.representation,by rw [← ho]; simp [Value.as],
    a.representation_sound p q ha hp hq⟩

theorem ffiAccountantAdd_sound (state v out : Value)
    {orders : Array Numerics.Binary64} (a : MultiDPAccountant orders)
    (g : PrivacyGuarantee) (hs : state.as .accountant = some ⟨orders,a⟩)
    (hv : v.as .guarantee = some g) (p q : Law A) (r s : Law B)
    (ha : a.Holds p q) (hg : g.Holds r s)
    (hp : p.IsProbability) (hq : q.IsProbability) (hr : r.IsProbability) (hs' : s.IsProbability)
    (h : ffiAccountantAdd state v = some out) :
    ∃ b : MultiDPAccountant orders, out.as .accountant = some ⟨orders,b⟩ ∧
      b.Holds (p.product r) (q.product s) := by
  have ho : Value.mk .accountant ⟨orders,a.add g⟩ = out := by
    simpa [ffiAccountantAdd,hs,hv] using h
  exact ⟨a.add g,by rw [← ho]; simp [Value.as],
    a.add_sound g p q r s ha hg hp hq hr hs'⟩

/-- Direction zero requires both propositions; a one-sided report requires only
    the proposition for its selected ordered pair. -/
def ReportDirectionHolds (direction : UInt8) (forward reverse : Prop) : Prop :=
  (direction = 0 ∨ direction = 1 → forward) ∧
    (direction = 0 ∨ direction = 2 → reverse)

/-- Transport a directional certificate through Lean's float encoding. -/
theorem ReportDirectionHolds.interchange (direction : UInt8)
    (P Q : Numerics.Binary64 → Prop) (x : Numerics.Binary64)
    (hp : P x → Model.isNaN x = false) (hq : Q x → Model.isNaN x = false)
    (h : ReportDirectionHolds direction (P x) (Q x)) :
    ReportDirectionHolds direction (P (Numerics.ofFloat (Numerics.toFloat x)))
      (Q (Numerics.ofFloat (Numerics.toFloat x))) := by
  constructor
  · intro hd
    have hx := h.1 hd
    rw [Numerics.ofFloat_toFloat x (hp hx)]
    exact hx
  · intro hd
    have hx := h.2 hd
    rw [Numerics.ofFloat_toFloat x (hq hx)]
    exact hx

private theorem reportCurve_sound (g : PrivacyGuarantee) (direction : UInt8)
    (f : DirectionalGuarantee → Curve) (curve : Curve)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hc : reportCurve g direction f = some curve) (hy : curve xs = some ys)
    (P Q : Prop)
    (hf : f g.forward xs = some ys → P)
    (hr : f g.reverse xs = some ys → Q)
    (hb : symmetricBatch (f g.forward) (f g.reverse) xs = some ys → P ∧ Q) :
    ReportDirectionHolds direction P Q := by
  constructor
  · rintro (hd | hd)
    · subst direction
      have he : symmetricBatch (f g.forward) (f g.reverse) = curve := by
        simpa [reportCurve] using hc
      exact (hb (by rw [he]; exact hy)).1
    · subst direction
      have he : f g.forward = curve := by simpa [reportCurve] using hc
      exact hf (by rw [he]; exact hy)
  · rintro (hd | hd)
    · subst direction
      have he : symmetricBatch (f g.forward) (f g.reverse) = curve := by
        simpa [reportCurve] using hc
      exact (hb (by rw [he]; exact hy)).2
    · subst direction
      have he : f g.reverse = curve := by simpa [reportCurve] using hc
      exact hr (by rw [he]; exact hy)

/-- The exported log-delta result is the binary64 encoding of a pointwise
    sound batch, with the requested direction. -/
private theorem ffiReportBatch_result (report : PrivacyGuarantee → UInt8 → Curve)
    (v query out : Value) (direction : UInt8)
    (g : PrivacyGuarantee) (hv : v.as .guarantee = some g)
    (xs : FloatArray) (hx : query.as .f64Array = some xs)
    (h : ffiReportBatch report v query direction = some out) :
    ∃ ys : Vector Numerics.Binary64 (xs.data.map Numerics.ofFloat).size,
      report g direction (xs.data.map Numerics.ofFloat) = some ys ∧
      out = .mk .f64Array ⟨ys.toArray.map Numerics.toFloat⟩ := by
  cases hy : report g direction (xs.data.map Numerics.ofFloat) with
  | none => simp [ffiReportBatch,hv,hx,hy] at h
  | some ys =>
    have ho : Value.mk .f64Array ⟨ys.toArray.map Numerics.toFloat⟩ = out := by
      simpa [ffiReportBatch,hv,hx,hy] using h
    exact ⟨ys,rfl,ho.symm⟩

theorem reportLogDeltaBatch_sound (g : PrivacyGuarantee) (direction : UInt8)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : reportLogDeltaBatch g direction xs = some ys) (i : Fin xs.size)
    (e : Rat) (he : Model.toRat? xs[i.val] = some e) (he0 : 0 ≤ e) :
    ReportDirectionHolds direction (LogDeltaHolds e ys[i.val] p q)
      (LogDeltaHolds e ys[i.val] q p) := by
  cases hc : reportCurve g direction DirectionalGuarantee.logDeltaBatch with
  | none => simp [reportLogDeltaBatch,hc] at hy
  | some curve =>
    have hcurve : curve xs = some ys := by simpa [reportLogDeltaBatch,hc] using hy
    exact reportCurve_sound g direction _ curve xs ys hc hcurve _ _
      (fun h' => g.forward.logDeltaBatch_sound p q hg.1 hp hq xs ys h' i e he he0)
      (fun h' => g.reverse.logDeltaBatch_sound q p hg.2 hq hp xs ys h' i e he he0)
      (fun h' => g.logDeltaBatch_sound p q hg hp hq xs ys h' i e he he0)

theorem ffiGuaranteeLogDeltaBatch_sound (v eps out : Value) (direction : UInt8)
    (g : PrivacyGuarantee) (hv : v.as .guarantee = some g)
    (xs : FloatArray) (hx : eps.as .f64Array = some xs)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (h : ffiGuaranteeLogDeltaBatch v eps direction = some out) :
    ∃ ys : Vector Numerics.Binary64 (xs.data.map Numerics.ofFloat).size,
      out = .mk .f64Array ⟨ys.toArray.map Numerics.toFloat⟩ ∧
      ∀ (i : Fin (xs.data.map Numerics.ofFloat).size) (e : Rat),
        Model.toRat? (xs.data.map Numerics.ofFloat)[i.val] = some e → 0 ≤ e →
        ReportDirectionHolds direction (LogDeltaHolds e (Numerics.ofFloat (Numerics.toFloat ys[i.val])) p q)
          (LogDeltaHolds e (Numerics.ofFloat (Numerics.toFloat ys[i.val])) q p) := by
  obtain ⟨ys,hy,ho⟩ := ffiReportBatch_result reportLogDeltaBatch v eps out direction g hv xs hx h
  refine ⟨ys,ho,fun i e he he0 => ?_⟩
  exact ReportDirectionHolds.interchange direction (fun x => LogDeltaHolds e x p q)
    (fun x => LogDeltaHolds e x q p) ys[i.val] (fun h' => h'.1) (fun h' => h'.1)
    (reportLogDeltaBatch_sound g direction p q hg hp hq _ ys hy i e he he0)

private theorem minimumTradeoff_sound (alpha : Rat) (a b : Numerics.Binary64)
    (p q : Law A) (ha : TradeoffHolds alpha a p q) (hb : TradeoffHolds alpha b q p) :
    TradeoffHolds alpha (Model.minimum a b) p q ∧
      TradeoffHolds alpha (Model.minimum a b) q p := by
  have hn := Model.isNaN_minimum_eq_false_of_isNaN_eq_false a b ha.1 hb.1
  have hm := Model.toEReal_minimum_eq_min a b ha.1 hb.1
  refine ⟨⟨hn,?_⟩,⟨hn,?_⟩⟩
  · intro test ht halpha
    rw [hm]
    exact (min_le_left _ _).trans (ha.2 test ht halpha)
  · intro test ht halpha
    rw [hm]
    exact (min_le_right _ _).trans (hb.2 test ht halpha)

theorem reportTradeoffBatch_sound (g : PrivacyGuarantee) (direction : UInt8)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : reportTradeoffBatch g direction xs = some ys) (i : Fin xs.size) (alpha : Rat)
    (ha : Model.toRat? xs[i.val] = some alpha) :
    ReportDirectionHolds direction (TradeoffHolds alpha ys[i.val] p q)
      (TradeoffHolds alpha ys[i.val] q p) := by
  let reverse : PrivacyGuarantee := ⟨g.reverse,g.forward⟩
  have hr : reverse.Holds q p := ⟨hg.2,hg.1⟩
  have both (hd : direction = 0) :
      TradeoffHolds alpha ys[i.val] p q ∧ TradeoffHolds alpha ys[i.val] q p := by
    subst direction
    cases hu : g.tradeoffBatch xs with
    | none => simp [reportTradeoffBatch,hu] at hy
    | some u =>
      cases hw : reverse.tradeoffBatch xs with
      | none => simp [reportTradeoffBatch,hu,reverse,hw] at hy
      | some w =>
        have he : (Vector.ofFn fun j : Fin xs.size => Model.minimum u[j.val] w[j.val]) = ys := by
          simpa [reportTradeoffBatch,hu,reverse,hw] using hy
        rw [← he,Vector.getElem_ofFn]
        exact minimumTradeoff_sound alpha _ _ p q
          (g.tradeoffBatch_sound p q hg hp hq xs u hu i alpha ha)
          (reverse.tradeoffBatch_sound q p hr hq hp xs w hw i alpha ha)
  constructor
  · rintro (hd | hd)
    · exact (both hd).1
    · subst direction
      exact g.tradeoffBatch_sound p q hg hp hq xs ys (by simpa [reportTradeoffBatch] using hy) i alpha ha
  · rintro (hd | hd)
    · exact (both hd).2
    · subst direction
      exact reverse.tradeoffBatch_sound q p hr hq hp xs ys
        (by simpa [reportTradeoffBatch,reverse] using hy) i alpha ha

theorem ffiGuaranteeTradeoffBatch_sound (v alphas out : Value) (direction : UInt8)
    (g : PrivacyGuarantee) (hv : v.as .guarantee = some g)
    (xs : FloatArray) (hx : alphas.as .f64Array = some xs)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (h : ffiGuaranteeTradeoffBatch v alphas direction = some out) :
    ∃ ys : Vector Numerics.Binary64 (xs.data.map Numerics.ofFloat).size,
      out = .mk .f64Array ⟨ys.toArray.map Numerics.toFloat⟩ ∧
      ∀ (i : Fin (xs.data.map Numerics.ofFloat).size) (alpha : Rat),
        Model.toRat? (xs.data.map Numerics.ofFloat)[i.val] = some alpha →
        ReportDirectionHolds direction (TradeoffHolds alpha (Numerics.ofFloat (Numerics.toFloat ys[i.val])) p q)
          (TradeoffHolds alpha (Numerics.ofFloat (Numerics.toFloat ys[i.val])) q p) := by
  obtain ⟨ys,hy,ho⟩ := ffiReportBatch_result reportTradeoffBatch v alphas out direction g hv xs hx h
  exact ⟨ys,ho,fun i alpha ha =>
    ReportDirectionHolds.interchange direction (fun x => TradeoffHolds alpha x p q)
      (fun x => TradeoffHolds alpha x q p) ys[i.val] (fun h' => h'.1) (fun h' => h'.1)
      (reportTradeoffBatch_sound g direction p q hg hp hq (xs.data.map Numerics.ofFloat) ys hy i alpha ha)⟩

theorem ffiAccountantNew_sound (v grid out : Value)
    (g : PrivacyGuarantee) (hv : v.as .guarantee = some g)
    (xs : FloatArray) (hx : grid.as .f64Array = some xs)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (h : ffiAccountantNew v grid = some out) :
    ∃ a : MultiDPAccountant (xs.data.map Numerics.ofFloat),
      out.as .accountant = some ⟨xs.data.map Numerics.ofFloat,a⟩ ∧ a.Holds p q := by
  have ho : Value.mk .accountant ⟨xs.data.map Numerics.ofFloat,
      g.accountant (xs.data.map Numerics.ofFloat)⟩ = out := by
    simp [ffiAccountantNew,hv,hx] at h
    exact h.2
  exact ⟨g.accountant (xs.data.map Numerics.ofFloat),by rw [← ho]; simp [Value.as],
    g.accountant_sound _ p q hg hp hq⟩

private theorem roundPure_sound (g : DirectionalGuarantee) (p q : Law A)
    (hg : g.Holds p q) (e bound : Rat) (he : g.pureBound = some e) (hle : e ≤ bound) :
    MaxDivergence.Holds (Numerics.roundUp bound) p q := by
  obtain ⟨he0,h⟩ := g.pureBound_sound p q hg e he
  apply MaxDivergence.of_exp_bound bound (he0.trans hle)
  intro event
  exact (h event).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (by exact_mod_cast hle))) le_rfl)

theorem reportPureEpsilon_sound (g : PrivacyGuarantee) (direction : UInt8)
    (p q : Law A) (hg : g.Holds p q) :
    ReportDirectionHolds direction (MaxDivergence.Holds (reportPureEpsilon g direction) p q)
      (MaxDivergence.Holds (reportPureEpsilon g direction) q p) := by
  have both : MaxDivergence.Holds (reportPureEpsilon g 0) p q ∧
      MaxDivergence.Holds (reportPureEpsilon g 0) q p := by
    cases hf : g.forward.pureBound with
    | none =>
      simpa [reportPureEpsilon,hf] using
        And.intro (MaxDivergence.infinite p q) (MaxDivergence.infinite q p)
    | some f =>
      cases hr : g.reverse.pureBound with
      | none =>
        simpa [reportPureEpsilon,hf,hr] using
          And.intro (MaxDivergence.infinite p q) (MaxDivergence.infinite q p)
      | some r =>
        simpa [reportPureEpsilon,hf,hr] using
          And.intro (roundPure_sound g.forward p q hg.1 f (max f r) hf (le_max_left _ _))
            (roundPure_sound g.reverse q p hg.2 r (max f r) hr (le_max_right _ _))
  constructor
  · rintro (hd | hd)
    · subst direction
      exact both.1
    · subst direction
      cases hf : g.forward.pureBound with
      | none => simpa [reportPureEpsilon,hf] using MaxDivergence.infinite p q
      | some f => simpa [reportPureEpsilon,hf] using roundPure_sound g.forward p q hg.1 f f hf le_rfl
  · rintro (hd | hd)
    · subst direction
      exact both.2
    · subst direction
      cases hr : g.reverse.pureBound with
      | none => simpa [reportPureEpsilon,hr] using MaxDivergence.infinite q p
      | some r => simpa [reportPureEpsilon,hr] using roundPure_sound g.reverse q p hg.2 r r hr le_rfl

/-- Finite log budgets use the ordinary inversion contract; negative infinity
    uses the pure-DP contract rather than Lean's total real logarithm at zero. -/
def EpsilonAtLogHolds (l e : Numerics.Binary64) (p q : Law A) : Prop :=
  (l = Model.negInf FloatFormat.binary64 → MaxDivergence.Holds e p q) ∧
    (∀ r : Rat, Model.toRat? l = some r → EpsilonHolds r e p q)

theorem reportEpsilonBatch_sound (g : PrivacyGuarantee) (direction : UInt8)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : reportEpsilonBatch g direction xs = some ys) (i : Fin xs.size) :
    ReportDirectionHolds direction (EpsilonAtLogHolds xs[i.val] ys[i.val] p q)
      (EpsilonAtLogHolds xs[i.val] ys[i.val] q p) := by
  let negInf := Model.negInf FloatFormat.binary64
  let inputs := xs.map fun l => if l = negInf then Model.posZero FloatFormat.binary64 else l
  cases hc : reportCurve g direction DirectionalGuarantee.epsilonBatch with
  | none => simp [reportEpsilonBatch,hc] at hy
  | some curve =>
    cases hz : curve inputs with
    | none => simp [reportEpsilonBatch,hc,inputs,negInf,hz] at hy
    | some zs =>
      have he : (Vector.ofFn fun j : Fin xs.size =>
          if xs[j.val] = negInf then reportPureEpsilon g direction
          else zs[j.val]'(by simp [inputs])) = ys := by
        simpa [reportEpsilonBatch,hc,inputs,negInf,hz] using hy
      rw [← he,Vector.getElem_ofFn]
      by_cases hi : xs[i.val] = negInf
      · simp only [hi,ite_true]
        have hb := reportPureEpsilon_sound g direction p q hg
        have hn : ∀ r : Rat, Model.toRat? negInf ≠ some r := by
          intro r hr
          have hf := Model.Algebraic.isFinite_of_toRat?_eq_some hr
          have hfalse : Model.isFinite negInf = false := by decide
          rw [hfalse] at hf
          contradiction
        exact ⟨fun hd => ⟨fun _ => hb.1 hd,fun r hr => False.elim (hn r hr)⟩,
          fun hd => ⟨fun _ => hb.2 hd,fun r hr => False.elim (hn r hr)⟩⟩
      · simp only [hi,ite_false]
        have hf (r : Rat) (hr : Model.toRat? xs[i.val] = some r) :
            ReportDirectionHolds direction (EpsilonHolds r (zs[i.val]'(by simp [inputs])) p q)
              (EpsilonHolds r (zs[i.val]'(by simp [inputs])) q p) := by
          let j : Fin inputs.size := ⟨i.val,by simp [inputs]⟩
          have hd : Model.toRat? inputs[j.val] = some r := by
            simpa [j,inputs,hi] using hr
          exact reportCurve_sound g direction _ curve inputs zs hc hz _ _
            (fun h' => g.forward.epsilonBatch_sound p q hg.1 hp hq inputs zs h' j r hd)
            (fun h' => g.reverse.epsilonBatch_sound q p hg.2 hq hp inputs zs h' j r hd)
            (fun h' => g.epsilonBatch_sound p q hg hp hq inputs zs h' j r hd)
        exact ⟨fun hd => ⟨fun h' => False.elim (hi h'),fun r hr => (hf r hr).1 hd⟩,
          fun hd => ⟨fun h' => False.elim (hi h'),fun r hr => (hf r hr).2 hd⟩⟩

theorem ffiGuaranteeEpsilonBatch_sound (v logs out : Value) (direction : UInt8)
    (g : PrivacyGuarantee) (hv : v.as .guarantee = some g)
    (xs : FloatArray) (hx : logs.as .f64Array = some xs)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (h : ffiGuaranteeEpsilonBatch v logs direction = some out) :
    ∃ ys : Vector Numerics.Binary64 (xs.data.map Numerics.ofFloat).size,
      out = .mk .f64Array ⟨ys.toArray.map Numerics.toFloat⟩ ∧
      ∀ i : Fin (xs.data.map Numerics.ofFloat).size,
        ReportDirectionHolds direction
          (EpsilonAtLogHolds (xs.data.map Numerics.ofFloat)[i.val] (Numerics.ofFloat (Numerics.toFloat ys[i.val])) p q)
          (EpsilonAtLogHolds (xs.data.map Numerics.ofFloat)[i.val] (Numerics.ofFloat (Numerics.toFloat ys[i.val])) q p) := by
  obtain ⟨ys,hy,ho⟩ := ffiReportBatch_result reportEpsilonBatch v logs out direction g hv xs hx h
  refine ⟨ys,ho,fun i => ?_⟩
  have hs := reportEpsilonBatch_sound g direction p q hg hp hq (xs.data.map Numerics.ofFloat) ys hy i
  constructor
  · intro hd
    constructor
    · intro hl
      have hb := (hs.1 hd).1 hl
      rw [Numerics.ofFloat_toFloat _ hb.1]
      exact hb
    · intro r hr
      have hb := (hs.1 hd).2 r hr
      rw [Numerics.ofFloat_toFloat _ hb.1]
      exact hb
  · intro hd
    constructor
    · intro hl
      have hb := (hs.2 hd).1 hl
      rw [Numerics.ofFloat_toFloat _ hb.1]
      exact hb
    · intro r hr
      have hb := (hs.2 hd).2 r hr
      rw [Numerics.ofFloat_toFloat _ hb.1]
      exact hb

/-- A probability report bounds the event slack directly, not its logarithm. -/
def DeltaHolds (eps : Rat) (b : Numerics.Binary64) (p q : Law A) : Prop :=
  Model.isNaN b = false ∧
    ∀ d : ℝ, Model.toEReal b ≤ (d : EReal) → ∀ event,
      p.mass event ≤ ENNReal.ofReal (Real.exp (eps : ℝ))*q.mass event + ENNReal.ofReal d

theorem probabilityOfLogBound_sound (eps : Rat) (l v : Numerics.Binary64)
    (p q : Law A) (hp : p.IsProbability) (hl : LogDeltaHolds eps l p q)
    (hv : probabilityOfLogBound l = some v) : DeltaHolds eps v p q := by
  by_cases hz : l = Model.negInf FloatFormat.binary64
  · subst l
    have he : Model.posZero FloatFormat.binary64 = v := by
      simpa [probabilityOfLogBound] using hv
    subst v
    refine ⟨Model.isNaN_eq_false_of_isFinite_eq_true _ (Model.isFinite_posZero _),?_⟩
    intro d _ event
    exact (hl.zero_bound eps p q event).trans (le_add_right le_rfl)
  · cases hr : Model.toRat? l with
    | none => simp [probabilityOfLogBound,hz,hr] at hv
    | some x =>
      by_cases hx : 0 ≤ x
      · have he : Model.posOne FloatFormat.binary64 = v := by
          simpa [probabilityOfLogBound,hz,hr,hx] using hv
        subst v
        refine ⟨by decide,?_⟩
        intro d hd event
        have hone : Model.toEReal (Model.posOne FloatFormat.binary64) = (1 : EReal) := by
          rw [Model.toEReal_eq_coe_toReal_of_isFinite _ (Model.isFinite_posOne _), Model.toReal_posOne]
          rfl
        rw [hone] at hd
        have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have hmass := p.mass_le_one_of_probability hp event
        exact hmass.trans ((show 1 ≤ ENNReal.ofReal d by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hd').trans (le_add_left le_rfl))
      · have he : Numerics.probabilityUpper x = v := by
          simpa [probabilityOfLogBound,hz,hr,hx] using hv
        subst v
        have hn : Model.isNaN (Numerics.probabilityUpper x) = false := by
          unfold Numerics.probabilityUpper Numerics.roundUp
          exact Model.isNaN_ofRat_up_eq_false _ _ (by decide)
        refine ⟨hn,?_⟩
        intro d hd event
        have hupper : Real.exp (x : ℝ) ≤ d := by
          exact_mod_cast (Numerics.probabilityUpper_sound x (le_of_not_ge hx)).trans hd
        exact (hl.2 (x : ℝ) (by rw [decode_epsilon _ _ hr]) event).trans
          (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hupper))

private theorem listMapM_point {α β : Type*} (f : α → Option β)
    (xs : List α) (ys : List β) (h : xs.mapM f = some ys) (i : Nat) :
    xs[i]?.bind f = ys[i]? := by
  induction xs generalizing ys i with
  | nil =>
    simp at h
    subst ys
    simp
  | cons x xs ih =>
    cases hf : f x with
    | none => simp [List.mapM_cons,hf] at h
    | some y =>
      cases ht : xs.mapM f with
      | none => simp [List.mapM_cons,hf,ht] at h
      | some zs =>
        have he : y :: zs = ys := by simpa [List.mapM_cons,hf,ht] using h
        subst ys
        cases i with
        | zero => simpa using hf
        | succ i => simpa using ih zs ht i

private theorem vectorMapM_point {α β : Type*} {n : Nat} (f : α → Option β)
    (xs : Vector α n) (ys : Vector β n) (h : xs.mapM f = some ys) (i : Fin n) :
    f xs[i.val] = some ys[i.val] := by
  have ha : xs.toArray.mapM f = some ys.toArray := by
    simpa using congrArg (fun v => Vector.toArray <$> v) h
  have hl : xs.toArray.toList.mapM f = some ys.toArray.toList := by
    simpa using congrArg (fun v => Array.toList <$> v) ha
  have hh := listMapM_point f _ _ hl i.val
  simpa [i.isLt] using hh

theorem reportDeltaBatch_sound (g : PrivacyGuarantee) (direction : UInt8)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : reportDeltaBatch g direction xs = some ys) (i : Fin xs.size)
    (e : Rat) (he : Model.toRat? xs[i.val] = some e) (he0 : 0 ≤ e) :
    ReportDirectionHolds direction (DeltaHolds e ys[i.val] p q)
      (DeltaHolds e ys[i.val] q p) := by
  cases hl : reportLogDeltaBatch g direction xs with
  | none => simp [reportDeltaBatch,hl] at hy
  | some logs =>
    have hm : logs.mapM probabilityOfLogBound = some ys := by
      simpa [reportDeltaBatch,hl] using hy
    have hpoint := vectorMapM_point probabilityOfLogBound logs ys hm i
    have hs := reportLogDeltaBatch_sound g direction p q hg hp hq xs logs hl i e he he0
    exact ⟨fun hd => probabilityOfLogBound_sound e _ _ p q hp (hs.1 hd) hpoint,
      fun hd => probabilityOfLogBound_sound e _ _ q p hq (hs.2 hd) hpoint⟩

theorem ffiGuaranteeDeltaBatch_sound (v eps out : Value) (direction : UInt8)
    (g : PrivacyGuarantee) (hv : v.as .guarantee = some g)
    (xs : FloatArray) (hx : eps.as .f64Array = some xs)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (h : ffiGuaranteeDeltaBatch v eps direction = some out) :
    ∃ ys : Vector Numerics.Binary64 (xs.data.map Numerics.ofFloat).size,
      out = .mk .f64Array ⟨ys.toArray.map Numerics.toFloat⟩ ∧
      ∀ (i : Fin (xs.data.map Numerics.ofFloat).size) (e : Rat),
        Model.toRat? (xs.data.map Numerics.ofFloat)[i.val] = some e → 0 ≤ e →
        ReportDirectionHolds direction (DeltaHolds e (Numerics.ofFloat (Numerics.toFloat ys[i.val])) p q)
          (DeltaHolds e (Numerics.ofFloat (Numerics.toFloat ys[i.val])) q p) := by
  obtain ⟨ys,hy,ho⟩ := ffiReportBatch_result reportDeltaBatch v eps out direction g hv xs hx h
  exact ⟨ys,ho,fun i e he he0 =>
    ReportDirectionHolds.interchange direction (fun x => DeltaHolds e x p q)
      (fun x => DeltaHolds e x q p) ys[i.val] (fun h' => h'.1) (fun h' => h'.1)
      (reportDeltaBatch_sound g direction p q hg hp hq (xs.data.map Numerics.ofFloat) ys hy i e he he0)⟩

private theorem reportEpsilonCurve_valid (g : PrivacyGuarantee) (direction : UInt8)
    (curve : Curve) (hc : reportCurve g direction DirectionalGuarantee.epsilonBatch = some curve)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : curve xs = some ys) (i : Fin xs.size) :
    ∃ l : Rat, Model.toRat? xs[i.val] = some l := by
  have hv : xs.all validLogDelta = true := by
    unfold reportCurve at hc
    split at hc
    · have he := Option.some.inj hc
      subst curve
      obtain ⟨u,_,hu,_,_⟩ := symmetricBatch_values _ _ xs ys hy i
      exact g.forward.epsilonBatch_valid xs u hu
    · have he := Option.some.inj hc
      subst curve
      exact g.forward.epsilonBatch_valid xs ys hy
    · have he := Option.some.inj hc
      subst curve
      exact g.reverse.epsilonBatch_valid xs ys hy
    · simp at hc
  have hi := Array.all_eq_true.mp hv i.val i.isLt
  cases hl : Model.toRat? xs[i.val] with
  | none => simp [validLogDelta,hl] at hi
  | some l => exact ⟨l,rfl⟩

private theorem reportEpsilonBatch_valid (g : PrivacyGuarantee) (direction : UInt8)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : reportEpsilonBatch g direction xs = some ys) (i : Fin xs.size) :
    xs[i.val] = Model.negInf FloatFormat.binary64 ∨
      ∃ l : Rat, Model.toRat? xs[i.val] = some l := by
  let negInf := Model.negInf FloatFormat.binary64
  let inputs := xs.map fun l => if l = negInf then Model.posZero FloatFormat.binary64 else l
  by_cases hi : xs[i.val] = negInf
  · exact Or.inl hi
  · right
    cases hc : reportCurve g direction DirectionalGuarantee.epsilonBatch with
    | none => simp [reportEpsilonBatch,hc] at hy
    | some curve =>
      cases hz : curve inputs with
      | none => simp [reportEpsilonBatch,hc,inputs,negInf,hz] at hy
      | some zs =>
        let j : Fin inputs.size := ⟨i.val,by simp [inputs]⟩
        obtain ⟨l,hl⟩ := reportEpsilonCurve_valid g direction curve hc inputs zs hz j
        exact ⟨l,by simpa [j,inputs,hi] using hl⟩

private theorem probabilityLogBudget_sound (d : Rat) (hd : 0 ≤ d)
    (l : Rat) (hl : Model.toRat? (probabilityLogBudget d) = some l) :
    Real.exp (l : ℝ) ≤ (d : ℝ) := by
  by_cases hz : d = 0
  · subst d
    have hf := Model.Algebraic.isFinite_of_toRat?_eq_some hl
    have hn : Model.isFinite (probabilityLogBudget 0) = false := by decide
    rw [hn] at hf
    contradiction
  by_cases ho : d = 1
  · subst d
    have he : l = 0 := by
      have hdec := decode_epsilon _ _ hl
      have hz : Model.toEReal (probabilityLogBudget 1) = 0 := by
        rw [show probabilityLogBudget 1 = Model.posZero FloatFormat.binary64 by rfl]
        exact Model.toEReal_zero _ false
      rw [hz] at hdec
      exact_mod_cast hdec.symm
    simp [he]
  · have hle := Numerics.probabilityLogLower_sound d (lt_of_le_of_ne hd (Ne.symm hz))
    have hdec : Model.toRat? (Numerics.probabilityLogLower d) = some l := by
      simpa [probabilityLogBudget,hz,ho] using hl
    rw [decode_epsilon _ _ hdec] at hle
    have hle' : (l : ℝ) ≤ Real.log (d : ℝ) := by exact_mod_cast hle
    have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast lt_of_le_of_ne hd (Ne.symm hz)
    exact (Real.exp_le_exp.mpr hle').trans_eq (Real.exp_log hd')

private theorem epsilonLogToProbability_sound (d : Rat) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (l e : Numerics.Binary64) (p q : Law A)
    (hl : l = probabilityLogBudget d)
    (hv : l = Model.negInf FloatFormat.binary64 ∨ ∃ r : Rat, Model.toRat? l = some r)
    (he : EpsilonAtLogHolds l e p q) : (ApproxDP.mk e d).Holds p q := by
  rcases hv with hzero | ⟨r,hr⟩
  · have h := he.1 hzero
    exact ⟨h.1,h.2.1,hd,hd1,fun eps hE event =>
      (h.2.2 eps hE event).trans (le_add_right le_rfl)⟩
  · have h := he.2 r hr
    have hb := probabilityLogBudget_sound d hd r (hl ▸ hr)
    exact ⟨h.1,h.2.1,hd,hd1,fun eps hE event =>
      (h.2.2 eps hE event).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hb))⟩

private theorem approxInf_sound (d : Rat) (hd : 0 ≤ d) (hd1 : d ≤ 1) (p q : Law A) :
    (ApproxDP.mk (Model.posInf FloatFormat.binary64) d).Holds p q := by
  have hi := MaxDivergence.infinite p q
  exact ⟨hi.1,hi.2.1,hd,hd1,fun e he event => (hi.2.2 e he event).trans (le_add_right le_rfl)⟩

private theorem directEpsilon_sound (g : DirectionalGuarantee) (d : Rat)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (p q : Law A) (hg : g.Holds p q) :
    (ApproxDP.mk ((g.epsilonAtProbabilityDirect d).getD (Model.posInf FloatFormat.binary64)) d).Holds p q := by
  cases h : g.epsilonAtProbabilityDirect d with
  | none => simpa [h] using approxInf_sound d hd hd1 p q
  | some e => simpa [h] using g.epsilonAtProbabilityDirect_sound d p q hg hd1 e h

private theorem approxEpsilon_weaken (d : Rat) (a b : Numerics.Binary64) (p q : Law A)
    (ha : (ApproxDP.mk a d).Holds p q) (hn : Model.isNaN b = false)
    (hle : Model.toEReal a ≤ Model.toEReal b) : (ApproxDP.mk b d).Holds p q :=
  ⟨hn,ha.2.1.trans hle,ha.2.2.1,ha.2.2.2.1,
    fun e he => ha.2.2.2.2 e (hle.trans he)⟩

private theorem reportDirectEpsilon_sound (g : PrivacyGuarantee) (direction : UInt8)
    (d : Rat) (hd : 0 ≤ d) (hd1 : d ≤ 1) (p q : Law A) (hg : g.Holds p q) :
    ReportDirectionHolds direction ((ApproxDP.mk (reportDirectEpsilon g direction d) d).Holds p q)
      ((ApproxDP.mk (reportDirectEpsilon g direction d) d).Holds q p) := by
  have both : (ApproxDP.mk (reportDirectEpsilon g 0 d) d).Holds p q ∧
      (ApproxDP.mk (reportDirectEpsilon g 0 d) d).Holds q p := by
    cases hf : g.forward.epsilonAtProbabilityDirect d with
    | none =>
      simpa [reportDirectEpsilon,hf] using And.intro (approxInf_sound d hd hd1 p q) (approxInf_sound d hd hd1 q p)
    | some f =>
      cases hr : g.reverse.epsilonAtProbabilityDirect d with
      | none =>
        simpa [reportDirectEpsilon,hf,hr] using And.intro (approxInf_sound d hd hd1 p q) (approxInf_sound d hd hd1 q p)
      | some r =>
        have h₁ := g.forward.epsilonAtProbabilityDirect_sound d p q hg.1 hd1 f hf
        have h₂ := g.reverse.epsilonAtProbabilityDirect_sound d q p hg.2 hd1 r hr
        have hn := Model.isNaN_maximum_eq_false_of_isNaN_eq_false f r h₁.1 h₂.1
        have hm := Model.toEReal_maximum_eq_max f r h₁.1 h₂.1
        simpa [reportDirectEpsilon,hf,hr] using And.intro
          (approxEpsilon_weaken d f (Model.maximum f r) p q h₁ hn (by rw [hm]; exact le_max_left _ _))
          (approxEpsilon_weaken d r (Model.maximum f r) q p h₂ hn (by rw [hm]; exact le_max_right _ _))
  constructor
  · rintro (h | h)
    · subst direction
      exact both.1
    · subst direction
      exact directEpsilon_sound g.forward d hd hd1 p q hg.1
  · rintro (h | h)
    · subst direction
      exact both.2
    · subst direction
      exact directEpsilon_sound g.reverse d hd hd1 q p hg.2

theorem reportEpsilonProbabilityBatch_sound (g : PrivacyGuarantee) (direction : UInt8)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : reportEpsilonProbabilityBatch g direction xs = some ys) (i : Fin xs.size)
    (d : Rat) (hd : Model.toRat? xs[i.val] = some d) :
    ReportDirectionHolds direction ((ApproxDP.mk ys[i.val] d).Holds p q)
      ((ApproxDP.mk ys[i.val] d).Holds q p) := by
  cases hs : (Vector.mk xs rfl).mapM decodeProbability with
  | none => simp [reportEpsilonProbabilityBatch,hs] at hy
  | some ds =>
    have hpoint := vectorMapM_point decodeProbability (Vector.mk xs rfl) ds hs i
    have hv : (0 ≤ d ∧ d ≤ 1) ∧ d = ds[i.val] := by
      simpa [decodeProbability,hd,not_or] using hpoint
    let logs := ds.map probabilityLogBudget
    cases hz : reportEpsilonBatch g direction (ds.toArray.map probabilityLogBudget) with
    | none => simp [reportEpsilonProbabilityBatch,hs,hz] at hy
    | some zs =>
      have he : (Vector.ofFn fun j : Fin xs.size =>
          tighterBound (zs[j.val]'(by simp))
            (reportDirectEpsilon g direction ds[j.val])) = ys := by
        simpa [reportEpsilonProbabilityBatch,hs,hz] using hy
      rw [← he,Vector.getElem_ofFn,← hv.2]
      let j : Fin logs.toArray.size := ⟨i.val,by simp [logs]⟩
      have hlog : logs.toArray[j.val] = probabilityLogBudget d := by
        simp [logs,j,hv.2]
      have hvalid := reportEpsilonBatch_valid g direction logs.toArray zs hz j
      have hreport := reportEpsilonBatch_sound g direction p q hg hp hq logs.toArray zs hz j
      have hdirect := reportDirectEpsilon_sound g direction d hv.1.1 hv.1.2 p q hg
      constructor
      · intro dir
        have h₁ := epsilonLogToProbability_sound d hv.1.1 hv.1.2 _ _ p q hlog hvalid (hreport.1 dir)
        have h₂ := hdirect.1 dir
        unfold tighterBound
        split <;> assumption
      · intro dir
        have h₁ := epsilonLogToProbability_sound d hv.1.1 hv.1.2 _ _ q p hlog hvalid (hreport.2 dir)
        have h₂ := hdirect.2 dir
        unfold tighterBound
        split <;> assumption

theorem ffiGuaranteeEpsilonProbabilityBatch_sound (v deltas out : Value) (direction : UInt8)
    (g : PrivacyGuarantee) (hv : v.as .guarantee = some g)
    (xs : FloatArray) (hx : deltas.as .f64Array = some xs)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (h : ffiGuaranteeEpsilonProbabilityBatch v deltas direction = some out) :
    ∃ ys : Vector Numerics.Binary64 (xs.data.map Numerics.ofFloat).size,
      out = .mk .f64Array ⟨ys.toArray.map Numerics.toFloat⟩ ∧
      ∀ (i : Fin (xs.data.map Numerics.ofFloat).size) (d : Rat),
        Model.toRat? (xs.data.map Numerics.ofFloat)[i.val] = some d →
        ReportDirectionHolds direction ((ApproxDP.mk (Numerics.ofFloat (Numerics.toFloat ys[i.val])) d).Holds p q)
          ((ApproxDP.mk (Numerics.ofFloat (Numerics.toFloat ys[i.val])) d).Holds q p) := by
  obtain ⟨ys,hy,ho⟩ := ffiReportBatch_result reportEpsilonProbabilityBatch v deltas out direction g hv xs hx h
  exact ⟨ys,ho,fun i d hd =>
    ReportDirectionHolds.interchange direction (fun x => (ApproxDP.mk x d).Holds p q)
      (fun x => (ApproxDP.mk x d).Holds q p) ys[i.val] (fun h' => h'.1) (fun h' => h'.1)
      (reportEpsilonProbabilityBatch_sound g direction p q hg hp hq (xs.data.map Numerics.ofFloat) ys hy i d hd)⟩

end OpenDP.Dynamic
