module

public import OpenDP.Dynamic.MomentTable
public import OpenDP.Dynamic.FitMeasurement
public import OpenDP.Transformations.MomentTableMap
public import OpenDP.Measurements.MomentFormula
public import OpenDP.Measurements.MomentModelFit
public import OpenDP.Measurements.MomentEstimators
public import OpenDP.Measurements.DesignRows
public import Lean.Data.Json
public import Lean.Data.Json.Printer

@[expose] public section

set_option warningAsError true

namespace OpenDP

/-- Appending a field keeps the indicator fields of a row map. -/
def MomentIndicators.append {s : MomentInputSchema} {src f : MomentFieldDomain}
    {m : MomentBatchRowMap s src f} (ind : MomentIndicators m)
    (field : L2FloatRowDomain) (eval : Array FloatArray → FloatArray)
    (valid : ∀ x, Domain.member field (eval x)) :
    MomentIndicators (m.append field eval valid) :=
  let old (i : Fin f.fields.size) : Fin (⟨f.fields.push field⟩ : MomentFieldDomain).fields.size :=
    ⟨i.val, by simp⟩
  ⟨ind.fields.map old, fun x hx i hi => by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have hrow : (m.append field eval valid).row x = (m.row x).push (eval (m.row x)) :=
      MomentBatchRowMap.appendWith_row _ _ _ _ _ _ x hx
    have hs : (m.row x).size = f.fields.size := (m.valid x hx).1
    rw [hrow]
    have hw : (⟨f.fields.push field⟩ : MomentFieldDomain).fields[(old j).val]'(old j).isLt =
        f.fields[j.val]'j.isLt := by
      simp [old, Array.getElem_push_lt]
    have hf : momentField ((m.row x).push (eval (m.row x))) (old j).val = momentField (m.row x) j.val := by
      unfold momentField
      rw [Array.getElem?_push_lt (by simp only [old]; omega)]
      simp [old, Array.getElem?_eq_getElem (show j.val < (m.row x).size by omega)]
    unfold momentIndicatorField
    rw [hw, hf]
    exact ind.sound x hx j hj⟩

/-- A flat coordinate of a field domain as (field, index). -/
def momentFlatRef? (d : MomentFieldDomain) (c : Nat) : Option LinearFieldRef := Id.run do
  let mut base := 0
  for h : i in [0:d.fields.size] do
    let w := d.fields[i].width
    if c < base + w then return some (i, c - base)
    base := base + w
  return none

/-- A clipped field of the row map: products of flat coordinates, less an
    optional coordinate (a response clip subtracts the offset), centered,
    scaled and pulled into the L2 ball of the clip's radius. -/
structure MomentClipField where
  terms : List (List Nat)
  minus : Option Nat := none
  clip : DesignClip
  deriving DecidableEq

/-- The clipped field at a row: `clip((Π x - o - center) / scale)`. -/
def momentClipRow (refs : List (List LinearFieldRef)) (minus : Option LinearFieldRef) (c : DesignClip)
    (row : Array FloatArray) : FloatArray :=
  let ts := refs.toArray
  let at_ (r : LinearFieldRef) := momentRowRat (momentField row r.1) r.2
  let o := (minus.map at_).getD 0
  let u (i : Fin refs.length) := ((ts[i.val]!.map at_).prod - o - c.center[i.val]!) / c.scale[i.val]!
  designRoundRows (designRadial c.radius u)

theorem momentClipRow_member (refs : List (List LinearFieldRef)) (minus : Option LinearFieldRef)
    (c : DesignClip) (row : Array FloatArray) (hr : 0 ≤ c.radius) :
    Domain.member (c.field refs.length) (momentClipRow refs minus c row) :=
  designRoundRows_member c _ hr (designRadial_bound _ _)

/-- Append a clipped field (flat coordinates of the target). -/
def MomentBatchRowMap.appendClip? {s : MomentInputSchema} {src f : MomentFieldDomain}
    (m : MomentBatchRowMap s src f) (ind : MomentIndicators m) (k : MomentClipField) :
    Option ((g : MomentFieldDomain) × (m' : MomentBatchRowMap s src g) × MomentIndicators m') := do
  let refs ← k.terms.mapM (·.mapM (momentFlatRef? f))
  let minus ← k.minus.mapM (momentFlatRef? f)
  let c := k.clip
  if h : c.validWidth refs.length then
    have hr : 0 ≤ c.radius := by
      simp [DesignClip.validWidth] at h
      exact le_of_lt h.1.1.1.1.1
    let eval := momentClipRow refs minus c
    let valid := fun x => momentClipRow_member refs minus c x hr
    return ⟨_, m.append (c.field refs.length) eval valid, ind.append _ eval valid⟩
  else none

/-- The `degree + 1` B-spline functions nonzero at `x` on the knot vector
    `t`, with `x` in span `s` (`t[s] ≤ x`), by the Cox–de Boor recurrence
    (Piegl and Tiller, algorithm A2.2), in binary64. -/
def momentSplineLocal (t : Array Float) (p s : Nat) (x : Float) : Array Float := Id.run do
  let mut n : Array Float := #[1]
  let mut left : Array Float := Array.replicate (p+1) 0
  let mut right : Array Float := Array.replicate (p+1) 0
  for j in [1:p+1] do
    left := left.set! j (x - t[s+1-j]!)
    right := right.set! j (t[s+j]! - x)
    let mut saved : Float := 0
    let mut next : Array Float := #[]
    for r in [0:j] do
      let d := right[r+1]! + left[j-r]!
      let temp := if d == 0 then 0 else n[r]! / d
      next := next.push (saved + right[r+1]! * temp)
      saved := left[j-r]! * temp
    n := next.push saved
  return n

/-- All `width` functions of a spline basis at `x`, clamped to `[lo, hi]`
    (the last span is closed, so `x = hi` reads the last function as 1). -/
def momentSplineValues (b : MomentSpline) (lo hi : Rat) (x : Float) : Array Float :=
  let p := b.degree
  let k := b.interior
  let inner : List Rat := if b.knots.isEmpty then
      (List.range k).map fun i => lo + (hi - lo) * ((i + 1 : Nat) : Rat) / ((k + 1 : Nat) : Rat)
    else b.knots
  let t := (List.replicate (p+1) lo ++ inner ++ List.replicate (p+1) hi).toArray.map momentDecodeRat
  let flo := momentDecodeRat lo
  let fhi := momentDecodeRat hi
  -- a NaN reads the boundary's low end
  let x := if x.isNaN then flo else max flo (min fhi x)
  let n := b.width
  -- the span: the last s ≤ n - 1 with t[s] ≤ x
  let s := ((List.range n).filter fun s => p ≤ s && t[s]! ≤ x).getLast?.getD p
  let local_ := momentSplineLocal t p s x
  (Array.range n).map fun i => if s ≤ i + p && i ≤ s then local_[i + p - s]! else 0

/-- A spline field at a row: the basis at the column's coordinate, pulled into
    the unit L2 ball (a basis row is nonnegative and sums to 1, so its norm is
    at most 1 and the pull changes nothing up to rounding; the bound is proved
    by the pull, on the exact values of the binary64 basis). -/
def momentSplineRow (b : MomentSpline) (lo hi : Rat) (ref : LinearFieldRef) (row : Array FloatArray) :
    FloatArray :=
  let v := momentSplineValues b lo hi (momentRowCoordinate (momentField row ref.1) ref.2)
  designRoundRows (designRadial 1 fun i : Fin b.width => (decodeFloat v[i.val]!).getD 0)

theorem momentSplineRow_member (b : MomentSpline) (lo hi : Rat) (ref : LinearFieldRef) (row : Array FloatArray) :
    Domain.member ((⟨1,#[],#[]⟩ : DesignClip).field b.width) (momentSplineRow b lo hi ref row) :=
  designRoundRows_member ⟨1,#[],#[]⟩ _ (by norm_num) (designRadial_bound _ _)

/-- Append a spline field. Without explicit boundary knots, the boundary is
    the column's public bound `[-r, r]` (its field's radius). -/
def MomentBatchRowMap.appendSpline? {s : MomentInputSchema} {src f : MomentFieldDomain}
    (m : MomentBatchRowMap s src f) (ind : MomentIndicators m) (b : MomentSpline) :
    Option ((g : MomentFieldDomain) × (m' : MomentBatchRowMap s src g) × MomentIndicators m') := do
  let ref ← momentFlatRef? f b.column
  let r := ((f.fields[ref.1]?).map (·.radius)).getD 0
  let (lo,hi) := b.boundary.getD (-r,r)
  if hi ≤ lo || b.knots.any (fun k => k ≤ lo || hi ≤ k) then none
  let eval := momentSplineRow b lo hi ref
  let valid := momentSplineRow_member b lo hi ref
  return ⟨_, m.append _ eval valid, ind.append _ eval valid⟩

/-- A field the specification appends to the row map. -/
inductive MomentAppendField
  | clip (k : MomentClipField)
  | spline (b : MomentSpline)
  deriving DecidableEq

def MomentBatchRowMap.appendField? {s : MomentInputSchema} {src f : MomentFieldDomain}
    (m : MomentBatchRowMap s src f) (ind : MomentIndicators m) :
    MomentAppendField → Option ((g : MomentFieldDomain) × (m' : MomentBatchRowMap s src g) × MomentIndicators m')
  | .clip k => m.appendClip? ind k
  | .spline b => m.appendSpline? ind b

end OpenDP

namespace OpenDP.Dynamic

open Lean

/-! # Native surface of the model

MOMENT_MODEL_DESIGN.md, "Host surface". A host sends the table space and one
JSON specification (column names, factors, and named equations with their
formulas and options) and receives JSON. Parsing, planning, compiling and
fitting happen here; hosts keep only packing and display.

* `odp_lean_compile_model`: specification → the checked plan, a transformation
  from the table to the released vector.
* `odp_lean_make_model_measurement`: a compiled plan and a scale → one
  Gaussian measurement returning the draw (`ffiMakeModelMeasurement_privacy`).
* `odp_lean_fit_release`: the draw, its scale and a model → states. The model
  may differ from the compiled one (a refit or projection of the same draw):
  each equation reads what it needs, and fails alone when a statistic it needs
  is not in the release.
* `odp_lean_read_release`: the draw and a product of columns → its value and
  noise variance.
* `odp_lean_predict`: an equation's state and public rows → predictions, with
  lags read from earlier public rows of the same series.

The specification:

```
{"fields": ["x", "y", ...],            numeric coordinates of the table, in order
 "keys": ["id", ...],                  key columns, in order
 "factors": [{"column": "g", "levels": ["A","B"], "reference": 0, "other": 1}],
 "equations": [{"name": "e", "formula": "y ~ x + factor(g)",
                "weight": "w", "penalty": {"lasso": 0.1}, "series": [["id"], "t"],
                "rows": false, "residual_lag": false, "response_gram": false,
                "standardize": false, "priority": 1, "levels": ["g"],
                "estimator": "linear" | "scaler" | {"pca": k}, "variances": false,
                "clip": {"radius": r, "center": [c...], "scale": [s...]}}]}
```

A factor's indicators are appended after the table's coordinates in the order
of `factors`; `factor(g)` in a formula names its non-reference indicators.
Numbers in a penalty or priority are read exactly as decimals.

A clip appends one field to the row map: the equation's fixed terms at the
row, centered, scaled and pulled into the L2 ball of the radius
(`designTermsRow`). The equation then reads that field instead of its terms
(a lagged term reads the field at its lag), so its coefficients are on the
clipped design `z = clip((x - center) / scale)`, and predictions clip too.
Center defaults to zeros and scale to ones. -/

/-- A JSON number, exactly. -/
def momentJsonRat? (j : Json) : Except String Rat := do
  let n ← j.getNum?
  return (n.mantissa : Rat) / (10 ^ n.exponent : Nat)

def momentJsonOpt? {α : Type} (j : Json) (k : String) (f : Json → Except String α) : Except String (Option α) :=
  match j.getObjVal? k with
  | .ok .null => .ok none
  | .ok v => some <$> f v
  | .error _ => .ok none

/-- A JSON array; a bare value is an array of one (R writes a vector of
    length one as a scalar). -/
def momentJsonList? (j : Json) : Except String (Array Json) :=
  match j with
  | .arr a => .ok a
  | .null => .error "expected an array"
  | .obj _ => .error "expected an array"
  | v => .ok #[v]

/-- An object whose keys are all in `allowed`; otherwise name the first
    unknown key as an unknown `what`. -/
def momentJsonOnly? (j : Json) (what : String) (allowed : List String) : Except String Unit := do
  let kvs ← j.getObj?
  match (kvs.toList.map (·.1)).find? (fun k => !allowed.contains k) with
  | some k => throw s!"unknown {what} '{k}'"
  | none => pure ()

def momentJsonStrings? (j : Json) : Except String (List String) := do
  (← momentJsonList? j).toList.mapM (·.getStr?)

def momentJsonPenalty? (j : Json) : Except String MomentPenalty := do
  match j with
  | .null => return .none
  | .str "none" => return .none
  | _ =>
  if let some a ← momentJsonOpt? j "ridge" momentJsonRat? then return .ridge a
  if let some a ← momentJsonOpt? j "lasso" momentJsonRat? then return .lasso a
  if let some v ← momentJsonOpt? j "elastic_net" pure then
    let #[a,r] ← v.getArr? | throw "elastic_net expects [alpha, l1_ratio]"
    return .elasticNet (← momentJsonRat? a) (← momentJsonRat? r)
  if let some v ← momentJsonOpt? j "adaptive" pure then
    let #[a,fs] ← v.getArr? | throw "adaptive expects [alpha, [factors]]"
    return .adaptive (← momentJsonRat? a) (← (← momentJsonList? fs).toList.mapM momentJsonRat?)
  if let some v ← momentJsonOpt? j "matrix" pure then
    return .matrix (← (← momentJsonList? v).toList.mapM fun row => do (← momentJsonList? row).toList.mapM momentJsonRat?)
  throw "unknown penalty"

/-- `{"mean": m, "sd": s, "sigma": σ}`: m and s one per coefficient or one for all. -/
def momentJsonPrior? (j : Json) : Except String MomentPenalty := do
  momentJsonOnly? j "prior key" ["mean","sd","sigma"]
  let mean ← match j.getObjVal? "mean" with
    | .ok v => (← momentJsonList? v).toList.mapM momentJsonRat?
    | .error _ => pure [0]
  let sd ← match j.getObjVal? "sd" with
    | .ok v => (← momentJsonList? v).toList.mapM momentJsonRat?
    | .error _ => throw "a prior needs sd"
  if sd.any (· ≤ 0) then throw "a prior's sd is positive"
  let sigma ← momentJsonOpt? j "sigma" momentJsonRat?
  if let some σ := sigma then if σ ≤ 0 then throw "a prior's sigma is positive"
  return .prior mean sd sigma

/-- How an equation is estimated. Least squares (with blocks, instruments and
    penalties as its fields say) unless it names another estimator. The
    vector estimators (scaler, PCA, covariance, graphical lasso, factor
    analysis) read the terms; the class estimators read the terms within
    each level of a factor; the estimators of several outputs read the
    terms and the responses. -/
inductive MomentEstimator
  | linear
  | scaler
  | pca (k : Nat)
  | covariance (shrinkage : Rat)
  | graphicalLasso (alpha : Rat)
  | factorAnalysis (k : Nat)
  | lda (factor : String)
  | qda (factor : String)
  | naiveBayes (factor : String)
  | centroid (factor : String)
  | cca (k : Nat)
  | pls (k : Nat)
  | reducedRank (r : Nat)
  | multiTask (alpha ratio : Rat)

/-- The factor of a class estimator. -/
def MomentEstimator.factor? : MomentEstimator → Option String
  | .lda g | .qda g | .naiveBayes g | .centroid g => some g
  | _ => none

/-- Estimators with responses: least squares and those of several outputs. -/
def MomentEstimator.regression : MomentEstimator → Bool
  | .linear | .cca _ | .pls _ | .reducedRank _ | .multiTask _ _ => true
  | _ => false

def momentJsonEstimator? (j : Json) : Except String MomentEstimator := do
  match j with
  | .str "linear" => return .linear
  | .str "scaler" => return .scaler
  | _ =>
    let nat (k : String) := momentJsonOpt? j k (·.getNat?)
    let str (k : String) := momentJsonOpt? j k (·.getStr?)
    if let some k ← nat "pca" then return .pca k
    if let some s ← momentJsonOpt? j "covariance" momentJsonRat? then
      if s < 0 || s > 1 then throw "a covariance shrinkage is between 0 and 1"
      return .covariance s
    if let some a ← momentJsonOpt? j "graphical_lasso" momentJsonRat? then
      if a ≤ 0 then throw "the graphical lasso needs a positive alpha"
      return .graphicalLasso a
    if let some k ← nat "factor_analysis" then return .factorAnalysis k
    if let some g ← str "lda" then return .lda g
    if let some g ← str "qda" then return .qda g
    if let some g ← str "naive_bayes" then return .naiveBayes g
    if let some g ← str "centroid" then return .centroid g
    if let some k ← nat "cca" then return .cca k
    if let some k ← nat "pls" then return .pls k
    if let some r ← nat "reduced_rank" then return .reducedRank r
    if let some v ← momentJsonOpt? j "multitask" pure then
      let #[a,r] ← v.getArr? | throw "multitask expects [alpha, l1_ratio]"
      let a ← momentJsonRat? a
      let r ← momentJsonRat? r
      if a < 0 || r < 0 || r > 1 then throw "multitask needs alpha ≥ 0 and an l1 ratio between 0 and 1"
      return .multiTask a r
    throw "unknown estimator"

structure MomentEquationSpec where
  name : String
  equation : MomentEquation
  /-- Labels of the fixed terms when they differ from the equation's terms (a clip). -/
  labels : List String := []
  /-- A clipped design: the clip and the raw terms it replaced. The state is
      reported in the raw terms' units and predictions read the raw terms. -/
  clip : Option (DesignClip × List MomentModelTerm) := none
  /-- A clipped response: the clip, the raw responses and the raw offset it
      replaced. The state is reported in the raw responses' units, and
      predictions add the raw offset. -/
  responseClip : Option (DesignClip × List Nat × Option Nat) := none
  estimator : MomentEstimator := .linear
  variances : Bool := false
  /-- Classical standard errors: the sampling covariance σ²(X′X)⁻¹ plus the
      noise covariance (`standard_errors`; reads the response Gram). -/
  standardErrors : Bool := false
  /-- `sigma ~ g`: the level names of the factor, in the order of the
      equation's `sigmaBy` then the reference level. -/
  sigmaLevels : List String := []

structure MomentModelSpec where
  schema : MomentFormulaSchema
  factors : List FitFactor
  /-- Fields appended to the row map, in order: per equation, its new spline
      bases, its design clip, its response clip. -/
  clips : List MomentAppendField := []
  equations : List MomentEquationSpec

def MomentModelSpec.model (s : MomentModelSpec) : MomentModel :=
  ⟨s.equations.map fun q => (q.name,q.equation)⟩

/-- The plan's statistics in a canonical order, so the physical layout of a
    draw does not depend on the order of the equations. -/
def MomentModelSpec.logical (s : MomentModelSpec) : Array MomentStatRequest :=
  (s.model.requests.map (fun r => (toString (repr r),r)) |>.mergeSort (fun a b => a.1 ≤ b.1) |>.map (·.2)).toArray

def momentJsonBool (j : Json) (k : String) : Bool :=
  match j.getObjValAs? Bool k with
  | .ok b => b
  | .error _ => false

def momentJsonOptions? (j : Json) : Except String MomentFormulaOptions := do
  if let some g ← momentJsonOpt? j "priority" momentJsonRat? then
    if g ≤ 0 then throw "a priority is a positive gain"
  let series ← momentJsonOpt? j "series" fun v => do
    let #[ks,t] ← v.getArr? | throw "series expects [[keys], time]"
    return (← momentJsonStrings? ks, ← t.getStr?)
  return { weight := ← momentJsonOpt? j "weight" (·.getStr?)
           penalty := ← (do
             let penalty ← momentJsonOpt? j "penalty" momentJsonPenalty?
             let prior ← momentJsonOpt? j "prior" momentJsonPrior?
             match penalty, prior with
             | some _, some _ => throw "give a penalty or a prior, not both"
             | some p, none => pure p
             | none, some p => pure p
             | none, none => pure .none)
           series, rows := momentJsonBool j "rows", residualLag := momentJsonBool j "residual_lag"
           responseGram := momentJsonBool j "response_gram", standardize := momentJsonBool j "standardize"
           priority := ← momentJsonOpt? j "priority" momentJsonRat?
           levels := (← momentJsonOpt? j "levels" momentJsonStrings?).getD [] }

/-- The coefficient names of an equation, in the state's order. -/
def momentTermNameOf (σ : MomentFormulaSchema) (t : MomentModelTerm) : String :=
  if t.isEmpty then "1" else
  -- a repeated factor is a power: [x, x, z] is `x^2:z`
  let distinct := t.foldl (fun acc f => if acc.contains f then acc else acc ++ [f]) []
  ":".intercalate (distinct.map fun f =>
    let base := match σ.fields[f.field]? with
      | some n => n
      | none => (σ.labels.lookup f.field).getD s!"#{f.field}"
    let name := if f.offset == 0 then base else s!"lag({base}, {f.offset})"
    let k := t.count f
    if k == 1 then name else s!"{name}^{k}")

/-- A penalty on coefficients in the raw terms' units, as a penalty on the
    clipped design's coefficients γ (β_j = γ_j / s_j for the first `p` of `k`
    coefficients): ridge α‖β‖² is diag(α/s²); a matrix M is S⁻¹MS⁻¹; the l1
    weight of coefficient j is divided by s_j. The elastic net's l2 part
    stays on the clipped design. -/
def momentClipPenalty (scale : Array Rat) (k : Nat) : MomentPenalty → MomentPenalty
  | .ridge a => .matrix ((List.range k).map fun i => (List.range k).map fun j =>
      if i != j then 0 else a / (scale[i]?.getD 1)^2)
  | .matrix m => .matrix (m.zipIdx.map fun (row,i) => row.zipIdx.map fun (v,j) =>
      v / ((scale[i]?.getD 1) * (scale[j]?.getD 1)))
  | .lasso a => .adaptive a ((List.range k).map fun j => 1 / (scale[j]?.getD 1))
  | .adaptive a fs => .adaptive a (fs.zipIdx.map fun (f,j) => f / (scale[j]?.getD 1))
  -- γ_j = s_j β_j: the prior on γ_j has mean s_j m_j and sd s_j sd_j
  | .prior m sd σ =>
    let spread (xs : List Rat) := if xs.length == 1 then List.replicate k xs[0]! else xs
    .prior ((spread m).zipIdx.map fun (v,j) => v * (scale[j]?.getD 1))
      ((spread sd).zipIdx.map fun (v,j) => v * (scale[j]?.getD 1)) σ
  | p => p

/-- A clipped state in the raw terms' units: β_j = γ_j / s_j on the clipped
    terms and the intercept less Σ β_j c_j; as a linear map of the state
    vector (intercepts, then each response's coefficients), for covariances. -/
def momentClipJacobian (c : DesignClip) (r k : Nat) : Array (Array Float) :=
  let n := r + r * k
  let s (j : Nat) : Rat := c.scale[j]?.getD 1
  let m (j : Nat) : Rat := c.center[j]?.getD 0
  (Array.range n).map fun i => (Array.range n).map fun l =>
    let v : Rat :=
      if i < r then
        if l == i then 1
        else if r ≤ l && (l - r) / k == i && (l - r) % k < c.scale.size then -(m ((l - r) % k)) / s ((l - r) % k)
        else 0
      else if l == i then (if (i - r) % k < c.scale.size then 1 / s ((i - r) % k) else 1) else 0
    momentDecodeRat v

def momentClipState (c : DesignClip) (st : LinearFitState) : LinearFitState :=
  let r := st.intercept.size
  let k := (st.coefficients[0]?.map (·.size)).getD 0
  let v := matVec (momentClipJacobian c r k) (st.intercept ++ st.coefficients.flatten)
  { st with intercept := v.extract 0 r, coefficients := (Array.range r).map fun i => v.extract (r + i*k) (r + (i+1)*k) }

/-- A penalty on the raw response's coefficients as a penalty on the clipped
    response's, for a response scale `s` (the state is β = s·γ): the least
    squares term scales by s², so l1 weights divide by s and quadratic
    penalties are unchanged. -/
def momentResponsePenalty (s : Rat) : MomentPenalty → MomentPenalty
  | .lasso a => .lasso (a / s)
  | .adaptive a fs => .adaptive (a / s) fs
  | .elasticNet a ρ =>
    let l1 := a * ρ / s
    let l2 := a * (1 - ρ)
    if l1 + l2 == 0 then .elasticNet 0 ρ else .elasticNet (l1 + l2) (l1 / (l1 + l2))
  -- β = s·γ: the prior on γ is the prior on β divided by s, and so is σ
  | .prior m sd σ => .prior (m.map (· / s)) (sd.map (· / s)) (σ.map (· / s))
  | p => p

/-- A clipped response's state in the raw responses' units: response i's
    intercept is c_i + s_i·a_i and its coefficients are s_i·b. -/
def momentResponseState (c : DesignClip) (st : LinearFitState) : LinearFitState :=
  let s (i : Nat) : Float := momentDecodeRat (c.scale[i]?.getD 1)
  let m (i : Nat) : Float := momentDecodeRat (c.center[i]?.getD 0)
  { st with intercept := st.intercept.mapIdx fun i a => m i + s i * a
            coefficients := st.coefficients.mapIdx fun i row => row.map (s i * ·) }

/-- The per-coordinate scales of a state vector (intercepts, then each
    response's `k` coefficients) under a response clip. -/
def momentResponseScales (c : DesignClip) (r k : Nat) : Array Float :=
  let s (i : Nat) : Float := momentDecodeRat (c.scale[i]?.getD 1)
  (Array.range r).map s ++ (Array.range (r * k)).map fun l => s (l / k)

/-- The keys of an equation: its name and formula, then its options. -/
def momentEquationKeys : List String :=
  ["name","formula","weight","penalty","series","rows","residual_lag","response_gram","standardize",
   "priority","levels","estimator","variances","clip","response_clip","standard_errors","prior","sigma"]

/-- Parse a specification for a table with `width` coordinates. -/
def momentModelSpec? (width : Nat) (text : String) : Except String MomentModelSpec := do
  let j ← Json.parse text
  momentJsonOnly? j "model key" ["fields","keys","factors","equations"]
  let fields ← momentJsonStrings? (← j.getObjVal? "fields")
  if fields.length != width then throw s!"expected {width} field names, got {fields.length}"
  let keys := (← momentJsonOpt? j "keys" momentJsonStrings?).getD []
  let raw := (← momentJsonOpt? j "factors" fun v => do return (← v.getArr?).toList).getD []
  let (factors,named,full,labels,base) ← raw.foldlM (init := ([],[],[],[],width))
      fun (fs,named,full,labels,base) f => do
    momentJsonOnly? f "factor key" ["column","levels","reference","other"]
    let name ← (← f.getObjVal? "column").getStr?
    let column ← match fields.idxOf? name with
      | some c => pure c
      | none => throw s!"unknown factor column '{name}'"
    let levels ← momentJsonStrings? (← f.getObjVal? "levels")
    let reference := (← momentJsonOpt? f "reference" (·.getNat?)).getD 0
    let other := (← momentJsonOpt? f "other" (·.getNat?)).getD reference
    let coords := ((List.range levels.length).filter (· != reference)).map (base + ·)
    let all := (List.range levels.length).map (base + ·)
    let ls := levels.zipIdx.map fun (l,i) => (base + i,s!"factor({name})[{l}]")
    return (fs ++ [⟨column,name,levels,reference,other⟩],named ++ [(name,coords)],full ++ [(name,all)],
      labels ++ ls,base + levels.length)
  let schema : MomentFormulaSchema := ⟨fields,keys,named,full,labels,[]⟩
  let rats (v : Json) : Except String (Array Rat) := do (← momentJsonList? v).mapM momentJsonRat?
  let (clips,equations,_,schema) ← (← (← j.getObjVal? "equations").getArr?).toList.foldlM
      (init := (([] : List MomentAppendField),([] : List MomentEquationSpec),base,schema))
      fun (clips,qs,base,schema) q => do
    momentJsonOnly? q "equation option" momentEquationKeys
    let name ← (← q.getObjVal? "name").getStr?
    let formula ← (← q.getObjVal? "formula").getStr?
    let o ← momentJsonOptions? q
    -- each new spline basis appends one field; equal bases share it
    let (clips,schema,base) := (← momentFormulaSplines? schema formula).foldl (init := (clips,schema,base))
      fun (clips,schema,base) (kind,b) =>
        if (schema.splines.lookup b).isSome then (clips,schema,base) else
        let x := (schema.fields[b.column]?).getD s!"#{b.column}"
        -- a second distinct basis named the same way is `bs(x)#2`
        let used (p : String) := schema.labels.any fun (_,l) => l.startsWith s!"{p}["
        let plain := s!"{kind}({x})"
        let name := if !used plain then plain else
          ((List.range 98).map (fun i => s!"{plain}#{i+2}")).find? (!used ·) |>.getD s!"{plain}#{base}"
        let labels := (List.range (b.width - 1)).map fun j => (base + 1 + j,s!"{name}[{j+1}]")
        let splines := schema.splines ++ [(b,base)]
        let labels := schema.labels ++ labels
        (clips ++ [.spline b],{schema with splines, labels},base + b.width)
    let equation ← parseMomentEquation? schema o formula
    let estimator := (← momentJsonOpt? q "estimator" momentJsonEstimator?).getD .linear
    -- the scaler, naive Bayes and the centroids read squares and sums only
    let diagonal := match estimator with | .scaler | .naiveBayes _ | .centroid _ => true | _ => false
    -- (the vector and class estimators name a placeholder response; a
    -- regression cannot regress a response on itself)
    if estimator.regression &&
        equation.terms.any (fun t => equation.responses.any fun y => t == [⟨y,0⟩]) then
      throw "a response cannot also be a term of its own equation"
    let standardErrors := momentJsonBool q "standard_errors"
    if standardErrors && !(match estimator with | .linear => true | _ => false) then
      throw "standard errors are for least squares"
    let variances := momentJsonBool q "variances" || standardErrors
    -- the estimators of several outputs read the products of the responses
    -- (a prior without its sigma estimates it from the residual sum of squares)
    let priorSigma := match equation.penalty with | .prior _ _ none => true | _ => false
    let responseGram := equation.responseGram || standardErrors || priorSigma ||
      (estimator.regression && !(match estimator with | .linear => true | _ => false))
    -- a class estimator reads the Gram within each level of its factor
    let levels ← match estimator.factor? with
      | none => pure equation.levels
      | some g => match schema.factors.lookup g with
        | some cs => pure (equation.levels ++ [cs])
        | none => throw s!"unknown factor '{g}' of the estimator"
    let equation := {equation with diagonal, responseGram, levels}
    -- sigma ~ g: one residual variance per level (reads the Gram within each level)
    let (equation,sigmaLevels) ← match ← momentJsonOpt? q "sigma" (·.getStr?) with
      | none => pure (equation,([] : List String))
      | some g => do
        let some ff := factors.find? (·.name == g) | throw s!"unknown factor '{g}' of sigma"
        let cs := (schema.factors.lookup g).getD []
        if !(match estimator with | .linear => true | _ => false) then throw "sigma needs least squares"
        if !equation.blocks.isEmpty || equation.residualLag.isSome || equation.responses.length != 1 then
          throw "sigma weights pooled moments of one response; blocks and the lag-one residual read other statistics"
        let names := (ff.levels.zipIdx.filter (·.2 != ff.reference)).map (·.1) ++ [ff.levels[ff.reference]!]
        pure ({equation with sigmaBy := cs, responseGram := true},names)
    -- A design clip, then a response clip: each appends one field.
    let (clips,equation,labels,design,base) ← match ← momentJsonOpt? q "clip" pure with
      | none => pure (clips,equation,([] : List String),(none : Option (DesignClip × List MomentModelTerm)),base)
      | some c => do
        momentJsonOnly? c "clip key" ["radius","center","scale"]
        let p := equation.terms.length
        let radius ← momentJsonRat? (← c.getObjVal? "radius")
        let center := (← momentJsonOpt? c "center" rats).getD (Array.replicate p 0)
        let scale := (← momentJsonOpt? c "scale" rats).getD (Array.replicate p 1)
        let clip : DesignClip := ⟨radius,center,scale⟩
        if !clip.validWidth p then throw "a clip needs a positive radius and one center and positive scale per term"
        let terms ← equation.terms.mapM fun t => do
          match t.map (·.offset) |>.eraseDups with
          | [] | [_] => return t.map (·.field)
          | _ => throw "a clipped term reads one row (one lag)"
        let rewritten := equation.terms.zipIdx.map fun (t,j) =>
          ([⟨base + j,(t.head?.map (·.offset)).getD 0⟩] : MomentModelTerm)
        let labels := equation.terms.map (momentTermNameOf schema)
        let k := p + equation.endogenous.length
        let penalty := momentClipPenalty clip.scale k equation.penalty
        -- β′Sβ with β_j = γ_j / s_j is γ′(S⁻¹SS⁻¹)γ
        let smoothing := equation.smoothing.zipIdx.map fun (row,i) => row.zipIdx.map fun (v,j) =>
          v / ((scale[i]?.getD 1) * (scale[j]?.getD 1))
        pure (clips ++ [.clip {terms, clip}],{equation with terms := rewritten, penalty, smoothing},labels,
          some (clip,equation.terms),base + p)
    let (clips,equation,response,base) ← match ← momentJsonOpt? q "response_clip" pure with
      | none => pure (clips,equation,(none : Option (DesignClip × List Nat × Option Nat)),base)
      | some c => do
        if !(match estimator with | .linear => true | _ => false) then
          throw "a response clip needs least squares"
        momentJsonOnly? c "clip key" ["radius","center","scale"]
        let r := equation.responses.length
        let radius ← momentJsonRat? (← c.getObjVal? "radius")
        let center := (← momentJsonOpt? c "center" rats).getD (Array.replicate r 0)
        let scale := (← momentJsonOpt? c "scale" rats).getD (Array.replicate r 1)
        let clip : DesignClip := ⟨radius,center,scale⟩
        if !clip.validWidth r then
          throw "a response clip needs a positive radius and one center and positive scale per response"
        if !equation.intercept && center.any (· != 0) then
          throw "without an intercept, a response clip is centered at 0"
        let penalty := momentResponsePenalty (scale[0]?.getD 1) equation.penalty
        pure (clips ++ [.clip {terms := equation.responses.map ([·]), minus := equation.offset, clip}],
          {equation with responses := (List.range r).map (base + ·), offset := none, penalty},
          some (clip,equation.responses,equation.offset),base + r)
    let spec : MomentEquationSpec :=
      { name := name, equation := equation, estimator := estimator, variances := variances, standardErrors := standardErrors, labels := labels,
        clip := design, responseClip := response, sigmaLevels }
    return (clips,qs ++ [spec],base,schema)
  return ⟨schema,factors,clips,equations⟩

/-- The row map of a specification: the identity, then each factor's
    indicators, then the appended fields (spline bases and clips). -/
def momentModelRowMap? (d : MomentTableDomain) (factors : List FitFactor)
    (clips : List MomentAppendField) :
    Option ((f : MomentFieldDomain) × (m : MomentBatchRowMap d.schema d.row f) × MomentIndicators m) := do
  let r ← factors.foldlM (init := ⟨_,MomentBatchRowMap.identity d.schema d.row,MomentIndicators.empty _⟩)
    fun ⟨_,m,i⟩ ff => do
      if !ff.validSlot d.row then none
      let ⟨m',i'⟩ ← ff.appendIndicators? m i
      return ⟨_,m',i'⟩
  clips.foldlM (init := r) fun ⟨_,m,i⟩ k => m.appendField? i k

def momentTableWidth (d : MomentTableDomain) : Nat :=
  d.row.fields.foldl (fun n f => n + f.width) 0

def momentSpecText? (v : Value) : Option String := do
  String.fromUTF8? (← v.as .bytes)

/-- Text out: its UTF-8 bytes as a list of naturals (the ABI has no bytes
    result). -/
def momentTextValue (s : String) : Value := .mk .natList (s.toUTF8.toList.map (·.toNat))

/-- The allocation of a model's priorities: one public gain on the
    prioritized statistics of every equation that sets it (the compiler takes
    one gain); `none` without priorities, and an error for unequal ones. -/
def momentModelAllocation? (s : MomentModelSpec) : Except String (Option MomentTermAllocation) := do
  let logical := s.logical
  let set := s.equations.filterMap fun q => q.equation.priority.map (q.equation,·)
  match set.map (·.2) |>.eraseDups with
  | [] => return none
  | [g] =>
    let wanted := set.flatMap fun (e,_) => e.prioritized
    let ids := (List.range logical.size).filter fun i => wanted.contains logical[i]!
    return some (.priority ids g)
  | _ => throw "equations with priorities must share one gain"

/-- Compile a specification on a table: its row map and program. -/
def momentModelProgram? (d : MomentTableDomain) (s : MomentModelSpec) :
    Option (MomentTableProgram d s.logical) := do
  let ⟨_,m,i⟩ ← momentModelRowMap? d s.factors s.clips
  compileMomentTable? d m i s.logical (← (momentModelAllocation? s).toOption)

def momentModelTable? (space : PackedSpace) : Option MomentTableDomain := do
  let ⟨⟨.momentTable,.momentBounds⟩,d,_,_⟩ := space | none
  return d

def momentSpecOf? (d : MomentTableDomain) (spec : Value) : Option MomentModelSpec := do
  (momentModelSpec? (momentTableWidth d) (← momentSpecText? spec)).toOption

end OpenDP.Dynamic
