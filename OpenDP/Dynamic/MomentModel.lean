module

public import OpenDP.Dynamic.MomentTable
public import OpenDP.Dynamic.FitMeasurement
public import OpenDP.Transformations.MomentTableMap
public import OpenDP.Measurements.MomentFormula
public import OpenDP.Measurements.MomentModelFit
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

/-- Append the clipped design of `terms` (flat coordinates of the target). -/
def MomentBatchRowMap.appendClip? {s : MomentInputSchema} {src f : MomentFieldDomain}
    (m : MomentBatchRowMap s src f) (ind : MomentIndicators m) (terms : List (List Nat)) (c : DesignClip) :
    Option ((g : MomentFieldDomain) × (m' : MomentBatchRowMap s src g) × MomentIndicators m') := do
  let refs ← terms.mapM (·.mapM (momentFlatRef? f))
  if h : c.validWidth refs.length then
    have hr : 0 ≤ c.radius := by
      simp [DesignClip.validWidth] at h
      exact le_of_lt h.1.1.1.1.1
    let eval := designTermsRow refs c
    let valid := fun x => designTermsRow_member refs c x hr
    return ⟨_, m.append (c.field refs.length) eval valid, ind.append _ eval valid⟩
  else none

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

def momentJsonStrings? (j : Json) : Except String (List String) := do
  (← j.getArr?).toList.mapM (·.getStr?)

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
    return .adaptive (← momentJsonRat? a) (← (← fs.getArr?).toList.mapM momentJsonRat?)
  if let some v ← momentJsonOpt? j "matrix" pure then
    return .matrix (← (← v.getArr?).toList.mapM fun row => do (← row.getArr?).toList.mapM momentJsonRat?)
  throw "unknown penalty"

/-- How an equation is estimated. Least squares (with blocks, instruments and
    penalties as its fields say) unless it asks for the scaler or PCA. -/
inductive MomentEstimator
  | linear
  | scaler
  | pca (k : Nat)

def momentJsonEstimator? (j : Json) : Except String MomentEstimator := do
  match j with
  | .str "linear" => return .linear
  | .str "scaler" => return .scaler
  | _ => match ← momentJsonOpt? j "pca" (·.getNat?) with
    | some k => return .pca k
    | none => throw "unknown estimator"

structure MomentEquationSpec where
  name : String
  equation : MomentEquation
  /-- Labels of the fixed terms when they differ from the equation's terms (a clip). -/
  labels : List String := []
  /-- A clipped design: the clip and the raw terms it replaced. The state is
      reported in the raw terms' units and predictions read the raw terms. -/
  clip : Option (DesignClip × List MomentModelTerm) := none
  estimator : MomentEstimator := .linear
  variances : Bool := false

structure MomentModelSpec where
  schema : MomentFormulaSchema
  factors : List FitFactor
  /-- Clipped designs, in order: the flat coordinates of each term, and the clip. -/
  clips : List (List (List Nat) × DesignClip) := []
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
           penalty := (← momentJsonOpt? j "penalty" momentJsonPenalty?).getD .none
           series, rows := momentJsonBool j "rows", residualLag := momentJsonBool j "residual_lag"
           responseGram := momentJsonBool j "response_gram", standardize := momentJsonBool j "standardize"
           priority := ← momentJsonOpt? j "priority" momentJsonRat?
           levels := (← momentJsonOpt? j "levels" momentJsonStrings?).getD [] }

/-- The coefficient names of an equation, in the state's order. -/
def momentTermNameOf (σ : MomentFormulaSchema) (t : MomentModelTerm) : String :=
  if t.isEmpty then "1" else
  ":".intercalate (t.map fun f =>
    let base := match σ.fields[f.field]? with
      | some n => n
      | none => (σ.labels.lookup f.field).getD s!"#{f.field}"
    if f.offset == 0 then base else s!"lag({base}, {f.offset})")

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

def momentApplyJacobian (J : Array (Array Float)) (v : Array Float) : Array Float :=
  J.map fun row => (row.zip v).foldl (fun t (a,b) => t + a * b) 0

def momentClipState (c : DesignClip) (st : LinearFitState) : LinearFitState :=
  let r := st.intercept.size
  let k := (st.coefficients[0]?.map (·.size)).getD 0
  let v := momentApplyJacobian (momentClipJacobian c r k) (st.intercept ++ st.coefficients.flatten)
  { st with intercept := v.extract 0 r, coefficients := (Array.range r).map fun i => v.extract (r + i*k) (r + (i+1)*k) }

/-- Parse a specification for a table with `width` coordinates. -/
def momentModelSpec? (width : Nat) (text : String) : Except String MomentModelSpec := do
  let j ← Json.parse text
  let fields ← momentJsonStrings? (← j.getObjVal? "fields")
  if fields.length != width then throw s!"expected {width} field names, got {fields.length}"
  let keys := (← momentJsonOpt? j "keys" momentJsonStrings?).getD []
  let raw := (← momentJsonOpt? j "factors" fun v => do return (← v.getArr?).toList).getD []
  let (factors,named,full,labels,base) ← raw.foldlM (init := ([],[],[],[],width))
      fun (fs,named,full,labels,base) f => do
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
  let schema : MomentFormulaSchema := ⟨fields,keys,named,full,labels⟩
  let rats (v : Json) : Except String (Array Rat) := do (← v.getArr?).mapM momentJsonRat?
  let (clips,equations,_) ← (← (← j.getObjVal? "equations").getArr?).toList.foldlM
      (init := (([] : List (List (List Nat) × DesignClip)),([] : List MomentEquationSpec),base)) fun (clips,qs,base) q => do
    let name ← (← q.getObjVal? "name").getStr?
    let formula ← (← q.getObjVal? "formula").getStr?
    let o ← momentJsonOptions? q
    let equation ← parseMomentEquation? schema o formula
    let estimator := (← momentJsonOpt? q "estimator" momentJsonEstimator?).getD .linear
    -- the scaler reads squares and sums only
    let diagonal := match estimator with | .scaler => true | _ => false
    -- (the scaler and PCA name a placeholder response; least squares cannot
    -- regress a response on itself)
    if (match estimator with | .linear => true | _ => false) &&
        equation.terms.any (fun t => equation.responses.any fun y => t == [⟨y,0⟩]) then
      throw "a response cannot also be a term of its own equation"
    let variances := momentJsonBool q "variances"
    let equation := {equation with diagonal}
    match ← momentJsonOpt? q "clip" pure with
    | none => return (clips,qs ++ [{ name, equation, estimator, variances }],base)
    | some c =>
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
      return (clips ++ [(terms,clip)],
        qs ++ [{ name, equation := {equation with terms := rewritten, penalty}, estimator, variances, labels
                 clip := some (clip,equation.terms) }],base + p)
  return ⟨schema,factors,clips,equations⟩

/-- The row map of a specification: the identity, then each factor's
    indicators, then each clipped design. -/
def momentModelRowMap? (d : MomentTableDomain) (factors : List FitFactor)
    (clips : List (List (List Nat) × DesignClip)) :
    Option ((f : MomentFieldDomain) × (m : MomentBatchRowMap d.schema d.row f) × MomentIndicators m) := do
  let r ← factors.foldlM (init := ⟨_,MomentBatchRowMap.identity d.schema d.row,MomentIndicators.empty _⟩)
    fun ⟨_,m,i⟩ ff => do
      if !ff.validSlot d.row then none
      let ⟨m',i'⟩ ← ff.appendIndicators? m i
      return ⟨_,m',i'⟩
  clips.foldlM (init := r) fun ⟨_,m,i⟩ (terms,c) => m.appendClip? i terms c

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
def momentModelAllocation? (s : MomentModelSpec) : Except String (Option MomentPairAllocation) := do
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

/-- The checked plan: the table to the released vector. -/
@[export odp_lean_compile_model]
def ffiCompileModel (space : PackedSpace) (spec : Value) : Option Packed := do
  let d ← momentModelTable? space
  let p ← momentModelProgram? d (← momentSpecOf? d spec)
  return packTransformation ⟨.momentTable,.momentBounds⟩ ⟨.f64Array,.l2Rat⟩ p.transformation

/-- Why a specification does not compile: the parse error, or the plan. -/
@[export odp_lean_model_error]
def ffiModelError (space : PackedSpace) (spec : Value) : Value :=
  let msg : String := match momentModelTable? space, momentSpecText? spec with
    | none, _ => "expected a moment table space"
    | _, none => "expected UTF-8 JSON"
    | some d, some text => match momentModelSpec? (momentTableWidth d) text with
      | .error e => e
      | .ok s => match momentModelRowMap? d s.factors s.clips, momentModelAllocation? s with
        | none, _ => "a factor does not apply to its column (levels must be distinct, reference and other levels \
            in range, and the column bounded by the level count less one), or a clip is invalid"
        | _, .error e => e
        | some _, .ok _ => match momentModelProgram? d s with
          | none => "the compiler refused a requirement (a term it cannot bound on this table)"
          | some _ => ""
  momentTextValue msg

/-- One Gaussian measurement on a compiled plan, returning the draw. -/
@[export odp_lean_make_model_measurement]
def ffiMakeModelMeasurement (plan : Packed) (scale : UInt64) : Option PackedMeasurement :=
  makeFitMeasurement? plan scale 1 (fun _ draw => draw)

theorem ffiMakeModelMeasurement_privacy (plan : Packed) (scale : UInt64)
    (released : PackedMeasurement) (h : ffiMakeModelMeasurement plan scale = some released) (d : Value) :
    ∃ gaussian noisy, ffiMakeGaussian plan.outputSpace scale = some gaussian ∧
      plan.thenMeasurement gaussian = .ok noisy ∧ released.map d = noisy.map d ∧
      (released.certified ↔ noisy.certified) :=
  makeFitMeasurement_privacy _ _ _ _ _ h d

/-! ## Releases and states -/

/-- The release of a draw of the plan at a scale. -/
def momentModelRelease? (space : PackedSpace) (spec draw : Value) (scale : UInt64) :
    Option (MomentTableDomain × MomentModelSpec × MomentRelease) := do
  let d ← momentModelTable? space
  let s ← momentSpecOf? d spec
  let p ← momentModelProgram? d s
  let data ← draw.as .f64Array
  if data.size != p.layout.physical.size then none else
  let q ← decodeFloat (Float.ofBits scale)
  if q < 0 then none else
  return (d,s,MomentRelease.ofProgram p data q)

/-- Statistics the table's public invariants determine: the row count of a
    table of fixed size. -/
def momentPublicFacts (d : MomentTableDomain) : List (MomentStatRequest × Rat) :=
  match d.rowCount with
  | some n => [([{sample := .rows, outer := .singleton, inner := .all, left := [], right := []}], (n : Rat))]
  | none => []

/-- A finite float as its exact decimal value: its rational value has a
power-of-two denominator `2^k`, written as `num·5^k` over `10^k`, so a host
parses back the same double. Nonfinite values are null. -/
def momentJsonFloat (x : Float) : Json :=
  match decodeFloat x with
  | some q =>
    let k := Nat.log2 q.den
    .num ⟨q.num * 5 ^ k, k⟩
  | none => .null

def momentJsonFloats (xs : Array Float) : Json := .arr (xs.map momentJsonFloat)

def momentJsonRatF (q : Rat) : Json := momentJsonFloat (momentDecodeRat q)

def momentStateJson (s : LinearFitState) : Json :=
  .mkObj [("rank",toJson s.rank),("intercept",momentJsonFloats s.intercept),
    ("coefficients",.arr (s.coefficients.map momentJsonFloats))]

def momentDiagnosticsJson (g : LinearFitDiagnostics) : Json :=
  .mkObj [("condition",(g.condition.map momentJsonFloat).getD .null),
    ("residual",(g.residual.map fun m => Json.arr (m.map fun r => .arr (r.map momentJsonRatF))).getD .null),
    ("r_squared",(g.rSquared.map fun xs => Json.arr (xs.map fun x => (x.map momentJsonRatF).getD .null)).getD .null)]

def momentCoefficientNames (σ : MomentFormulaSchema) (q : MomentEquationSpec) : List String :=
  let e := q.equation
  (if q.labels.isEmpty then e.terms.map (momentTermNameOf σ) else q.labels) ++
    e.endogenous.map fun c => momentTermNameOf σ [c]

def momentFitEquation (σ : MomentFormulaSchema) (Q : MomentReads) (q : MomentEquationSpec) : Json :=
  let e := q.equation
  let names := Json.arr ((momentCoefficientNames σ q).toArray.map toJson)
  let err (m : String) : Json := .mkObj [("name",toJson q.name),("error",toJson m)]
  match q.estimator with
  | .scaler => match e.fitScaler? Q with
    | some s => .mkObj [("name",toJson q.name),("terms",names),("mean",momentJsonFloats s.mean),
        ("variance",momentJsonFloats s.variance),("scale",momentJsonFloats s.scale)]
    | none => err "a statistic of the scaler is not in the release"
  | .pca k => match e.fitPca? Q k with
    | some (.pca mean components variances) => .mkObj [("name",toJson q.name),("terms",names),
        ("mean",momentJsonFloats mean),("components",.arr (components.map momentJsonFloats)),
        ("variances",momentJsonFloats variances)]
    | _ => err "PCA failed or a statistic is not in the release"
  | .linear =>
    let mixed := e.blocks.any (·.kind == .random) || e.residualLag.isSome
    -- A clipped equation reports its state in the raw terms' units.
    let unclip (st : LinearFitState) : LinearFitState := match q.clip with
      | some (c,_) => momentClipState c st
      | none => st
    let unclipCov (st : LinearFitState) (cov : Array (Array Float)) : Array (Array Float) := match q.clip with
      | some (c,_) =>
        let J := momentClipJacobian c st.intercept.size ((st.coefficients[0]?.map (·.size)).getD 0)
        let JC := J.map fun row => (Array.range cov.size).map fun l =>
          (row.zip cov).foldl (fun t (a,crow) => t + a * crow[l]!) 0
        JC.map fun row => J.map fun jrow => (row.zip jrow).foldl (fun t (a,b) => t + a * b) 0
      | none => cov
    let levels := Json.arr ((e.fitLevels? Q).toArray.map fun keys =>
      Json.arr (keys.toArray.map fun s => match s with
        | some [st] => momentStateJson (unclip st)
        | _ => .null))
    if mixed then
      match e.fitMixed? Q with
      | some m =>
        let cov := match m.covariance with
          | some c => Json.mkObj [("rank",toJson c.rank),("parameters",(c.parameters.map momentJsonFloats).getD .null),
              ("boundary",toJson c.boundary),("noise_ratio",(c.noiseRatio.map momentJsonFloat).getD .null),
              ("condition",(c.condition.map momentJsonFloat).getD .null)]
          | none => .null
        let vars := if q.variances then (e.mixedVariances? Q).map momentJsonFloats |>.getD .null else .null
        .mkObj [("name",toJson q.name),("terms",names),("state",momentStateJson (unclip m.fixed)),("status",toJson m.status),
          ("covariance",cov),("diagnostics",momentDiagnosticsJson m.diagnostics),("variances",vars),("levels",levels)]
      | none => err "a statistic of the model is not in the release, or the fit failed"
    else
      match e.fitLinear? Q with
      | some states =>
        let cov := if q.variances then (e.coefficientCovariance? Q).bind fun c =>
            states.head?.map fun st => unclipCov st c else none
        let vars := cov.map (fun c => momentJsonFloats (c.mapIdx fun i r => r[i]!)) |>.getD .null
        let noise := cov.map (fun c => Json.arr (c.map momentJsonFloats)) |>.getD .null
        let diagnostics := match states with
          | [st] => (e.linearDiagnostics? Q st).map momentDiagnosticsJson |>.getD .null
          | _ => .null
        .mkObj [("name",toJson q.name),("terms",names),("states",.arr (states.toArray.map (momentStateJson ∘ unclip))),
          ("variances",vars),("noise_covariance",noise),("levels",levels),("diagnostics",diagnostics)]
      | none => err "a statistic of the model is not in the release, or the fit failed"

/-- States of a model from a draw of the plan compiled from `spec`. `fit` is
    the model to fit: the same specification, or another on the same columns
    (a refit; no privacy cost). -/
@[export odp_lean_fit_release]
def ffiFitRelease (space : PackedSpace) (spec draw : Value) (scale : UInt64) (fit : Value) : Option Value := do
  let (d,s,R) ← momentModelRelease? space spec draw scale
  let f ← momentSpecOf? d fit
  -- The row map is part of the plan: a refit keeps its factors and its clips.
  if f.factors != s.factors || !(f.clips <+: s.clips) then none
  let Q := (R.reads R.search f.model.requests).withPublic (momentPublicFacts d)
  let out := Json.arr (f.equations.toArray.map (momentFitEquation f.schema Q))
  return momentTextValue out.compress

/-- Read a product of columns of one equation (its sample and weight) from a
    draw: `{"equation": name, "product": ["x", "y"]}` → value and variance. -/
@[export odp_lean_read_release]
def ffiReadRelease (space : PackedSpace) (spec draw : Value) (scale : UInt64) (request : Value) : Option Value := do
  let (d,s,R) ← momentModelRelease? space spec draw scale
  let j ← (Json.parse (← momentSpecText? request)).toOption
  let name ← (j.getObjValAs? String "equation").toOption
  let q ← s.equations.find? (·.name == name)
  let names ← (j.getObjVal? "product" >>= momentJsonStrings?).toOption
  let m ← names.mapM fun n => match s.schema.labels.find? (·.2 == n) with
    | some (c,_) => some (⟨c,0⟩ : MomentFactor)
    | none => (do
        let ts ← momentFormulaTokens? n
        let (x,_) ← MomentFormulaExpr.atom ts
        s.schema.numeric? x).toOption
  let r := [q.equation.pooled m]
  let x ← match (momentPublicFacts d).lookup r with
    | some v => some (v,(0 : Rat))
    | none => (R.read? R.search r).map fun x => (x.value,x.variance)
  return momentTextValue (Json.mkObj [("value",momentJsonRatF x.1),("variance",momentJsonRatF x.2)]).compress

/-- Predictions of one equation's state on public rows (a moment batch of the
    table's schema): the intercept plus each term at the row, lags read from
    earlier rows of the row's series. A row whose window is incomplete gets
    `NaN`. `state` is `{"specification": ..., "equation": name,
    "intercept": a, "coefficients": [b...]}`. -/
@[export odp_lean_predict]
def ffiPredict (space : PackedSpace) (state rows : Value) : Option Value := do
  let d ← momentModelTable? space
  let j ← (Json.parse (← momentSpecText? state)).toOption
  let spec ← (j.getObjVal? "specification").toOption
  let s ← (momentModelSpec? (momentTableWidth d) spec.compress).toOption
  let name ← (j.getObjValAs? String "equation").toOption
  let q ← s.equations.find? (·.name == name)
  let a ← (j.getObjVal? "intercept" >>= momentJsonRat?).toOption
  let bs ← (j.getObjVal? "coefficients" >>= fun v => do (← v.getArr?).toList.mapM momentJsonRat?).toOption
  let e := q.equation
  -- a clipped equation's state is in the raw terms' units
  -- (a within fit predicts Xβ without per-key effects: differences of its
  -- predictions are predicted changes)
  let fixed := match q.clip with | some (_,raw) => raw | none => e.terms
  let terms := fixed ++ e.endogenous.map fun c => ([c] : MomentModelTerm)
  if bs.length != terms.length then none else
  let ⟨_,m,_⟩ ← momentModelRowMap? d s.factors s.clips
  let b ← rows.as .momentBatch
  let X := d.rows m b
  let D := MomentTermData.ofRows X
  let sample := e.sample
  let out : Array Float := (Array.finRange X.length).map fun i =>
    if sample.unit D i then
      let offset := match e.offset with
        | some o => sample.product D i [⟨o,0⟩]
        | none => 0
      momentDecodeRat (a + ((terms.zip bs).map fun (t,c) => c * sample.product D i t).sum + offset)
    else (0 : Float)/0
  return .mk .f64Array ⟨out⟩


/-- A prediction as a one-coordinate field clipped to `|ŷ| ≤ bound`. -/
def momentPredictionRow (bound : Rat) (value : Array FloatArray → Rat) (row : Array FloatArray) : FloatArray :=
  designRoundRows (designRadial (max 0 bound) (fun _ : Fin 1 => value row))

theorem momentPredictionRow_member (bound : Rat) (value : Array FloatArray → Rat) (row : Array FloatArray) :
    Domain.member (⟨1,max 0 bound,false⟩ : L2FloatRowDomain) (momentPredictionRow bound value row) :=
  designRoundRows_member ⟨max 0 bound,#[],#[]⟩ _ (le_max_left _ _) (designRadial_bound _ _)

/-- Rowwise predictions of one equation's state on the private table: each
    row's fields mapped as the model maps them (factor indicators, clipped
    designs), with the prediction appended as a last field clipped to the
    public bound `|a| + Σ |b| · Π radius (+ the offset's radius)`. Keys are
    kept, so the output is a table under the same bounds (the map is the identity).
    An equation with lags is refused: a rowwise map sees one row. `state` is
    as for `odp_lean_predict`. -/
@[export odp_lean_make_model_inference]
def ffiMakeModelInference (space : PackedSpace) (state : Value) : Option Packed := do
  let d ← momentModelTable? space
  let j ← (Json.parse (← momentSpecText? state)).toOption
  let spec ← (j.getObjVal? "specification").toOption
  let s ← (momentModelSpec? (momentTableWidth d) spec.compress).toOption
  let name ← (j.getObjValAs? String "equation").toOption
  let q ← s.equations.find? (·.name == name)
  let a ← (j.getObjVal? "intercept" >>= momentJsonRat?).toOption
  let bs ← (j.getObjVal? "coefficients" >>= fun v => do (← v.getArr?).toList.mapM momentJsonRat?).toOption
  let e := q.equation
  let fixed := match q.clip with | some (_,raw) => raw | none => e.terms
  let terms := fixed ++ e.endogenous.map fun c => ([c] : MomentModelTerm)
  if bs.length != terms.length || !e.lags.isEmpty || terms.any (·.any (·.offset != 0)) then none else
  let ⟨g,m,_⟩ ← momentModelRowMap? d s.factors s.clips
  let refs ← terms.mapM (·.mapM fun f => momentFlatRef? g f.field)
  let offset ← e.offset.mapM (momentFlatRef? g)
  let radius (r : LinearFieldRef) : Rat := ((g.fields[r.1]?).map (·.radius)).getD 0
  let product (row : Array FloatArray) (t : List LinearFieldRef) : Rat :=
    (t.map fun (f,i) => momentRowRat (momentField row f) i).prod
  let value (row : Array FloatArray) : Rat :=
    a + ((refs.zip bs).map fun (t,c) => c * product row t).sum + (offset.map fun r => product row [r]).getD 0
  let bound : Rat := |a| + ((refs.zip bs).map fun (t,c) => |c| * (t.map radius).prod).sum +
    (offset.map radius).getD 0
  let m' := m.append ⟨1,max 0 bound,false⟩ (momentPredictionRow bound value) (momentPredictionRow_member bound value)
  some (packTransformation ⟨.momentTable,.momentBounds⟩ ⟨.momentTable,.momentBounds⟩
    (d.mapRows _ m'.row m'.valid))

end OpenDP.Dynamic
