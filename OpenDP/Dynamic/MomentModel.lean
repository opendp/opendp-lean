module

public import OpenDP.Dynamic.MomentModelOutput

@[expose] public section

set_option warningAsError true

namespace OpenDP.Dynamic

open Lean

/-! # Native surface of the model: compile, measure, preview, fit, read, predict -/

/-- The checked plan: the table to the released vector. -/
@[export odp_lean_compile_model]
def ffiCompileModel (space : PackedSpace) (spec : Value) : Option Packed := do
  let d ← momentModelTable? space
  let p ← momentModelProgram? d (← momentSpecOf? d spec)
  return packTransformation ⟨.momentTable,.momentBounds⟩ ⟨.f64Array,.l2Rat⟩ p.transformation

/-- A statistic in words: the product it sums, and its sample. -/
def momentRequestName (σ : MomentFormulaSchema) (r : MomentStatRequest) : String :=
  match r.head? with
  | none => "an empty statistic"
  | some t =>
    let fs := t.left ++ t.right
    let product := if fs.isEmpty then "the row count" else
      "the sum of " ++ "·".intercalate (fs.map fun f => momentTermNameOf σ [f])
    let key (l : Nat) := (σ.keys[l]?).getD s!"key {l}"
    match t.sample with
    | .rows => product
    | .windows series time _ _ =>
      s!"{product} over windows of {", ".intercalate (series.map key)} along {key time}"

/-- Why a compiled plan is refused, for the first statistic that is refused
    on its own: a lag that reaches its series' time range, a term that reads
    no bounded column, or a sensitivity bound too large for binary64. -/
def momentModelDiagnosis (d : MomentTableDomain) (s : MomentModelSpec) : String := Id.run do
  let some ⟨f,m,i⟩ := momentModelRowMap? d s.factors s.clips
    | return "a factor or a clip does not apply to the table"
  let key (l : Nat) := (s.schema.keys[l]?).getD s!"key {l}"
  for q in s.equations do
    for r in q.equation.requests do
      for t in r do
        if let .windows _ τ Λ _ := t.sample then
          if let some range := d.timeRange τ then
            if range ≤ momentMaxLag Λ then
              return s!"equation '{q.name}': lag {momentMaxLag Λ} reaches past the time range of \
                '{key τ}' ({range} slots); declare a longer key range or use a smaller lag"
        if !t.coveredOn f then
          return s!"equation '{q.name}': {momentRequestName s.schema r} reads a column the table does not have"
      if (compileMomentTable? d m i #[r]).isNone then
        return s!"equation '{q.name}': {momentRequestName s.schema r} cannot be bounded on this table; \
          its sensitivity bound is too large for a double (reduce the column bounds, max_rows, \
          or the lags)"
  if s.equations.any (fun q => (compileMomentTable? d m i q.equation.requests.toArray).isNone) then
    return "an equation's statistics are each bounded, but their joint sensitivity bound is too large \
      for a double (reduce the column bounds or max_rows)"
  return "the equations are each bounded, but their joint sensitivity bound is too large for a double \
    (reduce the column bounds or max_rows, or fit fewer equations at once)"

/-- Why a specification does not compile: the parse error, or the plan. -/
@[export odp_lean_model_error]
def ffiModelError (space : PackedSpace) (spec : Value) : Value :=
  let msg : String := match momentModelTable? space, momentSpecText? spec with
    | none, _ => "expected a moment table space"
    | _, none => "expected UTF-8 JSON"
    | some d, some text => match momentModelSpec? (momentTableWidth d) text with
      | .error e => e
      | .ok s => match momentModelRowMap? d s.factors s.clips, momentModelAllocation? s with
        | none, _ => if (momentModelRowMap? d s.factors []).isNone then
            "a factor does not apply to its column (levels must be distinct, reference and other levels \
            in range, and the column bounded by the level count less one)"
          else
            -- the first appended field that does not apply
            let bad := (List.range s.clips.length).find? fun i =>
              (momentModelRowMap? d s.factors (s.clips.take (i+1))).isNone
            match bad.bind (s.clips[·]?) with
            | some (.spline b) =>
              let name := (s.schema.fields[b.column]?).getD s!"#{b.column}"
              let bound := match b.boundary with
                | some (lo,hi) => s!"[{momentDecodeRat lo}, {momentDecodeRat hi}]"
                | none => "the column bound [-r, r] (no Boundary.knots)"
              s!"a spline basis of '{name}' does not apply: its boundary {bound} must be nonempty \
                and contain every knot strictly inside"
            | _ => "a clip does not apply: its terms must read columns of the table"
        | _, .error e => e
        | some _, .ok _ => match momentModelProgram? d s with
          | none => momentModelDiagnosis d s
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

/-- The noise of a plan before any data: for each equation, each statistic it
    reads and the standard deviation of its noise at `scale`. A read's
    variance depends only on the plan and the scale, not on the draw, so it is
    computed on a zero draw; no data is touched. Public facts have no noise. -/
@[export odp_lean_model_preview]
def ffiModelPreview (space : PackedSpace) (spec : Value) (scale : UInt64) : Option Value := do
  let d ← momentModelTable? space
  let s ← momentSpecOf? d spec
  let p ← momentModelProgram? d s
  let q ← decodeFloat (Float.ofBits scale)
  if q < 0 then none else
  let R := MomentRelease.ofProgram p ⟨Array.replicate p.layout.physical.size (0 : Float)⟩ q
  let facts := momentPublicFacts d
  let equation (e : MomentEquationSpec) : Json :=
    let stats := e.equation.requests.eraseDups.map fun r =>
      let sd : Json := match facts.lookup r with
        | some _ => momentJsonFloat 0
        | none => match R.read? R.search r with
          | some x => momentJsonFloat (momentDecodeRat x.variance).sqrt
          | none => .null
      Json.mkObj [("statistic",toJson (momentRequestName s.schema r)),("sd",sd)]
    Json.mkObj [("name",toJson e.name),("statistics",.arr stats.toArray)]
  return momentTextValue (Json.arr (s.equations.toArray.map equation)).compress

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

/-- A column name as a factor: a numeric column or an indicator label. -/
def momentNamedFactor? (σ : MomentFormulaSchema) (n : String) : Option MomentFactor :=
  match σ.labels.find? (·.2 == n) with
  | some (c,_) => some ⟨c,0⟩
  | none => (do
      let ts ← momentFormulaTokens? n
      let (x,_) ← MomentFormulaExpr.atom ts
      σ.numeric? x).toOption

/-- A statistic of one equation named in JSON: a list of column names is the
    product summed over the equation's sample; `{"by": [keys], "left": [...],
    "right": [...]}` is the per-group product Σ_g (Σ left)(Σ right) / n_g over
    the groups of the keys, as an absorbed block reads it. -/
def momentNamedRequest? (σ : MomentFormulaSchema) (e : MomentEquation) (j : Json) : Option MomentStatRequest := do
  let names (v : Json) : Option MomentModelTerm := do
    (← (momentJsonStrings? v).toOption).mapM (momentNamedFactor? σ)
  match j.getObjVal? "by" with
  | .ok by_ =>
    let keys ← (momentJsonStrings? by_).toOption
    let lanes ← keys.mapM fun k => σ.keys.idxOf? k
    some (e.absorbed lanes (← names (← (j.getObjVal? "left").toOption)) (← names (← (j.getObjVal? "right").toOption)))
  | .error _ => some [e.pooled (← names j)]

/-- Read statistics of one equation (its sample and weight) from a draw.
    `{"equation": name, "product": p}` gives the value and noise variance of
    one statistic; `{"equation": name, "products": [p, ...]}` gives their
    values and noise covariance matrix. A statistic is named as in
    `momentNamedRequest?`. Public facts read exactly with no variance. -/
@[export odp_lean_read_release]
def ffiReadRelease (space : PackedSpace) (spec draw : Value) (scale : UInt64) (request : Value) : Option Value := do
  let (d,s,R) ← momentModelRelease? space spec draw scale
  let j ← (Json.parse (← momentSpecText? request)).toOption
  let name ← (j.getObjValAs? String "equation").toOption
  let q ← s.equations.find? (·.name == name)
  let read (r : MomentStatRequest) : Option (Rat × List (Nat × Rat)) :=
    match (momentPublicFacts d).lookup r with
    | some v => some (v,[])
    | none => (R.read? R.search r).map fun x => (x.value,x.weights)
  match j.getObjVal? "products" with
  | .ok ps =>
    let rs ← (← ps.getArr?.toOption).toList.mapM (momentNamedRequest? s.schema q.equation)
    let xs ← rs.mapM read
    let cov := momentJointCovariance R.columns xs
    return momentTextValue (Json.mkObj [("values",.arr (xs.toArray.map fun x => momentJsonRatF x.1)),
      ("covariance",.arr (cov.toArray.map fun row => .arr (row.toArray.map momentJsonRatF)))]).compress
  | .error _ =>
    let r ← momentNamedRequest? s.schema q.equation (← (j.getObjVal? "product").toOption)
    let x ← read r
    let v := (momentJointCovariance R.columns [x]).head?.bind (·.head?) |>.getD 0
    return momentTextValue (Json.mkObj [("value",momentJsonRatF x.1),("variance",momentJsonRatF v)]).compress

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
  let sample := e.sample
  -- a clipped response folded the offset in: predictions add the raw one
  let rawOffset := match q.responseClip with | some (_,_,o) => o | none => e.offset
  let predict (X : MomentTermRows) : Array Float :=
    let D := MomentTermData.ofRows X
    (Array.finRange X.length).map fun i =>
      if sample.unit D i then
        let offset := match rawOffset with
          | some o => sample.product D i [⟨o,0⟩]
          | none => 0
        momentDecodeRat (a + ((terms.zip bs).map fun (t,c) => c * sample.product D i t).sum + offset)
      else (0 : Float)/0
  -- Recursive forecasts: the rows listed in `forecast` take their own
  -- prediction as the response, so later rows' lags read it; repeated until
  -- no prediction changes (at most once per forecast row).
  let forecast : List Nat :=
    ((j.getObjVal? "forecast" >>= fun v => do (← v.getArr?).toList.mapM (·.getNat?)).toOption).getD []
  let y := (match q.responseClip with | some (_,ys,_) => ys.head? | none => e.responses.head?).getD 0
  let mut X := d.rows m b
  let mut out := predict X
  for _ in [0:forecast.length] do
    let X' := X.mapIdx fun i r =>
      if forecast.contains i then
        match decodeFloat (out[i]?.getD 0) with
        | some v => (r.1,fun c => if c == y then v else r.2 c)
        | none => r
      else r
    let out' := predict X'
    let same := out'.map Float.toBits == out.map Float.toBits
    X := X'
    out := out'
    if same then break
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
  let offset ← (match q.responseClip with | some (_,_,o) => o | none => e.offset).mapM (momentFlatRef? g)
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
