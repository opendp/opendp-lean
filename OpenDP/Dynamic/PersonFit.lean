module

public import OpenDP.Dynamic.RowFit
public import OpenDP.Dynamic.PersonMoments
public import OpenDP.Measurements.MixedFitLayout
public import OpenDP.Measurements.TemporalFitLayout

@[expose] public section

set_option warningAsError true

namespace OpenDP.Dynamic

local instance personFitDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance personFitMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance personFitSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

open FloatLib.Floats.Formats.BinaryInterchange

def temporalConsumerPart? (flat : MomentDatasetDomain MomentFieldDomain)
    (sample : PersonSampleSpec) (specs : Value) : Option TemporalFitPart := do
  let consumers ← fitConsumers? flat specs
  let joint ← consumers.jointLayout?
  if !joint.valid || joint.mapping.any (·.clip.isSome) || joint.vector.isSome || consumers.linear.any (fun consumer =>
    match consumer.outputTag.source with
    | .linear l => l.design.terms.flatten.any l.design.responses.contains ||
        (consumer.offset && consumer.layout.design.responses.getLast?.any l.design.responses.contains)
    | _ => true) then none else
  let factors := joint.mapping.bind (·.factor) |>.elim [] (·.factors)
  let used := joint.layouts.flatMap fun l =>
    (l.design.responses ++ l.design.weight.toList ++ l.design.terms.flatten).map Prod.fst
  if !(List.range sample.refs.length).all (fun i => used.contains i ||
    (factors.zipIdx).any (fun (f,k) => f.column == i && used.contains (sample.refs.length+k))) then none else
  return ⟨sample,joint,consumers⟩

/-- The ordinary consumer compiler assigns indicator fields in its window-local
    basis. Resolve them to the certified source-row indicators at the same lag. -/
def windowFactorRefs? {row : MomentFieldDomain} {w : MomentWindow}
    (root : Option FitFactorSet) (refs : Array (MomentWindowField row w)) (factors : List FitFactor) :
    Option (Array (MomentWindowField row w)) := do
  let indicators ← factors.toArray.mapM fun f => do
    let base ← refs[f.column]?
    let global ← root
    let (_,k) ← global.factors.zipIdx.find? (fun (g,_) =>
      g == {f with column := base.field.val, name := g.name})
    let i := row.fields.size - global.factors.length + k
    if h : i < row.fields.size then
      some ({ base with field := ⟨i,h⟩ } : MomentWindowField row w)
    else none
  return refs ++ indicators

structure TemporalWindowRequest (row : MomentFieldDomain) extends BoundPersonSample row where
  header : Value
  payload : Value

def personSampleSpec? (header : Value) : Option PersonSampleSpec := do
  let kind ← header.first
  let sample ← if kind.as .nat == some 0 then some PersonFitSample.rows
    else (kind.as .natList).map PersonFitSample.windows
  return ⟨sample, ← rowFieldRefs? (← (← header.second).as .natList)⟩

def temporalWindowRequest? {d : MomentGroupedDomain (List Nat)} (p : MomentPersonCalendar d)
    (item : Value) (policy : PersonSamplePolicy) : Option (TemporalWindowRequest p.domain.row) := do
  let header ← item.first
  let sample ← personSampleSpec? header
  return ⟨← sample.bind? p policy,header,← item.second⟩

/-- The complete-window sample determines the local numeric fields. Any
    indicator appended by an estimator must resolve to the same source coding
    and lag before the estimator can request moments in that local basis. -/
def _root_.OpenDP.BoundPersonSample.bindDesign? {row : MomentFieldDomain} (q : BoundPersonSample row)
    (root localFactors : Option FitFactorSet) (fields : MomentFieldDomain) :
    Option (Array (MomentWindowField row q.window)) := do
  let refs ← windowFactorRefs? root q.refs (localFactors.elim [] (·.factors))
  if q.window.fields refs != fields then none else some refs

def TemporalWindowRequest.bindFit? {row : MomentFieldDomain} (q : TemporalWindowRequest row)
    (maxUnits : Nat) (factors : Option FitFactorSet) :
    Option (TemporalFitPart × Array (MomentWindowField row q.window)) := do
  let part ← temporalConsumerPart? (momentDatasetDomain (q.window.fields q.refs) maxUnits false)
    q.spec q.payload
  let fields := (← part.joint.domain?).vector.elementDomain
  return (part,
    ← q.toBoundPersonSample.bindDesign? factors (part.joint.mapping.bind (·.factor)) fields)

def groupedWithFields (d : MomentGroupedDomain (List Nat)) (fields : MomentFieldDomain) :
    MomentGroupedDomain (List Nat) :=
  let unit := d.vector.elementDomain
  let row := unit.vector.elementDomain
  {d with vector := {d.vector with elementDomain :=
    {unit with vector := {unit.vector with elementDomain := {row with row := fields}}}}}

/-- Retained temporal tags carry a joint layout and the original public
    consumer specification. Rebind the latter on the checked window sample,
    then require the stored layout to agree with that binding. -/
def temporalFitParts? (d : MomentGroupedDomain (List Nat)) (schema : Value)
    (factors : Option FitFactorSet) : Option (List TemporalFitPart) := do
  if d.vector.size.isSome || d.vector.elementDomain.vector.size.isSome then none else
  let fields := d.vector.elementDomain.vector.elementDomain.row
  if !factors.all (·.validSlot fields) then none else
  let p ← momentPersonCalendar? (factors.elim d (fun fs => groupedWithFields d (fs.fields fields)))
  let items ← fitTuple? schema
  if items.isEmpty then none else
  let parts ← items.mapM fun item => do
    let payload ← item.second
    let stored ← readJointFitLayout? (← payload.first)
    let q ← temporalWindowRequest? p (.product (← item.first) (← payload.second)) .fixedEffects
    let (part,_) ← q.bindFit? d.maxRows factors
    if stored != part.joint then none else some part
  if !(parts.map (·.sample)).Nodup then none else some parts

/-- Bind only public window and equation specifications, without building a reduction. -/
def logicalTemporalParts? (d : MomentGroupedDomain (List Nat)) (partitions : Value)
    (factors : Option FitFactorSet := none) : Option (List BoundTemporalPart) := do
  let p ← momentPersonCalendar? d
  if d.vector.size.isSome || d.vector.elementDomain.vector.size.isSome then none else
  let items ← fitTuple? partitions
  if items.isEmpty then none else
  let parts ← items.mapM fun item => do
    let request ← temporalWindowRequest? p item .fixedEffects
    (request.bindFit? d.maxRows factors).map Prod.fst
  return (← bindTemporalParts? parts).2

/-- Lower equality moments over one complete-window support. Numeric terms
    and grouping keys use the same checked sample on each carrier. -/
def compileWindowEquality? {d : MomentGroupedDomain (List Nat)} (p : MomentPersonCalendar d)
    (w : MomentWindow) (refs : Array (MomentWindowField p.domain.row w))
    (keyCount : Option Nat) (key : List Nat → Nat → Nat)
    (readKey : MomentBatch → Option Nat → Nat → Nat)
    (soundKey : ∀ b row k, readKey b row k = key ((row.map fun i => (b.keyedAt i).1).getD []) k)
    (requests : Array MomentPairRequest) (allocation : Option MomentPairAllocation := none) :
    Option (IndexedPersonMoments d × List (List (Nat × Rat))) := do
  if d.vector.size.isSome || d.vector.elementDomain.vector.size.isSome then none else
  let align := p.groupedWindowMap w refs false
  let (program,rows,_) ← compileEqualityMomentsProfileWithEval? align.outputDomain keyCount key requests true allocation false
  let logical : MomentDatasetProgram d := program.program.pullback align.eval
    (fun xs hx => align.valid xs ⟨⟨trivial,hx.1.2⟩,hx.2⟩) (fun h => h.mapUnits _)
  let features := momentReductionFeatures (w.fields refs)
  let temporal : IndexedPersonMoments d :=
    ⟨logical,fun b reader =>
      program.run (MomentBatchUnitReader.windowPairRowsWithKey b p reader w refs features (readKey b)),
      fun b reader => by
        rw [MomentBatchUnitReader.windowPairRowsWithKey_eq b p reader w refs features key (readKey b) (soundKey b)]
        exact program.sound (align.eval (reader.units b))⟩
  return (temporal,rows)

/-- An equality workload chooses its support before the pair planner sees
    any operands. Only the windowed branch changes the contribution cap. -/
inductive PersonFitEqualitySupport (d : MomentGroupedDomain (List Nat)) where
  | rows
  | windows (calendar : MomentPersonCalendar d) (window : MomentWindow)
      (refs : Array (MomentWindowField calendar.domain.row window))

/-- Fixed effects need no grouping keys. Grouped workloads bind projections
    of current-row keys before compiling their evaluator. -/
inductive PersonFitEqualityKeys where
  | unkeyed
  | grouped (plan : Array MomentKeyProjection)

def PersonFitEqualityKeys.count : PersonFitEqualityKeys → Option Nat
  | .unkeyed => none
  | .grouped plan => some plan.size

def PersonFitEqualityKeys.logical : PersonFitEqualityKeys → List Nat → Nat → Nat
  | .unkeyed => fun _ _ => 0
  | .grouped plan => MomentKeyProjection.logicalKey plan

def PersonFitEqualityKeys.packed : PersonFitEqualityKeys → MomentBatch → Nat → Nat → Nat
  | .unkeyed => fun _ _ _ => 0
  | .grouped plan => personPackedKey plan

theorem PersonFitEqualityKeys.packed_eq (keys : PersonFitEqualityKeys) (b : MomentBatch) (row : Nat) :
    keys.packed b row = keys.logical (b.keyedAt row).1 := by
  cases keys with
  | unkeyed => rfl
  | grouped plan => exact personPackedKey_eq plan b row

structure PersonFitEqualityWorkload (d : MomentGroupedDomain (List Nat)) where
  support : PersonFitEqualitySupport d
  keys : PersonFitEqualityKeys
  requests : Array MomentPairRequest
  allocation : Option MomentPairAllocation := none

def PersonFitEqualityWorkload.compile? {d : MomentGroupedDomain (List Nat)} (work : PersonFitEqualityWorkload d) :
    Option (IndexedPersonMoments d × List (List (Nat × Rat))) := do
  let keys := work.keys
  match work.support with
  | .rows =>
    let (program,rows,_) ← compileEqualityMomentsProfileWithEval? d keys.count keys.logical
      work.requests true work.allocation false
    let features := momentReductionFeatures d.vector.elementDomain.vector.elementDomain.row
    return (⟨program.program,fun b reader => program.run (reader.pairRows b features (keys.packed b)),
      fun b reader => by
        rw [reader.pairRows_eq b features keys.logical (keys.packed b) (keys.packed_eq b)]
        exact program.sound (reader.units b)⟩,rows)
  | .windows calendar window refs =>
    let read := fun b row k => (row.map fun i => keys.packed b i k).getD (keys.logical [] k)
    compileWindowEquality? calendar window refs keys.count keys.logical read
      (fun b row k => by cases row with
        | none => rfl
        | some i => exact congrFun (keys.packed_eq b i) k) work.requests work.allocation

/-- Bind a fixed-effect summary to its chosen sample's operand basis. Raw
    rows bypass time indexing and keep every original observation. -/
def temporalEqualityWorkload? {d : MomentGroupedDomain (List Nat)} (p : MomentPersonCalendar d)
    (w : MomentWindow) (refs : Array (MomentWindowField p.domain.row w)) (sample : PersonFitSample)
    (terms : List LinearTerm) : Option (PersonFitEqualityWorkload d) := do
  match sample with
  | .rows =>
    if !refs.all (·.offset == 0) then none else
    let coordinate := p.domain.row.bindCoordinates
    let requests ← bindFitSingletonProducts? (fun (i,j) => do
      let ref ← refs[i]?
      coordinate (ref.field.val,j)) terms
    return ⟨.rows,.unkeyed,requests,none⟩
  | .windows lags =>
    if lags != w.lags then none else
    let requests ← bindFitSingletonProducts? (w.fields refs).bindCoordinates terms
    return ⟨.windows p w refs,.unkeyed,requests,none⟩

def compileTemporalProgram? {d : MomentGroupedDomain (List Nat)} (p : MomentPersonCalendar d)
    (partitions : Value) (fit : Bool) (factors : Option FitFactorSet := none) :
    Option (IndexedPersonMoments d × Value) := do
  if d.vector.size.isSome || d.vector.elementDomain.vector.size.isSome then none else
  let head::rest ← fitTuple? partitions | none
  let width (p : IndexedPersonMoments d) := some p.program.width
  let compile := fun item => do
    let request ← temporalWindowRequest? p item (if fit then .fixedEffects else .moments)
    let w := request.window
    do
      let (refs,terms,tag) ← if fit then do
        let (part,refs) ← request.bindFit? d.maxRows factors
        some (refs,part.joint.monomials,Value.product request.header (.product (jointFitLayoutValue part.joint) request.payload))
      else some (request.refs,← linearTerms? request.payload,Value.mk .nat 0)
      let workload ← temporalEqualityWorkload? p w refs request.spec.sample terms
      let (temporal,rows) ← workload.compile?
      return (← MomentWorkloadBlock.bind? width temporal rows.toArray,tag,request.spec.sample)
  let (first,tag,sample) ← compile head
  let (work,tags,_) ← rest.foldlM (fun (work,tags,seen) item => do
    let (next,tag,sample) ← compile item
    if seen.contains sample then none else
    let joined ← work.append? width (fun a b => some (a.append b)) next
    return (joined,tags.push tag,sample::seen)) (first,#[tag],[sample])
  return (work.program,.product (.list tags) (.list (work.decoder.rows.map momentSparseRowValue)))

-- The factor coding is part of the retained tag, not merely a transport hint.
def temporalDesignSpec? (v : Value) : Option (Option FitFactorSet × Value) :=
  if (fitTuple? v).isSome then some (none,v) else do
    return (some (← fitFactorSet? (← v.first)),← v.second)

def groupedFactorSlots (fs : FitFactorSet) (raw : MomentFieldDomain) : MomentFieldDomain :=
  ⟨fs.factors.foldl (fun fields f => fields.set! f.column ⟨1,(f.width-1 : Nat),true⟩) raw.fields⟩

def packedGroupedFactorDomain? (d : MomentGroupedDomain (List Nat)) (s : MomentInputSchema)
    (fs : FitFactorSet) : Option (MomentGroupedDomain (List Nat) × List Nat) := do
  let unit := d.vector.elementDomain
  if unit.vector.size.isSome || d.vector.size.isSome then none else
  let raw := unit.vector.elementDomain.row
  if !fs.factors.all (fun f => f.column < raw.fields.size) then none else
  let logical := groupedFactorSlots fs raw
  let lanes ← s.factorLanesFor? (fs.factors.map (·.column))
  let _ ← packedFactorRow? raw logical s fs lanes
  return (groupedWithFields d logical,lanes)

def compileMappedTemporal? (d : MomentGroupedDomain (List Nat)) (batch : Option MomentInputSchema)
    (fs : FitFactorSet) (partitions : Value) (fit : Bool) : Option Packed := do
  let views := fun v : Value => do
    return Value.product (.product (fitFactorSetValue fs) (← v.first)) (← v.second)
  let raw := d.vector.elementDomain.vector.elementDomain.row
  match batch with
  | none =>
    let bridge ← fs.groupedRows? d
    let (program,tag) ← compileTemporalProgram? (← momentPersonCalendar? bridge.outputDomain) partitions fit (some fs)
    let tx ← program.program.toTransformationWithEval?
    return packTransformation ⟨.momentShared,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ (← chain bridge tx.val)
      (some (← views tag))
  | some schema =>
    let (input,lanes) ← packedGroupedFactorDomain? d schema fs
    let logical := input.vector.elementDomain.vector.elementDomain.row
    let target := fs.fields logical
    let design ← packedFactorDesign? raw logical target schema fs lanes
    let calendar ← momentPersonCalendar? (groupedWithFields d target)
    let (program,tag) ← compileTemporalProgram? calendar partitions fit (some fs)
    let lifted ← design.runUnitProgram? d program.program program.run program.sound
    return packTransformation ⟨.momentBatch,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ lifted (some (← views tag))

/-- Lift an indexed plan without a factor map. The batch interpreter is
    justified by the same evaluator equation used for mapped carriers. -/
def packIndexedFitUnits? {d : MomentGroupedDomain (List Nat)} (p : IndexedPersonMoments d)
    (schema : MomentInputSchema) : Option
      (Transformation MomentBatchDomain SymmetricDistance FloatArrayDomain (L2Distance Rat)) := do
  if !packedUnitSchemaMatches d schema then none else
  let tx ← p.program.toTransformationWithEval?
  return MomentBatchDomain.liftUnitsWith schema tx.val (fun b => p.run b (b.unitReader _))
    (fun b _ => (p.sound b (b.unitReader _)).trans (tx.property _).symm)

def compileTemporalMoments? (s : PackedSpace) (request : Value) (fit : Bool) : Option Packed := do
  let (d,batch) ← momentUnitSpace? s
  if !batch.all (packedUnitSchemaMatches d) then none else
  let (factors,partitions) ← temporalDesignSpec? request
  if let some fs := factors then return ← compileMappedTemporal? d batch fs partitions fit
  let (program,views) ← compileTemporalProgram? (← momentPersonCalendar? d) partitions fit
  match batch with
  | none =>
    let tx ← program.program.toTransformationWithEval?
    return packTransformation ⟨.momentShared,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ tx.val (some views)
  | some schema =>
    return packTransformation ⟨.momentBatch,.symmetric⟩ ⟨.f64Array,.l2Rat⟩
      (← packIndexedFitUnits? program schema) (some views)

@[export odp_lean_make_temporal_fit_layout]
def ffiMakeTemporalFitLayout (s : PackedSpace) (partitions : Value) : Option Packed :=
  compileTemporalMoments? s partitions true

@[export odp_lean_make_temporal_moment_views]
def ffiMakeTemporalMomentViews (s : PackedSpace) (partitions : Value) : Option Packed :=
  compileTemporalMoments? s partitions false

def bindTemporalFit? (p : Packed) : Option BoundTemporalFit := do
  let (domain,batch) ← momentUnitSpace? p.inputSpace
  let (schema,width,rows) ← fitPlanRows? p
  let (factors,parts) ← temporalDesignSpec? schema
  let domain ← match batch,factors with
    | some s,some fs => (packedGroupedFactorDomain? domain s fs).map Prod.fst
    | _,_ => some domain
  BoundTemporalFit.bind? domain (← temporalFitParts? domain parts factors) width rows factors

/-- Bind visible and requested partitions without constructing a transformation. -/
def boundTemporalSelection? (root : BoundTemporalFit) (space : PackedSpace) (visible requested : Value) :
    Option TemporalFitSelection := do
  let (domain,_) ← momentUnitSpace? space
  if root.domain != domain then none else
  let (vf,visible) ← temporalDesignSpec? visible
  let (rf,requested) ← temporalDesignSpec? requested
  if vf != root.factors || rf != vf then none else
  let fields := domain.vector.elementDomain.vector.elementDomain.row
  if !vf.all (·.validSlot fields) then none else
  let designed := vf.elim domain (fun fs => groupedWithFields domain (fs.fields fields))
  root.selectView? (← logicalTemporalParts? designed visible vf) (← logicalTemporalParts? designed requested vf)

def temporalFitRead? (spans : List BoundTemporalPart) (layout : MomentReleaseLayout)
    (release : Value) (firstStage : Bool) (penalties : Option (List Rat) := none) : Option Value := do
  let data := (← layout.rounded? (← release.as .f64Array)).data.map decodeFloat
  let fit (penalty : Option Rat) : Option Value := do
    let results ← spans.mapM (·.fit? data firstStage penalty)
    return .list (results.toArray.map fun entries =>
      .list (entries.toArray.map fun entry =>
        .product (.optional (entry.state.map fun (tag,fit) => .product (fitPlanLayoutValue tag) (linearStateValue fit)))
          (.product (.mk .bool entry.invalidMass) (.optional (entry.diagnostics.map linearDiagnosticsValue)))))
  match penalties with
  | none => fit none
  | some path => return .list (← path.mapM (fit ∘ some)).toArray

def temporalReleaseSelection? (source : Packed) (space : PackedSpace) (visible target : Value) :
    Option (List BoundTemporalPart × MomentReleaseLayout) := do
  let root ← bindTemporalFit? source
  let selected ← boundTemporalSelection? root space visible target
  let view ← root.moments.select? selected.parts selected.toMomentReleaseSelection
  return (view.schema,view.backing)

def ffiTemporalFitSelection (source : Packed) (space : PackedSpace) (visible requested : Value) : Option Value := do
  let root ← bindTemporalFit? source
  let selected ← boundTemporalSelection? root space visible requested
  return .mk .natList selected.targetToVisible

def bindGroupedFixedDesign? {K : Type} (d : MomentGroupedDomain K) (model : LinearModelSpec)
    (responseGram : Bool) : Option LinearFitLayout := do
  let domain := momentDatasetDomain d.vector.elementDomain.vector.elementDomain.row d.maxRows false
  let model := {model with design := {model.design with responseGram := model.design.responseGram || responseGram}}
  return (← model.bindDesign? domain).val

def groupedLinearLayout? {K : Type} (d : MomentGroupedDomain K) (carrier : Nat)
    (model : LinearModelSpec)
    (person : List Nat) (columns : List (List Nat)) (panel : Nat)
    (rawTimed : Bool := false) : Option GroupedLinearLayout := do
  let unit := d.vector.elementDomain
  if (unit.vector.elementDomain.time.isSome && !rawTimed) ||
      unit.vector.size.isSome || d.vector.size.isSome then none else
  let fixed ← bindGroupedFixedDesign? d model false
  let tag : GroupedLinearLayout :=
    ⟨⟨.linear fixed,none,model.factors⟩,person,columns,unit.maxRows,carrier,panel,none⟩
  if tag.valid then some tag else none

/-- Bind one grouped formula to the existing equality workload. The optional
    factor is appended inside each complete protected unit. -/
def compileGroupedLinear? {K : Type} [DecidableEq K] (d : MomentGroupedDomain K) (carrier : Nat)
    (model : LinearModelSpec)
    (person : List Nat) (columns : List (List Nat)) (panel : Nat) (rawTimed : Bool := false) :
    Option (Transformation (MomentGroupedDomain K) SymmetricDistance FloatArrayDomain (L2Distance Rat) ×
      GroupedLinearLayout × List (List (Nat × Rat))) := do
  let tag ← groupedLinearLayout? d carrier model person columns panel rawTimed
  let mapped ← model.factors.mapM (·.groupedRows? d)
  let target := mapped.elim d (·.outputDomain)
  let (program,rows) ← compileEqualityMoments? target none (fun _ _ => 0) (← tag.requests?) true
  let tx ← program.toTransformation?
  let tx ← mapped.elim (some tx) (fun t => chain t tx)
  return (tx,tag,rows)

/-- The same expanded domain certifies the grouped workload, but the runtime
    reads each required operand from the packed coordinates. -/
def compilePackedGroupedFactor? (raw : MomentGroupedDomain (List Nat)) (s : MomentInputSchema)
    (formula : LinearFitDesign) (person : List Nat) (columns : List (List Nat)) (panel : Nat)
    (factors : FitFactorSet) (carrier : Nat) (rawTimed : Bool) : Option
      (Transformation MomentBatchDomain SymmetricDistance FloatArrayDomain (L2Distance Rat) ×
        GroupedLinearLayout × List (List (Nat × Rat))) := do
  let fields := raw.vector.elementDomain.vector.elementDomain.row
  -- Restore the logical marker domain for public binding, but do not build
  -- that intermediate carrier when evaluating the transformation.
  let (logicalInput,lanes) ← packedGroupedFactorDomain? raw s factors
  let logical := logicalInput.vector.elementDomain.vector.elementDomain.row
  let tag ← groupedLinearLayout? logicalInput carrier ⟨formula,some factors⟩ person columns panel rawTimed
  let expanded := factors.fields logical
  let design ← packedFactorDesign? fields logical expanded s factors lanes
  let target := groupedWithFields raw expanded
  let work : PersonFitEqualityWorkload target := ⟨.rows,.unkeyed,← tag.requests?,none⟩
  let (p,rows) ← work.compile?
  let tx ← design.runUnitProgram? raw p.program p.run p.sound
  return (tx,tag,rows)

def groupedLinearSettings? (spec : Value) : Option (Nat × List Nat × List (List Nat)) := do
  let panel ← (← spec.first).as .nat
  let names ← spec.second
  let person ← (← names.first).as .natList
  let columns ← (← fitTuple? (← names.second)).mapM (·.as .natList)
  return (panel,person,columns)

@[export odp_lean_grouped_projection_target]
def ffiGroupedProjectionTarget (s : PackedSpace) (desc spec : Value) : Option Value := do
  let (panel,person,columns) ← groupedLinearSettings? spec
  let model ← linearModelSpec? desc
  let build {K : Type} (d : MomentGroupedDomain K) (carrier : Nat) :=
    (groupedLinearLayout? d carrier model person columns panel).map groupedLinearTag
  match s with
  | ⟨⟨.momentGrouped,.symmetric⟩,d,_,_⟩ => build d 0
  | ⟨⟨.momentShared,.symmetric⟩,d,_,_⟩ => build d 1
  | _ => none

def compilePackedGroupedLinear? (d : MomentGroupedDomain (List Nat)) (s : MomentInputSchema)
    (model : LinearModelSpec) (person : List Nat) (columns : List (List Nat))
    (panel carrier : Nat) (rawTimed : Bool := false) : Option
      (Transformation MomentBatchDomain SymmetricDistance FloatArrayDomain (L2Distance Rat) ×
        GroupedLinearLayout × List (List (Nat × Rat))) := do
  if let some fs := model.factors then
    compilePackedGroupedFactor? d s model.design person columns panel fs carrier rawTimed
  else
    let tag ← groupedLinearLayout? d carrier model person columns panel rawTimed
    let keys ← s.keyProjections? []
    let work : PersonFitEqualityWorkload d := ⟨.rows,.grouped keys.val,← tag.requests?,none⟩
    let (program,rows) ← work.compile?
    return (← packIndexedFitUnits? program s,tag,rows)

@[export odp_lean_make_grouped_linear_layout]
def ffiMakeGroupedLinearLayout (s : PackedSpace) (desc request : Value) : Option Packed := do
  -- Packed units carry no logical scalar keys. Require the caller to identify
  -- the logical carrier explicitly, and check it against the native input.
  let carrier ← (← request.first).as .nat
  if carrier > 1 then none else
  let (panel,person,columns) ← groupedLinearSettings? (← request.second)
  let model ← linearModelSpec? desc
  let views := fun (tag : GroupedLinearLayout) (rows : List (List (Nat × Rat))) =>
    some (Value.product (groupedLinearTag tag) (.list (rows.map momentSparseRowValue).toArray))
  match s with
  | ⟨⟨.momentGrouped,.symmetric⟩,d,_,_⟩ =>
    if carrier != 0 then none else
    let (tx,tag,rows) ← compileGroupedLinear? d 0 model person columns panel
    return packTransformation ⟨.momentGrouped,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ tx (views tag rows)
  | ⟨⟨.momentShared,.symmetric⟩,d,_,_⟩ =>
    if carrier != 1 then none else
    let (tx,tag,rows) ← compileGroupedLinear? d 1 model person columns panel
    return packTransformation ⟨.momentShared,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ tx (views tag rows)
  | ⟨⟨.momentBatch,.symmetric⟩,.units d schema,_,_⟩ =>
    if carrier == 0 && !schema.discrete.all (· == .factor) then none else
    let (tx,tag,rows) ← compilePackedGroupedLinear? d schema model person columns panel carrier
    return packTransformation ⟨.momentBatch,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ tx (views tag rows)
  | _ => none

def mixedBlocks? (blocks : Value) : Option (List (Nat × List LinearTerm)) := do
  (← fitTuple? blocks).mapM fun v => do
    return (← (← v.first).as .nat, ← linearTerms? (← v.second))

def mixedKeySlots? (slots : Value) : Option (List (List Nat)) := do
  (← fitTuple? slots).mapM (·.as .natList)

def readMixedFitLayout? (tag : Value) : Option MixedFitLayout := do
  let [13,lag,panel,1] ← (← tag.first).as .natList | none
  if lag > 1 || panel > 7 then none else
  let body ← tag.second
  let p ← readFitPlanLayout? (← body.first)
  let .linear fixed := p.source | none
  let data ← body.second
  let blocks ← mixedBlocks? (← data.first)
  let slots ← mixedKeySlots? (← data.second)
  if slots.any List.isEmpty || blocks.any (fun b => b.1 > slots.length) then none else
  return ⟨fixed,blocks,lag == 1,p.factor,panel,slots⟩

def makeMixedFitLayout? (d : MomentGroupedDomain (List Nat)) (model : LinearModelSpec)
    (blocks : Value) (lag : Bool)
    (panel : Nat) (keySlots : List (List Nat)) :
    Option MixedFitLayout := do
  let fixed ← bindGroupedFixedDesign? d model true
  let l : MixedFitLayout := ⟨fixed,← mixedBlocks? blocks,lag,model.factors,panel,keySlots⟩
  if panel > 7 || fixed.fields.fields.any (·.radius < 0) || !l.validFor d then none else some l

def mixedFitLayoutValue (l : MixedFitLayout) (blocks : Value) : Value :=
  let data := Value.product blocks (.list (l.keySlots.map (.mk .natList ·)).toArray)
  .product (.mk .natList [13,l.lag.toNat,l.panel,1]) (.product (fitPlanLayoutValue l.base) data)

def mixedFitKeys? (l : MixedFitLayout) (d : MomentGroupedDomain (List Nat))
    (batch : Option MomentInputSchema) : Option (Array MomentKeyProjection) := do
  if l.blocks.any (fun (g,_) => g > l.keySlots.length) then none else
  if let some b := batch then return (← b.keyProjections? l.keySlots).val
  -- The logical reference carrier has no lane schema, but time is reserved.
  let time := d.vector.elementDomain.vector.elementDomain.time
  if l.keySlots.flatten.any (fun j => time.any (fun | .key i _ => i == j)) then none else
  l.keySlots.toArray.mapM MomentKeyProjection.compile?

/-- One ordered covariance/panel request union and one precision policy.
    Both support-specific compilers consume this same pre-release workload. -/
structure MixedFitWorkload where
  keys : Array MomentKeyProjection
  requests : Array MomentCovarianceRequest
  allocation : Option MomentPairAllocation

def mixedFitWorkload? (layout : MixedFitLayout) (d : MomentGroupedDomain (List Nat))
    (batch : Option MomentInputSchema)
    (allocation : MixedFitLayout → Option (Option MomentPairAllocation)) : Option MixedFitWorkload := do
  if layout.blocks.isEmpty then none else
  return ⟨← mixedFitKeys? layout d batch, ← layout.workload? d.vector.elementDomain.maxRows,
    ← allocation layout⟩

def MixedFitWorkload.compileRaw? (work : MixedFitWorkload) (d : MomentGroupedDomain (List Nat)) :
    Option (IndexedPersonMoments d × List (List (Nat × Rat))) := do
  let requests := work.requests.toList.map fun | .equality r => PersonMomentRequest.equality r | .lag r => .lag r
  let (program,#[rows],_) ← compileSharedPairViewsWithEval? d [requests] work.allocation false work.keys | none
  return (program,rows.toList)

def MixedFitWorkload.compileWindow? (work : MixedFitWorkload) {d : MomentGroupedDomain (List Nat)}
    (calendar : MomentPersonCalendar d) (window : MomentWindow)
    (refs : Array (MomentWindowField calendar.domain.row window)) :
    Option (IndexedPersonMoments d × List (List (Nat × Rat))) := do
  let equality ← work.requests.mapM fun request => match request with
    | .equality rows => some rows
    | .lag _ => none
  let workload : PersonFitEqualityWorkload d := ⟨.windows calendar window refs,.grouped work.keys,equality,work.allocation⟩
  workload.compile?

def mixedWindowRolesValid (l : MixedFitLayout) (pairs : List (Nat × Nat))
    (sourceFactors : Option FitFactorSet) : Bool :=
  let current := l.fixed.design.responses ++ l.blocks.flatMap (·.2.flatten)
  let categorical := (sourceFactors.elim [] (·.factors)).filterMap (fun f => pairs[f.column]?.map Prod.fst)
  !l.lag && current.all (fun (i,_) => (pairs[i]?.map Prod.snd) == some 0) &&
    (current ++ l.fixed.design.terms.flatten).all
      (fun (i,_) => pairs[i]?.all (fun (field,_) => !categorical.contains field))

def mixedWindowTag (tag : Value) (window : Option Value) : Value :=
  window.elim tag (fun header => .product (.mk .natList [12]) (.product tag header))

def mixedWindowTagParts? (tag : Value) : Option (Value × Option Value) := do
  if (← tag.first).as .natList == some [12] then
    let body ← tag.second
    return (← body.first,some (← body.second))
  else return (tag,none)

/-- Lift each window-local vocabulary back to its source field. Multiple
    offsets of one field must use the same coding (including fallback). -/
def mixedWindowFactors? (pairs : List (Nat × Nat)) (factors : Option FitFactorSet) :
    Option (Option FitFactorSet) :=
  factors.mapM fun fs => do
    let factors ← fs.factors.mapM fun f => do
      let (i,_) ← pairs[f.column]?
      return { f with column := i, name := toString i }
    let distinct := factors.eraseDups
    if !(distinct.map (·.column)).Nodup then none else some ⟨distinct⟩

/-- Bind pre-expansion fields and source vocabulary lanes, equally for
    compilation and for validating the retained sample description. -/
def bindMixedWindow? (raw : MomentGroupedDomain (List Nat)) (batch : Option MomentInputSchema)
    (header : Value) (factor : Option FitFactorSet) :
    Option ((d : MomentGroupedDomain (List Nat)) × (p : MomentPersonCalendar d) ×
      BoundPersonSample p.domain.row × Option FitFactorSet × List Nat) := do
  let spec ← personSampleSpec? header
  let root ← mixedWindowFactors? spec.refs factor
  let (d,lanes) ← match batch,root with
    | some schema,some fs => packedGroupedFactorDomain? raw schema fs
    | _,_ => some (raw,[])
  let calendar ← momentPersonCalendar? d
  let q ← spec.bind? calendar .covariance
  return ⟨d,calendar,q,root,lanes⟩

def bindMixedWindowLayout? {d : MomentGroupedDomain (List Nat)} (p : MomentPersonCalendar d)
    (q : BoundPersonSample p.domain.row) (layout : MixedFitLayout) :
    Option (MomentGroupedDomain (List Nat) × GroupedWindowSupport) := do
  let aligned := (p.groupedWindowMap q.window q.refs false).outputDomain
  let fields := q.window.fields q.refs
  if layout.blocks.isEmpty || q.spec.sample != .windows q.window.lags || q.window.lags.isEmpty ||
      !mixedWindowRolesValid layout q.spec.refs layout.factor ||
      layout.fixed.fields != layout.factor.elim fields (·.fields fields) || !layout.validFor aligned then none else
  return (aligned,⟨p.slots,q.window.lags,q.spec.refs⟩)

def rawMixedPanelSpec? (request : Value) (root : Option FitFactorSet) :
    Option (LinearModelSpec × List Nat × List (List Nat) × Nat) := do
  let model ← linearModelSpec? (← request.first)
  let (mask,person,columns) ← groupedLinearSettings? (← request.second)
  let compatible := model.factors.all fun fs => fs.factors.all fun f => root.all fun rs =>
    (rs.factors.find? (·.column == f.column)).all (· == { f with name := toString f.column })
  if mask == 0 || !compatible then none else
  return (model,person,columns,mask)

/-- A direct sum on one certified carrier. Neither block changes the other's
    support or decoder, and only the final workload is measured. -/
def appendMixedRawPanel? {D : Type} [Domain D] [DecidableEq D] [MetricSpace D SymmetricDistance]
    (mixed panel : Transformation D SymmetricDistance FloatArrayDomain (L2Distance Rat))
    (mixedTag : Value) (panelTag : GroupedLinearLayout) (rows panelRows : List (List (Nat × Rat))) :
    Option (Transformation D SymmetricDistance FloatArrayDomain (L2Distance Rat) × Value) := do
  let mixed ← TransformMomentWorkload.bind? mixed rows
  let panel ← TransformMomentWorkload.bind? panel panelRows
  let work ← mixed.append? panel
  let tag := Value.product (.mk .natList [14]) (.product mixedTag (groupedLinearTag panelTag))
  return (work.program,.product tag (.list (work.decoder.rows.map momentSparseRowValue)))

def compileMixedWindow? (raw : MomentGroupedDomain (List Nat)) (batch : Option MomentInputSchema)
    (header : Value) (model : LinearModelSpec) (blocks : Value)
    (panel : Nat) (keySlots : List (List Nat))
    (allocation : MixedFitLayout → Option (Option MomentPairAllocation))
    (rawPanel : Option Value := none) : Option Packed := do
  let ⟨d,p,q,root,lanes⟩ ← bindMixedWindow? raw batch header model.factors
  let aligned := (p.groupedWindowMap q.window q.refs false).outputDomain
  let layout ← makeMixedFitLayout? aligned model blocks false panel keySlots
  let _ ← bindMixedWindowLayout? p q layout
  let work ← mixedFitWorkload? layout aligned batch allocation
  let mapped ← match batch with
    | none => root.mapM (·.groupedRows? d)
    | some _ => some none
  let logicalFields := p.domain.row
  let expanded := root.elim d (fun fs => groupedWithFields d (fs.fields logicalFields))
  let calendar ← momentPersonCalendar? expanded
  let expand ← q.spec.bind? calendar .covariance
  let refs ← expand.bindDesign? root model.factors layout.fixed.fields
  let (program,rows) ← work.compileWindow? calendar expand.window refs
  let tag := mixedWindowTag (mixedFitLayoutValue layout blocks) (some header)
  let views := Value.product tag (.list (rows.map momentSparseRowValue).toArray)
  let request ← rawPanel.mapM (rawMixedPanelSpec? · root)
  if !request.all (fun (panel,_,_,_) =>
      let categorical := (panel.factors.elim [] (·.factors)).map (·.column)
      let numeric := layout.fixed.design.responses ++ layout.fixed.design.terms.flatten ++ layout.blocks.flatMap (·.2.flatten)
      numeric.all fun (i,_) => q.spec.refs[i]?.all (fun (j,_) => !categorical.contains j)) then none else
  let panelRoles := fun (l : GroupedLinearLayout) => l.linear.any fun p =>
    let categorical := (root.elim [] (·.factors)).map (·.column)
    (p.design.responses ++ p.design.terms.flatten).all (fun (i,_) => !categorical.contains i)
  match batch with
  | none =>
    let t ← program.program.toTransformationWithEval?
    let out ← mapped.elim (some t.val) (fun bridge => chain bridge t.val)
    let (out,views) ← match request with
      | none => some (out,views)
      | some (panelModel,person,columns,mask) => do
        let (panel,l,pr) ← compileGroupedLinear? raw 1 panelModel person columns mask true
        if !panelRoles l then none else appendMixedRawPanel? out panel tag l rows pr
    return packTransformation ⟨.momentShared,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ out (some views)
  | some schema =>
    let out ← match root with
      | none => packIndexedFitUnits? program schema
      | some fs => do
        let design ← packedFactorDesign? raw.vector.elementDomain.vector.elementDomain.row
          logicalFields calendar.domain.row schema fs lanes
        design.runUnitProgram? raw program.program program.run program.sound
    let (out,views) ← match request with
      | none => some (out,views)
      | some (panelModel,person,columns,mask) => do
        let (panel,l,pr) ← compilePackedGroupedLinear? raw schema panelModel person columns mask 1 true
        if !panelRoles l then none else appendMixedRawPanel? out panel tag l rows pr
    return packTransformation ⟨.momentBatch,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ out (some views)

/-- The request contains blocks, an explicit public key projection, and an
    optional complete-window support. Windowed covariance binds its design
    on the aligned fields and keeps the grouping key of the current row. -/
@[export odp_lean_make_mixed_fit_layout]
def ffiMakeMixedFitLayout (s : PackedSpace) (design spec scaling : Value) (mode : UInt8) : Option Packed := do
  let (blocks,keySlots,header,panel) ← match ← fitTuple? spec with
    | [blocks,slots] => some (blocks,← mixedKeySlots? slots,none,none)
    | [blocks,slots,header] => some (blocks,← mixedKeySlots? slots,some header,none)
    | [blocks,slots,header,panel] => some (blocks,← mixedKeySlots? slots,some header,some panel)
    | _ => none
  let (raw,batch) ← momentUnitSpace? s
  if !batch.all (packedUnitSchemaMatches raw) then none else
  let model ← linearModelSpec? design
  let allocation := fun layout : MixedFitLayout => do
    let index := layout.slotIndex
    let g := index.tSlot layout.residualIndex 0 0
    -- Prioritize the fixed-effect summary, excluding the response square.
    let priority := (List.range (index.tStride-1)).map (g+·)
    if let some gains := scaling.as .f64Array then
      some (some (.physical (← gains.data.mapM decodeFloat)))
    else do
      let gain ← decodeFloat (← scaling.as .float)
      pure (if gain == 1 then none else some (.priority priority gain))
  if let some h := header then
    if mode.toNat.testBit 0 then none else
    match panel with
    | none => compileMixedWindow? raw batch h model blocks (mode.toNat / 2) keySlots allocation
    | some desc =>
      if mode != 0 then none else compileMixedWindow? raw batch h model blocks 0 keySlots allocation (some desc)
  else
  let (d,factorLanes) ← match batch, model.factors with
    | some s, some fs => packedGroupedFactorDomain? raw s fs
    | _, _ => some (raw,[])
  let layout ← makeMixedFitLayout? d model blocks (mode.toNat.testBit 0) (mode.toNat / 2) keySlots
  let work ← mixedFitWorkload? layout d batch allocation
  let tag := mixedFitLayoutValue layout blocks
  let mapped ← if batch.isNone then layout.factor.mapM (·.groupedRows? d) else some none
  let target := if batch.isSome && layout.factor.isSome then groupedWithFields d layout.fixed.fields
    else mapped.elim d (·.outputDomain)
  let (indexed,rows) ← work.compileRaw? target
  let views := some (.product tag (.list (rows.map momentSparseRowValue).toArray))
  match batch with
  | none =>
    let tx ← indexed.program.toTransformationWithEval?
    let out ← mapped.elim (some tx.val) (fun bridge => chain bridge tx.val)
    return packTransformation ⟨.momentShared,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ out views
  | some schema =>
    let out ← match layout.factor with
      | none => packIndexedFitUnits? indexed schema
      | some fs => do
        let rawFields := raw.vector.elementDomain.vector.elementDomain.row
        let logicalFields := d.vector.elementDomain.vector.elementDomain.row
        let targetFields := target.vector.elementDomain.vector.elementDomain.row
        let design ← packedFactorDesign? rawFields logicalFields targetFields schema fs factorLanes
        design.runUnitProgram? raw indexed.program indexed.run indexed.sound
    return packTransformation ⟨.momentBatch,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ out views

def mixedFitValue? (l : MixedFitLayout) (data : Array Rat)
    (rows : Array (List (Nat × Rat))) (scale : UInt64) : Option Value := do
  let fit ← l.fit? data rows ((decodeFloat (Float.ofBits scale)).filter (· ≥ 0))
  let report := fit.covariance
  let out := .list #[.mk .nat fit.status, .optional (report.map fun a => .mk .nat a.rank),
    .optional (report.bind (fun a => a.condition.map (.mk .float))),
    .optional (report.bind (fun a => a.noiseRatio.map (.mk .float))),
    .optional (report.bind (fun a => a.parameters.map (fun p => .mk .f64Array ⟨p⟩))),
    .mk .bool fit.invalidMass, .mk .bool fit.fixedRank, linearDiagnosticsValue fit.diagnostics]
  return .product (.product (fitPlanLayoutValue l.base) (linearStateValue fit.fixed)) out


def mixedFitTarget? (raw : MomentGroupedDomain (List Nat)) (batch : Option MomentInputSchema)
    (root : MixedFitLayout) (support : Option GroupedWindowSupport)
    (spec : Value) : Option MixedFitLayout := do
  if spec.as .nat == some 0 then return root
  let (design,blocks,lag) ← match support, ← fitTuple? spec with
    | none, [design,blocks,lag] => some (design,blocks,lag)
    | some expected, [design,blocks,lag,header] =>
      let sample ← personSampleSpec? header
      if sample.sample == .windows expected.lags && sample.refs == expected.refs && lag.as .bool == some false then
        some (design,blocks,lag)
      else none
    | _, _ => none
  let d ← match support,batch,root.factor with
    | none,some s,some fs => (packedGroupedFactorDomain? raw s fs).map Prod.fst
    | _,_,_ => some raw
  let model ← linearModelSpec? design
  let l ← makeMixedFitLayout? d model blocks (← lag.as .bool) 0 root.keySlots
  if !support.all (fun w => mixedWindowRolesValid l w.refs root.factor) then none else
  let _ ← mixedFitKeys? l d batch
  return l

end OpenDP.Dynamic
