module

public import OpenDP.Dynamic.RowMoments
public import OpenDP.Dynamic.Noise
public import OpenDP.Transformations.MomentWorkload
public import OpenDP.Transformations.MomentBatchFactors
public import OpenDP.Transformations.MomentBatchMap
public import OpenDP.Measurements.EstimatorRows
public import OpenDP.Measurements.JointFit
public import OpenDP.Measurements.GroupedLinearFit
public import OpenDP.Measurements.LinearContrast
public import OpenDP.Measurements.LinearModelSpec

@[expose] public section

set_option warningAsError true

namespace OpenDP.Dynamic

local instance rowFitDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance rowFitMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance rowFitSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

open FloatLib.Floats.Formats.BinaryInterchange

def fitFieldsValue (d : MomentFieldDomain) : Value :=
  .list (d.fields.map fun f =>
    .product (.mk .natList [f.width,f.nonnegative.toNat]) (.mk .radius f.radius))

def fitLayoutValue (l : MomentFitLayout) : Value :=
  .product (.mk .natList ([1,l.feature,l.response.elim 0 (·+1),l.domain.maxRows,
      l.domain.vector.size.isSome.toNat,l.fullGram.toNat] ++
      (if l.responseGram then [l.fitResponse.toNat] else []))) (fitFieldsValue l.fields)

def fitTuple? (v : Value) : Option (List Value) := do
  match v with
  | .list args => return args.toList
  | _ => momentArgs? (← (← v.first).as .nat) (← v.second)

def fitDomain? (v : Value) (n fixed : Nat) : Option (MomentDatasetDomain MomentFieldDomain) := do
  let fields ← fitTuple? v
  if fixed > 1 then none else
  let fields ← fields.mapM fun f => do
    let [w,pos] ← (← f.first).as .natList | none
    let r ← (← f.second).as .radius
    if pos > 1 || r < 0 then none else return (⟨w,r,pos == 1⟩ : L2FloatRowDomain)
  return momentDatasetDomain ⟨fields.toArray⟩ n (fixed == 1)

@[export odp_lean_domain_moment_fields]
def ffiDomainMomentFields (fields : Value) (n : UInt64) (fixed : UInt8) : Option PackedDomain := do
  return ⟨.momentRows, ← fitDomain? fields n.toNat fixed.toNat⟩

@[export odp_lean_make_estimator_clip]
def ffiMakeEstimatorClip (input output : PackedSpace) (spec : Value) : Option Packed := do
  let (source,batch) ← momentRowSpace? input
  let ⟨⟨.momentRows,.symmetric⟩,target,_,_⟩ := output | none
  if source.maxRows != target.maxRows || source.vector.size != target.vector.size then none else
  let clips ← (← fitTuple? spec).mapM fun v => do
    match v.as .nat with
    | some 0 => some EstimatorClip.keep
    | some 1 => some EstimatorClip.l2
    | _ => do
      let scalar (value : Value) := value.as .float >>= decodeFloat
      if let some lo := v.first >>= scalar then
        return .interval lo (← scalar (← v.second))
      let [lo, hi, offset] ← fitTuple? v | none
      return .centered (← scalar lo) (← scalar hi) (← scalar offset)
  let fields := target.vector.elementDomain
  if let some schema := batch then
    let fixed := source.vector.size.isSome
    let raw := source.vector.elementDomain
    if source != momentDatasetDomain raw source.maxRows fixed ||
        target != momentDatasetDomain fields source.maxRows fixed ||
        schema.fields != raw.fields.toList.map (·.width) ||
        !estimatorClipsValid raw fields clips.toArray then none else
    letI : DecidablePred (Domain.member fields) := fields.memberDecidable
    if hz : Domain.member fields (estimatorZeroRow fields) then
      if hs : schema.fields = fields.fields.toList.map (·.width) then
        let f := fun row => estimatorGuardRow fields (estimatorClipRow fields clips.toArray row)
        let t := MomentBatchDomain.mapRowsWith schema raw fields source.maxRows fixed f hs
          (fun row _ => estimatorGuardRow_member fields hz (estimatorClipRow fields clips.toArray row))
        return packTransformation ⟨.momentBatch,.symmetric⟩ ⟨.momentBatch,.symmetric⟩ t
      else none
    else none
  else
    let t ← makeEstimatorClip? source fields clips.toArray
    return packTransformation ⟨.momentRows,.symmetric⟩ ⟨.momentRows,.symmetric⟩ t

def fitLayout? (v : Value) : Option MomentFitLayout := do
  let 1 :: x :: y :: n :: fixed :: full :: selection ← (← v.first).as .natList | none
  let (fitResponse,responseGram) ← match selection with
    | [] => some (y != 0,false)
    | [fit] => if fit ≤ 1 then some (fit == 1,true) else none
    | _ => none
  if full > 1 then none else
  let d ← fitDomain? (← v.second) n fixed
  let layout : MomentFitLayout :=
    ⟨d,x,if y = 0 then none else some (y-1),full == 1,fitResponse,responseGram⟩
  if layout.valid then some layout else none

def fitModels? (v : Value) : Option (List MomentFitModel) := do
  (← fitTuple? v).mapM fun m => do
    match m.as .natList with
    | some [0] => some .scaler
    | some [2,k] => some (.pca k)
    | _ =>
      let [1, standardized] ← (← m.first).as .natList | none
      let q ← decodeFloat (← (← m.second).as .float)
      if standardized > 1 || q ≤ 0 then none else
      return .ridge q (standardized == 1)

def fitStateValue : MomentFitState → Value
  | .scaler s => .product (.mk .nat 0)
    (.list #[.mk .f64Array ⟨s.mean⟩,.mk .f64Array ⟨s.variance⟩,.mk .f64Array ⟨s.scale⟩])
  | .ridge a b => .product (.mk .nat 1) (.list #[.mk .float a,.mk .f64Array ⟨b⟩])
  | .pca m vs v => .product (.mk .nat 2)
    (.list #[.mk .f64Array ⟨m⟩,.list (vs.map fun w => .mk .f64Array ⟨w⟩),.mk .f64Array ⟨v⟩])

def fitState? (v : Value) : Option MomentFitState := do
  let tag ← (← v.first).as .nat
  let args ← fitTuple? (← v.second)
  match tag,args with
  | 0,[m,v,s] => return .scaler ⟨(← m.as .f64Array).data,(← v.as .f64Array).data,(← s.as .f64Array).data⟩
  | 1,[a,b] => return .ridge (← a.as .float) (← b.as .f64Array).data
  | 2,[m,vs,v] =>
    let directions ← (← fitTuple? vs).mapM (fun w => (w.as .f64Array).map FloatArray.data)
    return .pca (← m.as .f64Array).data directions.toArray (← v.as .f64Array).data
  | _,_ => none

def fitRequestedLayout? (d : MomentDatasetDomain MomentFieldDomain) (x : Nat)
    (y : Option Nat) (responseGram : Bool) (models : List MomentFitModel) : Option MomentFitLayout :=
  let fitResponse := models.any MomentFitModel.needsResponse
  let l : MomentFitLayout := ⟨d,x,if fitResponse || responseGram then y else none,
    models.any MomentFitModel.needsGram,fitResponse,responseGram⟩
  if l.supports models then some l else none

def fitPlanRows? (p : Packed) : Option (Value × Nat × List (List (Nat × Rat))) := do
  let ⟨⟨.f64Array,.l2Rat⟩,o,_,_⟩ := p.outputSpace | none
  let width ← o.size
  let m ← p.momentViews
  let schema ← m.first
  let .list rows ← m.second | none
  let rows ← rows.toList.mapM fun row => do
    let .list entries := row | none
    entries.toList.mapM fun w => do
      let i ← (← w.first).as .nat
      let q ← momentViewRatio? (← w.second)
      if i < width then some (i,q) else none
  return (schema,width,rows)

def fitPhysicalDraw? (width : Nat) (draw : Value) : Option (Array Rat) := do
  let z ← draw.as .f64Array
  if z.size != width then none else z.data.mapM decodeFloat

def fitDecode? (width : Nat) (rows : List (List (Nat × Rat))) (v : Value) : Option FloatArray := do
  momentRoundSparseRows? (← fitPhysicalDraw? width v) rows

@[export odp_lean_fit_released_moments]
def ffiFitReleasedMoments (release specifications : Value) : Option Value := do
  let l ← fitLayout? (← release.first)
  let models ← fitModels? specifications
  if !l.supports models then none else
  let stats ← l.decode? (← (← release.second).as .f64Array)
  return .list ((← fitMomentStates? stats models).map fitStateValue).toArray

@[export odp_lean_apply_moment_fit]
def ffiApplyMomentFit (state records : Value) : Option Value := do
  let fit ← fitState? state
  let rows ← (← fitTuple? records).mapM fun r => do
    let x ← (← r.as .f64Array).data.mapM decodeFloat
    return Value.mk .f64Array ⟨← fit.apply? x⟩
  return .list rows.toArray

def fitGaussian? (p : Packed) (scale : UInt64) : Option PackedMeasurement := do
  let q ← decodeFloat (Float.ofBits scale)
  if q < 0 then none else
  (p.thenMeasurement (← ffiMakeGaussian p.outputSpace scale)).toOption

def linearTermValue (term : LinearTerm) : Value :=
  .mk .natList (term.flatMap fun (i,j) => [i,j])

def linearTerms? (v : Value) : Option (List LinearTerm) := do
  (← fitTuple? v).mapM fun term => do rowFieldRefs? (← term.as .natList)

def linearTermsValue (terms : List LinearTerm) : Value :=
  .list (terms.map linearTermValue).toArray

def linearDesignValue (d : LinearFitDesign) : Value :=
  .product (.mk .natList ((d.intercept.toNat :: d.weight.toList.flatMap (fun (i,j) => [i,j])) ++
      (if d.responseGram then [1] else [])))
    (.product (linearTermValue d.responses) (linearTermsValue d.terms))

def linearRawDesign? (v : Value) : Option LinearFitDesign := do
  let intercept :: flags ← (← v.first).as .natList | none
  if intercept > 1 then none else
  let (weight,responseGram) ← match flags with
    | [] => some (none,false)
    | [1] => some (none,true)
    | [i,j] => some (some (i,j),false)
    | [i,j,1] => some (some (i,j),true)
    | _ => none
  let rest ← v.second
  let responses ← rowFieldRefs? (← (← rest.first).as .natList)
  let terms ← linearTerms? (← rest.second)
  return ⟨responses,terms,intercept == 1,weight,responseGram⟩

def linearDesign? (v : Value) : Option LinearFitDesign :=
  (linearRawDesign? v).map LinearFitDesign.normalize

def linearRequestedLayout? (d : MomentDatasetDomain MomentFieldDomain) (design : Value) :
    Option LinearFitLayout := do
  let spec : LinearModelSpec := ⟨← linearRawDesign? design,none⟩
  return (← spec.bindDesign? d).val

def linearLayoutValue (l : LinearFitLayout) : Value :=
  .product (.mk .natList [2,l.domain.maxRows,l.domain.vector.size.isSome.toNat])
    (.product (fitFieldsValue l.fields) (linearDesignValue l.design))

def readLinearLayout? (v : Value) : Option LinearFitLayout := do
  let [2,n,fixed] ← (← v.first).as .natList | none
  let pair ← v.second
  let l : LinearFitLayout := ⟨← fitDomain? (← pair.first) n fixed, ← linearDesign? (← pair.second)⟩
  if l.valid then some l else none

def fitTaggedLayout? (schema : Value) : Option FitLayout :=
  (fitLayout? schema).map FitLayout.vector <|> (readLinearLayout? schema).map FitLayout.linear

def fitLayoutTag : FitLayout → Value
  | .vector l => fitLayoutValue l
  | .linear l => linearLayoutValue l

def designClip? (v : Value) (p : Nat) : Option DesignClip := do
  let q ← decodeFloat (← (← v.first).as .float)
  let args ← v.second
  let read (v : Value) (defaultValue : Rat) : Option (Array Rat) := do
    if v.as .nat == some 0 then some (Array.replicate p defaultValue)
    else (← v.as .f64Array).data.mapM decodeFloat
  return ⟨q, ← read (← args.first) 0, ← read (← args.second) 1⟩

def designClipValue (c : DesignClip) : Value :=
  .product (.mk .float (momentDecodeRat c.radius))
    (.product (.mk .f64Array ⟨c.center.map momentDecodeRat⟩)
      (.mk .f64Array ⟨c.scale.map momentDecodeRat⟩))

def fitFactorValue (f : FitFactor) : Value :=
  .product (.mk .natList [f.column,f.reference,f.other])
    (.list ((f.name :: f.levels).map (fun label =>
      .mk .natList (label.toUTF8.data.toList.map UInt8.toNat))).toArray)

def fitFactor? (v : Value) : Option FitFactor := do
  let [column,reference,other] ← (← v.first).as .natList | none
  let name :: levels ← (← fitTuple? (← v.second)).mapM (fun entry => do
    let bytes ← entry.as .natList
    if bytes.any (· > 255) then none else
    String.fromUTF8? ⟨(bytes.map Nat.toUInt8).toArray⟩) | none
  return ⟨column,name,levels,reference,other⟩

def fitFactorSetValue (fs : FitFactorSet) : Value :=
  match fs.factors with
  | [f] => fitFactorValue f
  | factors => .product (.mk .natList [7]) (.list (factors.map fitFactorValue).toArray)

def fitFactorSet? (v : Value) : Option FitFactorSet := do
  let factors ← if (← v.first).as .natList == some [7] then
      (← fitTuple? (← v.second)).mapM fitFactor?
    else return ⟨[← fitFactor? v]⟩
  if factors.length < 2 then none else some ⟨factors⟩

/-- Decode formula syntax without changing roles or canonicalizing terms. -/
def linearModelSpec? (v : Value) : Option LinearModelSpec := do
  let head ← v.first
  if (head.as .natList).isSome then return ⟨← linearRawDesign? v,none⟩
  else return ⟨← linearRawDesign? head,some (← fitFactorSet? (← v.second))⟩

/-- The optional payload is the penalty/clip specification for least squares. -/
def linearModelConfig? (config : Value) (responseGram : Bool) : Option (LinearModelRoles × Option Value) := do
  match config.first.bind (·.as .natList) with
  | some [10] =>
    let payload ← config.second
    let [field] ← rowFieldRefs? (← (← payload.first).as .natList) | none
    let penalty ← payload.second
    if (penalty.first.bind (·.as .natList)).any (fun t => t.head? == some 8) then none else
    return (.offset field,some penalty)
  | some [8,n] =>
    if n == 0 then none else
    let refs ← rowFieldRefs? (← (← config.second).as .natList)
    let endogenous := refs.take n
    if endogenous.length != n then none else
    return (.instrumental endogenous (refs.drop n) (n == 1 && responseGram),none)
  | some (8 :: _) => none
  | _ => return (.response,some config)

def fitPlanBaseValue (l : FitPlanLayout) : Value :=
  match l.clip with
  | none => fitLayoutTag l.source
  | some c => .product (.mk .natList [3]) (.product (fitLayoutTag l.source) (designClipValue c))

def fitPlanLayoutValue (l : FitPlanLayout) : Value :=
  match l.factor with
  | none => fitPlanBaseValue l
  | some f => .product (.mk .natList [4]) (.product (fitPlanBaseValue l) (fitFactorSetValue f))

def readFitPlanBase? (schema : Value) : Option FitPlanLayout := do
  if (← schema.first).as .natList == some [3] then
    let payload ← schema.second
    let l ← readLinearLayout? (← payload.first)
    let c ← designClip? (← payload.second) l.design.terms.length
    if !c.valid l.design then none else some ⟨.linear l,some c,none⟩
  else return ⟨← fitTaggedLayout? schema,none,none⟩

def readFitPlanLayout? (schema : Value) : Option FitPlanLayout := do
  if (← schema.first).as .natList != some [4] then readFitPlanBase? schema else
  let payload ← schema.second
  let base ← readFitPlanBase? (← payload.first)
  let f ← fitFactorSet? (← payload.second)
  let .linear l := base.source | none
  let tag := { base with factor := some f }
  let d := tag.inputDomain
  let roles := l.design.responses ++ l.design.weight.toList
  if !f.validSlot d.vector.elementDomain || f.domain d != l.domain ||
      roles.any (fun i => (i.index? d.vector.elementDomain).isNone) ||
      (roles ++ l.design.terms.flatten).any (fun i => f.factors.any (fun factor => i.1 == factor.column)) then none else
  return tag

def fitRowMapValue (m : FitRowMap) : Value :=
  let d := m.inputDomain
  .product (.mk .natList [d.maxRows,d.vector.size.isSome.toNat,m.clip.isSome.toNat,m.factor.isSome.toNat])
    (.product (fitFieldsValue d.vector.elementDomain)
      (.product (m.clip.elim (.mk .nat 0) (fun c => .product (linearTermsValue c.terms) (designClipValue c.config)))
        (m.factor.elim (.mk .nat 0) fitFactorSetValue)))

def readFitRowMap? (v : Value) : Option FitRowMap := do
  let [n,fixed,clipped,factored] ← (← v.first).as .natList | none
  let payload ← v.second
  let d ← fitDomain? (← payload.first) n fixed
  let wire ← payload.second
  let clip ← match clipped, ← wire.first with
    | 0, v => if v.as .nat == some 0 then some none else none
    | 1, cfg => do
      let terms := (← linearTerms? (← cfg.first)).map normalizeLinearTerm
      some (some ⟨terms,← designClip? (← cfg.second) terms.length⟩)
    | _,_ => none
  let factor ← match factored, ← wire.second with
    | 0, v => if v.as .nat == some 0 then some none else none
    | 1, cfg => (fitFactorSet? cfg).map some
    | _,_ => none
  let m : FitRowMap := ⟨d,clip,factor⟩
  if m.mapped && m.valid then some m else none

def jointFitLayoutValue (joint : JointFitLayout) : Value :=
  let layouts := .list (joint.layouts.map linearLayoutValue).toArray
  match joint.mapping, joint.vector with
  | some mapping, _ => .product (.mk .natList [6,3]) (.product (fitRowMapValue mapping) layouts)
  | none, some vector => .product (.mk .natList [6,2]) (.product (fitLayoutValue vector) layouts)
  | none, none => .product (.mk .natList [6]) layouts

def readJointFitLayout? (schema : Value) : Option JointFitLayout := do
  let header ← (← schema.first).as .natList
  let payload ← schema.second
  let (mapping,vector,items) ← match header with
    | [6] => some (none,none,payload)
    | [6,2] => some (none,some (← fitLayout? (← payload.first)),← payload.second)
    | [6,3] => some (some (← readFitRowMap? (← payload.first)),none,← payload.second)
    | _ => none
  let layouts ← (← fitTuple? items).mapM readLinearLayout?
  let joint : JointFitLayout := ⟨layouts,mapping,vector⟩
  if joint.valid then some joint else none

def fitRowBlockSchema : FitRowBlock → Value
  | .single l => fitPlanLayoutValue l
  | .joint l => jointFitLayoutValue l

def fitRowBlocksValue (blocks : List FitRowBlock) : Value :=
  .product (.mk .natList [6,4]) (.list (blocks.map fitRowBlockSchema).toArray)

def readFitRowBlocks? (v : Value) : Option (List FitRowBlock) := do
  if (← v.first).as .natList != some [6,4] then none else
  let blocks ← (← fitTuple? (← v.second)).mapM fun schema =>
    ((readFitPlanLayout? schema).map FitRowBlock.single) <|> ((readJointFitLayout? schema).map FitRowBlock.joint)
  let head :: _ :: _ := blocks | none
  let input ← head.inputDomain?
  if blocks.all (fun b => b.inputDomain? == some input) then some blocks else none

def packedFactorInput? (d : MomentDatasetDomain MomentFieldDomain) (s : MomentInputSchema)
    (tag : FitRowMap) : Option (Transformation MomentBatchDomain SymmetricDistance
      (MomentDatasetDomain MomentFieldDomain) SymmetricDistance) := do
  let fs ← tag.factor
  makePackedFactorRows? d tag.inputDomain s fs (← s.factorLanesFor? (fs.factors.map (·.column)))

/-- Bind all blocks to one packed operand layout. Even a block without a
    factor expansion can refer to a marker supplied by another block. -/
def fitRowBlocksInput? (raw logical : MomentDatasetDomain MomentFieldDomain) (s : MomentInputSchema)
    (blocks : List FitRowBlock) : Option (MomentBatchRowMap s raw.vector.elementDomain
      logical.vector.elementDomain) := do
  if s.factorLanes.isEmpty then
    if h : raw = logical then return h ▸ MomentBatchRowMap.identity s raw.vector.elementDomain
    else none
  else
    if raw.maxRows != logical.maxRows || raw.vector.size != logical.vector.size then none else
    let factors := ((blocks.flatMap FitRowBlock.factors).eraseDups).mergeSort (·.column ≤ ·.column)
    packedFactorMarkers? raw.vector.elementDomain logical.vector.elementDomain s ⟨factors⟩
      (← s.factorLanesFor? (factors.map (·.column)))

def fitInputMatches (d logical : MomentDatasetDomain MomentFieldDomain) (batch : Option MomentInputSchema)
    (tag : Option FitRowMap) : Bool :=
  d == logical || ((do packedFactorInput? d (← batch) (← tag)) : Option _).isSome

def fitPlan? (p : Packed) : Option (FitPlanLayout × Value × Nat × List (List (Nat × Rat))) := do
  let (d,batch) ← momentRowSpace? p.inputSpace
  let (schema,width,rows) ← fitPlanRows? p
  let l ← readFitPlanLayout? schema
  if !fitInputMatches d l.inputDomain batch (some l.rowMap) || rows.length != l.moments.summaryLayout.width then none else
  return (l,schema,width,rows)

def jointFitPlan? (p : Packed) : Option (JointFitLayout × Value × Nat × List (List (Nat × Rat))) := do
  let (d,batch) ← momentRowSpace? p.inputSpace
  let (schema,width,rows) ← fitPlanRows? p
  let joint ← readJointFitLayout? schema
  let logical ← joint.inputDomain?
  if !fitInputMatches d logical batch joint.mapping || rows.length != joint.monomials.length then none else
  return (joint,schema,width,rows)

def fitConsumers? (d : MomentDatasetDomain MomentFieldDomain) (specifications : Value) :
    Option FitConsumers := do
  let (x,y,selection,allowUnavailable) ← match (← specifications.first).as .natList with
    | some [x,y,g] => some (x,y,g,false)
    | some [x,y,g,1] => some (x,y,g,true)
    | _ => none
  if selection > 1 then none else
  let args ← specifications.second
  let models ← fitModels? (← args.first)
  let formulas ← (← fitTuple? (← args.second)).mapM fun spec => do
    let model ← linearModelSpec? (← spec.first)
    let (roles,config) ← linearModelConfig? (← spec.second) model.design.responseGram
    match ← model.bind? d roles with
    | .instrumental reduced structural =>
      return (⟨reduced.val,.iv structural.val,none,model.factors,false⟩ : LinearFitConsumer)
    | .leastSquares layout offset =>
        let l := layout.val
        let config ← config
        let matrixHeader (v : Value) := v.first.bind (·.as .natList) == some [9]
        let (penalty,clip) ← if (config.as .float).isSome || matrixHeader config then some (config,none)
          else do
            let c ← designClip? (← config.second) l.design.terms.length
            if !c.valid l.design then none else some (← config.first,some c)
        let estimator : LinearEstimator ← if matrixHeader penalty then do
            let rows ← (← fitTuple? (← penalty.second)).mapM fun row => do
              (← row.as .f64Array).data.mapM decodeFloat
            if validQuadraticPenalty l.design.terms.length rows.toArray then some (.quadratic rows.toArray) else none
          else do
            let q ← decodeFloat (← penalty.as .float)
            if q < 0 then none else some (.leastSquares q)
        return (⟨l,estimator,clip,model.factors,offset⟩ : LinearFitConsumer)
  let vector ← if models.isEmpty then do
    if x != 0 || y != 0 || formulas.isEmpty then none else some none
  else
    let response := if y == 0 then none else some (y-1)
    let responseGram := selection == 1 && (formulas.isEmpty || response.isSome)
    (fitRequestedLayout? d x response responseGram models).map (fun l => some (l,models))
  return ⟨vector,formulas,allowUnavailable⟩

/-- Project the typed fit requests into the existing public dictionary syntax. -/
def fitRequestValue : RowMomentRequest → Value
  | .fields bs =>
    .product (.list (bs.map fun b =>
      .product (.mk .natList (b.parameters.1 :: b.fields)) (.mk .float b.parameters.2.1)).toArray)
      (.list #[])
  | .polynomials ps =>
    .product (.list #[]) (linearTermsValue (ps.map fun p => p.flatMap (·.factors)))
  | _ => .product (.list #[]) (.list #[])

def fitConsumerTags (consumers : FitConsumers) : Value :=
  .list (consumers.linear.map fun c =>
    Value.product (fitPlanLayoutValue c.tag) (fitPlanLayoutValue c.outputTag)).toArray

/-- Describe formula consumers for host labels without choosing a covering workload. -/
@[export odp_lean_fit_consumer_tags]
def ffiFitConsumerTags (s : PackedSpace) (specifications : Value) : Option Value := do
  let (d,_) ← momentRowSpace? s
  return fitConsumerTags (← fitConsumers? d specifications)

@[export odp_lean_fit_plan_info]
def ffiFitPlanInfo (s : PackedSpace) (specifications : Value) (includeRequests : UInt8) : Option Value := do
  let (d,_) ← momentRowSpace? s
  let consumers ← fitConsumers? d specifications
  let designs := fitConsumerTags consumers
  if let some block := consumers.rowBlock? then
    let workload ← block.workload?
    let requests := if includeRequests == 1 || (includeRequests == 2 && workload.mapping.isSome) then
      workload.requests.map fitRequestValue else []
    return .product (fitRowBlockSchema block) (.product designs (.list requests.toArray))
  let blocks ← consumers.rowBlocks?
  let schema := fitRowBlocksValue blocks
  let _ ← readFitRowBlocks? schema
  return .product schema (.product designs (.list #[]))

/-- Describe a projection target without planning or certifying a physical workload.
    An IV target defaults to the reduced design; the structural read is explicit. -/
@[export odp_lean_fit_projection_target]
def ffiFitProjectionTarget (s : PackedSpace) (specifications : Value) (structural : UInt8) : Option Value := do
  let (d,_) ← momentRowSpace? s
  let c ← fitConsumers? d specifications
  if structural > 1 then none else
  if let (none,[linear]) := (c.vector,c.linear) then
    let tag := match linear.estimator with
      | .iv _ => if structural == 1 then linear.outputTag else linear.tag
      | _ => linear.tag
    return fitPlanLayoutValue tag
  (c.coveringLayout?).map fitPlanLayoutValue

def linearViewRows? (p : Packed) (terms : List LinearTerm) : Option (List (List (Nat × Rat))) := do
  let ⟨domain,physical,basis⟩ ← p.rowMomentTerms
  checkFitMomentRows? physical basis (← terms.mapM (linearCoordinate? domain))

/-- Read a logical row-moment request from an existing certified workload. -/
@[export odp_lean_decode_row_moment_request]
def ffiDecodeRowMomentRequest (p : Packed) (request release : Value) : Option Value := do
  let ⟨⟨.f64Array,.l2Rat⟩,o,_,_⟩ := p.outputSpace | none
  let ⟨domain,physical,basis⟩ ← p.rowMomentTerms
  let blocks ← (← rowMomentRequest? request).compile? domain true
  let rows ← checkFitMomentRows? physical basis (blocks.flatMap CertifiedMomentBlock.terms)
  return .mk .f64Array (← fitDecode? (← o.size) rows release)

def fitLayoutViews? (p : Packed) (l : FitLayout) : Option Value := do
  let (d,_) ← momentRowSpace? p.inputSpace
  if l.domain != d then none else
  let rows ← linearViewRows? p l.summaryLayout.monomials
  return .list (rows.map momentSparseRowValue).toArray

/-- Check actual factor identities in the workload's own coordinates. -/
@[export odp_lean_bind_fit_layout]
def ffiBindFitLayout (p : Packed) (schema : Value) : Option Packed := do
  if let some joint := readJointFitLayout? schema then
    let (d,_) ← momentRowSpace? p.inputSpace
    if joint.domain? != some d || joint.mapping.isSome then none else
    let rows ← linearViewRows? p joint.monomials
    return p.withMomentViews (.product schema (.list (rows.map momentSparseRowValue).toArray))
  let l ← fitTaggedLayout? schema
  return p.withMomentViews (.product (fitLayoutTag l) (← fitLayoutViews? p l))

def fitSchemaRowMap? (schema : Value) : Option FitRowMap :=
  (readJointFitLayout? schema).bind (·.mapping) <|> (readFitPlanLayout? schema).map (·.rowMap)

def indexedDesignRows? (raw : MomentDatasetDomain MomentFieldDomain) (s : MomentInputSchema)
    (tag : FitRowMap) : Option Packed := do
  let logical := tag.inputDomain
  if raw.maxRows != logical.maxRows || raw.vector.size != logical.vector.size ||
      (raw.vector.size.isSome && raw.vector.size != some raw.maxRows) then none else
  let markers ← if tag.factor.isSome && !s.factorLanes.isEmpty then do
    let fs ← tag.factor
    packedFactorMarkers? raw.vector.elementDomain logical.vector.elementDomain s fs
      (← s.factorLanesFor? (fs.factors.map (·.column)))
  else if h : raw = logical then
    some (h ▸ MomentBatchRowMap.identity s raw.vector.elementDomain)
  else none
  let expanded ← if let some fs := tag.factor then do
    let rec append {d} (m : MomentBatchRowMap s raw.vector.elementDomain d) (fs : List FitFactor) :
        Option ((target : MomentFieldDomain) × MomentBatchRowMap s raw.vector.elementDomain target) :=
      match fs with
      | [] => some ⟨d,m⟩
      | f :: rest => do append (← f.appendBatch? m) rest
    append markers fs.factors
  else some ⟨_,markers⟩
  let ⟨_fields,m⟩ := expanded
  let pack {target} (m : MomentBatchRowMap s raw.vector.elementDomain target) := do
    let t := m.toTransformation raw.maxRows raw.vector.size.isSome
    if t.inputDomain != .rows raw s || t.outputDomain != tag.outputDomain then none else
    some (packTransformation ⟨.momentBatch,.symmetric⟩ ⟨.momentRows,.symmetric⟩ t none none
      (some (.design m raw.maxRows raw.vector.size.isSome)))
  if let some c := tag.clip then
    if hr : 0 ≤ c.config.radius then
      pack (m.append (c.config.field c.terms.length) (designTermsRow c.terms c.config)
        (fun row => designTermsRow_member c.terms c.config row hr))
    else none
  else pack m

/-- Keep the public logical-row output of explicit design maps, without
    constructing intermediate raw, marker, or expanded row lists. -/
def packedDesignRows? (raw : MomentDatasetDomain MomentFieldDomain) (s : MomentInputSchema)
    (tag : FitRowMap) : Option Packed := do
  let logical := tag.inputDomain
  let markers ← if tag.factor.isSome && !s.factorLanes.isEmpty then do
    let fs ← tag.factor
    if raw.maxRows != logical.maxRows || raw.vector.size != logical.vector.size then none else
    packedFactorRow? raw.vector.elementDomain logical.vector.elementDomain s fs
      (← s.factorLanesFor? (fs.factors.map (·.column)))
  else if h : raw = logical then
    some ⟨Prod.snd,fun _ hx => h ▸ hx⟩
  else none
  let ⟨marker,validMarker⟩ := markers
  let fields := tag.factorDomain.vector.elementDomain
  let expanded : {row : (List Nat × Array FloatArray) → Array FloatArray //
      ∀ x, Domain.member raw.vector.elementDomain x.2 → Domain.member fields (row x)} ←
    match h : tag.factor with
    | none => some ⟨marker,by simpa [fields,FitRowMap.factorDomain,h] using validMarker⟩
    | some fs =>
      if hf : ∀ f ∈ fs.factors, f.other < f.width then
        some ⟨fun x => fs.append (marker x),fun x hx => by
          simpa [fields,FitRowMap.factorDomain,h,FitFactorSet.domain,momentDatasetDomain] using
            fs.append_member _ _ (validMarker x hx) hf⟩
      else none
  let pack (d : MomentFieldDomain) (row : (List Nat × Array FloatArray) → Array FloatArray)
      (valid : ∀ x, Domain.member raw.vector.elementDomain x.2 → Domain.member d (row x)) := do
    let t := MomentBatchDomain.designRowsWith s raw d row valid
    if t.outputDomain != tag.outputDomain then none else
    some (packTransformation ⟨.momentBatch,.symmetric⟩ ⟨.momentRows,.symmetric⟩ t none)
  if let some c := tag.clip then
    if hr : 0 ≤ c.config.radius then
      pack ⟨fields.fields.push (c.config.field c.terms.length)⟩
        (fun x => let row := expanded.val x; row.push (designTermsRow c.terms c.config row))
        (fun x hx => momentAppendField_member _ _ _ _ (expanded.property x hx)
          (designTermsRow_member c.terms c.config _ hr))
    else none
  else pack fields expanded.val expanded.property

/-- Only this certified constructor attaches the design tag to a row map.
    Ordinary transformation composition drops moment-view metadata. -/
@[export odp_lean_make_design_rows]
def ffiMakeDesignRows (s : PackedSpace) (schema : Value) : Option Packed := do
  let (raw,batch) ← momentRowSpace? s
  let tag ← fitSchemaRowMap? schema
  if !tag.mapped || !tag.valid then none else
  if let some b := batch then
    return (← indexedDesignRows? raw b tag <|> packedDesignRows? raw b tag).withMomentViews schema
  let d := raw
  if tag.inputDomain != d then none else
  let build t := packTransformation ⟨.momentRows,.symmetric⟩ ⟨.momentRows,.symmetric⟩ t none
  let factor ← tag.factor.mapM fun f => return build (← f.makeRows? d)
  let clip ← tag.clip.mapM fun c => do
    if h : 0 ≤ c.config.radius then
      some (build (makeDesignTermsRows tag.factorDomain c.terms c.config h))
    else none
  let p ← match factor,clip with
    | some a,some b => (a.chain b).toOption
    | some a,none | none,some a => some a
    | none,none => none
  return p.withMomentViews schema

def mappedFitMomentRows? (p : Packed) (tag : FitRowMap) (terms : List LinearTerm) :
    Option (List (List (Nat × Rat))) := do
  let (some fs,none) := (tag.factor,tag.clip) | linearViewRows? p terms
  let ⟨fields,physical,_⟩ ← p.rowMomentTerms
  let source := tag.inputDomain.vector.elementDomain
  if let [f] := fs.factors then
    if hf : fields = f.fields source then
      if ho : f.other < f.width then factorViewRows? f source ho (hf ▸ physical) terms else none
    else none
  else if hf : fields = fs.fields source then
    if ho : ∀ f ∈ fs.factors, f.other < f.width then
      factorSetViewRows? fs source ho (hf ▸ physical) terms
    else none
  else none

/-- Read the fitted views from the physical terms of a checked mapped design. -/
def mappedFitViews? (p : Packed) (d : MomentDatasetDomain MomentFieldDomain) (schema : Value) :
    Option Value := do
  let (tag,terms,output) ← if let some joint := readJointFitLayout? schema then do
      pure (← joint.mapping,joint.monomials,schema)
    else do
      let tag ← readFitPlanLayout? schema
      pure (tag.rowMap,tag.moments.summaryLayout.monomials,fitPlanLayoutValue tag)
  if d != tag.outputDomain then none else
  let rows ← mappedFitMomentRows? p tag terms
  return .product output (.list (rows.map momentSparseRowValue).toArray)

def fuseMappedRowExecution? {i j k l : SpaceKey} {t : i.PureTrans j} {u : k.PureTrans l}
    (design : RowExecution i j t) (reduce : RowExecution k l u) : Option Packed :=
  match design, reduce with
  | @RowExecution.design _ _ target m n fixed, .reduce d blocks t sound =>
    if h : d = target then
      let blocks' : List (CertifiedMomentBlock target) := h ▸ blocks
      if ht : t.inputDomain = (m.toTransformation n fixed).outputDomain then
        some (packTransformation ⟨.momentBatch,.symmetric⟩ ⟨.f64Array,.l2Rat⟩
          (m.lift n fixed blocks' t ht (by subst d; exact sound)))
      else none
    else none
  | _, _ => none

@[export odp_lean_bind_mapped_fit_layout]
def ffiBindMappedFitLayout (rowMap p : Packed) (schema : Value) : Option Packed := do
  if (rowMap.input.domain != .momentRows && rowMap.input.domain != .momentBatch) ||
      rowMap.output.domain != .momentRows then none else
  let ⟨⟨.momentRows,.symmetric⟩,d,_,_⟩ := p.inputSpace | none
  let origin ← rowMap.momentViews
  if let some joint := readJointFitLayout? schema then
    let tag ← joint.mapping
    let origin ← (readJointFitLayout? origin).bind (·.mapping)
    if origin != tag then failure
  else
    let tag ← readFitPlanLayout? schema
    let origin ← readFitPlanLayout? origin
    if !origin.sameDesignRows tag then failure
  let views ← mappedFitViews? p d schema
  let chained ← (rowMap.chain p).toOption
  let fused := do
    let ⟨_,design,_⟩ ← rowMap.rowExecution
    let ⟨_,reduce,_⟩ ← p.rowExecution
    fuseMappedRowExecution? design reduce
  return ((fused.getD chained).withRowMomentTerms p).withMomentViews views

def packMappedFitLayout? (raw : MomentDatasetDomain MomentFieldDomain) (s : MomentInputSchema)
    (workload : FitRowWorkload) (schema : Value) (extra : Bool) : Option Packed := do
  let tag ← workload.mapping
  let fields := tag.factorDomain.vector.elementDomain
  let d := workload.domain
  if tag.outputDomain != d || raw.maxRows != d.maxRows || raw.vector.size != d.vector.size ||
      (raw.vector.size.isSome && raw.vector.size != some raw.maxRows) then none else
  let m ← if let some fs := tag.factor then do
      let lanes ← s.factorLanesFor? (fs.factors.map (·.column))
      packedFactorDesign? raw.vector.elementDomain tag.inputDomain.vector.elementDomain fields s fs lanes
    else if h : raw.vector.elementDomain = fields then
      some (h ▸ MomentBatchRowMap.identity s raw.vector.elementDomain)
    else none
  let pack {target} (m : MomentBatchRowMap s raw.vector.elementDomain target) :=
    if h : target = d.vector.elementDomain then
      packPlannedRowMoments? d workload.requests false extra (.mapped (h ▸ m))
    else none
  let p ← if let some c := tag.clip then
      if h : 0 ≤ c.config.radius then
        pack (m.append (c.config.field c.terms.length) (designTermsRow c.terms c.config)
          (fun row => designTermsRow_member c.terms c.config row h))
      else none
    else pack m
  return p.withMomentViews (← mappedFitViews? p d schema)

def planFitRowBlock? (block : FitRowBlock) (workload : FitRowWorkload) :
    Option (PlannedRowMoments workload.domain × List (List (Nat × Rat))) := do
  let schema := fitRowBlockSchema block
  let d := workload.domain
  let plan@⟨p,t⟩ ← planCertifiedRowMoments? d workload.requests false
  let packed := packTransformation ⟨.momentRows,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t.val none
    (some ⟨d.vector.elementDomain,p.terms,p.basis⟩)
  let bound ← if workload.mapping.isSome then
    some (packed.withMomentViews (← mappedFitViews? packed d schema))
    else ffiBindFitLayout packed schema
  let (_,_,rows) ← fitPlanRows? bound
  return (plan,rows)

def compileFitRowBlock? (block : FitRowBlock) :
    Option (TransformMomentWorkload (MomentDatasetDomain MomentFieldDomain) SymmetricDistance) := do
  let workload ← block.workload?
  let (⟨_,t⟩,rows) ← planFitRowBlock? block workload
  let input := workload.inputDomain
  if let some map := workload.mapping then
    let a ← map.factor.elim (some (OpenDP.identity input .unit trivial)) (·.makeRows? input)
    let b ← map.clip.mapM fun c =>
      if h : 0 ≤ c.config.radius then some (makeDesignTermsRows map.factorDomain c.terms c.config h) else none
    let connect (l r : Transformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
        (MomentDatasetDomain MomentFieldDomain) SymmetricDistance) :=
      if h : l.outputDomain = r.inputDomain then some (chainCompatible l r h rfl) else none
    let a ← b.elim (some a) (connect a)
    if h : a.outputDomain = t.val.inputDomain then
      return ← TransformMomentWorkload.bind? (chainCompatible a t.val h rfl) rows
    else none
  TransformMomentWorkload.bind? t.val rows

def appendFitBlockFactors? {s raw logical} (fs : FitFactorSet)
    (m : MomentBatchRowMap s raw logical) : Option ((target : MomentFieldDomain) × MomentBatchRowMap s raw target) := do
  if !fs.validSlot logical then none else
  fs.factors.foldlM (init := ⟨logical,m⟩) fun ⟨current,reader⟩ f => do
    return ⟨f.fields current,← f.appendBatch? reader⟩

def compilePackedFitRowBlock? (raw logical : MomentDatasetDomain MomentFieldDomain)
    (block : FitRowBlock) {s : MomentInputSchema}
    (input : MomentBatchRowMap s raw.vector.elementDomain logical.vector.elementDomain) :
    Option (TransformMomentWorkload MomentBatchDomain SymmetricDistance) := do
  let workload ← block.workload?
  if h : logical = workload.inputDomain then
    let (⟨p,t⟩,rows) ← planFitRowBlock? block workload
    let d := workload.domain
    let input := h ▸ input
    let lift {target} (m : MomentBatchRowMap s raw.vector.elementDomain target) := do
      if eq : target = d.vector.elementDomain then
        if hd : t.val.inputDomain = momentDatasetDomain d.vector.elementDomain raw.maxRows raw.vector.size.isSome then
          let t' := (eq ▸ m : MomentBatchRowMap s raw.vector.elementDomain d.vector.elementDomain).lift
            raw.maxRows raw.vector.size.isSome p.blocks t.val hd t.property
          if t'.inputDomain = MomentBatchDomain.rows raw s then
            TransformMomentWorkload.bind? t' rows
          else none
        else none
      else none
    if let some map := workload.mapping then
      let input ← if hd : map.inputDomain = workload.inputDomain then
        some (hd.symm ▸ input : MomentBatchRowMap s raw.vector.elementDomain map.inputDomain.vector.elementDomain)
        else none
      let ⟨_,factor⟩ ← map.factor.elim (some ⟨_,input⟩) (fun fs => appendFitBlockFactors? fs input)
      if let some c := map.clip then
        if hr : 0 ≤ c.config.radius then
          lift (factor.append (c.config.field c.terms.length) (designTermsRow c.terms c.config)
            (fun row => designTermsRow_member c.terms c.config row hr))
        else none
      else lift factor
    else lift input
  else none

/-- Concatenate certified blocks and rebase their decoder rows. Extra
    monomials need a specific coordinate system and are not broadcast. -/
def makeFitRowBlocks? (s : PackedSpace) (blocks : List FitRowBlock) (extra : Value) : Option Packed := do
  if !(← linearTerms? extra).isEmpty then none else
  let (input,batch) ← momentRowSpace? s
  let views (layout : MomentReleaseLayout) :=
    some (.product (fitRowBlocksValue blocks) (.list (layout.rows.map momentSparseRowValue)))
  let o : SpaceKey := ⟨.f64Array,.l2Rat⟩
  match batch with
  | none =>
    let head :: rest ← blocks.mapM compileFitRowBlock? | none
    let work ← rest.foldlM TransformMomentWorkload.append? head
    if input == work.program.inputDomain then
      some (packTransformation ⟨.momentRows,.symmetric⟩ o work.program (views work.decoder))
    else none
  | some b =>
    let logical ← (← blocks.head?).inputDomain?
    let reader ← fitRowBlocksInput? input logical b blocks
    let head :: rest ← blocks.mapM (fun block => compilePackedFitRowBlock? input logical block reader) | none
    let work ← rest.foldlM TransformMomentWorkload.append? head
    return packTransformation ⟨.momentBatch,.symmetric⟩ o work.program (views work.decoder)

@[export odp_lean_make_fit_layout]
def ffiMakeFitLayout (s : PackedSpace) (schema extra : Value) : Option Packed := do
  if let some blocks := readFitRowBlocks? schema then return ← makeFitRowBlocks? s blocks extra
  let (raw,batch) ← momentRowSpace? s
  let block ← (readJointFitLayout? schema).map FitRowBlock.joint <|>
    (readFitPlanLayout? schema).map FitRowBlock.single
  let terms ← linearTerms? extra
  let workload := (← block.workload?).withExtras terms
  let extra := !terms.isEmpty
  if let (some b, some map) := (batch, workload.mapping) then
    if (if map.factor.isSome then !b.factorLanes.isEmpty else map.clip.isSome) then
      return ← packMappedFitLayout? raw b workload schema extra
  if raw != workload.inputDomain then none else
  let p ← packPlannedRowMoments? workload.domain workload.requests false extra
    (if workload.mapping.isSome then .logical else batch.elim .logical .batch)
  if workload.mapping.isSome then ffiBindMappedFitLayout (← ffiMakeDesignRows s schema) p schema
  else ffiBindFitLayout p schema

def linearPenalties? (v : Value) : Option (List Rat) := do
  let penalties ← (← v.as .f64Array).data.toList.mapM decodeFloat
  if penalties.isEmpty || penalties.any (· < 0) then none else some penalties

def linearStateValue (s : LinearFitState) : Value :=
  .product (.mk .nat s.rank) (.product (.mk .f64Array ⟨s.intercept⟩)
    (.list (s.coefficients.map (fun b => .mk .f64Array ⟨b⟩))))

def groupedLinearTag (l : GroupedLinearLayout) : Value :=
  let modes := match l.window with
    | none => []
    | some w => [w.slots,w.lags.length] ++ w.lags ++ w.refs.flatMap (fun (i,h) => [i,h])
  .product (.mk .natList ([15,l.rowCap,l.carrier,l.panel] ++ modes))
    (.product (.product (.mk .natList l.person)
      (.list (l.columns.map (Value.mk .natList)).toArray)) (fitPlanLayoutValue l.base))

def readGroupedLinearTag? (v : Value) : Option GroupedLinearLayout := do
  let some (15 :: b :: carrier :: panel :: rest) := (← v.first).as .natList | none
  let window ← match rest with
    | [] => some none
    | slots :: count :: fields => do
      let refs ← rowFieldRefs? (fields.drop count)
      some (some ⟨slots,fields.take count,refs⟩)
    | _ => none
  let payload ← v.second
  let names ← payload.first
  let person ← (← names.first).as .natList
  let columns ← (← fitTuple? (← names.second)).mapM (·.as .natList)
  let base ← readFitPlanLayout? (← payload.second)
  let l : GroupedLinearLayout := ⟨base,person,columns,b,carrier,panel,window⟩
  if l.valid then some l else none

def groupedFitPlan? (p : Packed) :
    Option (GroupedLinearLayout × Value × Nat × List (List (Nat × Rat))) := do
  let (schema,width,rows) ← fitPlanRows? p
  let l ← readGroupedLinearTag? schema
  if rows.length != l.width then none else
  let carrier := if l.carrier == 0 then DomainKey.momentGrouped else .momentShared
  if !(p.input.domain == carrier || p.input.domain == .momentBatch) ||
      p.input.metric != .symmetric then none else
  return (l,schema,width,rows)

def groupedPanelStatesValue? (l : GroupedLinearLayout) (read : Nat → Option Rat) : Option Value := do
  let states ← l.panelStates? read
  return .list (states.toArray.map fun state =>
    .optional (state.map fun fit => .product (groupedLinearTag l) (linearStateValue fit)))

def roundedPathValue? (values : List (Option Value)) (multiple : Bool) : Option Value := do
  let values ← if multiple then some (values.map Value.optional) else values.mapM id
  return .list values.toArray

def groupedLinearStatesValue? (l : GroupedLinearLayout) (slots : Array (Option Rat)) (alphas : List Rat) :
    Option Value := do
  if l.panel != 0 then
    if alphas != [0] || slots.size != l.width then none else
    groupedPanelStatesValue? l (fun i => slots[i]?.join)
  else do
    let states ← l.fixedStates? slots alphas
    roundedPathValue? (states.map (Option.map fun fit => .product (groupedLinearTag l) (linearStateValue fit)))
      (alphas.length > 1)

def fitDecodedRelease? (schema : Value) (layout : MomentReleaseLayout) (v : Value) : Option Value := do
  return .product schema (.mk .f64Array (← layout.rounded? (← v.as .f64Array)))

def checkedFitRowBlocks? (p : Packed) :
    Option (MomentDatasetDomain MomentFieldDomain × FitSummaryReader × Value × Nat × List (List (Nat × Rat))) := do
  let (raw,batch) ← momentRowSpace? p.inputSpace
  let (schema,width,rows) ← fitPlanRows? p
  let blocks ← readFitRowBlocks? schema
  let d ← (← blocks.head?).inputDomain?
  if raw != d && !batch.any (fun s => (fitRowBlocksInput? raw d s blocks).isSome) then none else
  let reader ← fitRowBlocksReader? blocks
  if rows.length != reader.width then none else
  return (d,reader,schema,width,rows)

/-- Every retained fit carries its physical draw and any rounded cache. -/
def fitRetainedReleaseValue (cache : Option Value) (draw : Value) : Value :=
  .product (.optional cache) draw

inductive RoundedFitReader where
  | row (reader : FitSummaryReader)
  | grouped (layout : GroupedLinearLayout)

def RoundedFitReader.width : RoundedFitReader → Nat
  | .row r => r.width
  | .grouped l => l.width

/-- Root coverage is checked against the transformation's input space and
    decoder. A rounded cache is bound separately, in its own visible schema. -/
inductive RoundedFitRootKind where
  | single (layout : FitPlanLayout)
  | grouped (layout : GroupedLinearLayout)
  | collection (domain : MomentDatasetDomain MomentFieldDomain) (reader : FitSummaryReader)

structure BoundRoundedFitRoot where
  kind : RoundedFitRootKind
  schema : Value
  release : MomentReleaseLayout

def bindRoundedFitRoot? (p : Packed) : Option BoundRoundedFitRoot := do
  if let some (l,schema,width,rows) := fitPlan? p then
    return ⟨.single l,schema,⟨width,rows.toArray⟩⟩
  if let some (l,schema,width,rows) := groupedFitPlan? p then
    return ⟨.grouped l,schema,⟨width,rows.toArray⟩⟩
  if let some (l,schema,width,rows) := jointFitPlan? p then
    return ⟨.collection (← l.inputDomain?) (← l.summaryReader?),schema,⟨width,rows.toArray⟩⟩
  let (domain,reader,schema,width,rows) ← checkedFitRowBlocks? p
  return ⟨.collection domain reader,schema,⟨width,rows.toArray⟩⟩

abbrev RoundedFitTarget := FitPlanLayout ⊕ GroupedLinearLayout

def RoundedFitReader.select? (source : RoundedFitReader) (target : RoundedFitTarget) :
    Option (List Nat) :=
  match source,target with
  | .row r,.inl t => (r.select t).map (List.map Fin.val)
  | .grouped l,.inr t => l.select? t
  | _,_ => none

/-- Bind the visible rounded cache, not the physical draw. Unavailable slots
    remain local to the consumers that read them. -/
abbrev BoundRoundedFitRelease := BoundMomentRelease RoundedFitReader .rounded

def bindRoundedFitRelease? (release : Value) : Option BoundRoundedFitRelease := do
  let schema ← release.first
  let reader ← if let some l := readGroupedLinearTag? schema then some (.grouped l)
    else if let some joint := readJointFitLayout? schema then joint.summaryReader?.map RoundedFitReader.row
    else if let some blocks := readFitRowBlocks? schema then (fitRowBlocksReader? blocks).map RoundedFitReader.row
    else (readFitPlanLayout? schema).map (fun l => RoundedFitReader.row l.summaryReader)
  let slots ← (← release.second).as .f64Array
  if slots.size != reader.width || !slots.data.all momentSlotValid then none else
  return ⟨reader,slots⟩

def BoundRoundedFitRelease.read? (source : BoundRoundedFitRelease) (target : RoundedFitTarget)
    (decode : Float → Option α) : Option (List Nat × Array α) := do
  let indices ← source.schema.select? target
  let view ← source.select? target ⟨none,indices⟩
  return (indices, ← view.backing.data.mapM decode)

@[export odp_lean_grouped_panel_moments]
def ffiGroupedPanelMoments (release : Value) (effect : UInt8) : Option Value := do
  let bound ← bindRoundedFitRelease? release
  let .grouped l := bound.schema | none
  let (_,rows) ← l.panelView? effect.toNat
  let stats ← (← groupedPanelRead? rows (fun i => bound.backing.data[i]? >>= decodeFloat)).mapM fitRound?
  return .product (.mk .f64Array ⟨stats⟩) (.list (rows.map momentSparseRowValue).toArray)

def projectRoundedFit? (schema release : Value) : Option Value := do
  let (target,tag) ← if let some l := readGroupedLinearTag? schema then
      some (Sum.inr l,groupedLinearTag l)
    else (readFitPlanLayout? schema).map fun l => (Sum.inl l,fitPlanLayoutValue l)
  let bound ← bindRoundedFitRelease? release
  let (indices,data) ← bound.read? target fun x => (decodeFloat x).map (fun _ => x)
  return .product (.product tag (.mk .f64Array ⟨data⟩)) (.mk .natList indices)

def fitConsumerStatesValue? (c : FitConsumers) (select : FitPlanLayout → Option FitSummary) :
    Option Value := do
  let (vector,linear) ← c.fit? select
  let tagged ← (c.linear.zip linear).mapM fun (request,state) => do
    let value := state.map fun s => Value.product (fitPlanLayoutValue request.outputTag) (linearStateValue s)
    match request.estimator with
    | .iv _ => some (Value.optional value)
    | _ => if c.allowUnavailable then some (Value.optional value) else value
  let vector ← vector.mapM fun state =>
    if c.allowUnavailable then some (Value.optional (state.map fitStateValue))
    else state.map fitStateValue
  return .product (.list vector.toArray) (.list tagged.toArray)

/-- Reuse the bound source index across consumers in fresh fits and refits. -/
def readerConsumerStatesValue? (c : FitConsumers) (source : FitSummaryReader) (stats : FloatArray) :
    Option Value := do
  let select ← source.selector? (stats.data.map decodeFloat)
  fitConsumerStatesValue? c select

def linearFitConsumers? (tag : FitPlanLayout) (penalties : Value) : Option FitConsumers := do
  let .linear l := tag.source | none
  let alphas ← linearPenalties? penalties
  return ⟨none,alphas.map (fun q => ⟨l,.leastSquares q,tag.clip,tag.factor,false⟩),alphas.length > 1⟩

/-- A rounded release runs row equations or grouped estimators against the
    checked logical slots supplying their sample. -/
inductive RoundedFitConsumers where
  | row (consumers : FitConsumers) (reader : FitSummaryReader) (linearOnly : Bool := false)
  | grouped (layout : GroupedLinearLayout) (penalties : List Rat)

def RoundedFitConsumers.fit? (request : RoundedFitConsumers) (slots : FloatArray) : Option Value :=
  match request with
  | .row c reader linearOnly => do
    let states ← readerConsumerStatesValue? c reader slots
    if linearOnly then states.second else some states
  | .grouped l penalties => groupedLinearStatesValue? l (slots.data.map decodeFloat) penalties

/-- Check every requested read against the visible release before running any
    consumer. Read summaries directly in that release's basis; refitting does
    not require constructing an intermediate projection in the plan's layout. -/
def fitReleasedConsumerStatesValue? (c : FitConsumers) (release : Value) : Option Value := do
  let bound ← bindRoundedFitRelease? release
  let .row reader := bound.schema | none
  if !c.coveredByReader reader then none else
  RoundedFitConsumers.fit? (.row c reader) bound.backing

/-- Fit logical consumers against the visible release, without compiling a target workload. -/
def refitFitConsumers? (s : PackedSpace) (release specifications : Value) : Option Value := do
  let (d,_) ← momentRowSpace? s
  fitReleasedConsumerStatesValue? (← fitConsumers? d specifications) release

/-- A penalty path reuses the visible reader and source cache for every result. -/
def refitFitConsumerPath? (s : PackedSpace) (release specifications penalties : Value) : Option Value := do
  let (d,_) ← momentRowSpace? s
  let c ← fitConsumers? d specifications
  let bound ← bindRoundedFitRelease? release
  let .row reader := bound.schema | none
  if !c.coveredByReader reader then none else
  let select ← reader.selector? (bound.backing.data.map decodeFloat)
  let paths ← (← linearPenalties? penalties).mapM fun penalty => do
    fitConsumerStatesValue? (← c.withPenalty? penalty) select
  return .list paths.toArray

structure BoundFitConsumers where
  consumers : FitConsumers
  reader : FitSummaryReader
  schema : Value
  release : MomentReleaseLayout

def BoundRoundedFitRoot.bindConsumers? (root : BoundRoundedFitRoot) (specifications : Value) :
    Option BoundFitConsumers := do
  let (domain,reader) ← match root.kind with
    | .single l => some (l.inputDomain,l.summaryReader)
    | .collection domain reader => some (domain,reader)
    | .grouped _ => none
  let consumers ← fitConsumers? domain specifications
  if !consumers.coveredByReader reader then none else
  return ⟨consumers,reader,root.schema,root.release⟩

def bindFitConsumers? (p : Packed) (specifications : Value) : Option BoundFitConsumers := do
  (← bindRoundedFitRoot? p).bindConsumers? specifications

def fitPlanReleasedMoments? (p : Packed) (release specifications : Value) : Option Value := do
  let bound ← bindFitConsumers? p specifications
  fitReleasedConsumerStatesValue? bound.consumers release

def refitRoundedLinear? (schema release penalties : Value) : Option Value := do
  if let some l := readGroupedLinearTag? schema then
    let alphas ← linearPenalties? penalties
    let bound ← bindRoundedFitRelease? release
    let (_,slots) ← bound.read? (.inr l) some
    RoundedFitConsumers.fit? (.grouped l alphas) ⟨slots⟩
  else do
    let tag ← readFitPlanLayout? schema
    let c ← linearFitConsumers? tag penalties
    (← fitReleasedConsumerStatesValue? c release).second

def fitSummaryVectorValue? (v : Array Rat) : Option Value :=
  (v.mapM fitRound?).map fun xs => .mk .f64Array ⟨xs⟩

def fitSummaryMatrixValue? (m : Array (Array Rat)) : Option Value :=
  (m.mapM fitSummaryVectorValue?).map Value.list

def fitSummaryValue? (l : FitSummaryLayout) (s : FitSummary) : Option Value := do
  let optional {α : Type} (encode : α → Option Value) (v : Option α) : Option Value :=
    (v.mapM encode).map Value.optional
  let publicMass := if s.mass.isSome then l.publicMass else none
  let mass ← match publicMass with
    | some n => some (Value.optional (some (.mk .nat n)))
    | none => optional (fun n => (fitRound? n).map (Value.mk .float)) s.mass
  return .list #[
    mass, .mk .bool publicMass.isSome,
    ← optional fitSummaryVectorValue? s.featureSums,
    ← optional fitSummaryVectorValue? s.featureSquares,
    ← optional fitSummaryMatrixValue? s.featureGram,
    ← optional fitSummaryVectorValue? s.responseSums,
    ← optional fitSummaryMatrixValue? s.featureResponse,
    ← optional fitSummaryMatrixValue? s.responseGram]

@[export odp_lean_fit_moment_summary]
def ffiFitMomentSummary (release : Value) : Option Value := do
  let schema ← release.first
  let data ← (← release.second).as .f64Array
  if let some l := readGroupedLinearTag? schema then
    if data.size != l.width then none else
    fitSummaryValue? l.pooled (← l.pooled.decode? ⟨data.data.extract 0 l.pooled.width⟩)
  else
    let l := (← readFitPlanLayout? schema).moments.summaryLayout
    fitSummaryValue? l (← l.decode? data)

abbrev FitPostprocess := Bool → Value → Value

def fitAfterNoise (schema : Value) (layout : MomentReleaseLayout)
    (solve : FloatArray → Option Value) : FitPostprocess := fun retain v =>
  .optional (do
    let stats ← layout.rounded? (← v.as .f64Array)
    -- Keep the physical draw even on reconstruction failure. The decoded
    -- cache preserves consumer rounding and avoids decoding again in hosts.
    -- A malformed physical draw still fails before fitting.
    if retain then
      let decoded := Value.product schema (.mk .f64Array stats)
      return .product (.optional (solve stats)) (fitRetainedReleaseValue (some decoded) v)
    else solve stats)

def makeFitMeasurement? (p : Packed) (scale : UInt64) (retain : UInt8)
    (postprocess : Bool → Value → Value) : Option PackedMeasurement := do
  if retain > 1 then none else
  let noisy ← fitGaussian? p scale
  (noisy.postprocess (postprocess (retain == 1))).toOption

def BoundRoundedFitRoot.fitPostprocess? (root : BoundRoundedFitRoot) (specifications : Value) :
    Option FitPostprocess := do
  let bound ← root.bindConsumers? specifications
  return fitAfterNoise bound.schema bound.release
    (RoundedFitConsumers.row bound.consumers bound.reader).fit?

def fitPostprocess? (p : Packed) (specifications : Value) : Option FitPostprocess := do
  (← bindRoundedFitRoot? p).fitPostprocess? specifications

def BoundRoundedFitRoot.linearPostprocess? (root : BoundRoundedFitRoot) (penalties : Value) :
    Option FitPostprocess := do
  let request ← match root.kind with
    | .grouped l => do
      let alphas ← linearPenalties? penalties
      if l.panel != 0 && alphas.any (· != 0) then none else
      pure (RoundedFitConsumers.grouped l alphas)
    | .single tag => do
      pure (RoundedFitConsumers.row (← linearFitConsumers? tag penalties) tag.summaryReader true)
    | .collection .. => none
  return fitAfterNoise root.schema root.release request.fit?

private theorem fitOptionResult_ok {E A : Type} {r : Except E A} {a : A}
    (h : r.toOption = some a) : r = .ok a := by
  cases r <;> simp_all [Except.toOption]

/-- All fit postprocessing, including reconstruction failure, preserves the
    map and certificate of one Gaussian on the actual bound row workload. -/
theorem makeFitMeasurement_privacy (p : Packed) (scale : UInt64) (retain : UInt8)
    (postprocess : Bool → Value → Value) (fitted : PackedMeasurement)
    (h : makeFitMeasurement? p scale retain postprocess = some fitted) (d : Value) :
    ∃ gaussian noisy, ffiMakeGaussian p.outputSpace scale = some gaussian ∧
      p.thenMeasurement gaussian = .ok noisy ∧ fitted.map d = noisy.map d ∧
      (fitted.certified ↔ noisy.certified) := by
  unfold makeFitMeasurement? at h
  split at h
  · contradiction
  · obtain ⟨noisy,hn,hp⟩ := Option.bind_eq_some_iff.mp h
    have hp' := fitOptionResult_ok hp
    unfold fitGaussian? at hn
    obtain ⟨q,_,hn⟩ := Option.bind_eq_some_iff.mp hn
    split at hn
    · contradiction
    · obtain ⟨gaussian,hg,hr⟩ := Option.bind_eq_some_iff.mp hn
      exact ⟨gaussian,noisy,hg,fitOptionResult_ok hr,
        PackedMeasurement.postprocess_map _ _ _ hp' _,PackedMeasurement.postprocess_certified _ _ _ hp'⟩

def linearState? (state : Value) : Option LinearFitState := do
  let rank ← (← state.first).as .nat
  let parts ← state.second
  let a ← (← parts.first).as .f64Array
  let b ← (← fitTuple? (← parts.second)).mapM (fun v => (v.as .f64Array).map FloatArray.data)
  return ⟨rank,a.data,b.toArray⟩

@[export odp_lean_fit_residual_crossproducts]
def ffiFitResidualCrossproducts (release state : Value) : Option Value := do
  let schema ← release.first
  let data ← (← release.second).as .f64Array
  let fitSchema ← state.first
  let fit ← linearState? (← state.second)
  if let some l := readGroupedLinearTag? schema then
    let some other := readGroupedLinearTag? fitSchema | return .optional none
    if !l.sameSupport other || !l.base.sameLinearAxes other.base then
      return .optional none
    if data.size != l.width then none else
    let s ← l.pooled.decode? ⟨data.data.extract 0 l.pooled.width⟩
    return .optional (some (← fitSummaryMatrixValue? (← (← l.linear).residualCross? s fit)))
  else
    let l ← readFitPlanLayout? schema
    let some other := readFitPlanLayout? fitSchema | return .optional none
    if !l.sameLinearAxes other then return .optional none
    let .linear d := l.source | none
    let s ← l.moments.summaryLayout.decode? data
    return .optional (some (← fitSummaryMatrixValue? (← d.residualCross? s fit l.clip)))

@[export odp_lean_linear_fit_contrast]
def ffiLinearFitContrast (p : Packed) (release state options : Value) (approxGradient : UInt8) : Option Value := do
  let (schema,_,rows) ← fitPlanRows? p
  -- Use the bound decoder of the retained source, not the target's newly
  -- compiled workload. Cross-equation physical indices stay comparable.
  let source ← release.first
  let same := if let some l := readJointFitLayout? schema then
      readJointFitLayout? source == some l
    else if let some l := readFitPlanLayout? schema then readFitPlanLayout? source == some l else false
  if !same then none else
  let target ← readFitPlanLayout? (← state.first)
  let .linear d := target.source | none
  if d.design.weight.isSome || target.clip.isSome then none else
  let [response,a,noise] ← fitTuple? options | none
  let response ← response.as .nat
  let a ← (← a.as .f64Array).data.mapM decodeFloat
  let scale ← if let some f := noise.as .float then do
      let q ← decodeFloat f
      if 0 ≤ q then some (some q) else none
    else some none
  let fit ← linearState? (← state.second)
  let bound ← bindRoundedFitRelease? release
  let (indices,data) ← bound.read? (.inl target) decodeFloat
  let selected ← indices.toArray.mapM (rows.toArray[·]?)
  let s ← d.summaryLayout.decodeBlocks? data
  let out ← d.contrast? s fit response a selected scale
  let num (v : Option Rat) := Value.optional ((v.bind fitRound?).map (Value.mk .float))
  let gradient ← if approxGradient == 0 then some (momentSparseRowValue out.gradient) else do
    let entries ← out.gradient.mapM fun (i,q) => do
      return Value.product (.mk .nat i) (.mk .float (← fitRound? q))
    some (Value.list entries.toArray)
  return .list #[num (some out.estimate), gradient,
    num out.noiseVariance, num out.samplingVariance, num out.df,
    .optional (out.gramNoiseRatio.map (Value.mk .float)),
    .optional (out.residualNoiseRatio.map (Value.mk .float)),
    .optional (out.reason.map (Value.mk .nat)), .mk .bool d.publicMass.isSome]

def linearOffsetSource (target : FitPlanLayout) (d : LinearFitLayout)
    (refs : List LinearFieldRef) : FitPlanLayout :=
  { target with source := .linear { d with design := { d.design with responses := d.design.responses ++ refs } } }

@[export odp_lean_linear_offset_moments]
def ffiLinearOffsetMoments (release tag offset : Value) : Option Value := do
  let [o] ← rowFieldRefs? (← offset.as .natList) | none
  let target ← readFitPlanLayout? tag
  let .linear d := target.source | none
  let [y] := d.design.responses | none
  let source := linearOffsetSource target d [o]
  let bound ← bindRoundedFitRelease? release
  let (indices,data) ← bound.read? (.inl source) decodeFloat
  let entries := source.moments.summaryLayout.entries.toList
  let pos (entry : FitSummaryEntry) := entries.findIdx? (· == entry)
  let yo := entries.findIdx? (fun e => e == .responseProduct y o || e == .responseProduct o y)
  let rows ← d.summaryLayout.entries.toList.mapM fun e => do
    let i ← pos e
    match e with
    | .responseSum _ => return [(i,1),(← pos (.responseSum o),-1)]
    | .featureResponse x _ => return [(i,1),(← pos (.featureResponse x o),-1)]
    | .responseProduct _ _ => return [(i,1),(← yo,-2),(← pos (.responseProduct o o),1)]
    | _ => return [(i,1)]
  let values ← (← groupedPanelData? rows data).mapM fitRound?
  let rows ← rows.mapM (·.mapM fun (i,q) => do return (← indices[i]?,q))
  return .product (.mk .f64Array ⟨values⟩) (.list (rows.map momentSparseRowValue).toArray)

def linearDiagnosticsValue (d : LinearFitDiagnostics) : Value :=
  .list #[.optional (d.condition.map (Value.mk .float)),
    .optional (d.residual.bind fitSummaryMatrixValue?),
    .optional (d.rSquared.map fun ratios =>
      .list (ratios.map fun v => .optional ((v.bind fitRound?).map (Value.mk .float)))),
    .mk .bool d.centered]

@[export odp_lean_linear_fit_diagnostics]
def ffiLinearFitDiagnostics (release state offset : Value) (panel : UInt8) : Option Value := do
  let refs ← rowFieldRefs? (← offset.as .natList)
  let tag ← state.first
  let fit ← linearState? (← state.second)
  let bound ← bindRoundedFitRelease? release
  let (d,s,clip,grouped) ← if let some target := readGroupedLinearTag? tag then do
    if panel > 0 then
      let effect := panel.toNat-1
      if !target.panel.testBit effect then none else
      let target := { target with panel := 2^effect }
      let (_,slots) ← bound.read? (.inr target) (some ∘ decodeFloat)
      let (d,rows) ← target.panelView? effect
      let s ← groupedPanelSummary? d rows (fun i => slots[i]?.join)
      some (d,s,none,true)
    else
      let (_,slots) ← bound.read? (.inr target) (some ∘ decodeFloat)
      let data ← slots.mapM id
      let s ← target.pooled.decodeBlocks? (data.extract 0 target.pooled.width)
      some (← target.linear,s,none,true)
  else do
    let target ← readFitPlanLayout? tag
    let .linear d := target.source | none
    let source := linearOffsetSource target d refs
    let (_,data) ← bound.read? (.inl source) decodeFloat
    let s ← source.moments.summaryLayout.decodeBlocks? data
    let s ← if refs.isEmpty then some s else s.subtractOffset?
    some (d,s,target.clip,false)
  return linearDiagnosticsValue (d.diagnostics s fit clip grouped)

def linearPrediction? (v : Value) : Option (List LinearTerm × Option FitFactorSet) :=
  (linearTerms? v).map (fun ts => (ts,none)) <|>
    (do return (← linearTerms? (← v.first),some (← fitFactorSet? (← v.second))))

@[export odp_lean_apply_linear_fit]
def ffiApplyLinearFit (state terms rows : Value) : Option Value := do
  let state ← linearState? state
  let (ts,factor) ← linearPrediction? terms
  let output ← (← fitTuple? rows).mapM fun row => do
    let fields := (← (← fitTuple? row).mapM (·.as .f64Array)).toArray
    let mapped := factor.elim fields (fun f => f.append fields)
    return Value.mk .f64Array ⟨← state.predict? ts mapped⟩
  return .list output.toArray

@[export odp_lean_make_estimator_inference]
def ffiMakeEstimatorInference (space : PackedSpace) (method state terms : Value) : Option Packed := do
  let ⟨⟨.momentRows,.symmetric⟩,d,_,_⟩ := space | none
  let t ← match ← method.as .natList with
    | [2] => do
      let s ← linearState? state
      let (ts,factor) ← linearPrediction? terms
      if factor.any (fun f => !f.validSlot d.vector.elementDomain) then none else
      let fields := factor.elim d.vector.elementDomain (fun f => f.fields d.vector.elementDomain)
      let bounds ← s.rowBounds? ts fields
      makeEstimatorInference? d bounds none (fun row => s.predict? ts (factor.elim row (fun f => f.append row)))
    | [op,feature] => do
      let f ← d.vector.elementDomain.fields[feature]?
      let s ← fitState? state
      let replace ← match op,s with
        | 0,.pca .. | 0,.scaler .. => some (some feature)
        | 1,.ridge .. => some none
        | _,_ => none
      let bounds ← s.rowBounds? f
      makeEstimatorInference? d bounds replace fun row => do
        let x ← (momentField row feature).data.mapM decodeFloat
        s.apply? x
    | _ => none
  return packTransformation ⟨.momentRows,.symmetric⟩ ⟨.momentRows,.symmetric⟩ t

end OpenDP.Dynamic
