module

public import OpenDP.Measurements.MultipleFactorRows
public import OpenDP.Measurements.IVFit

@[expose] public section

namespace OpenDP

set_option warningAsError true

structure FitPlanLayout where
  source : FitLayout
  clip : Option DesignClip := none
  factor : Option FitFactorSet := none
  deriving DecidableEq

def FitPlanLayout.inputDomain (l : FitPlanLayout) : MomentDatasetDomain MomentFieldDomain :=
  let d := l.source.domain
  match l.factor with
  | none => d
  | some fs =>
    let fields := fs.factors.foldl (fun fields _ => fields.pop) d.vector.elementDomain.fields
    momentDatasetDomain ⟨fields⟩ d.maxRows d.vector.size.isSome

def FitPlanLayout.mapped (l : FitPlanLayout) : Bool :=
  l.clip.isSome || l.factor.isSome

def FitPlanLayout.moments (l : FitPlanLayout) : FitLayout :=
  match l.source,l.clip with
  | .linear source,some c => .linear (source.mapped c)
  | source,_ => source

/-- The clipped coordinates depend on ordered terms, not on a response,
    a weight, or which summary blocks a consumer reads. -/
structure FitRowClip where
  terms : List LinearTerm
  config : DesignClip
  deriving DecidableEq

/-- A row map and its bounded input, independently of any estimator. -/
structure FitRowMap where
  inputDomain : MomentDatasetDomain MomentFieldDomain
  clip : Option FitRowClip := none
  factor : Option FitFactorSet := none
  deriving DecidableEq

def FitRowMap.mapped (m : FitRowMap) : Bool := m.clip.isSome || m.factor.isSome

def FitRowMap.factorDomain (m : FitRowMap) : MomentDatasetDomain MomentFieldDomain :=
  m.factor.elim m.inputDomain (·.domain m.inputDomain)

def FitRowMap.outputDomain (m : FitRowMap) : MomentDatasetDomain MomentFieldDomain :=
  let d := m.factorDomain
  m.clip.elim d fun c =>
    momentDatasetDomain ⟨d.vector.elementDomain.fields.push (c.config.field c.terms.length)⟩
      d.maxRows d.vector.size.isSome

def FitRowMap.allows (m : FitRowMap) (ref : LinearFieldRef) : Bool :=
  m.factor.all (fun fs => fs.factors.all (fun f => ref.1 != f.column))

def FitRowMap.valid (m : FitRowMap) : Bool :=
  let d := m.inputDomain
  (d.vector.size.isNone || d.vector.size == some d.maxRows) &&
    m.factor.all (·.validSlot d.vector.elementDomain) &&
    m.clip.all (fun c => c.config.validWidth c.terms.length && c.terms.all (!·.isEmpty) &&
      c.terms.flatten.all (fun ref => m.allows ref && (ref.index? m.factorDomain.vector.elementDomain).isSome))

def FitPlanLayout.rowMap (l : FitPlanLayout) : FitRowMap :=
  ⟨l.inputDomain,l.clip.map (fun c => ⟨l.source.summaryLayout.features,c⟩),l.factor⟩

def FitPlanLayout.requests (l : FitPlanLayout) : List RowMomentRequest :=
  match l.source,l.factor,l.clip with
  | .linear source,some fs,none =>
    let start := l.inputDomain.vector.elementDomain.fields.size
    if fs.factors.length == 1 then factorFitRequests source start else
    (fs.fitRequests? source.fields start source.summaryLayout.monomials).getD l.moments.requests
  | _,_,_ => l.moments.requests

/-- Physical binding still requires the certified map for the source design. -/
def FitPlanLayout.sameDesignRows (a b : FitPlanLayout) : Bool :=
  match a.source,b.source with
  | .linear x,.linear y =>
    a.mapped && a.factor == b.factor && a.clip == b.clip && x.domain == y.domain &&
      { x.design with responseGram := false } == { y.design with responseGram := false }
  | _,_ => false

def FitPlanLayout.compatibleRows (source target : FitPlanLayout) : Bool :=
  source.inputDomain == target.inputDomain &&
  match source.source,target.source with
  | .linear x,.linear y =>
    source.clip == target.clip &&
    if source.clip.isSome then
      source.factor == target.factor && x.design.terms == y.design.terms
    else match source.factor,target.factor with
    | some fs, none =>
      (y.design.responses ++ y.design.weight.toList ++ y.design.terms.flatten).all
        (fun ref => fs.factors.all (fun f => ref.1 != f.column))
    | a,b => a == b
  | _,_ =>
    let a := source.source.summaryLayout
    let b := target.source.summaryLayout
    !source.mapped && !target.mapped && a.features == b.features &&
      (b.responses.isEmpty || a.responses == b.responses)

/-- Coefficient and response coordinates must agree in their original order. -/
def FitPlanLayout.sameLinearAxes (a b : FitPlanLayout) : Bool :=
  match a.source,b.source with
  | .linear x,.linear y =>
    a.compatibleRows b && b.compatibleRows a &&
      { x.design with responseGram := false } == { y.design with responseGram := false }
  | _,_ => false

/-- Translate locally appended indicator fields into the release's factor basis.
    The original schema and each public vocabulary are checked before reading. -/
def FitRowMap.translateSummary? (source : FitRowMap) (target : FitPlanLayout) : Option FitSummaryLayout := do
  let localMap := target.rowMap
  if source.inputDomain != localMap.inputDomain || source.clip != localMap.clip then none else
  if source.clip.isSome then
    if source.factor == localMap.factor then some target.moments.summaryLayout else none
  else
    match target.source with
    | .linear _ =>
      let n := source.inputDomain.vector.elementDomain.fields.size
      let sf := source.factor.elim [] (·.factors)
      let tf := target.factor.elim [] (·.factors)
      let translate (ref : LinearFieldRef) : Option LinearFieldRef := do
        if ref.1 < n then
          if source.allows ref then some ref else none
        else
          let f ← tf[ref.1 - n]?
          let found := (sf.zipIdx).filter (fun (g,_) => f == g)
          let [(_,i)] := found | none
          return (n+i,ref.2)
      let s := target.moments.summaryLayout
      return { s with
        features := ← s.features.mapM (fun term => (term.mapM translate).map normalizeLinearTerm)
        responses := ← s.responses.mapM translate
        weight := ← s.weight.mapM translate }
    | .vector _ => if !source.mapped && !target.mapped then some target.moments.summaryLayout else none

def FitPlanLayout.translateSummary? (source target : FitPlanLayout) : Option FitSummaryLayout :=
  if let (.linear _,.linear _) := (source.source,target.source) then source.rowMap.translateSummary? target
  else if source.inputDomain == target.inputDomain && !source.mapped && !target.mapped then
    some target.moments.summaryLayout
  else none

structure FitPlanSelection (source target : FitPlanLayout) where
  translated : FitSummaryLayout
  selection : FitSummarySelection source.moments.summaryLayout.monomials source.moments.summaryLayout.width translated

/-- Match weighted terms in the translated basis, retaining the target axis order. -/
def FitPlanLayout.bindSelection (source : FitPlanLayout) :
    (target : FitPlanLayout) → Option (FitPlanSelection source target) :=
  let summary := source.moments.summaryLayout
  let index := FitTermIndex.build summary.monomials
  fun target => do
    let translated ← source.translateSummary? target
    if translated.width != target.moments.summaryLayout.width ||
        !translated.publicMass.all (fun n => source.inputDomain.vector.size == some n) then none else
    return ⟨translated, ← index.check? summary.width translated⟩

def FitPlanLayout.selection? (source target : FitPlanLayout) : Option (FitPlanSelection source target) :=
  source.bindSelection target

/-- Select checked release slots without looking at a draw. Projection reads
    the slots in order; fitting also decodes them as the target summary. -/
structure FitSummaryReader where
  width : Nat
  select : FitPlanLayout → Option (List (Fin width))

/-- A consumer selects all its slots from a single compatible block. A
    projected reader therefore cannot recover a sibling's hidden slots. -/
def FitSummaryReader.append (a b : FitSummaryReader) : FitSummaryReader :=
  ⟨a.width + b.width, fun target =>
    ((a.select target).map (List.map (Fin.castAdd b.width))) <|>
      ((b.select target).map (List.map (Fin.natAdd a.width)))⟩

def FitSummaryReader.selector? (source : FitSummaryReader) (data : Array (Option Rat)) :
    Option (FitPlanLayout → Option FitSummary) :=
  if h : data.size = source.width then some fun target => do
    let indices ← source.select target
    target.moments.summaryLayout.decodeBlocks? (← (fitReadSlots indices data h).mapM id)
  else none

def FitPlanLayout.summaryReader (source : FitPlanLayout) : FitSummaryReader :=
  let bind := source.bindSelection
  ⟨source.moments.summaryLayout.width, fun target => (bind target).map (·.selection.indices)⟩

inductive LinearEstimator where
  | leastSquares (penalty : Rat)
  | quadratic (penalty : Array (Array Rat))
  | iv (structural : LinearFitLayout)
  deriving DecidableEq

structure LinearFitConsumer where
  layout : LinearFitLayout
  estimator : LinearEstimator
  clip : Option DesignClip
  factor : Option FitFactorSet
  offset : Bool

def LinearFitConsumer.tag (c : LinearFitConsumer) : FitPlanLayout :=
  ⟨.linear c.layout, c.clip, c.factor⟩

def LinearFitConsumer.outputTag (c : LinearFitConsumer) : FitPlanLayout :=
  match c.estimator with
  | .iv structural => ⟨.linear structural,c.clip,c.factor⟩
  | _ => if c.offset then { c.tag with source := .linear { c.layout with
      design := { c.layout.design with responses := c.layout.design.responses.dropLast } } } else c.tag

def LinearFitConsumer.auxiliary (c : LinearFitConsumer) : List FitPlanLayout :=
  match c.estimator with
  | .iv structural => if structural.design.responseGram then [c.outputTag] else []
  | _ => []

def LinearFitConsumer.firstStage? (c : LinearFitConsumer) : Option LinearFitConsumer :=
  match c.estimator with
  | .iv _ =>
    let layout := { c.layout with design := { c.layout.design with responses := c.layout.design.responses.dropLast } }
    some { c with layout, estimator := .leastSquares 0 }
  | _ => none

def LinearFitConsumer.diagnosticSummary? (c : LinearFitConsumer) (select : FitPlanLayout → Option FitSummary) :
    Option FitSummary :=
  match c.estimator with
  | .iv _ => select c.outputTag
  | _ => if c.offset then (select c.tag).bind FitSummary.subtractOffset? else select c.tag

structure FitConsumers where
  vector : Option (MomentFitLayout × List MomentFitModel)
  linear : List LinearFitConsumer
  allowUnavailable : Bool

/-- Replace the scalar penalty on each equation without changing its read.
    IV and quadratic equations admit only the zero override. -/
def FitConsumers.withPenalty? (c : FitConsumers) (penalty : Rat) : Option FitConsumers := do
  let linear ← c.linear.mapM fun request =>
    match request.estimator with
    | .leastSquares _ => some { request with estimator := .leastSquares penalty }
    | _ => if penalty == 0 then some request else none
  return { c with linear }

def FitConsumers.coveredByReader (c : FitConsumers) (source : FitSummaryReader) : Bool :=
  let covers := fun target => (source.select target).isSome
  c.vector.all (fun (l,_) => covers ⟨.vector l,none,none⟩) &&
    c.linear.all (fun request => covers request.tag && request.auxiliary.all covers)

def FitConsumers.coveredBy (c : FitConsumers) (source : FitPlanLayout) : Bool :=
  c.coveredByReader source.summaryReader

def compareFormulaLayouts (a b : FitPlanLayout) : Ordering :=
  letI {α β : Type} [Ord α] [Ord β] : Ord (α × β) := lexOrd
  let designKey (d : LinearFitDesign) := (d.responses,d.terms,d.weight,d.intercept,d.responseGram)
  let clipKey (c : DesignClip) := (c.radius,c.center.toList,c.scale.toList)
  let factorKey (f : FitFactor) := (f.column,f.name,f.levels,f.reference,f.other)
  match a.source,b.source with
  | .linear x,.linear y =>
    (compare (designKey x.design) (designKey y.design)).then
      ((compare (a.clip.map clipKey) (b.clip.map clipKey)).then
        (compare (a.factor.map (·.factors.map factorKey)) (b.factor.map (·.factors.map factorKey))))
  | _,_ => .eq

/-- Select the canonical covering formula layout without reordering consumers.
    A vector layout is the fallback when no formula layout covers the request. -/
def FitConsumers.coveringLayout? (c : FitConsumers) : Option FitPlanLayout :=
  let formulas := c.linear.map LinearFitConsumer.tag ++ c.linear.flatMap LinearFitConsumer.auxiliary
  let best := formulas.foldl (fun best tag =>
    if c.coveredBy tag && best.all (fun incumbent => compareFormulaLayouts tag incumbent == .lt) then
      some tag else best) none
  best <|> (c.vector.map (fun (l,_) => ⟨.vector l,none,none⟩)).filter c.coveredBy

def FitConsumers.fit? (c : FitConsumers) (select : FitPlanLayout → Option FitSummary) :
    Option (List (Option MomentFitState) × List (Option LinearFitState)) := do
  let vector ← c.vector.mapM fun (l,models) => do
    let results := match (select ⟨.vector l,none,none⟩).bind
        (·.vectorStatistics? l.fitResponse) with
      | some stats => fitMomentStates stats models
      | none =>
        -- Keep the batched path for a fully available union. If a row does
        -- not round, retry only the smaller reads (not the measurement).
        let states := models.map fun model => do
          let fitResponse := model.needsResponse
          let layout := { l with
            fullGram := model.needsGram
            fitResponse := fitResponse
            responseGram := false
            response := if fitResponse then l.response else none }
          let summary ← select ⟨.vector layout,none,none⟩
          let stats ← summary.vectorStatistics? fitResponse
          ((fitMomentStates stats [model]).1.head?).join
        (states,none)
    if !c.allowUnavailable && results.1.any Option.isNone then none else some results
  let mut linear : Array (Option (Option LinearFitState)) := Array.replicate c.linear.length none
  let indexed := c.linear.zipIdx
  for (request,i) in indexed do
    if linear[i]!.isSome then continue
    let tag := request.tag
    let summary := (select tag).map fun s => request.clip.elim s (·.rescale s)
    if let .iv structural := request.estimator then
      linear := linear.set! i (some (summary.bind (fitIV? request.layout structural)))
      continue
    let selected : List (Nat × Rat) × Option (Array (Array Rat)) := match request.estimator with
      | .quadratic m => ([(i,0)],some m)
      | .leastSquares q => if request.offset then ([(i,q)],none) else
          (indexed.filterMap (fun (r,j) => match r.estimator with
            | .leastSquares penalty => if !r.offset && r.tag == tag then some (j,penalty) else none
            | _ => none),none)
      | _ => ([],none)
    let (group,matrix) := selected
    let summary := if request.offset then summary.bind FitSummary.subtractOffset? else summary
    let .linear output := request.outputTag.source | none
    -- A mixed vector fit can share the unweighted centered spectrum when
    -- it uses the same ordered feature scatter.
    let design := request.layout.design
    let raw := if design.intercept && design.weight.isNone && !tag.mapped &&
        c.vector.any (fun (l,_) => l.summaryLayout.features == design.terms) then
      vector.bind Prod.snd else none
    let solutions := summary.bind fun s => output.fitSummaries? s (group.map (·.2)) raw
      (request.clip.map (·.center)) (matrix := matrix)
    let states ← if c.allowUnavailable then some (solutions.getD (group.map fun _ => none))
      else do
        let states ← solutions
        if states.any Option.isNone then none else some states
    for ((j,_),state) in group.zip states do
      linear := linear.set! j (some state)
  return ((vector.map Prod.fst).getD [], ← linear.toList.mapM id)

end OpenDP
