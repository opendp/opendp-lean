module

public import OpenDP.PrivacyDefinitions
public import OpenDP.Transformations
public import OpenDP.Transformations.MomentDecoder
public import OpenDP.Transformations.MomentLagCalendarViews
public import OpenDP.Transformations.MomentLagJoint
public import OpenDP.Transformations.MomentBatchFactors
public import OpenDP.Transformations.MomentBatchMap
public import OpenDP.Transformations.MomentBatchTemporal
public import OpenDP.Transformations.RowMomentPlan
public import OpenDP.Measurements
public import OpenDP.Measurements.MomentFitPlan
public import OpenDP.Measurements.LinearFit
public import OpenDP.Measurements.EstimatorRows
public import OpenDP.Measurements.FitProjection
public import OpenDP.Measurements.JointFit
public import OpenDP.Measurements.IVFit
public import OpenDP.Measurements.GroupedLinearFit
public import OpenDP.Measurements.LinearContrast
public import OpenDP.Measurements.MixedFitLayout
public import OpenDP.Measurements.TemporalFitLayout
public import OpenDP.Measurements.Laplace
public import OpenDP.Measurements.Gaussian
public import OpenDP.Measurements.Vector
public import OpenDP.Measurements.StaircaseLInf
public import OpenDP.Measurements.StaircaseContinuousLInf
public import OpenDP.Measurements.StaircaseContinuousL1
public import OpenDP.Measurements.Continuous
public import OpenDP.Accounting
public import OpenDP.Accounting.Budget
public import OpenDP.Accounting.Replay
public import OpenDP.Protocols
public import OpenDP.InteractiveMeasurement
public import OpenDP.ProtocolMixture
public import OpenDP.Concurrent
public import OpenDP.InteractivePotentials
public import OpenDP.ConcurrentRenyi
public import OpenDP.ConcurrentAccounting
public import OpenDP.ConcurrentDP
public import OpenDP.ConcurrentOdometer
public import OpenDP.ConcurrentMeasurements
public import OpenDP.ConcurrentRDP
public import OpenDP.InteractiveLeaves
public import OpenDP.ConcurrentProduct
public import OpenDP.Adaptive
public import OpenDP.AdaptiveMeasurements
public import OpenDP.AdaptiveFixed
public import OpenDP.PLD.Adaptive
public import OpenDP.AdaptiveRenyi
public import OpenDP.Queryable
public import OpenDP.QueryableRefinement
public import OpenDP.Dynamic.QueryableRefinement
public import OpenDP.Dynamic.Reporting
public import OpenDP.Dynamic.Interchange
public import OpenDP.Dynamic.Noise

@[expose] public section

set_option warningAsError true

namespace OpenDP.Dynamic

local instance (k : SpaceKey) : Domain k.D := k.domainInst
local instance (k : SpaceKey) : Metric k.M := k.metricInst
local instance (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

open FloatLib.Floats.Formats.BinaryInterchange

/-- Decode a bounded public tuple using the existing pair interchange. -/
def momentArgs? (n : Nat) (v : Value) : Option (List Value) := do
  let mut rest := v
  let mut args := []
  for _ in [:n] do
    args := (← rest.first) :: args
    rest ← rest.second
  if rest.as .nat == some 0 then some args.reverse else none

def rowRequestGroups? {α : Type} (counts : List Nat) (values : List α) : Option (List (List α)) := do
  if counts.sum != values.length then none else
  let mut rest := values
  let mut groups := #[]
  for count in counts do
    groups := groups.push (rest.take count)
    rest := rest.drop count
  return groups.toList

def rowFieldBlocks? (scales lengths indices kinds offScales traceScales offsets : Value) :
    Option (List RowFieldBlock) := do
  let sc := (← scales.as .f64Array).data.toList
  let fs ← rowRequestGroups? (← lengths.as .natList) (← indices.as .natList)
  let ks ← kinds.as .natList
  let os ← offScales.as .f64Array
  let ts ← traceScales.as .f64Array
  let cs ← offsets.as .f64Array
  if [fs.length,ks.length,os.size,ts.size,cs.size].any (· != sc.length) then none else
  let specs := (sc.zip fs).zip (ks.zip (os.data.toList.zip (ts.data.toList.zip cs.data.toList)))
  specs.mapM fun ((scale,fields),(tag,off,trace,offset)) => do
    let kind ← match tag with
      | 0 => some RowFieldBlockKind.product
      | 1 => some (.compact off)
      | 2 => some (.compactTrace off trace offset)
      | 3 => some (.productTrace trace offset)
      | 4 => some .diagonal
      | 5 => some .slice
      | _ => none
    return ⟨scale,fields,kind⟩

def rowPolynomialRequest? (counts scales lengths indices : Value) : Option RowMomentRequest := do
  let ls ← lengths.as .natList
  let sc ← scales.as .f64Array
  if sc.size != ls.length then none else
  let factors ← rowFieldRefs? (← indices.as .natList)
  let refs ← rowRequestGroups? ls factors
  let terms := (sc.data.toList.zip refs).map fun (scale,rs) => (⟨scale,rs⟩ : MomentTerm RowFieldRef)
  return .polynomials (← rowRequestGroups? (← counts.as .natList) terms)

def rowAlignedRequest? (counts widths scales lengths indices : Value) : Option RowMomentRequest := do
  let fs ← rowRequestGroups? (← lengths.as .natList) (← indices.as .natList)
  let sc ← scales.as .f64Array
  let ws ← widths.as .natList
  let cs ← counts.as .natList
  if cs.length != ws.length || fs.length != sc.size then none else
  let products ← rowRequestGroups? cs (sc.data.toList.zip fs)
  return .aligned ((ws.zip products).map fun (w,ps) => ⟨w,ps⟩)

def rowScatter? (shape fields scales numerators denominators : Value) (channels : Bool) :
    Option RowScatter := do
  let m :: l :: selected ← shape.as .natList | none
  let count := if channels then m*m else m
  if !selected.isEmpty && (selected.length != count || selected.any (· > 1)) then none else
  let ns ← numerators.as .intList
  let ds ← denominators.as .natList
  if ns.length != ds.length || ds.any (· == 0) then none else
  return ⟨m,l,← fields.as .natList,(← scales.as .f64Array).data,
    (ns.zipWith (fun a b => (a : Rat)/(b : Rat)) ds).toArray,
    (selected.map (· == 1)).toArray⟩

def rowMomentRequest? (request : Value) : Option RowMomentRequest := do
  let kind ← (← request.first).as .nat
  let args ← request.second
  match kind with
  | 0 =>
    let [s,l,i,k,o,t,c] ← momentArgs? 7 args | none
    return .fields (← rowFieldBlocks? s l i k o t c)
  | 1 =>
    let [c,s,l,i] ← momentArgs? 4 args | none
    rowPolynomialRequest? c s l i
  | 2 =>
    let [c,w,s,l,i] ← momentArgs? 5 args | none
    rowAlignedRequest? c w s l i
  | 3 =>
    let [s,i,c,n,d] ← momentArgs? 5 args | none
    return .scatter (← rowScatter? s i c n d false)
  | 8 =>
    let [s,i,c,n,d] ← momentArgs? 5 args | none
    return .channels (← rowScatter? s i c n d true) none
  | 9 =>
    let [s,i,c,n,d,o,b] ← momentArgs? 7 args | none
    let [off] := (← o.as .f64Array).data.toList | none
    let cut ← b.as .natList
    return .channels (← rowScatter? s i c n d true) (some ⟨off,(cut.map (· == 1)).toArray⟩)
  | _ => none

def rowMomentRequests? (requests : Value) : Option (List RowMomentRequest) := do
  let count ← (← requests.first).as .nat
  if count == 0 then none else
  (← momentArgs? count (← requests.second)).mapM rowMomentRequest?

def compileMomentRequest? (d : MomentFieldDomain) (request : Value) :
    Option (List (CertifiedMomentBlock d)) := do
  (← rowMomentRequest? request).compile? d

/-- The direct constructor and the proposal checker retain request order. -/
def compileMomentRequests? (domain : MomentFieldDomain) (requests : Value)
    (logical : Bool := false) :
    Option (List (List (CertifiedMomentBlock domain))) := do
  (← rowMomentRequests? requests).mapM (fun r => r.compile? domain logical)

def momentRequestList? (requests : Value) : Option (List Value) := do
  let count ← (← requests.first).as .nat
  momentArgs? count (← requests.second)

def calendarLagRequest? (d : MomentCalendarDomain) (v : Value) :
    Option (Fin d.row.fields.size × Fin d.row.fields.size × Nat × Bool) := do
  let [arg] ← momentArgs? 1 (← v.second) | none
  let (l,r,h,rev) ← match ← arg.as .natList with
    | [l,r,h] => some (l,r,h,0)
    | [l,r,h,rev] => some (l,r,h,rev)
    | _ => none
  if hl : l < d.row.fields.size then
    if hr : r < d.row.fields.size then
      if h ≥ d.slots || rev > 1 || (rev == 1 && h == 0) then none else
      some (⟨l,hl⟩,⟨r,hr⟩,h,rev == 1)
    else none
  else none

/-- Ordinary requests use the same packed slot-major layout as calendar
    packing. Occupied statistics are evaluated on the original unit. -/
def compileCalendarMomentList? (d : MomentCalendarDomain) (rs : List Value) :
    Option (List (List (CertifiedCalendarBlock d))) := do
  let zero := momentCalendarZero d
  letI := d.row.memberDecidable zero
  if hz : Domain.member d.row zero then do
    let layout := momentCalendarLayout d
    if hr : ∀ i : Fin layout.fields.size, 0 ≤ (layout.fields[i.val]'i.isLt).radius then do
      rs.mapM fun r => do
        let kind ← (← r.first).as .nat
        if kind == 4 || kind == 6 || kind == 7 || kind == 10 then do
          let args ← momentArgs? (if kind == 4 then 1 else 2) (← r.second)
          let (arg,off,scales,coupled) ← match args with
            | [arg] => some (arg,none,none,none)
            | [arg,scale] => do
              let values ← scale.as .f64Array
              match values.data.toList with
              | [s] => if kind == 6 then some (arg,some s,none,none) else none
              | [s,t] => if kind == 10 then some (arg,none,none,some (s,t)) else none
              | [aw,sw,ab,sb] => if kind == 7 then some (arg,none,some (aw,sw,ab,sb),none) else none
              | _ => none
            | _ => none
          let fields ← arg.as .natList
          if fields.isEmpty then none else do
            let fs ← fields.mapM fun i =>
              if hi : i < d.row.fields.size then some (⟨i,hi⟩ : Fin d.row.fields.size) else none
            let b ← certifyCalendarCentered? d fs off scales coupled
            return [b]
        else if kind == 5 then do
          let (l,r,h,rev) ← calendarLagRequest? d r
          if rev then none else
          (certifyCalendarLag? d l r h hz).map (fun b => [b])
        else do
          let bs ← compileMomentRequest? layout r
          bs.mapM (fun b => certifyCalendarSlotMajor? d hz b hr)
    else none
  else none

def compileCalendarMomentRequests? (d : MomentCalendarDomain) (requests : Value) :
    Option (List (List (CertifiedCalendarBlock d))) := do
  let rs ← momentRequestList? requests
  if rs.isEmpty then none else compileCalendarMomentList? d rs

/-- Public request widths are read from the same certified blocks that
    determine the transformation's physical output. -/
@[export odp_lean_moment_request_widths]
def ffiMomentRequestWidths (s : PackedSpace) (requests : Value) : Option Value := do
  match s with
  | ⟨⟨.momentRows,.symmetric⟩,d,_,_⟩ =>
    let blocks ← compileMomentRequests? d.vector.elementDomain requests
    return .mk .natList (blocks.map fun bs => (bs.map fun b => b.terms.length).sum)
  | ⟨⟨.momentCalendar,.symmetric⟩,d,_,_⟩ =>
    let blocks ← compileCalendarMomentRequests? d.vector.elementDomain requests
    return .mk .natList (blocks.map fun bs => (bs.map fun b => b.unit.coordinates.length).sum)
  | ⟨⟨.momentGroupedCalendar,.symmetric⟩,d,_,_⟩ =>
    let blocks ← compileCalendarMomentRequests? d.vector.elementDomain.calendar requests
    return .mk .natList (blocks.map fun bs => (bs.map fun b => b.unit.coordinates.length).sum)
  | _ => none

/-- The sign is separate from the exact nonnegative rational interchange. -/
def momentViewCoefficient? (v : Value) : Option Rat := do
  let negative ← (← v.first).as .bool
  let magnitude ← (← v.second).as .radius
  if magnitude < 0 then none else
  some (if negative then -magnitude else magnitude)

/-- A decoding alias cannot use a zero ratio. Statistical polynomial
    coefficients may be zero, but must still retain their checked support. -/
def momentViewRatio? (v : Value) : Option Rat := do
  let q ← momentViewCoefficient? v
  if q = 0 then none else some q

def momentViewRatioValue (q : Rat) : Value :=
  Value.product (.mk .bool (decide (q < 0))) (.mk .radius |q|)

/-- Check each proposed span against the original ordered logical terms.
    A span is either a complete physical request or a contiguous subspan
    of it; its rational scale is checked on every selected coordinate.
    Offsets come from the very blocks used by the transformation. -/
def checkMomentAliases? {d : MomentFieldDomain}
    (physical : Array (MomentCoordinate (MomentFieldIndex d)))
    (ranges : Array (Nat × Nat)) (logical : List (CertifiedMomentBlock d))
    (proposal : Value) : Option Value := do
  let count ← (← proposal.first).as .nat
  let proposed ← momentArgs? count (← proposal.second)
  let terms := (logical.flatMap CertifiedMomentBlock.terms).toArray
  let mut used := 0
  let mut views : Array Value := #[]
  for entry in proposed do
    let ids ← (← entry.first).as .natList
    let ratio ← momentViewRatio? (← entry.second)
    let (offset,width,start,n) ← match ids with
      | [r] => do
        let (o,w) ← ranges[r]?
        some (o,w,0,w)
      | [r,i,n] => do
        let (o,w) ← ranges[r]?
        some (o,w,i,n)
      | _ => none
    if start+n > width || used+n > terms.size then none else
    for j in [:n] do
      let term ← terms[used+j]?
      let _ ← certifyMomentAlias? physical term (offset+start+j) ratio
    used := used+n
    views := views.push (Value.product (.mk .natList [offset+start,offset+start+n])
      (momentViewRatioValue ratio))
  if used != terms.size then none else return .list views

def momentViewWeights? (row : Value) : Option (List (Nat × Rat)) := do
  let count ← (← row.first).as .nat
  let entries ← momentArgs? count (← row.second)
  entries.mapM fun entry => do
    let j ← (← entry.first).as .nat
    let q ← momentViewRatio? (← entry.second)
    return (j,q)

/-- Check a sparse reconstruction row for each original logical
    coordinate. Unlike an alias, a row may be empty (the identically
    zero statistic), or use several signed rational coefficients. -/
def checkMomentSparseViews? {d : MomentFieldDomain}
    (physical : Array (MomentCoordinate (MomentFieldIndex d)))
    (logical : List (CertifiedMomentBlock d)) (proposal : Value) : Option Value := do
  let terms := logical.flatMap CertifiedMomentBlock.terms
  let rows ← momentArgs? terms.length proposal
  let checked ← (terms.zip rows).mapM fun (term,row) => do
    let weights ← momentViewWeights? row
    let cert ← certifyMomentLinearView? physical term weights
    return .list (cert.weights.map (fun (j,q) =>
      Value.product (.mk .nat j.val) (momentViewRatioValue q))).toArray
  return .list checked.toArray

def momentRowSpace? (s : PackedSpace) : Option (MomentDatasetDomain MomentFieldDomain × Option MomentInputSchema) :=
  match s with
  | ⟨⟨.momentRows,.symmetric⟩,d,_,_⟩ => some (d,none)
  | ⟨⟨.momentBatch,.symmetric⟩,.rows d schema,_,_⟩ => some (d,some schema)
  | _ => none

/-- All row inputs lower through the same physical blocks and certificate. -/
inductive RowMomentInput (target : MomentFieldDomain) where
  | logical
  | batch (schema : MomentInputSchema)
  | mapped {schema source} (mapping : MomentBatchRowMap schema source target)

def packRowMomentInput? (d : MomentDatasetDomain MomentFieldDomain)
    (blocks : List (CertifiedMomentBlock d.vector.elementDomain))
    (input : RowMomentInput d.vector.elementDomain)
    (t : Transformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
      FloatArrayDomain (L2Distance Rat))
    (sound : ∀ xs, t.eval xs = ⟨(blocks.flatMap fun b => b.program.run
      (momentFieldCoordinate d.vector.elementDomain) xs).toArray⟩)
    (views : Option Value) (terms : Option ((d : MomentFieldDomain) ×
      Array (MomentCoordinate (MomentFieldIndex d)) × Std.HashMap (List Nat) (List (Nat × Rat)))) : Option Packed :=
  match input with
  | .logical => some (packTransformation ⟨.momentRows,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t views terms)
  | .batch s => some (packTransformation ⟨.momentBatch,.symmetric⟩ ⟨.f64Array,.l2Rat⟩
      (MomentBatchDomain.liftRowsWith s t (MomentBatchDomain.runRows s blocks)
        (fun b h => (MomentBatchDomain.runRows_eq s blocks b h).trans (sound b.rows).symm)) views terms)
  | .mapped m =>
    if ht : t.inputDomain = momentDatasetDomain d.vector.elementDomain d.maxRows d.vector.size.isSome then
      some (packTransformation ⟨.momentBatch,.symmetric⟩ ⟨.f64Array,.l2Rat⟩
        (m.lift d.maxRows d.vector.size.isSome blocks t ht sound) views terms)
    else none

def packRowMomentBlocks? (d : MomentDatasetDomain MomentFieldDomain)
    (blocks : List (CertifiedMomentBlock d.vector.elementDomain))
    (terms : Array (MomentCoordinate (MomentFieldIndex d.vector.elementDomain))) (views : Option Value)
    (batch : Option MomentInputSchema := none) :
    Option Packed := do
  let domain := d.vector.elementDomain
  let t ← makeCertifiedFieldBlocksWithEval? domain d.maxRows blocks d.vector.size.isSome
  packRowMomentInput? d blocks (batch.elim .logical .batch) t.val t.property views
    (some ⟨domain,terms,{}⟩)

def packRowMomentViews? (d : MomentDatasetDomain MomentFieldDomain)
    (blocks : List (CertifiedMomentBlock d.vector.elementDomain)) (views : Option Value)
    (batch : Option MomentInputSchema := none) :
    Option Packed :=
  packRowMomentBlocks? d blocks (blocks.flatMap CertifiedMomentBlock.terms).toArray views batch

def momentSparseRowValue (ws : List (Nat × Rat)) : Value :=
  .list (ws.map fun (i,q) => Value.product (.mk .nat i) (momentViewRatioValue q)).toArray

def rowPlanValue {d : MomentFieldDomain} (plan : RowMomentPlan d) : Value :=
  .product (.mk .natList plan.occurrences) (.list (plan.views.map fun
    | .spans spans => .product (.mk .bool false) (.list (spans.map fun span =>
      .product (.mk .natList [span.start,span.stop]) (momentViewRatioValue span.ratio)))
    | .sparse rows => .product (.mk .bool true) (.list (rows.map momentSparseRowValue))))

def packPlannedRowMoments? (d : MomentDatasetDomain MomentFieldDomain)
    (requests : List RowMomentRequest) (views : Bool) (checkViews : Bool := views)
    (input : RowMomentInput d.vector.elementDomain := .logical) : Option Packed := do
  let domain := d.vector.elementDomain
  let fixed := d.vector.size.isSome
  let attempt := requests.all (RowMomentRequest.jointUnit domain)
  let base ← planRowMoments? domain requests (checkViews || attempt)
  let build (p : RowMomentPlan domain) := makeCertifiedFieldBlocksWithEval? domain d.maxRows p.blocks fixed
  let baseline ← build base
  let pack (p : RowMomentPlan domain)
      (t : {t : Transformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
        FloatArrayDomain (L2Distance Rat) // ∀ xs, t.eval xs =
          ⟨(p.blocks.flatMap fun b => b.program.run (momentFieldCoordinate domain) xs).toArray⟩}) : Option Packed :=
    let metadata := if views then some (rowPlanValue p) else none
    let terms := some ⟨domain,p.terms,p.basis⟩
    packRowMomentInput? d p.blocks input t.val t.property metadata terms
  if attempt then
    if let some joint := do
      let candidate ← jointRowMoments? base fixed
      let t ← build candidate
      let distance : Nat := if fixed then 2 else 1
      let old : Rat := baseline.val.map distance
      let new : Rat := t.val.map distance
      -- Add/remove keeps its ideal radius. Allow a small numerical margin
      -- for the additional arithmetic at the supplied public row cap.
      if (if fixed then new ≥ old else new > old + old/1000) then failure
      pack candidate t
    then return joint
  pack base baseline

@[export odp_lean_compile_row_moment_views]
def ffiCompileRowMomentViews (s : PackedSpace) (requests : Value) : Option Packed := do
  let (d,batch) ← momentRowSpace? s
  if d.vector.size.isSome && d.vector.size != some d.maxRows then none else
  packPlannedRowMoments? d (← rowMomentRequests? requests) true true (batch.elim .logical .batch)

/-- Row moment views and the transformation are compiled together. The
    public proposed layout is checked against the original logical requests;
    the physical blocks are compiled once, not recompiled to infer offsets. -/
def ffiMakeRowMomentViewsWith (s : PackedSpace) (requests logical proposals : Value)
    (sparse : Bool) : Option Packed := do
  let (d,batch) ← momentRowSpace? s
  if d.vector.size.isSome && d.vector.size != some d.maxRows then none else
  let domain := d.vector.elementDomain
  let blocks ← compileMomentRequests? domain requests
  let physical := blocks.flatMap id
  let logicalBlocks ← compileMomentRequests? domain logical true
  let ps ← momentArgs? logicalBlocks.length proposals
  let terms := (physical.flatMap CertifiedMomentBlock.terms).toArray
  let mut ranges : Array (Nat × Nat) := #[]
  let mut offset := 0
  for bs in blocks do
    let width := (bs.map fun b => b.terms.length).sum
    ranges := ranges.push (offset,width)
    offset := offset+width
  let views ← (logicalBlocks.zip ps).mapM fun (bs,p) =>
    if sparse then checkMomentSparseViews? terms bs p
    else checkMomentAliases? terms ranges bs p
  packRowMomentViews? d physical (some (.list views.toArray)) batch

@[export odp_lean_make_row_moment_views]
def ffiMakeRowMomentViews (s : PackedSpace) (requests logical proposals : Value) :
    Option Packed :=
  ffiMakeRowMomentViewsWith s requests logical proposals false

@[export odp_lean_make_sparse_row_moment_views]
def ffiMakeSparseRowMomentViews (s : PackedSpace) (requests logical proposals : Value) :
    Option Packed :=
  ffiMakeRowMomentViewsWith s requests logical proposals true

/-- Evaluate sparse rows on a finite binary64 release. The only rounded
    operation is conversion of the exact result; overflow is rejected. -/
@[export odp_lean_decode_sparse_moment_view]
def ffiDecodeSparseMomentView (release rows : Value) : Option Value := do
  let z ← release.as .f64Array
  let count ← (← rows.first).as .nat
  let rs ← momentArgs? count (← rows.second)
  return .mk .f64Array (← momentDecodeSparseRows? z (← rs.mapM momentViewWeights?))

@[export odp_lean_moment_views]
def ffiMomentViews (t : Packed) : Option Value := t.momentViews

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

def fitDecode? (width : Nat) (rows : List (List (Nat × Rat))) (v : Value) : Option FloatArray := do
  let z ← v.as .f64Array
  if z.size != width then none else momentDecodeSparseRows? z rows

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
  let l : LinearFitLayout := ⟨d,← linearDesign? design⟩
  if l.valid then some l else none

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

def jointFitLayoutValue (joint : JointFitLayout) : Value :=
  let layouts := .list (joint.layouts.map linearLayoutValue).toArray
  match joint.mapping, joint.vector with
  | some mapping, _ => .product (.mk .natList [6,1]) (.product (fitPlanLayoutValue mapping) layouts)
  | none, some vector => .product (.mk .natList [6,2]) (.product (fitLayoutValue vector) layouts)
  | none, none => .product (.mk .natList [6]) layouts

def readJointFitLayout? (schema : Value) : Option JointFitLayout := do
  let header ← (← schema.first).as .natList
  let payload ← schema.second
  let (mapping,vector,items) ← match header with
    | [6] => some (none,none,payload)
    | [6,1] => some (some (← readFitPlanLayout? (← payload.first)),none,← payload.second)
    | [6,2] => some (none,some (← fitLayout? (← payload.first)),← payload.second)
    | _ => none
  let layouts ← (← fitTuple? items).mapM readLinearLayout?
  let joint : JointFitLayout := ⟨layouts,mapping,vector⟩
  if joint.valid then some joint else none

def packedFactorInput? (d : MomentDatasetDomain MomentFieldDomain) (s : MomentInputSchema)
    (tag : FitPlanLayout) : Option (Transformation MomentBatchDomain SymmetricDistance
      (MomentDatasetDomain MomentFieldDomain) SymmetricDistance) := do
  let fs ← tag.factor
  makePackedFactorRows? d tag.inputDomain s fs (← s.factorLanesFor? (fs.factors.map (·.column)))

def fitInputMatches (d logical : MomentDatasetDomain MomentFieldDomain) (batch : Option MomentInputSchema)
    (tag : Option FitPlanLayout) : Bool :=
  d == logical || ((do packedFactorInput? d (← batch) (← tag)) : Option _).isSome

def fitPlan? (p : Packed) : Option (FitPlanLayout × Value × Nat × List (List (Nat × Rat))) := do
  let (d,batch) ← momentRowSpace? p.inputSpace
  let (schema,width,rows) ← fitPlanRows? p
  let l ← readFitPlanLayout? schema
  if !fitInputMatches d l.inputDomain batch (some l) || rows.length != l.moments.summaryLayout.width then none else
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
  let readDesign : Value → Option (LinearFitDesign × Option FitFactorSet) := fun desc => do
    let head ← desc.first
    if (head.as .natList).isSome then
        some (← linearRawDesign? desc,none)
      else some (← linearRawDesign? head,some (← fitFactorSet? (← desc.second)))
  let layout : LinearFitDesign → Option FitFactorSet → Option LinearFitLayout := fun raw factor => do
    match factor with
      | none =>
        let l : LinearFitLayout := ⟨d,raw.normalize⟩
        if l.valid then some l else none
      | some f => f.expand? d raw.normalize
  let formulas ← (← fitTuple? (← args.second)).mapM fun spec => do
    let (raw,factor) ← readDesign (← spec.first)
    let config ← spec.second
    let (raw,config,offset) ← if config.first.bind (·.as .natList) == some [10] then do
        let payload ← config.second
        let [o] ← rowFieldRefs? (← (← payload.first).as .natList) | none
        if raw.responses.length != 1 then none else
        some ({ raw with responses := raw.responses ++ [o] },← payload.second,true)
      else some (raw,config,false)
    let (l,estimator,clip) ← if let some (8 :: fields) := config.first.bind (·.as .natList) then do
        -- The legacy header implies one endogenous field and also retains
        -- the requested reduced response Gram. New multi-endogenous fits
        -- need a response Gram only on the structural auxiliary.
        let n ← match fields with
          | [] => some 1
          | [n] => if 1 < n then some n else none
          | _ => none
        let refs ← rowFieldRefs? (← (← config.second).as .natList)
        let endogenous := refs.take n
        let instruments := refs.drop n
        if endogenous.length != n then none else
        let [response] := raw.responses | none
        let reduced := { raw with
          responses := endogenous ++ [response]
          terms := raw.terms ++ instruments.map (fun ref => [ref])
          responseGram := fields.isEmpty && raw.responseGram }
        let structRaw := { raw with terms := raw.terms ++ endogenous.map (fun ref => [ref]) }
        if !validIVDesigns reduced structRaw then none else
        some (← layout reduced factor,.iv (← layout structRaw factor),none)
      else do
        let l ← layout raw factor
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
        some (l,estimator,clip)
    return (⟨l,estimator,clip,factor,offset⟩ : LinearFitConsumer)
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
  if let some layout := consumers.coveringLayout? then
    let requests := if includeRequests == 1 || (includeRequests == 2 && layout.mapped) then
      layout.requests.map fitRequestValue else []
    return .product (fitPlanLayoutValue layout) (.product designs (.list requests.toArray))
  let joint ← consumers.jointLayout?
  if !joint.valid then none else
  let requests := if includeRequests == 1 || (includeRequests == 2 && joint.mapping.isSome) then
    joint.requests.map fitRequestValue else []
  return .product (jointFitLayoutValue joint) (.product designs (.list requests.toArray))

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

def compileLinearMonomials? (d : MomentFieldDomain) (terms : List LinearTerm) :
    Option (List (CertifiedMomentBlock d)) :=
  terms.mapM fun term => do certifyPolynomialCoordinate? d (← linearCoordinate? d term)

@[export odp_lean_make_row_monomials]
def ffiMakeRowMonomials (s : PackedSpace) (terms : Value) : Option Packed := do
  let (d,batch) ← momentRowSpace? s
  let ts ← linearTerms? terms
  if ts.isEmpty || (d.vector.size.isSome && d.vector.size != some d.maxRows) then none else
  let blocks ← compileLinearMonomials? d.vector.elementDomain ((ts.map normalizeLinearTerm).eraseDups)
  packRowMomentViews? d blocks none batch

def linearViewRows? (p : Packed) (terms : List LinearTerm) : Option (List (List (Nat × Rat))) := do
  let ⟨domain,physical,basis⟩ ← p.rowMomentTerms
  checkFitMomentRows? physical basis (← terms.mapM (linearCoordinate? domain))

@[export odp_lean_decode_row_monomials]
def ffiDecodeRowMonomials (p : Packed) (terms release : Value) : Option Value := do
  let ⟨⟨.f64Array,.l2Rat⟩,o,_,_⟩ := p.outputSpace | none
  let rows ← linearViewRows? p (← linearTerms? terms)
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

/-- Only this certified constructor attaches the design tag to a row map.
    Ordinary transformation composition drops moment-view metadata. -/
@[export odp_lean_make_design_rows]
def ffiMakeDesignRows (s : PackedSpace) (schema : Value) : Option Packed := do
  let (raw,batch) ← momentRowSpace? s
  let tag ← (readJointFitLayout? schema).bind (·.mapping) <|> readFitPlanLayout? schema
  let .linear l := tag.source | none
  if !tag.mapped then none else
  let bridge ← batch.mapM fun b =>
    if tag.factor.isSome && !b.factorLanes.isEmpty then packedFactorInput? raw b tag
    else some (MomentBatchDomain.unpackRows b raw)
  let d := bridge.elim raw (·.outputDomain)
  if tag.inputDomain != d then none else
  let build t := packTransformation ⟨.momentRows,.symmetric⟩ ⟨.momentRows,.symmetric⟩ t none
  let factor ← tag.factor.mapM fun f => return build (← f.makeRows? d)
  let clip ← tag.clip.mapM fun c => return build (← makeDesignRows? l c)
  let p ← match factor,clip with
    | some a,some b => (a.chain b).toOption
    | some a,none | none,some a => some a
    | none,none => none
  let p ← bridge.elim (some p) (fun t =>
    ((packTransformation ⟨.momentBatch,.symmetric⟩ ⟨.momentRows,.symmetric⟩ t none).chain p).toOption)
  return p.withMomentViews schema

/-- Read the fitted views from the physical terms of a checked mapped design. -/
def mappedFitViews? (p : Packed) (d : MomentDatasetDomain MomentFieldDomain) (schema : Value) :
    Option Value := do
  if let some joint := readJointFitLayout? schema then
    let tag ← joint.mapping
    if d != tag.moments.domain then none else
    let rows ← if let (some ⟨[f]⟩,none) := (tag.factor,tag.clip) then do
        let ⟨fields,physical,_⟩ ← p.rowMomentTerms
        let source := tag.inputDomain.vector.elementDomain
        if hf : fields = f.fields source then
          if ho : f.other < f.width then factorViewRows? f source ho (hf ▸ physical) joint.monomials
          else none
        else none
      else linearViewRows? p joint.monomials
    return .product schema (.list (rows.map momentSparseRowValue).toArray)
  let tag ← readFitPlanLayout? schema
  if d != tag.moments.domain then none else
  let views ← if let (some ⟨[f]⟩,none) := (tag.factor,tag.clip) then do
      let ⟨fields,physical,_⟩ ← p.rowMomentTerms
      if fields != d.vector.elementDomain then none else
      let source := tag.inputDomain.vector.elementDomain
      if hf : fields = f.fields source then
        if ho : f.other < f.width then
          let rows ← factorViewRows? f source ho (hf ▸ physical) tag.moments.summaryLayout.monomials
          pure (Value.list (rows.map momentSparseRowValue).toArray)
        else none
      else none
    else do
      let rows ← linearViewRows? p tag.moments.summaryLayout.monomials
      pure (.list (rows.map momentSparseRowValue).toArray)
  return .product (fitPlanLayoutValue tag) views

@[export odp_lean_bind_mapped_fit_layout]
def ffiBindMappedFitLayout (rowMap p : Packed) (schema : Value) : Option Packed := do
  if (rowMap.input.domain != .momentRows && rowMap.input.domain != .momentBatch) ||
      rowMap.output.domain != .momentRows then none else
  let ⟨⟨.momentRows,.symmetric⟩,d,_,_⟩ := p.inputSpace | none
  let origin ← rowMap.momentViews
  if let some joint := readJointFitLayout? schema then
    let tag ← joint.mapping
    let origin ← (readJointFitLayout? origin).bind (·.mapping)
    if origin.factor != tag.factor || origin.clip != tag.clip || origin.inputDomain != tag.inputDomain ||
        (tag.clip.isSome && !origin.sameDesignRows tag) then failure
  else
    let tag ← readFitPlanLayout? schema
    let origin ← readFitPlanLayout? origin
    if !origin.sameDesignRows tag then failure
  let views ← mappedFitViews? p d schema
  let composed ← (rowMap.chain p).toOption
  return (composed.withRowMomentTerms p).withMomentViews views

def makeFitMomentLayout? (l : FitPlanLayout) (terms : List LinearTerm)
    (batch : Option MomentInputSchema := none) : Option Packed := do
  let requests := l.requests ++ if terms.isEmpty then [] else [fitPolynomialRequest terms]
  packPlannedRowMoments? l.moments.domain requests false (!terms.isEmpty) (batch.elim .logical .batch)

def makeFitLayoutOnRows? (s : PackedSpace) (schema extra : Value) : Option Packed := do
  let (d,batch) ← momentRowSpace? s
  if let some joint := readJointFitLayout? schema then
    if joint.inputDomain? != some d then none else
    let domain ← joint.domain?
    let extras ← linearTerms? extra
    let requests := joint.requests ++
      if extras.isEmpty then [] else [fitPolynomialRequest extras]
    let p ← packPlannedRowMoments? domain requests false (!extras.isEmpty)
      (if joint.mapping.isSome then .logical else batch.elim .logical .batch)
    return ← if joint.mapping.isSome then ffiBindMappedFitLayout (← ffiMakeDesignRows s schema) p schema
      else ffiBindFitLayout p schema
  let tag ← readFitPlanLayout? schema
  if tag.inputDomain != d then none else
  let p ← makeFitMomentLayout? tag (← linearTerms? extra) (if tag.mapped then none else batch)
  if tag.mapped then ffiBindMappedFitLayout (← ffiMakeDesignRows s schema) p schema
  else ffiBindFitLayout p schema

def packMappedFitLayout? (raw : MomentDatasetDomain MomentFieldDomain) (s : MomentInputSchema)
    (tag : FitPlanLayout) (joint : Option JointFitLayout) (schema extra : Value) : Option Packed := do
  let .linear l := tag.source | none
  let d := tag.moments.domain
  if raw.maxRows != d.maxRows || raw.vector.size != d.vector.size ||
      (raw.vector.size.isSome && raw.vector.size != some raw.maxRows) then none else
  let m ← if let some fs := tag.factor then do
      let lanes ← s.factorLanesFor? (fs.factors.map (·.column))
      packedFactorDesign? raw.vector.elementDomain tag.inputDomain.vector.elementDomain l.fields s fs lanes
    else if h : raw.vector.elementDomain = l.fields then
      some (h ▸ MomentBatchRowMap.identity s raw.vector.elementDomain)
    else none
  let terms ← linearTerms? extra
  let requests := joint.elim tag.requests (·.requests) ++ if terms.isEmpty then [] else [fitPolynomialRequest terms]
  let pack {target} (m : MomentBatchRowMap s raw.vector.elementDomain target) :=
    if h : target = d.vector.elementDomain then
      packPlannedRowMoments? d requests false (!terms.isEmpty) (.mapped (h ▸ m))
    else none
  let p ← if let some c := tag.clip then
      if h : 0 ≤ c.radius then
        pack (m.append (c.field l.design.terms.length) (designRow l.design c)
          (fun row => designRow_member l.design c row h))
      else none
    else pack m
  return p.withMomentViews (← mappedFitViews? p d schema)

@[export odp_lean_make_fit_layout]
def ffiMakeFitLayout (s : PackedSpace) (schema extra : Value) : Option Packed := do
  let (raw,batch) ← momentRowSpace? s
  if let some b := batch then
    let joint := readJointFitLayout? schema
    let tag := joint.bind (·.mapping) <|> readFitPlanLayout? schema
    if let some tag := tag.filter (fun t => if t.factor.isSome then !b.factorLanes.isEmpty else t.clip.isSome) then
      return ← packMappedFitLayout? raw b tag joint schema extra
  makeFitLayoutOnRows? s schema extra

def linearPenalties? (v : Value) : Option (List Rat) := do
  let penalties ← (← v.as .f64Array).data.toList.mapM decodeFloat
  if penalties.isEmpty || penalties.any (· < 0) then none else some penalties

def linearStateValue (s : LinearFitState) : Value :=
  .product (.mk .nat s.rank) (.product (.mk .f64Array ⟨s.intercept⟩)
    (.list (s.coefficients.map (fun b => .mk .f64Array ⟨b⟩))))

def groupedLinearTag (l : GroupedLinearLayout) : Value :=
  .product (.mk .natList ([5,l.rowCap,l.carrier,l.random.toNat] ++ if l.panel != 0 then [l.panel] else []))
    (.product (.product (.mk .natList l.person)
      (.list (l.columns.map (Value.mk .natList)).toArray)) (fitPlanLayoutValue l.base))

def readGroupedLinearTag? (v : Value) : Option GroupedLinearLayout := do
  let some (5 :: b :: carrier :: random :: rest) := (← v.first).as .natList | none
  let panel ← match rest with
    | [] => some 0
    | [n] => if n > 0 then some n else none
    | _ => none
  let payload ← v.second
  let names ← payload.first
  let person ← (← names.first).as .natList
  let columns ← (← fitTuple? (← names.second)).mapM (·.as .natList)
  let base ← readFitPlanLayout? (← payload.second)
  let l : GroupedLinearLayout := ⟨base,person,columns,b,carrier,random == 1,panel⟩
  if random ≤ 1 && l.valid then some l else none

def groupedFitPlan? (p : Packed) :
    Option (GroupedLinearLayout × Value × Nat × List (List (Nat × Rat))) := do
  let (schema,width,rows) ← fitPlanRows? p
  let l ← readGroupedLinearTag? schema
  if rows.length != l.width then none else
  let carrier := if l.carrier == 0 then DomainKey.momentGrouped else .momentShared
  if !(p.input.domain == carrier || p.input.domain == .momentBatch) ||
      p.input.metric != .symmetric then none else
  return (l,schema,width,rows)

def groupedFitProject? (target : GroupedLinearLayout) (release : Value)
    (allowUnavailable : Bool := false) : Option (List Nat × Array Float) := do
  let source ← readGroupedLinearTag? (← release.first)
  let indices ← source.select? target
  let data ← (← release.second).as .f64Array
  if data.size != source.width || !data.data.all momentSlotValid then none else
  let selected ← indices.toArray.mapM (data.data[·]?)
  if !allowUnavailable && !selected.all (fun x => (decodeFloat x).isSome) then none else
  return (indices,selected)

def groupedPanelStatesValue? (l : GroupedLinearLayout) (read : Nat → Option Rat) : Option Value := do
  let states ← ([0,1,2].filter l.panel.testBit).mapM fun effect => do
    let (d,rows) ← l.panelView? effect
    let state := do
      let s ← d.summaryLayout.decodeBlocks? (← groupedPanelRead? rows read)
      let fits ← d.fitSummary? s [0] (exactMass := true)
      return .product (groupedLinearTag l) (linearStateValue (← fits.head?))
    return Value.optional state
  return .list states.toArray

def groupedLinearStatesValue? (l : GroupedLinearLayout) (data : FloatArray) (alphas : List Rat) :
    Option Value := do
  if l.panel != 0 then
    if alphas != [0] || data.size != l.width then none else
    let slots := data.data.map decodeFloat
    return ← groupedPanelStatesValue? l (fun i => slots[i]?.join)
  let states ← l.fitStates? (data.data.map decodeFloat) alphas
  let encode (v : GroupedVariance) : Value :=
    let status (n : Nat) := .product (.mk .nat n) (Value.optional none)
    match v with
    | .counts => status 0
    | .design => status 1
    | .available boundary a b =>
      .product (.mk .nat (if boundary then 2 else 3))
        (Value.optional (some (.mk .f64Array ⟨#[a,b]⟩)))
  let values := states.map (Option.map fun (state,variance) =>
    let fixed := Value.product (groupedLinearTag l) (linearStateValue state)
    variance.elim fixed (fun v => .product fixed (encode v)))
  let values ← if alphas.length > 1 then some (values.map Value.optional) else values.mapM id
  return .list values.toArray

@[export odp_lean_grouped_panel_moments]
def ffiGroupedPanelMoments (release : Value) (effect : UInt8) : Option Value := do
  let l ← readGroupedLinearTag? (← release.first)
  let (_,rows) ← l.panelView? effect.toNat
  let data := (← (← release.second).as .f64Array).data
  if data.size != l.width || !data.all momentSlotValid then none else
  let slots := data.map decodeFloat
  let stats ← (← groupedPanelRead? rows (fun i => slots[i]?.join)).mapM fitRound?
  return .product (.mk .f64Array ⟨stats⟩) (.list (rows.map momentSparseRowValue).toArray)

def fitDecodeSlots? (width : Nat) (rows : List (List (Nat × Rat))) (v : Value) : Option FloatArray := do
  let z ← v.as .f64Array
  if z.size != width then none else momentDecodeSparseSlots? z rows

def fitDecodedRelease? (schema : Value) (width : Nat) (rows : List (List (Nat × Rat)))
    (v : Value) : Option Value := do
  return .product schema (.mk .f64Array (← fitDecodeSlots? width rows v))

@[export odp_lean_decode_fit_moment_release]
def ffiDecodeFitMomentRelease (p : Packed) (release : Value) : Option Value := do
  let (schema,width,rows) ← (fitPlan? p).map Prod.snd <|> (groupedFitPlan? p).map Prod.snd <|>
    (jointFitPlan? p).map Prod.snd
  fitDecodedRelease? schema width rows release

@[export odp_lean_make_fit_moment_release]
def ffiMakeFitMomentRelease (p : Packed) (scale : UInt64) : Option PackedMeasurement := do
  let (schema,width,rows) ← (fitPlan? p).map Prod.snd <|> (groupedFitPlan? p).map Prod.snd <|>
    (jointFitPlan? p).map Prod.snd
  let noisy ← fitGaussian? p scale
  (noisy.postprocess (fun draw => .optional (do
    let decoded ← fitDecodedRelease? schema width rows draw
    return .product decoded draw))).toOption

def fitProjectRelease? (target : FitPlanLayout) (release : Value)
    (decode : FloatArray → Option (Array α)) : Option (List Nat × Array α) := do
  let data ← (← release.second).as .f64Array
  if !data.data.all momentSlotValid then none else
  if let some joint := readJointFitLayout? (← release.first) then
    let binding ← joint.bindSelection?
    let ⟨_,selection⟩ ← binding.select target
    let selected ← selection.read? data.data
    return (selection.indices.map Fin.val, ← decode ⟨selected⟩)
  let source ← readFitPlanLayout? (← release.first)
  let selection ← source.selection? target
  if data.size != source.moments.summaryLayout.width then none else
  let selected ← selection.selection.read? data.data
  return (selection.selection.indices.map Fin.val, ← decode ⟨selected⟩)

@[export odp_lean_project_fit_moments]
def ffiProjectFitMoments (schema release : Value) : Option Value := do
  if let some target := readGroupedLinearTag? schema then
    let (indices,data) ← groupedFitProject? target release
    return .product (.product (groupedLinearTag target) (.mk .f64Array ⟨data⟩)) (.mk .natList indices)
  let target ← readFitPlanLayout? schema
  let (indices,data) ← fitProjectRelease? target release fun data =>
    if data.data.all (fun x => (decodeFloat x).isSome) then some data.data else none
  return .product (.product (fitPlanLayoutValue target) (.mk .f64Array ⟨data⟩)) (.mk .natList indices)

def fitCompatibleData? (target : FitPlanLayout) (release : Value) : Option (Array Rat) :=
  (fitProjectRelease? target release (fun data => data.data.mapM decodeFloat)).map Prod.snd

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

def linearConsumerStatesValue? (c : FitConsumers) (reader : FitSummaryReader) (data : FloatArray) :
    Option Value := do
  (← readerConsumerStatesValue? c reader data).second

/-- Check every requested read against the visible release before running any
    consumer. Read summaries directly in that release's basis; refitting does
    not require constructing an intermediate projection in the plan's layout. -/
def fitReleasedConsumerStatesValue? (c : FitConsumers) (release : Value) : Option Value := do
  let schema ← release.first
  let stats ← (← release.second).as .f64Array
  if !stats.data.all momentSlotValid then none else
  let reader ← if let some source := readJointFitLayout? schema then source.summaryReader? else
    (readFitPlanLayout? schema).map (·.summaryReader)
  if !c.coveredByReader reader then none else
  readerConsumerStatesValue? c reader stats

@[export odp_lean_fit_plan_released_moments]
def ffiFitPlanReleasedMoments (p : Packed) (release specifications : Value) : Option Value := do
  let c ← if let some (joint,_,_,_) := jointFitPlan? p then do
      let c ← fitConsumers? (← joint.inputDomain?) specifications
      if joint.covers c then some c else none
    else do
      let (l,_,_,_) ← fitPlan? p
      let c ← fitConsumers? l.inputDomain specifications
      if c.coveredBy l then some c else none
  fitReleasedConsumerStatesValue? c release

@[export odp_lean_refit_linear_target]
def ffiRefitLinearTarget (schema release penalties : Value) : Option Value := do
  if let some l := readGroupedLinearTag? schema then
    let alphas ← linearPenalties? penalties
    let (_,data) ← groupedFitProject? l release (allowUnavailable := l.panel != 0 || alphas.length > 1)
    return ← groupedLinearStatesValue? l ⟨data⟩ alphas
  let tag ← readFitPlanLayout? schema
  let c ← linearFitConsumers? tag penalties
  (← fitReleasedConsumerStatesValue? c release).second

@[export odp_lean_refit_linear]
def ffiRefitLinear (p : Packed) (release penalties : Value) : Option Value := do
  let schema ← ((groupedFitPlan? p).map (·.2.1)) <|> ((fitPlan? p).map (·.2.1))
  ffiRefitLinearTarget schema release penalties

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

def fitAfterNoise (schema : Value) (width : Nat) (rows : List (List (Nat × Rat)))
    (solve : FloatArray → Option Value) : FitPostprocess := fun retain v =>
  .optional (do
    let stats ← fitDecodeSlots? width rows v
    -- Keep the physical draw even on reconstruction failure. The decoded
    -- cache preserves consumer rounding and avoids decoding again in hosts.
    -- A malformed physical draw still fails before fitting.
    if retain then
      let decoded := Value.product schema (.mk .f64Array stats)
      return .product (.optional (solve stats)) (.product decoded v)
    else solve stats)

def makeFitMeasurement? (p : Packed) (scale : UInt64) (retain : UInt8)
    (postprocess : Bool → Value → Value) : Option PackedMeasurement := do
  if retain > 1 then none else
  let noisy ← fitGaussian? p scale
  (noisy.postprocess (postprocess (retain == 1))).toOption

def fitPostprocess? (p : Packed) (specifications : Value) : Option FitPostprocess := do
  if let some (joint,schema,width,rows) := jointFitPlan? p then
    let consumers ← fitConsumers? (← joint.inputDomain?) specifications
    let reader ← joint.summaryReader?
    if !consumers.coveredByReader reader then none else
    return fitAfterNoise schema width rows (readerConsumerStatesValue? consumers reader)
  let (l,schema,width,rows) ← fitPlan? p
  let consumers ← fitConsumers? l.inputDomain specifications
  let reader := l.summaryReader
  if !consumers.coveredByReader reader then none else
  return fitAfterNoise schema width rows (readerConsumerStatesValue? consumers reader)

def linearFitPostprocess? (p : Packed) (penalties : Value) : Option FitPostprocess := do
  if let some (l,schema,width,rows) := groupedFitPlan? p then
    let alphas ← linearPenalties? penalties
    if (l.random || l.panel != 0) && alphas.any (· != 0) then none else
    return fitAfterNoise schema width rows (groupedLinearStatesValue? l · alphas)
  else do
    let (tag,schema,width,rows) ← fitPlan? p
    let c ← linearFitConsumers? tag penalties
    let reader := tag.summaryReader
    return fitAfterNoise schema width rows (linearConsumerStatesValue? c reader)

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
    if l.person != other.person || l.columns != other.columns || l.rowCap != other.rowCap ||
        l.carrier != other.carrier || !l.base.sameLinearAxes other.base then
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
  let (indices,data) ← fitProjectRelease? target release (fun data => data.data.mapM decodeFloat)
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
  let (indices,data) ← fitProjectRelease? source release (fun a => a.data.mapM decodeFloat)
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

def linearDiagnosticsValue (d : LinearFitLayout) (s : FitSummary) (fit : LinearFitState)
    (clip : Option DesignClip) (grouped : Bool) : Value :=
  let residual := d.residualCross? s fit clip
  .list #[.optional ((d.condition? s clip grouped).map (Value.mk .float)),
    .optional (residual.bind fitSummaryMatrixValue?),
    .optional ((residual.bind (d.rSquared? s)).map fun ratios =>
      .list (ratios.map fun v => .optional ((v.bind fitRound?).map (Value.mk .float)))),
    .mk .bool d.design.intercept]

@[export odp_lean_linear_fit_diagnostics]
def ffiLinearFitDiagnostics (release state offset : Value) (panel : UInt8) : Option Value := do
  let refs ← rowFieldRefs? (← offset.as .natList)
  let tag ← state.first
  let fit ← linearState? (← state.second)
  let (d,s,clip,grouped) ← if let some target := readGroupedLinearTag? tag then do
    if panel > 0 then
      let effect := panel.toNat-1
      if !target.panel.testBit effect then none else
      let target := { target with panel := 2^effect }
      let (_,data) ← groupedFitProject? target release (allowUnavailable := true)
      let (d,rows) ← target.panelView? effect
      let slots := data.map decodeFloat
      let s ← d.summaryLayout.decodeBlocks? (← groupedPanelRead? rows (fun i => slots[i]?.join))
      some (d,s,none,true)
    else
      let (_,data) ← groupedFitProject? target release
      let s ← target.pooled.decode? ⟨data.extract 0 target.pooled.width⟩
      some (← target.linear,s,none,true)
  else do
    let target ← readFitPlanLayout? tag
    let .linear d := target.source | none
    let source := linearOffsetSource target d refs
    let data ← fitCompatibleData? source release
    let s ← source.moments.summaryLayout.decodeBlocks? data
    let s ← if refs.isEmpty then some s else s.subtractOffset?
    some (d,s,target.clip,false)
  return linearDiagnosticsValue d s fit clip grouped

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

/-- Original requests specify signed axes or unscaled occupied scatter
    (within, between, both, or their sum). Each logical row is a short
    sum of exact calendar atoms, independent of the selected encoding. -/
def calendarLogicalCoordinates? (d : MomentCalendarDomain) (v : Value) :
    Option (List (List (CalendarViewAtom d))) := do
  match ← (← v.first).as .nat with
  | 5 =>
    let (l,r,h,reverse) ← calendarLagRequest? d v
    return (calendarLagCoordinates d l r h reverse).map (fun c => [.lag c])
  | 12 =>
    let [arg] ← momentArgs? 1 (← v.second) | none
    let mode::fields ← arg.as .natList | none
    if fields.isEmpty then none else
    let fields ← fields.mapM fun i =>
      if h : i < d.row.fields.size then some (⟨i,h⟩ : Fin d.row.fields.size) else none
    let groups ← match mode with
      | 0 => some [[false],[true]]
      | 1 => some [[false]]
      | 2 => some [[true]]
      | 3 => some [[false,true]]
      | _ => none
    let indices := fields.flatMap (momentFieldChoices d.row)
    return groups.flatMap fun modes => indices.flatMap fun a => indices.map fun b =>
      modes.map fun k => .centered (CalendarCenteredCoordinate.normalize ⟨k,a,b⟩)
  | _ => none

/-- Offsets and exact inverse scales come from the actual physical
    blocks. No second native compilation or host-side width inference. -/
def checkCalendarMomentViews? (d : MomentCalendarDomain)
    (blocks : List (CertifiedCalendarBlock d)) (logical : List Value) :
    Option (List (List (List (Nat × Rat)))) := do
  let layout ← calendarViewLayout? blocks
  let physical := layout.terms.toArray
  let mut offsets : Std.HashMap (Nat × Nat × Nat × Nat × Nat × Nat) Nat := {}
  for i in [:physical.size] do
    let (a,q) ← physical[i]?
    if q != 0 then offsets := offsets.insert a.key i
  logical.mapM fun r => do
    let rows ← calendarLogicalCoordinates? d r
    rows.mapM fun row => do
      let cert ← certifyCalendarView? physical (fun a => offsets[a.key]?) row
      return cert.weights.map (fun (i,q) => (i.val,q))

/-- Literal (including explicitly scaled) requests are compiled from the
    logical input itself. Their identity rows span the actual block. -/
def compileCheckedCalendarViews? (d : MomentCalendarDomain) (physical logical : List Value)
    (person : Bool := false) :
    Option (List (CertifiedCalendarBlock d) × List (List (List (Nat × Rat)))) := do
  let kinds ← logical.mapM fun r => do (← r.first).as .nat
  let isView (k : Nat) := k == 5 || k == 12
  let shared := (logical.zip kinds).filterMap fun (r,k) => if isView k then some r else none
  let bs ← compileCalendarMomentList? d physical
  let mut blocks := bs.flatten.toArray
  let mut checked ← checkCalendarMomentViews? d bs.flatten shared
  let mut offset := (blocks.map fun b => b.unit.coordinates.length).sum
  let mut views := #[]
  for (r,k) in logical.zip kinds do
    if isView k then
      let w::ws := checked | none
      checked := ws
      views := views.push w
    else
      if person && !(k == 6 || k == 7 || k == 10) then none else
      let added ← compileCalendarMomentList? d [r]
      let width := (added.flatten.map fun b => b.unit.coordinates.length).sum
      views := views.push ((List.range width).map fun i => [(offset+i,1)])
      blocks := blocks ++ added.flatten.toArray
      offset := offset+width
  return (blocks.toList,views.toList)

/-- A grouped reduction uses the same scalar field order as product blocks. -/
def momentReductionFeatures (d : MomentFieldDomain) : Array (MomentFieldIndex d) :=
  ((List.ofFn (fun i : Fin d.fields.size =>
    List.ofFn (fun j : Fin (d.fields[i.val]'i.isLt).width => (⟨i,j⟩ : MomentFieldIndex d)))).flatten).toArray

def momentReductionGroup? (v : Value) : Option MomentPairGroup := do
  let [kind,index] ← v.as .natList | none
  match kind with
  | 0 => some .all
  | 1 => some (.key index)
  | 2 => some .privacyUnit
  | 3 => some .singleton
  | _ => none

def momentReductionTerm? (v : Value) : Option MomentPairTerm := do
  let [outer,inner,left,right,coefficient] ← momentArgs? 5 v | none
  let g ← momentReductionGroup? outer
  let h ← momentReductionGroup? inner
  let l ← left.as .natList
  let r ← right.as .natList
  let q ← momentViewCoefficient? coefficient
  return ⟨g,h,l,r,q⟩

def compileMomentReductions? (rs : List Value) : Option (Array MomentPairRequest) := do
  let logical ← rs.mapM fun r => do
    if (← (← r.first).as .nat) != 11 then none else
    let [terms] ← momentArgs? 1 (← r.second) | none
    let count ← (← terms.first).as .nat
    let ts ← momentArgs? count (← terms.second)
    ts.mapM momentReductionTerm?
  return logical.toArray

def momentReductionIdentity (logical : Array MomentPairRequest) :
    CertifiedMomentPairLayout logical :=
  ⟨logical,fun i => ⟨[(i,1)],by intro n d; simp⟩⟩

def momentPrecisionGroups {R S : Type} [DecidableEq S] (physical : Array R) (signature : R → S) :
    List (List (R × Nat)) :=
  let indexed := physical.toList.zipIdx
  ((physical.toList.map signature).eraseDups).map fun s => indexed.filter (fun r => signature r.1 == s)

/-- Optional public audit data: ordered physical indices, the certified
    insertion energy of their common block, and squared rounding error per
    coordinate from the enclosing final-rounding pass. -/
def momentPrecisionBlock (ids : List Nat) (energy errorSq : Rat) (magnitudes : List Rat := []) : Value :=
  .list #[.mk .natList ids, .mk .radius energy, .mk .radius errorSq,
    .list (magnitudes.map (.mk .radius ·)).toArray]

structure EqualityMomentProgram {K : Type} (d : MomentGroupedDomain K) (key : K → Nat → Nat) where
  program : MomentDatasetProgram d
  run : List (List MomentPairObservation) → FloatArray
  sound : ∀ xs, run (xs.map (List.map (momentPairLift key
    (momentReductionFeatures d.vector.elementDomain.vector.elementDomain.row)))) = ⟨(program.compute xs).val⟩

def compileEqualityMomentsProfileWithEval? {K : Type} (d : MomentGroupedDomain K)
    (keyCount : Option Nat) (key : K → Nat → Nat) (logical : Array MomentPairRequest) (views : Bool)
    (allocation : Option MomentPairAllocation) (profile : Bool) :
    Option (EqualityMomentProgram d key × List (List (Nat × Rat)) × List Value) := do
  let layout ← if views then compileMomentPairViews? logical allocation else some (momentReductionIdentity logical)
  let features := momentReductionFeatures d.vector.elementDomain.vector.elementDomain.row
  let t ← compileMomentReductionWithEval? d keyCount key features layout
  let rows := List.ofFn fun i : Fin logical.size =>
    (layout.views i).weights.map fun (j,q) => (j.val,q)
  let audit ← if profile then (momentPrecisionGroups layout.physical (momentPairJointSignature features)).flatMapM fun b => do
    let rs := b.map Prod.fst
    let scalar ← momentPairScalarEnergy? d keyCount key features rs
    let blocks := if (momentPairJointEnergy? d key features rs).any (·.sqBound ≤ scalar.sqBound) then [b]
      else b.map ([·])
    blocks.mapM fun b => do
      let e ← momentPairEnergy? d keyCount key features (b.map Prod.fst)
      let magnitudes := b.map fun (r,_) => (r.map fun t => |t.coefficient| *
        momentPairProductMagnitude (momentPairMagnitude features) (t.left++t.right)).sum
      pure (momentPrecisionBlock (b.map Prod.snd) e.sqBound
        (t.val.errorSq/(momentSqrtUpper t.val.width)^2) magnitudes)
    else some []
  return (⟨t.val,fun obs => ⟨(momentRoundVector (layout.protectedEncoding obs)).val⟩,
    fun xs => congrArg FloatArray.mk (t.property xs).symm⟩,rows,audit)

def packedUnitSchemaMatches (d : MomentGroupedDomain (List Nat)) (s : MomentInputSchema) : Bool :=
  let row := d.vector.elementDomain.vector.elementDomain
  s.fields == row.row.fields.toList.map (·.width) &&
    row.time.all (fun | .key col _ => s.discrete[col]? == some .index)

/-- Checked packed equality planning over explicit logical key projections.
This internal entry point does not publish a host transport or infer tuple roles. -/
def compilePackedEqualityViews? (d : MomentGroupedDomain (List Nat)) (s : MomentInputSchema)
    (slots : List (List Nat)) (logical : Array MomentPairRequest)
    (allocation : Option MomentPairAllocation := none) :
    Option (Transformation MomentBatchDomain SymmetricDistance FloatArrayDomain (L2Distance Rat) ×
      List (List (Nat × Rat))) := do
  if !packedUnitSchemaMatches d s then none else
  let ps ← s.keyProjections? slots
  let (p,rows,_) ← compileEqualityMomentsProfileWithEval? d (some ps.val.size)
    (MomentKeyProjection.logicalKey ps.val) logical true allocation false
  let t ← p.program.toTransformationWithEval?
  let features := momentReductionFeatures d.vector.elementDomain.vector.elementDomain.row
  return (MomentBatchDomain.liftUnitsWith s t.val (fun b => p.run (b.projectedPairRows s ps.val features))
    (fun b h => by rw [b.projectedPairRows_eq s ps.val features h,p.sound,t.property]),rows)

def compileEqualityMomentsProfile? {K : Type} (d : MomentGroupedDomain K)
    (keyCount : Option Nat) (key : K → Nat → Nat) (logical : Array MomentPairRequest) (views : Bool)
    (allocation : Option MomentPairAllocation) (profile : Bool) :
    Option (MomentDatasetProgram d × List (List (Nat × Rat)) × List Value) := do
  let (p,rows,audit) ← compileEqualityMomentsProfileWithEval? d keyCount key logical views allocation profile
  return (p.program,rows,audit)

def compileEqualityMoments? {K : Type} (d : MomentGroupedDomain K)
    (keyCount : Option Nat) (key : K → Nat → Nat) (logical : Array MomentPairRequest) (views : Bool)
    (allocation : Option MomentPairAllocation := none) :
    Option (MomentDatasetProgram d × List (List (Nat × Rat))) := do
  let (t,rows,_) ← compileEqualityMomentsProfile? d keyCount key logical views allocation false
  return (t,rows)

def temporalFitParts? (schema : Value) : Option (List TemporalFitPart) := do
  (← fitTuple? schema).mapM fun item => do
    let header ← item.first
    let lags ← (← header.first).as .natList
    let refs ← rowFieldRefs? (← (← header.second).as .natList)
    let payload ← item.second
    let joint ← readJointFitLayout? (← payload.first)
    let consumers ← fitConsumers? (← joint.inputDomain?) (← payload.second)
    if joint.vector.isSome || consumers.vector.isSome then none else
    return ⟨lags,refs,joint,consumers⟩

def momentUnitSpace? (s : PackedSpace) : Option (MomentGroupedDomain (List Nat) × Option MomentInputSchema) :=
  match s with
  | ⟨⟨.momentShared,.symmetric⟩,d,_,_⟩ => some (d,none)
  | ⟨⟨.momentBatch,.symmetric⟩,.units d schema,_,_⟩ => some (d,some schema)
  | _ => none

structure TemporalMomentProgram (d : MomentGroupedDomain (List Nat)) where
  program : MomentDatasetProgram d
  run : MomentBatch → Array Float
  sound : ∀ b, run b = (program.compute b.units).val

def TemporalMomentProgram.append {d : MomentGroupedDomain (List Nat)}
    (p q : TemporalMomentProgram d) : TemporalMomentProgram d :=
  ⟨p.program.append q.program, fun b => p.run b ++ q.run b, fun b => by
    rw [p.sound,q.sound]; rfl⟩

def temporalWindow? (row : MomentFieldDomain) (lags : List Nat) (pairs : List (Nat × Nat))
    (fit : Bool) : Option ((w : MomentWindow) × Array (MomentWindowField row w)) := do
  if lags != lags.mergeSort (· ≤ ·) ||
      (fit && lags != (((pairs.map Prod.snd).filter (· != 0)).mergeSort (· ≤ ·)).eraseDups) ||
      pairs != (pairs.mergeSort (fun a b => (@compare _ lexOrd a b).isLE)).eraseDups then none else
  if hw : lags.Nodup ∧ ∀ h ∈ lags, 0 < h then
    let w : MomentWindow := ⟨lags,hw.1,hw.2⟩
    let refs ← pairs.toArray.mapM fun (field,offset) => do
      if h : field < row.fields.size ∧ (offset = 0 ∨ offset ∈ w.lags) then
        some (⟨⟨field,h.1⟩,offset,h.2⟩ : MomentWindowField row w)
      else none
    return ⟨w,refs⟩
  else none

def temporalConsumerPart? (flat : MomentDatasetDomain MomentFieldDomain)
    (lags : List Nat) (pairs : List (Nat × Nat)) (specs : Value) : Option TemporalFitPart := do
  let consumers ← fitConsumers? flat specs
  let joint ← consumers.jointLayout?
  if !joint.valid || joint.mapping.isSome || joint.vector.isSome || consumers.linear.any (fun consumer =>
    match consumer.outputTag.source with
    | .linear l => l.design.terms.flatten.any l.design.responses.contains ||
        (consumer.offset && consumer.layout.design.responses.getLast?.any l.design.responses.contains)
    | _ => true) then none else
  let used := (joint.layouts.flatMap fun l =>
    (l.design.responses ++ l.design.weight.toList ++ l.design.terms.flatten).map Prod.fst).eraseDups
  if used.length != pairs.length then none else
  return ⟨lags,pairs,joint,consumers⟩

/-- Bind only public window and equation specifications, without building a reduction. -/
def logicalTemporalParts? (d : MomentGroupedDomain (List Nat)) (partitions : Value) :
    Option (List BoundTemporalPart) := do
  let p ← momentPersonCalendar? d
  if d.vector.size.isSome || d.vector.elementDomain.vector.size.isSome then none else
  let items ← fitTuple? partitions
  if items.isEmpty then none else
  let parts ← items.mapM fun item => do
    let header ← item.first
    let lags ← (← header.first).as .natList
    let pairs ← rowFieldRefs? (← (← header.second).as .natList)
    let ⟨w,refs⟩ ← temporalWindow? p.domain.row lags pairs true
    if w.cap p.slots d.vector.elementDomain.maxRows == 0 then none else
    temporalConsumerPart? (momentDatasetDomain (w.fields refs) d.maxRows false) lags pairs (← item.second)
  if !(parts.map (·.lags)).Nodup then none else
  return (← bindTemporalParts? parts).2

def compileTemporalMoments? (s : PackedSpace) (partitions : Value) (fit : Bool) : Option Packed := do
  let (d,batch) ← momentUnitSpace? s
  let p ← momentPersonCalendar? d
  if !batch.all (fun s => decide (s.discrete[p.time]? = some .index)) then none else
  if d.vector.size.isSome || d.vector.elementDomain.vector.size.isSome then none else
  let head::rest ← fitTuple? partitions | none
  let compile := fun item => do
    let header ← Value.first item
    let lags ← (← header.first).as .natList
    let pairs ← rowFieldRefs? (← (← header.second).as .natList)
    let ⟨w,refs⟩ ← temporalWindow? p.domain.row lags pairs fit
    if w.cap p.slots d.vector.elementDomain.maxRows == 0 then none else
    do
      let align := p.windowMap w refs false
      let flat := momentDatasetDomain (w.fields refs) d.maxRows false
      let specs ← item.second
      let (terms,tag) ← if fit then do
        let part ← temporalConsumerPart? flat lags pairs specs
        some (part.joint.monomials,Value.product header (.product (jointFitLayoutValue part.joint) specs))
      else some (← linearTerms? specs,.mk .nat 0)
      let coordinate := flat.vector.elementDomain.bindCoordinates
      let (program,rows,_) ← compileEqualityMomentsProfileWithEval? align.outputDomain none (fun _ _ => 0)
        (← terms.toArray.mapM fun term => do
          return [⟨.singleton,.all,← term.mapM coordinate,[],1⟩]) true none false
      let logical : MomentDatasetProgram d := program.program.pullback align.eval
        (fun xs hx => align.valid xs ⟨⟨trivial,hx.1.2⟩,hx.2⟩)
        (fun h => h.mapUnits _)
      let features := momentReductionFeatures (w.fields refs)
      let temporal : TemporalMomentProgram d :=
        ⟨logical,fun b => (program.run (b.windowPairRows p w refs features)).data,fun b => by
          rw [b.windowPairRows_eq]
          exact congrArg FloatArray.data (program.sound (align.eval b.units))⟩
      return (temporal,rows,tag,lags)
  let (first,rows,tag,lags) ← compile head
  let (program,rows,tags,_) ← rest.foldlM (fun (program,rows,tags,seen) item => do
    let (next,more,tag,lags) ← compile item
    if seen.contains lags then none else
    return (program.append next,rows ++ more.map (·.map fun (i,q) => (program.program.width+i,q)),
      tags.push tag,lags::seen)) (first,rows,#[tag],[lags])
  let tx ← program.program.toTransformationWithEval?
  let views := some (.product (.list tags) (.list (rows.map momentSparseRowValue).toArray))
  match batch with
  | none => return packTransformation ⟨.momentShared,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ tx.val views
  | some schema =>
    let lifted := MomentBatchDomain.liftUnitsWith schema tx.val (fun b => ⟨program.run b⟩)
      (fun b _ => (congrArg FloatArray.mk (program.sound b)).trans (tx.property b.units).symm)
    return packTransformation ⟨.momentBatch,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ lifted views

@[export odp_lean_make_temporal_fit_layout]
def ffiMakeTemporalFitLayout (s : PackedSpace) (partitions : Value) : Option Packed :=
  compileTemporalMoments? s partitions true

@[export odp_lean_make_temporal_moment_views]
def ffiMakeTemporalMomentViews (s : PackedSpace) (partitions : Value) : Option Packed :=
  compileTemporalMoments? s partitions false

def bindTemporalFit? (p : Packed) : Option BoundTemporalFit := do
  let (domain,_) ← momentUnitSpace? p.inputSpace
  let (schema,width,rows) ← fitPlanRows? p
  BoundTemporalFit.bind? domain (← temporalFitParts? schema) width rows

def temporalFitRead? (spans : List BoundTemporalPart) (width : Nat)
    (rows : List (List (Nat × Rat))) (release : Value) (firstStage : Bool) : Option Value := do
  let data := (← fitDecodeSlots? width rows release).data.map decodeFloat
  let results ← spans.mapM fun ⟨t,binding,start⟩ => do
    let select ← binding.summaryReader.selector? (data.extract start (start+binding.width))
    let stages := t.consumers.linear.map fun c =>
      if !firstStage then some c else match c.estimator with
      | .iv _ =>
        let layout := { c.layout with design := { c.layout.design with responses := c.layout.design.responses.dropLast } }
        some { c with layout, estimator := .leastSquares 0 }
      | _ => none
    let (_,states) ← ({ t.consumers with linear := stages.filterMap id, allowUnavailable := true }).fit? select
    let entries := (stages.foldl (fun (out,rest) c => match c,rest with
      | some request,state::rest => (out.push (some (request,state)),rest)
      | _,_ => (out.push none,rest)) (#[],states)).1
    return .list (entries.map fun entry => match entry with
    | none => .product (.optional none) (.product (.mk .bool false) (.optional none))
    | some (c,state) =>
      let mass := (select c.tag).bind (·.mass)
      let diagnostics := do
        let f ← state
        let .linear l := c.outputTag.source | none
        let summary ← match c.estimator with
          | .iv _ => select c.outputTag
          | _ => if c.offset then (select c.tag).bind FitSummary.subtractOffset? else select c.tag
        return linearDiagnosticsValue l summary f none false
      Value.product (.optional (state.map fun f => .product (fitPlanLayoutValue c.outputTag) (linearStateValue f)))
        (.product (.mk .bool (mass.any (· ≤ 0))) (.optional diagnostics)))
  return .list results.toArray

/-- Refit only through the visible temporal view, while reading the original
    physical draw once. Matching a hidden root window is not sufficient. -/
@[export odp_lean_fit_temporal_release]
def ffiFitTemporalRelease (source : Packed) (space : PackedSpace) (visible requested release : Value)
    (firstStage : UInt8) : Option Value := do
  if firstStage > 1 then none else
  let root ← bindTemporalFit? source
  let (domain,_) ← momentUnitSpace? space
  if root.domain != domain then none else
  let view ← logicalTemporalParts? domain visible
  let target ← logicalTemporalParts? domain requested
  let targetIndices ← temporalPartSelection? view target
  let viewIndices := (← temporalPartSelection? root.parts view).toArray
  let rootRows := root.rows.toArray
  let targetRows ← targetIndices.mapM fun i => do rootRows[← viewIndices[i]?]?
  temporalFitRead? target root.physicalWidth targetRows release (firstStage == 1)

def temporalFitPostprocess? (p : Packed) : Option FitPostprocess := do
  let bound ← bindTemporalFit? p
  let _ ← bound.selection? bound
  return fun keep draw => .optional (do
    let states ← temporalFitRead? bound.parts bound.physicalWidth bound.rows draw false
    return if keep then .product states draw else states)

@[export odp_lean_temporal_fit_selection]
def ffiTemporalFitSelection (source : Packed) (space : PackedSpace) (visible requested : Value) : Option Value := do
  let root ← bindTemporalFit? source
  let (domain,_) ← momentUnitSpace? space
  if root.domain != domain then none else
  let view ← logicalTemporalParts? domain visible
  let target ← logicalTemporalParts? domain requested
  let _ ← temporalPartSelection? root.parts view
  return .mk .natList (← temporalPartSelection? view target)

def groupedLinearLayout? {K : Type} (d : MomentGroupedDomain K) (carrier : Nat)
    (desc : Value) (person : List Nat) (columns : List (List Nat)) (random : Bool) (panel : Nat) :
    Option (GroupedLinearLayout × Option FitFactor) := do
  let unit := d.vector.elementDomain
  let row := unit.vector.elementDomain
  if row.time.isSome || unit.vector.size.isSome || d.vector.size.isSome then none else
  let flat := momentDatasetDomain row.row d.maxRows false
  let readDesign (desc : Value) : Option LinearFitDesign := do
    let s ← linearDesign? desc
    return { s with responseGram := s.responseGram || random }
  let (l,factor) ← (if ((← desc.first).as .natList).isSome then do
      let s ← readDesign desc
      let l : LinearFitLayout := ⟨flat,s⟩
      if l.valid then some (l,none) else none
    else do
      let f ← fitFactor? (← desc.second)
      pure (← f.expand? flat (← readDesign (← desc.first)),some f) : Option (LinearFitLayout × Option FitFactor))
  let tag : GroupedLinearLayout := ⟨⟨.linear l,none,factor.map (fun f => ⟨[f]⟩)⟩,person,columns,unit.maxRows,carrier,random,panel⟩
  if tag.valid then some (tag,factor) else none

/-- Bind one grouped formula to the existing equality workload. The optional
    factor is appended inside each complete protected unit. -/
def makeGroupedLinearLayout? {K : Type} (d : MomentGroupedDomain K) (carrier : Nat)
    (key : SpaceKey) (desc : Value) (person : List Nat) (columns : List (List Nat)) (random : Bool) (panel : Nat)
    (pack : Transformation (MomentGroupedDomain K) SymmetricDistance
      FloatArrayDomain (L2Distance Rat) → Packed)
    (packRows : Transformation (MomentGroupedDomain K) SymmetricDistance
      (MomentGroupedDomain K) SymmetricDistance → Packed) : Option Packed := do
  let (tag,factor) ← groupedLinearLayout? d carrier desc person columns random panel
  let mapped ← factor.mapM (·.groupedRows? d)
  let target := mapped.elim d (·.outputDomain)
  let (program,rows) ← compileEqualityMoments? target none (fun _ _ => 0) (← tag.requests?) true
  let p := pack (← program.toTransformation?)
  let p ← mapped.elim (some p) (fun t => ((packRows t).chain p).toOption)
  if p.input != key then none else
  return p.withMomentViews (.product (groupedLinearTag tag) (.list (rows.map momentSparseRowValue).toArray))

def packedGroupedFactorFields? (raw : MomentFieldDomain) (s : MomentInputSchema)
    (f : FitFactor) : Option (MomentFieldDomain × List Nat) := do
  let _ ← raw.fields[f.column]?
  return (⟨raw.fields.set! f.column ⟨1,(f.width-1 : Nat),true⟩⟩,← s.factorLanesFor? [f.column])

def packedGroupedFactorDomain? (raw : MomentGroupedDomain (List Nat)) (s : MomentInputSchema)
    (f : FitFactor) : Option (MomentGroupedDomain (List Nat) × List Nat) := do
  let unit := raw.vector.elementDomain
  let row := unit.vector.elementDomain
  if unit.vector.size.isSome || raw.vector.size.isSome then none else
  let (logical,lanes) ← packedGroupedFactorFields? row.row s f
  let _ ← packedFactorRow? row.row logical s ⟨[f]⟩ lanes
  return ({raw with vector := {raw.vector with elementDomain :=
    {unit with vector := {unit.vector with elementDomain := {row with row := logical}}}}},lanes)

/-- The same expanded domain certifies the grouped workload, but the runtime
    reads each required operand from the packed coordinates. -/
def compilePackedGroupedFactor? (raw : MomentGroupedDomain (List Nat)) (s : MomentInputSchema)
    (desc : Value) (person : List Nat) (columns : List (List Nat)) (random : Bool) (panel : Nat)
    (f : FitFactor) (carrier : Nat := 1) : Option Packed := do
  let fields := raw.vector.elementDomain.vector.elementDomain.row
  -- Restore the logical marker domain for public binding, but do not build
  -- that intermediate carrier when evaluating the transformation.
  let (logicalInput,lanes) ← packedGroupedFactorDomain? raw s f
  let logical := logicalInput.vector.elementDomain.vector.elementDomain.row
  let factors : FitFactorSet := ⟨[f]⟩
  let (tag,some checkedFactor) ← groupedLinearLayout? logicalInput carrier desc person columns random panel | none
  if checkedFactor != f then none else
  let design ← packedFactorDesign? fields logical (factors.fields logical) s factors lanes
  let bridge ← design.unitTransformation? raw
  let target := bridge.val.outputDomain
  let key : List Nat → Nat → Nat := fun _ _ => 0
  let (p,rows,_) ← compileEqualityMomentsProfileWithEval? target none key (← tag.requests?) true none false
  let t ← p.program.toTransformationWithEval?
  let features := momentReductionFeatures target.vector.elementDomain.vector.elementDomain.row
  let mapped : MomentBatchRowMap s fields target.vector.elementDomain.vector.elementDomain.row :=
    bridge.property.2.1.symm ▸ design
  let run b := if h : b.schema = s then p.run ((mapped.unitReader b h).pairRows b features (fun _ _ => 0))
    else ⟨#[]⟩
  have sound b (h : b.schema = s) : run b = t.val.eval (bridge.val.eval b) := by
    dsimp only [run]
    rw [dite_eq_left h, MomentBatchUnitReader.pairRows_eq _ b features key _ (fun _ => rfl),
      t.property, ← p.sound, bridge.property.2.2]
    simp [MomentBatchUnitReader.units,MomentBatchRowMap.unitReader,mapped,MomentBatchRowMap.cast_row,features]
  let tx ← MomentBatchDomain.runUnitsAfter? raw s bridge.val bridge.property.1 t.val run sound
  return packTransformation ⟨.momentBatch,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ tx
    (some (.product (groupedLinearTag tag) (.list (rows.map momentSparseRowValue).toArray)))

def groupedLinearSettings? (spec : Value) : Option (Bool × Nat × List Nat × List (List Nat)) := do
  let mode ← spec.first
  let (random,panel) ← (mode.as .bool).map (·,0) <|> (mode.as .nat).map (false,·)
  let names ← spec.second
  let person ← (← names.first).as .natList
  let columns ← (← fitTuple? (← names.second)).mapM (·.as .natList)
  return (random,panel,person,columns)

@[export odp_lean_grouped_projection_target]
def ffiGroupedProjectionTarget (s : PackedSpace) (desc spec : Value) : Option Value := do
  let (random,panel,person,columns) ← groupedLinearSettings? spec
  let build {K : Type} (d : MomentGroupedDomain K) (carrier : Nat) :=
    (groupedLinearLayout? d carrier desc person columns random panel).map (groupedLinearTag ∘ Prod.fst)
  match s with
  | ⟨⟨.momentGrouped,.symmetric⟩,d,_,_⟩ => build d 0
  | ⟨⟨.momentShared,.symmetric⟩,d,_,_⟩ => build d 1
  | _ => none

@[export odp_lean_make_grouped_linear_layout]
def ffiMakeGroupedLinearLayout (s : PackedSpace) (desc spec : Value) : Option Packed := do
  -- The optional marker preserves the logical person-only schema when
  -- a scalar-key grouped input is transported as key-free packed units.
  let mode ← spec.first
  let (spec,scalarKeys) ← (match mode.first, mode.second with
    | some mode, some marker => do
      if marker.as .nat != some 0 || s.kind.domain != .momentBatch then none else
      some (.product mode (← spec.second),true)
    | _,_ => some (spec,false) : Option (Value × Bool))
  let (random,panel,person,columns) ← groupedLinearSettings? spec
  match s with
  | ⟨⟨.momentGrouped,.symmetric⟩,d,_,_⟩ =>
    makeGroupedLinearLayout? d 0 ⟨.momentGrouped,.symmetric⟩ desc person columns random panel
      (fun t => packTransformation ⟨.momentGrouped,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t none)
      (fun t => packTransformation ⟨.momentGrouped,.symmetric⟩ ⟨.momentGrouped,.symmetric⟩ t none)
  | ⟨⟨.momentShared,.symmetric⟩,d,_,_⟩ =>
    makeGroupedLinearLayout? d 1 ⟨.momentShared,.symmetric⟩ desc person columns random panel
      (fun t => packTransformation ⟨.momentShared,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t none)
      (fun t => packTransformation ⟨.momentShared,.symmetric⟩ ⟨.momentShared,.symmetric⟩ t none)
  | ⟨⟨.momentBatch,.symmetric⟩,.units d schema,_,_⟩ =>
    if scalarKeys && !schema.discrete.all (· == .factor) then none else
    let carrier := if scalarKeys then 0 else 1
    if let some f := (desc.second.bind fitFactor?) then
      compilePackedGroupedFactor? d schema desc person columns random panel f carrier
    else
      let (tag,none) ← groupedLinearLayout? d carrier desc person columns random panel | none
      let (tx,rows) ← compilePackedEqualityViews? d schema [] (← tag.requests?)
      return packTransformation ⟨.momentBatch,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ tx
        (some (.product (groupedLinearTag tag) (.list (rows.map momentSparseRowValue).toArray)))
  | _ => none

def ffiCompileMomentReductions? {K : Type} (d : MomentGroupedDomain K)
    (keyCount : Option Nat) (key : K → Nat → Nat) (rs : List Value) (views : Bool) :
    Option (MomentDatasetProgram d × List (List (Nat × Rat))) := do
  compileEqualityMoments? d keyCount key (← compileMomentReductions? rs) views

/-- Compile all grouped reductions into one checked moment program.
    Grouped product syntax is lowered to the same sparse pair requests. -/
def ffiCompileGroupedMomentRequests? {A : Type} (d : MomentGroupedDomain A)
    (keyCount : Option Nat) (key : A → Nat → Nat) (requests : Value) (views : Bool) :
    Option (Transformation (MomentGroupedDomain A) SymmetricDistance
      FloatArrayDomain (L2Distance Rat) × Option Value) := do
  let count ← (← requests.first).as .nat
  if count == 0 then none else
  let rs ← momentArgs? count (← requests.second)
  let (p,vs) ← ffiCompileMomentReductions? d keyCount key rs views
  return (← p.toTransformation?,if views then some (.list (vs.map momentSparseRowValue).toArray) else none)

def momentRequestKind? (v : Value) : Option Nat := do
  (← v.first).as .nat

def personCalendarPhysicalRequest? (d : MomentCalendarDomain) (r : Value) : Option Value := do
  match ← momentRequestKind? r with
  | 5 =>
    let (l,r,h,rev) ← calendarLagRequest? d r
    let axes := if rev then [r.val,l.val,h] else [l.val,r.val,h]
    return .product (.mk .nat 5) (.product (.mk .natList axes) (.mk .nat 0))
  | 4 | 6 | 7 | 10 => some r
  | _ => none

def personCalendarDirectIndices? (d : MomentCalendarDomain) (r : Value)
    (bs : List (CertifiedCalendarBlock d)) : Option (List Nat) := do
  if (← momentRequestKind? r) == 5 then
    let checked ← checkCalendarMomentViews? d bs [r]
    let [rows] := checked | none
    rows.mapM fun row => do
      let [(i,q)] := row | none
      if q = 1 then some i else none
  else
    return List.range ((bs.map (fun b => b.unit.coordinates.length)).sum)

inductive PersonMomentRequest
  | equality (request : MomentPairRequest)
  | lag (request : MomentLagRequest)
  | calendar (request : Value)

def personCovarianceComponent? (v : Value) : Option MomentPairComponent := do
  let [support,kernel] ← momentArgs? 2 v | none
  let code ← support.as .natList
  let support ← if code == [4,0] then some MomentPairSupport.lagOne
    else (momentReductionGroup? support).map MomentPairSupport.equality
  let count ← (← kernel.first).as .nat
  let terms ← momentArgs? count (← kernel.second)
  let terms ← terms.mapM fun t => do
    let [q,l,r] ← momentArgs? 3 t | none
    return (← momentViewCoefficient? q,← l.as .natList,← r.as .natList)
  return ⟨support,terms⟩

def personLagTerm? (v : Value) : Option (Rat × MomentLagAtom) := do
  let [key,divisor,left,right,coefficient] ← momentArgs? 5 v | none
  let key ← match ← key.as .natList with
    | [] => some none
    | [k] => some (some k)
    | _ => none
  let divisor ← match ← divisor.as .nat with
    | 0 => some MomentLagDivisor.none
    | 1 => some MomentLagDivisor.person
    | 2 => some MomentLagDivisor.key
    | _ => none
  return (← momentViewCoefficient? coefficient,⟨key,divisor,← left.as .natList,← right.as .natList⟩)

def personMomentRequests? (r : Value) : Option (List PersonMomentRequest) := do
  match ← momentRequestKind? r with
  | 11 =>
    let #[request] ← compileMomentReductions? [r] | none
    return [.equality request]
  | 13 =>
    let [terms] ← momentArgs? 1 (← r.second) | none
    let ts ← momentArgs? (← (← terms.first).as .nat) (← terms.second)
    return [.lag (← ts.mapM personLagTerm?)]
  | 14 =>
    let [design,components] ← momentArgs? 2 (← r.second) | none
    let ws ← momentArgs? (← (← design.first).as .nat) (← design.second)
    let cs ← momentArgs? (← (← components.first).as .nat) (← components.second)
    let ws ← ws.mapM (fun w => w.as .natList)
    let cs ← cs.mapM personCovarianceComponent?
    if ws.isEmpty || cs.isEmpty then none else
    return (momentPairRegressionRequests ws cs).toList.map fun
      | .equality t => .equality t
      | .lag t => .lag t
  | _ => return [.calendar r]

def personScalarCalendarRequest? (d : MomentCalendarDomain) (r : Value) :
    Option (CalendarLagCoordinate d) := do
  if (← momentRequestKind? r) != 5 then none else
  let (l,r,h,rev) ← calendarLagRequest? d r
  let [c] := calendarLagCoordinates d l r h rev | none
  if c.scalarLagOne then some c else none

/-- Choose the executor from its public geometry. A one-coordinate
    calendar block can use the row cap without losing a joint field
    bound. On shorter calendars retain the existing whole-slot block. -/
def personSharedCalendarRequests? {d : MomentGroupedDomain (List Nat)} (p : MomentPersonCalendar d)
    (features : Array (MomentFieldIndex p.domain.row)) (rs : List Value)
    (lags : List MomentLagRequest) (sparse : Bool) : Option (List Value) := do
  let rs ← rs.mapM (personCalendarPhysicalRequest? p.domain)
  let rest := rs.filter (fun r => (personScalarCalendarRequest? p.domain r).isNone)
  if sparse then return rest
  let axes (c : CalendarLagCoordinate p.domain) := (c.left.1.val,c.right.1.val)
  let ordinary := rs.filterMap (personScalarCalendarRequest? p.domain)
  let reductions := lags.filterMap (momentLagScalarCoordinate? (d := p.domain) features ∘ momentLagCanonical)
  let ordered := ((ordinary ++ reductions).map axes).dedup.mergeSort
    (fun a b => decide (a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 ≤ b.2))
  return (ordered.map fun (l,r) =>
    Value.product (.mk .nat 5) (.product (.mk .natList [l,r,1]) (.mk .nat 0))) ++ rest

def personLowerScalarCalendar {d : MomentGroupedDomain (List Nat)} (p : MomentPersonCalendar d)
    (features : Array (MomentFieldIndex p.domain.row)) (r : PersonMomentRequest) : PersonMomentRequest :=
  match r with
  | .calendar v =>
    let lower := do
      let c ← personScalarCalendarRequest? p.domain v
      let seed ← momentLagCalendarSeed? p features (.lag c,1)
      return PersonMomentRequest.lag seed.request
    lower.getD r
  | _ => r

/-- Checked packed lag planning. The time slot still identifies a physical
index lane; only equality atoms use the logical key projection. Validate even
atoms removed by canonicalization, so a cancelled atom cannot hide a bad slot. -/
def compilePackedLagViews? (d : MomentGroupedDomain (List Nat)) (s : MomentInputSchema)
    (slots : List (List Nat)) (logical : Array MomentLagRequest) :
    Option (Transformation MomentBatchDomain SymmetricDistance FloatArrayDomain (L2Distance Rat) ×
      List (List (Nat × Rat))) := do
  if !packedUnitSchemaMatches d s then none else
  let ps ← s.keyProjections? slots
  let p ← momentPersonCalendar? d
  let features := momentReductionFeatures d.vector.elementDomain.vector.elementDomain.row
  if !logical.all (fun r => r.all (fun (_,a) =>
      a.valid features.size && a.key.all (fun j => j < ps.val.size))) then none else
  let layout ← compileMomentLagViews? logical #[] (momentLagScalarRepresentative (d := p.domain) features)
  let l ← compileMomentLagReductionWithEval? d features layout.physical (MomentKeyProjection.logicalKey ps.val)
  let t ← l.program.toTransformationWithEval?
  let rows := List.ofFn fun i : Fin logical.size =>
    (layout.views i).weights.map fun (j,q) => (j.val,q)
  let run b := ⟨l.run (b.projectedLagRows s ps.val features l.calendar.time l.calendar.slots)⟩
  return (MomentBatchDomain.liftUnitsWith s t.val run (fun b h => by
    dsimp only [run]
    rw [b.projectedLagRows_eq s ps.val features h,l.sound,t.property]),rows)

structure PersonMomentProgram (d : MomentGroupedDomain (List Nat)) where
  program : MomentDatasetProgram d
  batch : Option {run : MomentBatch → MomentBatchUnitReader d.vector.elementDomain.vector.elementDomain.row → FloatArray //
    ∀ b reader, run b reader = ⟨(program.compute (reader.units b)).val⟩} := none

/-- `none` keeps legacy physical slot numbering; an explicit plan uses
    logical slots, even when the projection array is empty. -/
abbrev PersonKeyPlan := Option (Array MomentKeyProjection)

def personKeyRead (keys : PersonKeyPlan) : List Nat → Nat → Nat :=
  keys.elim (fun k j => k[j]?.getD 0) MomentKeyProjection.logicalKey

def personPackedKey (keys : PersonKeyPlan) (b : MomentBatch) (row slot : Nat) : Nat :=
  match keys with
  | none => b.keyAt row slot 0
  | some ps => (MomentKeyProjection.read? ps (fun j => b.keyAt row j 0) slot).getD 0

theorem personPackedKey_eq (keys : PersonKeyPlan) (b : MomentBatch) (row : Nat) :
    personPackedKey keys b row = personKeyRead keys (b.keyedAt row).1 := by
  funext slot
  cases keys with
  | none => exact b.keyAt_eq row slot 0
  | some ps => exact congrArg (·.getD 0) (b.projectedKey_eq ps row slot)

def personPairReader {d : MomentFieldDomain} (keys : PersonKeyPlan)
    (features : Array (MomentFieldIndex d)) (b : MomentBatch) (reader : MomentBatchUnitReader d) :=
  reader.pairRows b features (personPackedKey keys b)

theorem personPairReader_eq {d : MomentFieldDomain} (keys : PersonKeyPlan)
    (features : Array (MomentFieldIndex d)) (b : MomentBatch) (reader : MomentBatchUnitReader d) :
    personPairReader keys features b reader = (reader.units b).map
      (List.map (momentPairLift (personKeyRead keys) features)) :=
  reader.pairRows_eq b features _ _ (personPackedKey_eq keys b)

def personLagReader {d : MomentFieldDomain} (keys : PersonKeyPlan)
    (features : Array (MomentFieldIndex d)) (b : MomentBatch) (reader : MomentBatchUnitReader d) (time slots : Nat) :=
  let observe := reader.observe features (personPackedKey keys b)
  b.mapUnitRows fun row => (b.keyAt row time slots,observe row)

theorem personLagReader_eq {d : MomentFieldDomain} (keys : PersonKeyPlan)
    (features : Array (MomentFieldIndex d)) (b : MomentBatch) (reader : MomentBatchUnitReader d) (time slots : Nat) :
    personLagReader keys features b reader time slots = (reader.units b).map
      (fun rows => momentLagLift time slots features rows (personKeyRead keys)) := by
  simp only [personLagReader,momentLagLift,MomentBatchUnitReader.units,MomentBatch.mapUnitRows,List.map_map,
    Function.comp_def,reader.observe_eq b features _ _ (personPackedKey_eq keys b),b.keyAt_eq]

def personMomentProgramWithEval {d : MomentGroupedDomain (List Nat)}
    (features : Array (MomentFieldIndex d.vector.elementDomain.vector.elementDomain.row)) (keys : PersonKeyPlan)
    (pair : EqualityMomentProgram d (personKeyRead keys))
    (lag : MomentLagProgram d features (personKeyRead keys)) (calendar : MomentDatasetProgram d)
    (calendarRun : {f : MomentBatch → MomentBatchUnitReader d.vector.elementDomain.vector.elementDomain.row → Array Float //
      ∀ b reader, f b reader = (calendar.compute (reader.units b)).val}) :
    PersonMomentProgram d :=
  let pairFeatures := momentReductionFeatures d.vector.elementDomain.vector.elementDomain.row
  ⟨(pair.program.append lag.program).append calendar,
    some ⟨fun b reader => ⟨(pair.run (personPairReader keys pairFeatures b reader)).data ++
      lag.run (personLagReader keys features b reader lag.calendar.time lag.calendar.slots) ++ calendarRun.val b reader⟩,
      fun b reader => by
        dsimp only
        rw [personPairReader_eq,personLagReader_eq,pair.sound,lag.sound,calendarRun.property]
        rfl⟩⟩

/-- All reductions operate on the same original person records. Direct
    calls preserve request order by an isometric permutation. -/
def ffiCompilePersonMomentsWithEval? (d : MomentGroupedDomain (List Nat)) (requests : Value)
    (logical : Option Value) (parsed : Option (List (List PersonMomentRequest)) := none)
    (allocation : Option MomentPairAllocation := none) (profile : Bool := false)
    (keys : PersonKeyPlan := none) : Option (PersonMomentProgram d × Option Value × List Value) := do
  if keys.isSome && logical.isNone then none else
  let rs ← momentRequestList? requests
  let original ← logical.elim (some rs) momentRequestList?
  let groups ← parsed <|> original.mapM personMomentRequests?
  if groups.isEmpty then none else
  let calendar ← momentPersonCalendar? d
  let features := momentReductionFeatures d.vector.elementDomain.vector.elementDomain.row
  let sparse := d.vector.elementDomain.maxRows < calendar.slots-1
  let groups := if logical.isSome && sparse then groups.map (List.map (personLowerScalarCalendar calendar features))
    else groups
  let workload := groups.flatten
  let pairRequests := workload.filterMap fun | .equality r => some r | _ => none
  let lagRequests := workload.filterMap fun | .lag r => some r | _ => none
  let calendarRequests := workload.filterMap fun | .calendar r => some r | _ => none
  let (pairEval,pairRows,pairAudit) ← compileEqualityMomentsProfileWithEval? d (keys.map (·.size))
    (personKeyRead keys) pairRequests.toArray logical.isSome allocation profile
  let pair := pairEval.program
  if !lagRequests.all (fun r => r.all (fun (_,a) =>
      a.valid features.size && a.key.all (fun j => keys.all (fun ps => j < ps.size)))) then none else
  if logical.isSome then
    let physical ← personSharedCalendarRequests? calendar features rs lagRequests sparse
    let (blocks,checked) ← compileCheckedCalendarViews? calendar.domain physical calendarRequests true
    let ⟨p,calendarRun⟩ ← calendar.programWithReader? blocks
    let mut seeds : Array (Nat × MomentLagRequest) := #[]
    let mut offset := 0
    if !lagRequests.isEmpty then
      for b in blocks do
        if let some source := calendarViewLayout? [b] then
          let reusable := momentLagCalendarSeeds calendar features source
          seeds := seeds ++ reusable.map (fun s => (offset+s.1.val,s.2.request))
        offset := offset+b.unit.coordinates.length
    let proposals := seeds.map Prod.snd
    let layout ← compileMomentLagViews? lagRequests.toArray proposals
      (momentLagScalarRepresentative (d := calendar.domain) features)
    if layout.physical.extract 0 proposals.size != proposals then none else
    let lagEval ← compileMomentLagReductionWithEval? d features
      (layout.physical.extract proposals.size layout.physical.size) (personKeyRead keys)
    let lag := lagEval.program
    let mut lags ← (List.finRange lagRequests.toArray.size).mapM fun i =>
      (layout.views i).weights.mapM fun (j,q) => do
        if j.val < seeds.size then
          return (pair.width+lag.width+(← seeds[j.val]?).1,q)
        else
          return (pair.width+j.val-seeds.size,q)
    let mut rows := #[]
    let mut pairs := pairRows
    let mut calendars := checked
    for requests in groups do
      let mut group := #[]
      for request in requests do
        match request with
        | .equality _ =>
          let w::ws := pairs | none
          pairs := ws
          group := group.push (momentSparseRowValue w)
        | .lag _ =>
          let w::ws := lags | none
          lags := ws
          group := group.push (momentSparseRowValue w)
        | .calendar _ =>
          let w::ws := calendars | none
          calendars := ws
          group := group ++ (w.map fun row =>
            momentSparseRowValue (row.map fun (i,q) => (pair.width+lag.width+i,q))).toArray
      rows := rows.push (.list group)
    let lagAudit ← if profile then
      if h : ∀ f : Fin features.size, 0 ≤ momentFieldMagnitude calendar.domain.row features[f.val] then do
        let physical := layout.physical.extract proposals.size layout.physical.size
        (momentPrecisionGroups physical (momentLagJointSignature features)).mapM fun b => do
          let e ← momentLagEnergy? calendar features (momentPairMagnitude_nonneg features h) (b.map Prod.fst)
            (personKeyRead keys)
          pure (momentPrecisionBlock (b.map (pair.width+·.2)) e.sqBound (lag.errorSq/(momentSqrtUpper lag.width)^2))
      else none
      else some []
    let mut calendarAudit := []
    if profile then
      let mut first := pair.width+lag.width
      for b in blocks do
        let width := b.unit.coordinates.length
        calendarAudit := calendarAudit ++ [momentPrecisionBlock ((List.range width).map (first+·))
          b.unit.sqBound p.errorSq]
        first := first+width
    return (personMomentProgramWithEval features keys pairEval lagEval p calendarRun,
      some (.list rows),pairAudit ++ lagAudit ++ calendarAudit)
  else
    let lag ← compileMomentLagReduction? d features lagRequests.toArray
    let physical ← calendarRequests.mapM (personCalendarPhysicalRequest? calendar.domain)
    let blocks ← compileCalendarMomentList? calendar.domain physical
    let orders ← (calendarRequests.zip blocks).mapM fun (r,bs) =>
      personCalendarDirectIndices? calendar.domain r bs
    let p ← calendar.program? blocks.flatten
    let mut ids := #[]
    let mut j := 0
    let mut k := pair.width
    let mut offset := pair.width+lag.width
    let mut orders := orders
    for request in workload do
      match request with
      | .equality _ =>
        ids := ids.push j
        j := j+1
      | .lag _ =>
        ids := ids.push k
        k := k+1
      | .calendar _ =>
        let order::rest := orders | none
        orders := rest
        ids := ids ++ (order.map (offset+·)).toArray
        offset := offset+order.length
    return (⟨← ((pair.append lag).append p).reorder? ids,none⟩,none,[])

def ffiCompilePersonMoments? (d : MomentGroupedDomain (List Nat)) (requests : Value)
    (logical : Option Value) (parsed : Option (List (List PersonMomentRequest)) := none)
    (allocation : Option MomentPairAllocation := none) (profile : Bool := false) :
    Option (MomentDatasetProgram d × Option Value × List Value) := do
  let (p,vs,audit) ← ffiCompilePersonMomentsWithEval? d requests logical parsed allocation profile
  return (p.program,vs,audit)

def readMixedFitLayout? (tag : Value) : Option MixedFitLayout := do
  let (lag,panel,projected) ← match (← tag.first).as .natList with
    | some [11,lag] => some (lag,0,false)
    | some [11,lag,panel] => some (lag,panel,false)
    | some [11,lag,panel,1] => some (lag,panel,true)
    | _ => none
  if lag > 1 || panel > 7 then none else
  let body ← tag.second
  let p ← readFitPlanLayout? (← body.first)
  let .linear fixed := p.source | none
  let data ← body.second
  let (blocks,keySlots) ← if projected then do
    let keys ← (← fitTuple? (← data.second)).mapM (·.as .natList)
    pure (← data.first,some keys)
    else some (data,none)
  let vs ← fitTuple? blocks
  let blocks ← vs.mapM fun v => do
    let g ← (← v.first).as .nat
    return (g, ← linearTerms? (← v.second))
  let factor ← p.factor.mapM fun s => do
    let [f] := s.factors | none
    some f
  return ⟨fixed,blocks,lag == 1,factor,panel,keySlots⟩

def makeMixedFitLayout? (d : MomentGroupedDomain (List Nat)) (design blocks : Value) (lag : Bool)
    (panel : Nat := 0) (keySlots : Option (List (List Nat)) := none) :
    Option (MixedFitLayout × Value) := do
  let unit := d.vector.elementDomain
  let row := unit.vector.elementDomain
  let domain := momentDatasetDomain row.row d.maxRows false
  let read (v : Value) := (linearDesign? v).map (fun s => { s with responseGram := true })
  let (fixed,factor) ← if let some s := read design then some ((⟨domain,s⟩ : LinearFitLayout),none) else do
    let f ← fitFactor? (← design.second)
    let s ← read (← design.first)
    pure (← f.expand? domain s,some f)
  let base : FitPlanLayout := ⟨.linear fixed,none,factor.map (fun f => ⟨[f]⟩)⟩
  let header := [11,lag.toNat] ++ (if let some _ := keySlots then [panel,1]
    else if panel == 0 then [] else [panel])
  let data := keySlots.elim blocks (fun ks => .product blocks (.list (ks.map (.mk .natList ·)).toArray))
  let tag := Value.product (.mk .natList header) (.product (fitPlanLayoutValue base) data)
  let l ← readMixedFitLayout? tag
  if !l.validFor d then none else some (l,tag)

def compileSharedEqualityViews? (d : MomentGroupedDomain (List Nat))
    (groups : List (List PersonMomentRequest)) (allocation : Option MomentPairAllocation) (profile : Bool)
    (keys : PersonKeyPlan := none) : Option (EqualityMomentProgram d (personKeyRead keys) × Value × List Value) := do
  let groups ← groups.mapM (List.mapM fun | .equality r => some r | _ => none)
  let (p,rows,audit) ← compileEqualityMomentsProfileWithEval? d (keys.map (·.size))
    (personKeyRead keys) groups.flatten.toArray true allocation profile
  let mut rest := rows
  let mut views := #[]
  for g in groups do
    views := views.push (.list ((rest.take g.length).map momentSparseRowValue).toArray)
    rest := rest.drop g.length
  return (p,.list views,audit)

def compileSharedPairViewsWithEval? (d : MomentGroupedDomain (List Nat))
    (groups : List (List PersonMomentRequest)) (allocation : Option MomentPairAllocation) (profile : Bool := false)
    (keys : PersonKeyPlan := none) : Option (PersonMomentProgram d × Value × List Value) := do
  if d.vector.elementDomain.vector.elementDomain.time.isSome then
    let empty := Value.product (.mk .nat 0) (.mk .nat 0)
    let (p,vs,audit) ← ffiCompilePersonMomentsWithEval? d empty (some empty) (some groups) allocation profile keys
    return (p, ← vs, audit)
  else
    let (p,views,audit) ← compileSharedEqualityViews? d groups allocation profile keys
    let features := momentReductionFeatures d.vector.elementDomain.vector.elementDomain.row
    return (⟨p.program,some ⟨fun b reader => p.run (personPairReader keys features b reader),fun b reader => by
      dsimp only
      rw [personPairReader_eq, p.sound]⟩⟩,views,audit)

def compileSharedPairViews? (d : MomentGroupedDomain (List Nat))
    (groups : List (List PersonMomentRequest)) (allocation : Option MomentPairAllocation) (profile : Bool := false) :
    Option (MomentDatasetProgram d × Value × List Value) := do
  let (p,views,audit) ← compileSharedPairViewsWithEval? d groups allocation profile
  return (p.program,views,audit)

@[export odp_lean_compile_shared_pair_views]
def ffiCompileSharedPairViews (s : PackedSpace) (requests scaling : Value) (profile : UInt8) : Option Packed := do
  let ⟨⟨.momentShared,.symmetric⟩,d,_,_⟩ := s | none
  let groups ← (← momentRequestList? requests).mapM personMomentRequests?
  if profile > 1 || groups.isEmpty || groups.flatten.any (fun | .calendar _ => true | _ => false) then none else
  let allocation ← if let some g := scaling.as .f64Array then
      some (some (.physical (← g.data.mapM decodeFloat)))
    else if scaling.as .nat == some 0 then some none else do
      let ids ← (← scaling.first).as .natList
      let gain ← decodeFloat (← (← scaling.second).as .float)
      pure (some (.priority ids gain))
  let (p,rows,audit) ← compileSharedPairViews? d groups allocation (profile == 1)
  return packTransformation ⟨.momentShared,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ (← p.toTransformation?)
    (some (.product rows (.list audit.toArray)))

def mixedFitBatchKeys? (l : MixedFitLayout) (batch : Option MomentInputSchema) : Option PersonKeyPlan :=
  match l.keySlots, batch with
  | none, none => some none
  | none, some b =>
    if l.blocks.all (fun (g,_) => g == 0 || b.discrete[g-1]? == some .equality)
    then some none else none
  | some slots, some b => do
    if !l.blocks.all (fun (g,_) => g ≤ slots.length) then none else
    return some (← b.keyProjections? slots).val
  | some _, none => none

/-- Internal mixed-fit builder; the existing export keeps physical key numbering.
    Checked projections are part of the retained layout, not supplied at refit. -/
def makeMixedFitWithKeys? (s : PackedSpace) (design blocks scaling : Value) (mode : UInt8)
    (keySlots : Option (List (List Nat))) : Option Packed := do
  let (raw,batch) ← momentUnitSpace? s
  if !batch.all (packedUnitSchemaMatches raw) then none else
  let factor := if (linearDesign? design).isSome then none else design.second.bind fitFactor?
  let (d,factorLanes) ← match batch, factor with
    | some s, some f => packedGroupedFactorDomain? raw s f
    | _, _ => some (raw,[])
  let (layout,tag) ← makeMixedFitLayout? d design blocks (mode.toNat.testBit 0) (mode.toNat / 2) keySlots
  if layout.blocks.isEmpty then none else
  let keys ← mixedFitBatchKeys? layout batch
  let mapped ← layout.factor.mapM (·.groupedRows? d)
  let target := mapped.elim d (·.outputDomain)
  let logical ← layout.workload? d.vector.elementDomain.maxRows
  let n := layout.endpoints.length
  let g := layout.residualIndex*n*n
  let priority := (List.range (n*n-1)).map (g+·)
  let allocation ← if let some gains := scaling.as .f64Array then
      some (some (.physical (← gains.data.mapM decodeFloat)))
    else do
      let gain ← decodeFloat (← scaling.as .float)
      pure (if gain == 1 then none else some (.priority priority gain))
  let parsed := logical.toList.map fun | .equality r => PersonMomentRequest.equality r | .lag r => .lag r
  let (program,vs,_) ← compileSharedPairViewsWithEval? target [parsed] allocation false keys
  let [rows] ← fitTuple? vs | none
  let tx ← program.program.toTransformationWithEval?
  let views := some (.product tag rows)
  match batch with
  | none =>
    let p := packTransformation ⟨.momentShared,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ tx.val none
    let p ← mapped.elim (some p) (fun t =>
      ((packTransformation ⟨.momentShared,.symmetric⟩ ⟨.momentShared,.symmetric⟩ t none).chain p).toOption)
    return p.withMomentViews (.product tag rows)
  | some schema =>
    let run ← program.batch
    let out ← match layout.factor with
      | none => some (MomentBatchDomain.liftUnitsWith schema tx.val (fun b => run.val b (b.unitReader _))
          (fun b _ => by simpa using (run.property b (b.unitReader _)).trans (tx.property _).symm))
      | some f => do
        let rawFields := raw.vector.elementDomain.vector.elementDomain.row
        let logicalFields := d.vector.elementDomain.vector.elementDomain.row
        let targetFields := target.vector.elementDomain.vector.elementDomain.row
        let design ← packedFactorDesign? rawFields logicalFields targetFields schema ⟨[f]⟩ factorLanes
        let input ← design.unitTransformation? raw
        let eval b := if h : b.schema = schema then run.val b (design.unitReader b h) else ⟨#[]⟩
        MomentBatchDomain.runUnitsAfter? raw schema input.val input.property.1 tx.val eval (fun b h => by
          dsimp only [eval]
          rw [dite_eq_left h,run.property,tx.property,input.property.2.2]
          rfl)
    return packTransformation ⟨.momentBatch,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ out views

@[export odp_lean_make_mixed_fit_layout]
def ffiMakeMixedFitLayout (s : PackedSpace) (design blocks scaling : Value) (mode : UInt8) : Option Packed :=
  makeMixedFitWithKeys? s design blocks scaling mode none

@[export odp_lean_make_projected_mixed_fit_layout]
def ffiMakeProjectedMixedFitLayout (s : PackedSpace) (design spec scaling : Value) (mode : UInt8) :
    Option Packed := do
  let slots ← (← fitTuple? (← spec.second)).mapM (·.as .natList)
  makeMixedFitWithKeys? s design (← spec.first) scaling mode (some slots)

def mixedFitValue? (l : MixedFitLayout) (data : Array Rat)
    (rows : Array (List (Nat × Rat))) (scale : UInt64) : Option Value := do
  let n := l.endpoints.length
  let q := l.count
  if data.size != q*n*n + q*q then none else
  let ids := (List.range n).toArray
  let t := (List.range q).toArray.map fun a => ids.map fun i => ids.map fun j => data[a*n*n+i*n+j]!
  let d := (List.range q).toArray.map fun i => (List.range q).toArray.map fun j => data[q*n*n+i*q+j]!
  let g := t[l.residualIndex]!
  let start := l.fixed.design.intercept.toNat
  let sums := if start == 0 then none else some (g[0]!.extract start (n-1))
  let first := g[0]!
  let last := g[n-1]!
  let summary : FitSummary := {
    mass := if start == 0 then none else some (first[0]!)
    featureSums := sums
    featureGram := some ((g.extract start (n-1)).map (·.extract start (n-1)))
    responseSums := if start == 0 then none else some #[first[n-1]!]
    featureResponse := some #[last.extract start (n-1)]
    responseGram := some #[#[last[n-1]!]] }
  let [fit] ← l.fixed.fitSummary? summary [0] (exactMass := true) | none
  let coefficients ← (← fit.coefficients[0]?).mapM decodeFloat
  let intercept ← decodeFloat (← fit.intercept[0]?)
  let c := (if start == 0 then #[] else #[-intercept]) ++ coefficients.map Neg.neg ++ #[1]
  let r := t.map (fun a => fitDot c (a.map (fitDot c)))
  let noise := (decodeFloat (Float.ofBits scale)).filter (· ≥ 0) |>.map (·, rows.extract (q*n*n) rows.size)
  let invalidMass := summary.mass.any (· ≤ 0)
  let fixedRank := fit.rank != l.fixed.design.terms.length
  let report := if (l.blocks.isEmpty && !l.lag) || fixedRank || invalidMass then none else
    fitMixedCovariance? (l.blocks.map (·.2.length)) l.lag d r (noise := noise)
  let legacy := !l.lag && l.blocks == [(0,[[]])]
  let first := d[0]!
  let mass := first[0]!
  let people := first[1]?.getD 0
  let counts := decide (0 < people ∧ people < mass)
  let report := report.map fun a =>
    if legacy && counts && a.rank == q && !a.noiseRatio.any (· ≥ 1) then
      let (v,e) := GroupedLinearLayout.nonnegativeTwoColumn mass people r[0]! r[1]!
      let parameters := do pure #[← fitRound? v, ← fitRound? e]
      { a with parameters := parameters, boundary := v == 0 || e == 0 }
    else if legacy && !counts then { a with parameters := none } else a
  let status := if invalidMass then 7 else if fixedRank then 0 else
    if legacy && !counts then 6 else
    if let some a := report then if a.rank != q then 1 else
      if a.noiseRatio.any (· ≥ 1) then 5 else
      if a.parameters.isNone then 2 else if a.boundary then 3 else 4 else 2
  let out := .list #[.mk .nat status, .optional (report.map fun a => .mk .nat a.rank),
    .optional (report.bind (fun a => a.condition.map (.mk .float))),
    .optional (report.bind (fun a => a.noiseRatio.map (.mk .float))),
    .optional (report.bind (fun a => a.parameters.map (fun p => .mk .f64Array ⟨p⟩))),
    .mk .bool invalidMass, .mk .bool fixedRank]
  return .product (.product (fitPlanLayoutValue l.base) (linearStateValue fit)) out

def mixedPhysical? (width : Nat) (physical : Value) : Option (Array Rat) := do
  let data ← (← physical.as .f64Array).data.mapM decodeFloat
  if data.size != width then none else some data

def mixedFitTarget? (raw : MomentGroupedDomain (List Nat)) (batch : Option MomentInputSchema)
    (root : MixedFitLayout) (spec : Value) : Option MixedFitLayout := do
  if spec.as .nat == some 0 then return root
  let some [design,blocks,lag] := fitTuple? spec | none
  let d ← match batch, root.factor with
    | some s, some f => (packedGroupedFactorDomain? raw s f).map Prod.fst
    | _, _ => some raw
  let l := (← makeMixedFitLayout? d design blocks (← lag.as .bool) 0 root.keySlots).1
  let _ ← mixedFitBatchKeys? l batch
  return l

structure BoundMixedRelease where
  root : MixedFitLayout
  physicalWidth : Nat
  rows : Array (List (Nat × Rat))
  domain : MomentGroupedDomain (List Nat)
  batch : Option MomentInputSchema

def bindMixedRelease? (p : Packed) : Option BoundMixedRelease := do
  let (d,batch) ← momentUnitSpace? p.inputSpace
  let (tag,width,rows) ← fitPlanRows? p
  let root ← readMixedFitLayout? tag
  if rows.length < root.covarianceRows then none else
  return ⟨root,width,rows.toArray,d,batch⟩

def BoundMixedRelease.covarianceRows (source : BoundMixedRelease) : Array (List (Nat × Rat)) :=
  source.rows.extract 0 source.root.covarianceRows

/-- Bind against the visible layout, then follow its checked references to the root decoder. -/
def BoundMixedRelease.covarianceSelection? (bound : BoundMixedRelease) (visible target : Value) :
    Option (MixedFitLayout × Array (List (Nat × Rat))) := do
  let resolve := fun spec =>
    ((some spec).filter (fun v => v.as .nat != some 0)).mapM
      (mixedFitTarget? bound.domain bound.batch bound.root)
  let source ← resolve visible
  let chosen ← resolve target
  let rows ← bound.root.covarianceSelection? bound.rows source chosen
  return (chosen.getD bound.root,rows)

def mixedFitSelection? (p : Packed) (visible target : Value) :
    Option (MixedFitLayout × Nat × List (List (Nat × Rat))) := do
  let bound ← bindMixedRelease? p
  let (layout,rows) ← bound.covarianceSelection? visible target
  return (layout,bound.physicalWidth,rows.toList)

@[export odp_lean_mixed_fit_selection]
def ffiMixedFitSelection (p : Packed) (visible target : Value) : Option Value := do
  let (_,_,rows) ← mixedFitSelection? p visible target
  return .list (rows.map momentSparseRowValue).toArray

def mixedFitRead? (l : MixedFitLayout) (rows : Array (List (Nat × Rat)))
    (scale : UInt64) (data : Array Rat) : Option Value := do
  mixedFitValue? l (← rows.mapM (momentDecodeSparse? data)) rows scale

def BoundMixedRelease.panelSelection? (source : BoundMixedRelease) (mask : Nat) :
    Option (GroupedLinearLayout × List (List (Nat × Rat))) := do
  let (layout,indices) ← source.root.panelSelection? source.domain.vector.elementDomain.maxRows mask
  let selected ← indices.mapM (source.rows[·]?)
  return (layout,selected.toList)

def mixedPanelSelection? (p : Packed) (panel : UInt8) :
    Option (GroupedLinearLayout × Nat × List (List (Nat × Rat))) := do
  let bound ← bindMixedRelease? p
  let (layout,rows) ← bound.panelSelection? panel.toNat
  return (layout,bound.physicalWidth,rows)

@[export odp_lean_grouped_within_noise_ratio]
def ffiGroupedWithinNoiseRatio (p : Packed) (release : Value) (scale : UInt64) : Option Value := do
  let (schema,_,rows) ← fitPlanRows? p
  let l ← readGroupedLinearTag? (← release.first)
  let decoder ← if let some root := readGroupedLinearTag? schema then
      if root != l then none else some rows
    else do
      let (panel,_,decoder) ← mixedPanelSelection? p l.panel.toUInt8
      if panel != l then none else some decoder
  let sigma ← decodeFloat (Float.ofBits scale)
  let data := (← (← release.second).as .f64Array).data
  if data.size != decoder.length || !data.all momentSlotValid || sigma < 0 then none else
  let slots := data.map decodeFloat
  let (d,rows) ← l.panelView? 1
  let summary ← d.summaryLayout.decodeBlocks? (← groupedPanelRead? rows (fun i => slots[i]?.join))
  let (diag,_,spectrum) ← fitEquilibrate? (← summary.featureGram)
  let lambda := (← spectrum.back?).value
  if lambda ≤ 0 then none else
  let entries := d.summaryLayout.entries.toList
  let variance ← (entries.zip rows).foldlM (init := (0 : Rat)) fun acc (entry,row) => do
    let .featureProduct x z := entry | return acc
    let pieces ← row.mapM fun (i,q) => do return (← decoder[i]?,q)
    let energy := momentSparseAdjointEnergy (pieces.map Prod.fst).toArray (pieces.map Prod.snd).toArray
    let i := d.design.terms.idxOf x
    let j := d.design.terms.idxOf z
    return acc + (if i == j then 1 else 2) * energy / (diag[i]! * diag[j]!)
  return .mk .float (← fitRound? (sigma*sigma*variance/lambda^2)).sqrt

@[export odp_lean_mixed_panel_projection]
def ffiMixedPanelProjection (p : Packed) (physical : Value) (panel : UInt8) : Option Value := do
  let (l,width,rows) ← mixedPanelSelection? p panel
  let stats ← fitDecode? width rows physical
  return .product (.product (groupedLinearTag l) (.mk .f64Array stats))
    (.list (rows.map momentSparseRowValue).toArray)

def mixedPanelStates? (l : GroupedLinearLayout) (rows : List (List (Nat × Rat))) (data : Array Rat) : Option Value :=
  -- Keep the historical binary64 boundary, but fail only the readers of an overflowing row.
  let rounded := rows.toArray.map fun row => (momentRoundSparse? data row).bind decodeFloat
  groupedPanelStatesValue? l (fun i => rounded[i]?.join)

@[export odp_lean_refit_mixed_panel]
def ffiRefitMixedPanel (p : Packed) (physical : Value) (panel : UInt8) : Option Value := do
  let (l,width,rows) ← mixedPanelSelection? p panel
  mixedPanelStates? l rows (← mixedPhysical? width physical)

def mixedFitStatesValue (l : MixedFitLayout) (covarianceRows : Array (List (Nat × Rat)))
    (panel : Option (GroupedLinearLayout × List (List (Nat × Rat))))
    (scale : UInt64) (data : Option (Array Rat)) : Value :=
  let covariance := Value.optional (data.bind (mixedFitRead? l covarianceRows scale))
  panel.elim covariance fun (plan,rows) =>
    .product covariance (.optional (data.bind (mixedPanelStates? plan rows)))

/-- Bind covariance and any requested panels before decoding the physical draw once.
    A covariance projection cannot recover panel access from its hidden root. -/
@[export odp_lean_refit_mixed_release]
def ffiRefitMixedRelease (p : Packed) (physical : Value) (scale : UInt64)
    (visible target : Value) (mask : UInt8) : Option Value := do
  let bound ← bindMixedRelease? p
  let (l,rows) ← bound.covarianceSelection? visible target
  let panel ← if mask == 0 then some none else do
    if visible.as .nat != some 0 then none else
    let (plan,panelRows) ← bound.panelSelection? mask.toNat
    if plan.base != l.base then none else
    some (some (plan,panelRows))
  return mixedFitStatesValue l rows panel scale (mixedPhysical? bound.physicalWidth physical)

def mixedFitPostprocess? (p : Packed) (scale : UInt64) : Option FitPostprocess := do
  let bound ← bindMixedRelease? p
  let l := bound.root
  let panel ← ((some l.panel).filter (· != 0)).mapM bound.panelSelection?
  let covarianceRows := bound.covarianceRows
  let width := bound.physicalWidth
  return fun keep physical =>
    let state := mixedFitStatesValue l covarianceRows panel scale (mixedPhysical? width physical)
    if keep then .product state physical else state

def checkedFitPostprocess? (p : Packed) (specification : Value) (scale : UInt64)
    (kind : UInt8) : Option FitPostprocess :=
  match kind with
  | 0 => fitPostprocess? p specification
  | 1 => linearFitPostprocess? p specification
  | 2 => (specification.as .nat).filter (· == 0) >>= fun _ => mixedFitPostprocess? p scale
  | 3 => (specification.as .nat).filter (· == 0) >>= fun _ => temporalFitPostprocess? p
  | _ => none

/-- Bind the requested fitting read before building a single Gaussian measurement.
    The kind distinguishes wire result shapes, not unchecked layout assertions. -/
@[export odp_lean_make_checked_fit]
def ffiMakeCheckedFit (p : Packed) (specification : Value) (scale : UInt64) (retain kind : UInt8) :
    Option PackedMeasurement := do
  makeFitMeasurement? p scale retain (← checkedFitPostprocess? p specification scale kind)

theorem ffiMakeCheckedFit_privacy (p : Packed) (specification : Value) (scale : UInt64) (retain kind : UInt8)
    (fitted : PackedMeasurement) (h : ffiMakeCheckedFit p specification scale retain kind = some fitted)
    (d : Value) :
    ∃ gaussian noisy, ffiMakeGaussian p.outputSpace scale = some gaussian ∧
      p.thenMeasurement gaussian = .ok noisy ∧ fitted.map d = noisy.map d ∧
      (fitted.certified ↔ noisy.certified) := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  exact makeFitMeasurement_privacy _ _ _ _ _ h d

def ffiCalendarWorkload? (d : MomentCalendarDomain) (requests : Value) (logical : Option Value) :
    Option (List (CertifiedCalendarBlock d) × Option Value) := do
  match logical with
  | none =>
    let blocks ← compileCalendarMomentRequests? d requests
    return (blocks.flatten,none)
  | some logical =>
    let (blocks,rows) ← compileCheckedCalendarViews? d (← momentRequestList? requests)
      (← momentRequestList? logical)
    if blocks.isEmpty then none else
    return (blocks,some (.list (rows.map (fun r => .list (r.map momentSparseRowValue).toArray)).toArray))

/-- Compile the common ordered workload on its declared input geometry.
    Compose before numerical error accounting and noise calibration. -/
def ffiMakeMomentsWith (s : PackedSpace) (requests : Value)
    (logical : Option Value) (reductionViews : Bool := false) : Option Packed := do
  if let some (d,batch) := momentRowSpace? s then
    if logical.isSome || reductionViews then none else
    if d.vector.size.isSome && d.vector.size != some d.maxRows then none else
    let domain := d.vector.elementDomain
    let blocks := (← compileMomentRequests? domain requests).flatten
    let t ← makeCertifiedFieldBlocksWithEval? domain d.maxRows blocks d.vector.size.isSome
    return ← packRowMomentInput? d blocks (batch.elim .logical .batch) t.val t.property none none
  match s with
  | ⟨⟨.momentCalendar,.symmetric⟩,d,_,_⟩ =>
    if reductionViews then none else
    if d.vector.size.isSome && d.vector.size != some d.maxRows then none else
    let domain := d.vector.elementDomain
    let (bs,views) ← ffiCalendarWorkload? domain requests logical
    let t ← makeCertifiedUnitBlocks? domain d.maxRows
      (bs.map CertifiedCalendarBlock.unit) d.vector.size.isSome
    return packTransformation ⟨.momentCalendar,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t views
  | ⟨⟨.momentGroupedCalendar,.symmetric⟩,d,_,_⟩ =>
    if reductionViews then none else
    if d.vector.size.isSome then none else
    let domain := d.vector.elementDomain
    let (bs,views) ← ffiCalendarWorkload? domain.calendar requests logical
    let t ← makeGroupedCalendarBlocks? domain d.maxRows bs
    return packTransformation ⟨.momentGroupedCalendar,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t views
  | ⟨⟨.momentGrouped,.symmetric⟩,d,_,_⟩ =>
    if logical.isSome then none else
    let (t,views) ← ffiCompileGroupedMomentRequests? d (some 1) (fun k _ => k) requests reductionViews
    return packTransformation ⟨.momentGrouped,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t views
  | ⟨⟨.momentShared,.symmetric⟩,d,_,_⟩ =>
    let (t,views) ← if !reductionViews && d.vector.elementDomain.vector.elementDomain.time.isSome then do
        let (p,views,_) ← ffiCompilePersonMoments? d requests logical
        let t ← p.toTransformation?
        pure (t,views)
      else if logical.isSome then none else
        ffiCompileGroupedMomentRequests? d none (fun k j => k[j]?.getD 0) requests reductionViews
    return packTransformation ⟨.momentShared,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t views
  | _ => none

@[export odp_lean_make_moments]
def ffiMakeMoments (s : PackedSpace) (requests : Value) : Option Packed :=
  ffiMakeMomentsWith s requests none

@[export odp_lean_compile_reduction_views]
def ffiCompileReductionViews (s : PackedSpace) (requests : Value) : Option Packed :=
  ffiMakeMomentsWith s requests none true

@[export odp_lean_make_calendar_moment_views]
def ffiMakeCalendarMomentViews (s : PackedSpace) (requests logical : Value) : Option Packed :=
  ffiMakeMomentsWith s requests (some logical)

/-- Verified whole-unit packing feeds the ordinary moment compiler. -/
def ffiMakeCalendarPackWith (s : PackedSpace) (occupancy : Bool) : Option Packed := do
  match s with
  | ⟨⟨.momentCalendar,.symmetric⟩,d,_,_⟩ =>
    if d.vector.size.isSome && d.vector.size != some d.maxRows then none else
    let t ← makeMomentCalendar? d.vector.elementDomain d.maxRows d.vector.size.isSome occupancy
    return packTransformation ⟨.momentCalendar,.symmetric⟩ ⟨.momentRows,.symmetric⟩ t
  | ⟨⟨.momentGroupedCalendar,.symmetric⟩,d,_,_⟩ =>
    if d.vector.size.isSome then none else
    let t ← makeGroupedMomentCalendar? d.vector.elementDomain d.maxRows occupancy
    return packTransformation ⟨.momentGroupedCalendar,.symmetric⟩ ⟨.momentRows,.symmetric⟩ t
  | _ => none

@[export odp_lean_make_calendar_pack]
def ffiMakeCalendarPack (s : PackedSpace) : Option Packed :=
  ffiMakeCalendarPackWith s false

@[export odp_lean_make_calendar_pack_occupied]
def ffiMakeCalendarPackOccupied (s : PackedSpace) : Option Packed :=
  ffiMakeCalendarPackWith s true

end OpenDP.Dynamic
