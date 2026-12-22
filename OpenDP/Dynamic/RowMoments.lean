module

public import OpenDP.Dynamic.Interchange
public import OpenDP.Transformations.MomentDecoder
public import OpenDP.Transformations.RowMomentPlan
public import OpenDP.Transformations.MomentLagCalendarViews

@[expose] public section

set_option warningAsError true

namespace OpenDP.Dynamic

local instance rowMomentsDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance rowMomentsMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance rowMomentsSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

open FloatLib.Floats.Formats.BinaryInterchange

/-- Decode a bounded public tuple using the existing pair interchange. -/
def momentArgs? (n : Nat) (v : Value) : Option (List Value) := do
  let mut rest := v
  let mut args := []
  for _ in [:n] do
    args := (← rest.first) :: args
    rest ← rest.second
  if rest.as .nat == some 0 then some args.reverse else none

/-- A checked view proposal uses a versioned header, distinct from the
    ordinary natural request count. Payloads use the same value-tuple encoding. -/
def momentViewProposalArgs? (n : Nat) (v : Value) : Option (List Value) := do
  if (← v.first).as .natList != some [1] then none else
  momentArgs? n (← v.second)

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
  | .logical => some (packTransformation ⟨.momentRows,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t views terms
      (some (.reduce d.vector.elementDomain blocks t sound)))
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

abbrev PlannedRowMoments (d : MomentDatasetDomain MomentFieldDomain) :=
  (p : RowMomentPlan d.vector.elementDomain) ×
    {t : Transformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
      FloatArrayDomain (L2Distance Rat) // ∀ xs, t.eval xs =
        ⟨(p.blocks.flatMap fun b => b.program.run (momentFieldCoordinate d.vector.elementDomain) xs).toArray⟩}

def planCertifiedRowMoments? (d : MomentDatasetDomain MomentFieldDomain)
    (requests : List RowMomentRequest) (checkViews : Bool) : Option (PlannedRowMoments d) := do
  let domain := d.vector.elementDomain
  let fixed := d.vector.size.isSome
  let attempt := requests.all (RowMomentRequest.jointUnit domain)
  let base ← planRowMoments? domain requests (checkViews || attempt)
  let build (p : RowMomentPlan domain) := makeCertifiedFieldBlocksWithEval? domain d.maxRows p.blocks fixed
  let baseline ← build base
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
      some (⟨candidate,t⟩ : PlannedRowMoments d)
    then return joint
  return ⟨base,baseline⟩

def packPlannedRowMoments? (d : MomentDatasetDomain MomentFieldDomain)
    (requests : List RowMomentRequest) (views : Bool) (checkViews : Bool := views)
    (input : RowMomentInput d.vector.elementDomain := .logical) : Option Packed := do
  let ⟨p,t⟩ ← planCertifiedRowMoments? d requests checkViews
  let metadata := if views then some (rowPlanValue p) else none
  let terms := some ⟨d.vector.elementDomain,p.terms,p.basis⟩
  packRowMomentInput? d p.blocks input t.val t.property metadata terms

/-- Row moment views and the transformation are compiled together. The
    public proposed layout is checked against the original logical requests;
    the physical blocks are compiled once, not recompiled to infer offsets. -/
def packProposedRowMomentViews? (d : MomentDatasetDomain MomentFieldDomain)
    (batch : Option MomentInputSchema) (requests logical proposals : Value) : Option Packed := do
  let domain := d.vector.elementDomain
  let blocks ← compileMomentRequests? domain requests
  let physical := blocks.flatMap id
  let logicalBlocks ← compileMomentRequests? domain logical true
  let ps ← momentArgs? logicalBlocks.length proposals
  let terms := (physical.flatMap CertifiedMomentBlock.terms).toArray
  let views ← (logicalBlocks.zip ps).mapM fun (bs,p) => checkMomentSparseViews? terms bs p
  packRowMomentViews? d physical (some (.list views.toArray)) batch

@[export odp_lean_compile_row_moment_views]
def ffiCompileRowMomentViews (s : PackedSpace) (requests : Value) : Option Packed := do
  let (d,batch) ← momentRowSpace? s
  if d.vector.size.isSome && d.vector.size != some d.maxRows then none else
  if ((← requests.first).as .nat).isSome then
    packPlannedRowMoments? d (← rowMomentRequests? requests) true true (batch.elim .logical .batch)
  else
    let [physical,logical,proposed] ← momentViewProposalArgs? 3 requests | none
    packProposedRowMomentViews? d batch physical logical proposed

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

end OpenDP.Dynamic
