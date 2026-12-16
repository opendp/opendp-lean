module

public import OpenDP.PrivacyDefinitions
public import OpenDP.Transformations
public import OpenDP.Transformations.MomentDecoder
public import OpenDP.Transformations.MomentLagCalendarViews
public import OpenDP.Transformations.MomentLagJoint
public import OpenDP.Measurements
public import OpenDP.Measurements.MomentFitPlan
public import OpenDP.Measurements.LinearFit
public import OpenDP.Measurements.EstimatorRows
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
    args := args ++ [← rest.first]
    rest ← rest.second
  if rest.as .nat == some 0 then some args else none

def compileFieldMoments? (domain : MomentFieldDomain)
    (scales lengths indices kinds offScales traceScales traceOffsets : Value) :
    Option (List (CertifiedMomentBlock domain)) := do
  let sc ← scales.as .f64Array
  let ls ← lengths.as .natList
  let ids ← indices.as .natList
  let ks ← kinds.as .natList
  let os ← offScales.as .f64Array
  let ts ← traceScales.as .f64Array
  let cs ← traceOffsets.as .f64Array
  if sc.size != ls.length || ids.length != ls.sum || ks.length != ls.length ||
      os.size != ls.length || ts.size != ls.length || cs.size != ls.length then none else
  let mut rest := ids
  let mut blocks : Array (AngularMomentBlock domain) := #[]
  let specs := ((sc.data.toList.zip ls).zip ks).zip os.data.toList
  for ((((scale,len),kind),off),(trace,offset)) in specs.zip (ts.data.toList.zip cs.data.toList) do
    if !(decodeFloat scale).isSome then none else
    let fields ← (rest.take len).mapM fun i =>
      if h : i < domain.fields.size then some ⟨i,h⟩ else none
    rest := rest.drop len
    let block ← if kind == 0 then
        some (MomentProductBlock.angular ⟨scale,fields⟩)
      else if kind == 3 then
        match fields with
        | i :: product =>
          makeAngularTraceBlock? (MomentProductBlock.encoding ⟨scale,product⟩)
            i trace offset
        | [] => none
      else if kind == 1 || kind == 2 then
        match fields.reverse with
        | i :: preFields => do
          let e ← makeCompactGramEncoding? domain i scale off preFields.reverse
          if kind == 2 then makeAngularTraceBlock? e i trace offset preFields.reverse
          else some e.angular
        | [] => none
      else if kind == 4 then
        match fields with
        | [i] => some (momentDiagonalGramEncoding domain i scale).angular
        | _ => none
      else none
    blocks := blocks.push block
  return certifyJointAngularMomentProducts domain blocks.toList

def compilePolynomialMoments? (domain : MomentFieldDomain)
    (counts scales lengths indices : Value) :
    Option (List (CertifiedMomentBlock domain)) := do
  let cs ← counts.as .natList
  let sc ← scales.as .f64Array
  let ls ← lengths.as .natList
  let ids ← indices.as .natList
  if cs.sum != sc.size || sc.size != ls.length || ids.length != 2*ls.sum then none else
  let mut rest := ids
  let mut terms : Array (MomentTerm (MomentFieldIndex domain)) := #[]
  for (scale,len) in sc.data.toList.zip ls do
    if !(decodeFloat scale).isSome then none else
    let mut factors : Array (MomentFieldIndex domain) := #[]
    for _ in [:len] do
      match rest with
      | a :: b :: tail =>
        if ha : a < domain.fields.size then
          if hb : b < (domain.fields[a]'ha).width then
            factors := factors.push ⟨⟨a,ha⟩,⟨b,hb⟩⟩
            rest := tail
          else none
        else none
      | _ => none
    terms := terms.push ⟨scale,factors.toList⟩
  let mut remaining := terms.toList
  let mut polys : Array (MomentCoordinate (MomentFieldIndex domain)) := #[]
  for count in cs do
    polys := polys.push (MomentCoordinate.sum (remaining.take count))
    remaining := remaining.drop count
  polys.toList.mapM (certifyPolynomialCoordinate? domain)

def compileAlignedMoments? (domain : MomentFieldDomain)
    (counts widths scales lengths indices : Value) :
    Option (List (CertifiedMomentBlock domain)) := do
  let cs ← counts.as .natList
  let ws ← widths.as .natList
  let sc ← scales.as .f64Array
  let ls ← lengths.as .natList
  let ids ← indices.as .natList
  if cs.length != ws.length || cs.sum != sc.size || sc.size != ls.length ||
      ids.length != ls.sum then none else
  let mut rest := ids
  let mut products : Array (MomentProductBlock domain) := #[]
  for (scale,len) in sc.data.toList.zip ls do
    if !(decodeFloat scale).isSome then none else
    let fields ← (rest.take len).mapM fun i =>
      if h : i < domain.fields.size then some ⟨i,h⟩ else none
    rest := rest.drop len
    products := products.push ⟨scale,fields⟩
  let mut remaining := products.toList
  let mut blocks : Array (CertifiedMomentBlock domain) := #[]
  for (count,width) in cs.zip ws do
    let block ← certifyAlignedProductSum? domain width (remaining.take count)
    remaining := remaining.drop count
    blocks := blocks.push block
  return blocks.toList

def compileScatterMoments? (domain : MomentFieldDomain)
    (shape indices scales numerators denominators : Value) (channels : Bool := false)
    (compact : Bool := false) (off : Float := 1) (cut : List Nat := [])
    (logical : Bool := false) :
    Option (List (CertifiedMomentBlock domain)) := do
  let dims ← shape.as .natList
  let m :: l :: selected := dims | none
  let count := if channels then m*m else m
  if !selected.isEmpty && (selected.length != count || selected.any (· > 1)) then none else
  let ids ← indices.as .natList
  let sc ← scales.as .f64Array
  let ns ← numerators.as .intList
  let ds ← denominators.as .natList
  if ns.length != ds.length || ds.any (· == 0) then none else
  let fs ← ids.mapM fun i =>
    if h : i < domain.fields.size then some (⟨i,h⟩ : Fin domain.fields.size) else none
  let fields := fs.toArray
  let n := fields.size
  let first ← fields[0]?
  let p := (domain.fields[first.val]'first.isLt).width
  let q := (ns.zipWith (fun a b => (a : Rat)/(b : Rat)) ds).toArray
  let field (i : Fin n) := fields[i.val]'i.isLt
  if channels then do
    if m == 0 || l == 0 || sc.size != m*m*n*n || ns.length != 1+l*(1+m*n) then none else
    let w (i : Fin l) := (q[1+i.val*(1+m*n)]?).getD 0
    let u (k : Fin m) (i : Fin l) (j : Fin n) :=
      (q[2+i.val*(1+m*n)+k.val*n+j.val]?).getD 0
    -- For a logical view, only its exact meaning is used. A conservative
    -- public trace witness allows checking the original unpruned request.
    let partition := if logical then
      (sc.data.toList.map (fun f => |(decodeFloat f).getD 0|)).sum else q[0]?.getD 0
    if hp : ∀ i : Fin n, (domain.fields[(field i).val]'(field i).isLt).width = p then
      let b ← certifyChannelGram? domain field hp
        (fun (k : Fin (m*m)) i j => momentRowCoordinate sc ((k.val*n+i.val)*n+j.val))
        w u partition (fun k => selected.isEmpty || selected[k.val]? == some 1) compact off
        (fun k => cut[k.val]? == some 1)
      return [b]
    else none
  else do
  let paired := ns.length == 1+m*l*(1+n)
  let stride := if paired then 1+n else 1+2*n
  if sc.size != m*n*n || ns.length != 1+m*l*stride then none else
  let w (k : Fin m) (i : Fin l) := (q[1+(k.val*l+i.val)*stride]?).getD 0
  let u (k : Fin m) (i : Fin l) (j : Fin n) :=
    (q[2+(k.val*l+i.val)*stride+j.val]?).getD 0
  let v (k : Fin m) (i : Fin l) (j : Fin n) :=
    if paired then u k i j else (q[2+(k.val*l+i.val)*stride+n+j.val]?).getD 0
  if hp : ∀ i : Fin n, (domain.fields[(field i).val]'(field i).isLt).width = p then
    let block ← certifyScatterModes? domain field hp
      (fun (k : Fin m) i j => momentRowCoordinate sc ((k.val*n+i.val)*n+j.val))
      w u (q[0]?.getD 0) (fun k => selected.isEmpty || selected[k.val]? == some 1) v
    return [block]
  else none

def compileMomentRequest? (domain : MomentFieldDomain) (request : Value)
    (logical : Bool := false) :
    Option (List (CertifiedMomentBlock domain)) := do
  let kind ← (← request.first).as .nat
  let args ← request.second
  match kind with
  | 0 =>
    let [s,l,i,k,o,t,c] ← momentArgs? 7 args | none
    compileFieldMoments? domain s l i k o t c
  | 1 =>
    let [c,s,l,i] ← momentArgs? 4 args | none
    compilePolynomialMoments? domain c s l i
  | 2 =>
    let [c,w,s,l,i] ← momentArgs? 5 args | none
    compileAlignedMoments? domain c w s l i
  | 3 =>
    let [s,i,c,n,d] ← momentArgs? 5 args | none
    compileScatterMoments? domain s i c n d
  | 8 =>
    let [s,i,c,n,d] ← momentArgs? 5 args | none
    compileScatterMoments? domain s i c n d true false 1 [] logical
  | 9 =>
    let [s,i,c,n,d,o,b] ← momentArgs? 7 args | none
    let values ← o.as .f64Array
    let [off] := values.data.toList | none
    let cut ← b.as .natList
    compileScatterMoments? domain s i c n d true true off cut
  | _ => none

/-- Preserve request boundaries around the common native block compiler. -/
def compileMomentRequests? (domain : MomentFieldDomain) (requests : Value)
    (logical : Bool := false) :
    Option (List (List (CertifiedMomentBlock domain))) := do
  let count ← (← requests.first).as .nat
  if count == 0 then none else
  let rs ← momentArgs? count (← requests.second)
  rs.mapM (fun r => compileMomentRequest? domain r logical)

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
          let lowered ← bs.mapM (fun b => b.lower? hr)
          return lowered.map fun b => CertifiedCalendarBlock.ofUnit
            (b.pullback (momentCalendarPack d zero)
              (fun xs hx => momentCalendarPack_member d zero hz xs hx))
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

def packRowMomentViews? (d : MomentDatasetDomain MomentFieldDomain)
    (blocks : List (CertifiedMomentBlock d.vector.elementDomain)) (views : Option Value) :
    Option Packed := do
  let domain := d.vector.elementDomain
  let t ← makeCertifiedFieldBlocks? domain d.maxRows blocks d.vector.size.isSome
  let terms := (blocks.flatMap CertifiedMomentBlock.terms).toArray
  return packTransformation ⟨.momentRows,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t views
    (some ⟨domain,terms⟩)

/-- Row moment views and the transformation are compiled together. The
    public proposed layout is checked against the original logical requests;
    the physical blocks are compiled once, not recompiled to infer offsets. -/
def ffiMakeRowMomentViewsWith (s : PackedSpace) (requests logical proposals : Value)
    (sparse : Bool) : Option Packed := do
  match s with
  | ⟨⟨.momentRows,.symmetric⟩,d,_,_⟩ =>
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
    packRowMomentViews? d physical (some (.list views.toArray))
  | _ => none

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

def momentSparseRowValue (ws : List (Nat × Rat)) : Value :=
  .list (ws.map fun (i,q) => Value.product (.mk .nat i) (momentViewRatioValue q)).toArray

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
  let ⟨⟨.momentRows,.symmetric⟩,source,_,_⟩ := input | none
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
  let t ← makeEstimatorClip? source target.vector.elementDomain clips.toArray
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

def fitRequestedLayout? (s : PackedSpace) (roles specifications : Value) : Option MomentFitLayout := do
  let ⟨⟨.momentRows,.symmetric⟩,d,_,_⟩ := s | none
  let models ← fitModels? specifications
  let (x,y,responseGram) ← match ← roles.as .natList with
    | [x] => some (x,none,false)
    | [x,y] => some (x,some y,false)
    | [x,y,1] => some (x,some y,true)
    | _ => none
  let fitResponse := models.any MomentFitModel.needsResponse
  let l : MomentFitLayout := ⟨d,x,if fitResponse || responseGram then y else none,
    models.any MomentFitModel.needsGram,fitResponse,responseGram⟩
  if l.supports models then some l else none

def compileFitFieldSpecs? (d : MomentFieldDomain) (blocks : List (Nat × List Nat × Float)) :
    Option (List (CertifiedMomentBlock d)) :=
  let zeros := FloatArray.mk (Array.replicate blocks.length 0)
  compileFieldMoments? d (.mk .f64Array ⟨Array.replicate blocks.length 1⟩)
    (.mk .natList (blocks.map fun (_,fields,_) => fields.length))
    (.mk .natList (blocks.flatMap fun (_,fields,_) => fields))
    (.mk .natList (blocks.map Prod.fst))
    (.mk .f64Array ⟨(blocks.map fun (_,_,scale) => scale).toArray⟩)
    (.mk .f64Array zeros) (.mk .f64Array zeros)

def compileFitBlocks? (l : MomentFitLayout) (off : Float) :
    Option (List (CertifiedMomentBlock l.fields)) :=
  compileFitFieldSpecs? l.fields (l.blocks off)

def bindFitMomentViews? (p : Packed) (l : MomentFitLayout) : Option Packed := do
  let ⟨domain,physical⟩ ← p.rowMomentTerms
  if h : domain = l.fields then
    let terms ← l.summaryLayout.monomials.mapM (linearCoordinate? l.fields)
    let rows ← checkFitMomentAliases? (h ▸ physical) terms
    return p.withMomentViews (.product (fitLayoutValue l) (.list (rows.map momentSparseRowValue).toArray))
  else none

@[export odp_lean_make_moment_fit_plan]
def ffiMakeMomentFitPlan (s : PackedSpace) (roles specifications : Value) : Option Packed := do
  let l ← fitRequestedLayout? s roles specifications
  let blocks ← compileFitBlocks? l fitGramOffScale
  let p ← packRowMomentViews? l.domain blocks none
  bindFitMomentViews? p l

/-- Publish the ordinary requests so a caller can share them with other
    consumers through the general planner. -/
@[export odp_lean_moment_fit_requests]
def ffiMomentFitRequests (s : PackedSpace) (roles specifications : Value) : Option Value := do
  let l ← fitRequestedLayout? s roles specifications
  return .list ((l.blocks fitGramOffScale).map fun (kind,fields,off) =>
    Value.product (.mk .natList (kind :: fields)) (.mk .float off)).toArray

/-- Bind to the checked row transformation's own encoded coordinates.
    A width or an unverified list of public view weights is insufficient. -/
@[export odp_lean_bind_moment_fit]
def ffiBindMomentFit (p : Packed) (roles specifications : Value) : Option Packed := do
  let l ← fitRequestedLayout? p.inputSpace roles specifications
  bindFitMomentViews? p l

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

def fitPlan? (p : Packed) :
    Option (MomentFitLayout × Nat × List (List (Nat × Rat))) := do
  let ⟨⟨.momentRows,.symmetric⟩,d,_,_⟩ := p.inputSpace | none
  let (schema,width,rows) ← fitPlanRows? p
  let layout ← fitLayout? schema
  if layout.domain != d || rows.length != layout.summaryLayout.width then none else
  return (layout,width,rows)

def fitDecode? (width : Nat) (rows : List (List (Nat × Rat))) (v : Value) : Option FloatArray := do
  let z ← v.as .f64Array
  if z.size != width then none else momentDecodeSparseRows? z rows

def fitReleaseValue (l : MomentFitLayout) (stats : FloatArray) : Value :=
  .product (fitLayoutValue l) (.mk .f64Array stats)

@[export odp_lean_decode_fit_moment_release]
def ffiDecodeFitMomentRelease (p : Packed) (release : Value) : Option Value := do
  let (l,width,rows) ← fitPlan? p
  return fitReleaseValue l (← fitDecode? width rows release)

def fitStatesValue? (layout : MomentFitLayout) (models : List MomentFitModel) (stats : FloatArray) :
    Option Value := do
  let fitted ← fitMomentStates? (← layout.decode? stats) models
  return .list (fitted.map fitStateValue).toArray

@[export odp_lean_fit_released_moments]
def ffiFitReleasedMoments (release specifications : Value) : Option Value := do
  let l ← fitLayout? (← release.first)
  let models ← fitModels? specifications
  if !l.supports models then none else
  fitStatesValue? l models (← (← release.second).as .f64Array)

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

@[export odp_lean_make_fit_moment_release]
def ffiMakeFitMomentRelease (p : Packed) (scale : UInt64) : Option PackedMeasurement := do
  let (l,width,rows) ← fitPlan? p
  let noisy ← fitGaussian? p scale
  (noisy.postprocess (fun v => .optional ((fitDecode? width rows v).map (fitReleaseValue l)))).toOption

def fitAfterNoise (l : MomentFitLayout) (width : Nat) (rows : List (List (Nat × Rat)))
    (models : List MomentFitModel) (retain : Bool) (v : Value) : Value :=
  .optional (do
    let stats ← fitDecode? width rows v
    let states ← fitStatesValue? l models stats
    return if retain then .product states (fitReleaseValue l stats) else states)

@[export odp_lean_make_moment_fit]
def ffiMakeMomentFit (p : Packed) (specifications : Value) (scale : UInt64) (retain : UInt8) :
    Option PackedMeasurement := do
  let (l,width,rows) ← fitPlan? p
  let models ← fitModels? specifications
  if !l.supports models || retain > 1 then none else
  let noisy ← fitGaussian? p scale
  (noisy.postprocess (fitAfterNoise l width rows models (retain == 1))).toOption

-- Fitting only maps the output of one compiled measurement.
theorem momentFit_postprocess (noisy fitted : PackedMeasurement) (l : MomentFitLayout)
    (width : Nat) (rows : List (List (Nat × Rat))) (models : List MomentFitModel) (retain : Bool)
    (h : noisy.postprocess (fitAfterNoise l width rows models retain) = .ok fitted) (d : Value) :
    fitted.map d = noisy.map d ∧ (fitted.certified ↔ noisy.certified) :=
  ⟨PackedMeasurement.postprocess_map _ _ _ h _,PackedMeasurement.postprocess_certified _ _ _ h⟩

private theorem fitOptionResult_ok {E A : Type} {r : Except E A} {a : A}
    (h : r.toOption = some a) : r = .ok a := by
  cases r <;> simp_all [Except.toOption]

/-- The exported fit composes one Gaussian with the common row plan,
    then preserves that measurement's map and certificate. -/
theorem ffiMakeMomentFit_privacy (p : Packed) (specifications : Value) (scale : UInt64) (retain : UInt8)
    (fitted : PackedMeasurement) (h : ffiMakeMomentFit p specifications scale retain = some fitted)
    (d : Value) :
    ∃ gaussian noisy, ffiMakeGaussian p.outputSpace scale = some gaussian ∧
      p.thenMeasurement gaussian = .ok noisy ∧ fitted.map d = noisy.map d ∧
      (fitted.certified ↔ noisy.certified) := by
  unfold ffiMakeMomentFit at h
  obtain ⟨⟨l,width,rows⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨models,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · contradiction
  · obtain ⟨noisy,hn,hp⟩ := Option.bind_eq_some_iff.mp h
    have hp' := momentFit_postprocess _ _ _ _ _ _ _ (fitOptionResult_ok hp) d
    unfold fitGaussian? at hn
    obtain ⟨q,_,hn⟩ := Option.bind_eq_some_iff.mp hn
    split at hn
    · contradiction
    · obtain ⟨gaussian,hg,hr⟩ := Option.bind_eq_some_iff.mp hn
      exact ⟨gaussian,noisy,hg,fitOptionResult_ok hr,hp'⟩

def linearRefs? : List Nat → Option LinearTerm
  | [] => some []
  | i :: j :: rest => (linearRefs? rest).map ((i,j) :: ·)
  | [_] => none

def linearTermValue (term : LinearTerm) : Value :=
  .mk .natList (term.flatMap fun (i,j) => [i,j])

def linearTerms? (v : Value) : Option (List LinearTerm) := do
  (← fitTuple? v).mapM fun term => do linearRefs? (← term.as .natList)

def linearTermsValue (terms : List LinearTerm) : Value :=
  .list (terms.map linearTermValue).toArray

def linearDesignValue (d : LinearFitDesign) : Value :=
  .product (.mk .natList ((d.intercept.toNat :: d.weight.toList.flatMap (fun (i,j) => [i,j])) ++
      (if d.responseGram then [1] else [])))
    (.product (linearTermValue d.responses) (linearTermsValue d.terms))

def linearDesign? (v : Value) : Option LinearFitDesign := do
  let intercept :: flags ← (← v.first).as .natList | none
  if intercept > 1 then none else
  let (weight,responseGram) ← match flags with
    | [] => some (none,false)
    | [1] => some (none,true)
    | [i,j] => some (some (i,j),false)
    | [i,j,1] => some (some (i,j),true)
    | _ => none
  let rest ← v.second
  let responses ← linearRefs? (← (← rest.first).as .natList)
  let terms ← linearTerms? (← rest.second)
  return (⟨responses,terms,intercept == 1,weight,responseGram⟩ : LinearFitDesign).normalize

def linearLayout? (s : PackedSpace) (design : Value) : Option LinearFitLayout := do
  let ⟨⟨.momentRows,.symmetric⟩,d,_,_⟩ := s | none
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

def linearPlan? (p : Packed) : Option (LinearFitLayout × Value × Nat × List (List (Nat × Rat))) := do
  let ⟨⟨.momentRows,.symmetric⟩,d,_,_⟩ := p.inputSpace | none
  let (schema,width,rows) ← fitPlanRows? p
  let layout ← readLinearLayout? schema
  if layout.domain != d || rows.length != layout.summaryLayout.width then none else
  return (layout,schema,width,rows)

/-- Match coverage against the emitted coordinates. Structured blocks may
    cover only part of the selected logical summary. -/
def linearPhysicalTerms {d : MomentFieldDomain} (blocks : List (CertifiedMomentBlock d))
    (required : List LinearTerm) : List LinearTerm := Id.run do
  let mut covered : Std.HashSet (List Nat) := {}
  for term in blocks.flatMap CertifiedMomentBlock.terms do
    if let [(q,xs)] := term.aliasTerms 1 then
      if q != 0 then covered := covered.insert (fitMonomialKey xs)
  let mut missing := #[]
  for term in required do
    let key := (term.map fun (i,j) => Nat.pair i j).mergeSort (· ≤ ·)
    if !covered.contains key then
      missing := missing.push (normalizeLinearTerm term)
      covered := covered.insert key
  return missing.toList

def linearFitRequestInfo? (d : MomentFieldDomain) (specs : List (Nat × List Nat × Float))
    (terms : List LinearTerm) : Option Value := do
  let physical ← compileFitFieldSpecs? d specs
  let blocks := specs.map fun (kind,fields,off) =>
    Value.product (.mk .natList (kind :: fields)) (.mk .float off)
  return .product (.list blocks.toArray) (linearTermsValue (linearPhysicalTerms physical terms))

@[export odp_lean_linear_fit_info]
def ffiLinearFitInfo (s : PackedSpace) (design : Value) : Option Value := do
  let l ← linearLayout? s design
  let base := { l with design := { l.design with responseGram := false } }
  let info ← linearFitRequestInfo? l.fields (l.featureBlocks fitGramOffScale) base.summaryLayout.monomials
  let requests ← if l.design.responseGram then do
    let summary := { l.summaryLayout with blocks := [.responseGram] }
    let response ← linearFitRequestInfo? l.fields (l.responseBlocks fitGramOffScale) summary.monomials
    pure (.list #[info,response])
  else pure info
  return .product (linearDesignValue l.design) requests

def compileLinearMonomials? (d : MomentFieldDomain) (terms : List LinearTerm) :
    Option (List (CertifiedMomentBlock d)) :=
  terms.mapM fun term => do certifyPolynomialCoordinate? d (← linearCoordinate? d term)

@[export odp_lean_make_row_monomials]
def ffiMakeRowMonomials (s : PackedSpace) (terms : Value) : Option Packed := do
  let ⟨⟨.momentRows,.symmetric⟩,d,_,_⟩ := s | none
  let ts ← linearTerms? terms
  if ts.isEmpty || (d.vector.size.isSome && d.vector.size != some d.maxRows) then none else
  let blocks ← compileLinearMonomials? d.vector.elementDomain ((ts.map normalizeLinearTerm).eraseDups)
  packRowMomentViews? d blocks none

@[export odp_lean_make_linear_workload]
def ffiMakeLinearWorkload (s : PackedSpace) (design extra : Value) : Option Packed := do
  let l ← linearLayout? s design
  let terms ← linearTerms? extra
  let _ ← terms.mapM (linearCoordinate? l.fields)
  let specs := l.featureBlocks fitGramOffScale ++ l.responseBlocks fitGramOffScale
  let products ← compileFitFieldSpecs? l.fields specs
  let monomials ← compileLinearMonomials? l.fields (linearPhysicalTerms products (l.summaryLayout.monomials ++ terms))
  packRowMomentViews? l.domain (products ++ monomials) none

def linearViewRows? (p : Packed) (terms : List LinearTerm) : Option (List (List (Nat × Rat))) := do
  let ⟨domain,physical⟩ ← p.rowMomentTerms
  checkFitMomentAliases? physical (← terms.mapM (linearCoordinate? domain))

@[export odp_lean_decode_row_monomials]
def ffiDecodeRowMonomials (p : Packed) (terms release : Value) : Option Value := do
  let ⟨⟨.f64Array,.l2Rat⟩,o,_,_⟩ := p.outputSpace | none
  let rows ← linearViewRows? p (← linearTerms? terms)
  return .mk .f64Array (← fitDecode? (← o.size) rows release)

@[export odp_lean_bind_linear_fit]
def ffiBindLinearFit (p : Packed) (design : Value) : Option Packed := do
  let l ← linearLayout? p.inputSpace design
  let rows ← linearViewRows? p l.summaryLayout.monomials
  return p.withMomentViews (.product (linearLayoutValue l) (.list (rows.map momentSparseRowValue).toArray))

def linearPenalties? (v : Value) : Option (List Rat) := do
  let penalties ← (← v.as .f64Array).data.toList.mapM decodeFloat
  if penalties.isEmpty || penalties.any (· < 0) then none else some penalties

def linearStateValue (s : LinearFitState) : Value :=
  .product (.mk .nat s.rank) (.product (.mk .f64Array ⟨s.intercept⟩)
    (.list (s.coefficients.map (fun b => .mk .f64Array ⟨b⟩))))

def linearStatesValue? (l : LinearFitLayout) (stats : FloatArray) (penalties : List Rat) :
    Option Value :=
  (l.fit? stats penalties).map fun states => .list (states.map linearStateValue).toArray

@[export odp_lean_decode_linear_release]
def ffiDecodeLinearRelease (p : Packed) (release : Value) : Option Value := do
  let (_,schema,width,rows) ← linearPlan? p
  return .product schema (.mk .f64Array (← fitDecode? width rows release))

def fitTaggedLayout? (schema : Value) :
    Option (MomentDatasetDomain MomentFieldDomain × FitSummaryLayout) :=
  (fitLayout? schema).map (fun l => (l.domain,l.summaryLayout)) <|>
    (readLinearLayout? schema).map (fun l => (l.domain,l.summaryLayout))

def fitCompatibleSummary? (domain : MomentDatasetDomain MomentFieldDomain)
    (target : FitSummaryLayout) (release : Value) : Option FitSummary := do
  let (d,source) ← fitTaggedLayout? (← release.first)
  if d != domain || !source.covers target then none else
  source.decode? (← (← release.second).as .f64Array)

/-- A target can consume a compatible superset from either tagged fit path. -/
@[export odp_lean_fit_plan_released_moments]
def ffiFitPlanReleasedMoments (p : Packed) (release specifications : Value) : Option Value := do
  let (l,_,_) ← fitPlan? p
  let models ← fitModels? specifications
  if !l.supports models then none else
  let s ← fitCompatibleSummary? l.domain l.summaryLayout release
  let fitted ← fitMomentStates? (← s.vectorStatistics? l.fitResponse) models
  return .list (fitted.map fitStateValue).toArray

@[export odp_lean_refit_linear]
def ffiRefitLinear (p : Packed) (release penalties : Value) : Option Value := do
  let (l,_,_,_) ← linearPlan? p
  let s ← fitCompatibleSummary? l.domain l.summaryLayout release
  let fitted ← l.fitSummary? s (← linearPenalties? penalties)
  return .list (fitted.map linearStateValue).toArray

def fitSummaryVectorValue? (v : Array Rat) : Option Value :=
  (v.mapM fitRound?).map fun xs => .mk .f64Array ⟨xs⟩

def fitSummaryMatrixValue? (m : Array (Array Rat)) : Option Value :=
  (m.mapM fitSummaryVectorValue?).map Value.list

@[export odp_lean_fit_moment_summary]
def ffiFitMomentSummary (release : Value) : Option Value := do
  let (_,l) ← fitTaggedLayout? (← release.first)
  let s ← l.decode? (← (← release.second).as .f64Array)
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

def linearAfterNoise (l : LinearFitLayout) (schema : Value) (width : Nat)
    (rows : List (List (Nat × Rat))) (penalties : List Rat) (retain : Bool) (v : Value) : Value :=
  .optional (do
    let stats ← fitDecode? width rows v
    let states ← linearStatesValue? l stats penalties
    return if retain then .product states (.product schema (.mk .f64Array stats)) else states)

@[export odp_lean_make_linear_fit]
def ffiMakeLinearFit (p : Packed) (penalties : Value) (scale : UInt64) (retain : UInt8) :
    Option PackedMeasurement := do
  let (l,schema,width,rows) ← linearPlan? p
  let alphas ← linearPenalties? penalties
  if retain > 1 then none else
  let noisy ← fitGaussian? p scale
  (noisy.postprocess (linearAfterNoise l schema width rows alphas (retain == 1))).toOption

/-- Linear fitting, including reconstruction failure, is deterministic
    postprocessing of the Gaussian on the actual combined row workload. -/
theorem ffiMakeLinearFit_privacy (p : Packed) (penalties : Value) (scale : UInt64) (retain : UInt8)
    (fitted : PackedMeasurement) (h : ffiMakeLinearFit p penalties scale retain = some fitted)
    (d : Value) :
    ∃ gaussian noisy, ffiMakeGaussian p.outputSpace scale = some gaussian ∧
      p.thenMeasurement gaussian = .ok noisy ∧ fitted.map d = noisy.map d ∧
      (fitted.certified ↔ noisy.certified) := by
  unfold ffiMakeLinearFit at h
  obtain ⟨⟨l,schema,width,rows⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨alphas,_,h⟩ := Option.bind_eq_some_iff.mp h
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

@[export odp_lean_apply_linear_fit]
def ffiApplyLinearFit (state terms rows : Value) : Option Value := do
  let state ← linearState? state
  let ts ← linearTerms? terms
  let output ← (← fitTuple? rows).mapM fun row => do
    let fields ← (← fitTuple? row).mapM (·.as .f64Array)
    return Value.mk .f64Array ⟨← state.predict? ts fields.toArray⟩
  return .list output.toArray

@[export odp_lean_make_estimator_inference]
def ffiMakeEstimatorInference (space : PackedSpace) (method state terms : Value) : Option Packed := do
  let ⟨⟨.momentRows,.symmetric⟩,d,_,_⟩ := space | none
  let t ← match ← method.as .natList with
    | [2] => do
      let s ← linearState? state
      let ts ← linearTerms? terms
      let bounds ← s.rowBounds? ts d.vector.elementDomain
      makeEstimatorInference? d bounds none (s.predict? ts)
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

def compileEqualityMoments? {K : Type} (d : MomentGroupedDomain K)
    (keyCount : Option Nat) (key : K → Nat → Nat) (logical : Array MomentPairRequest) (views : Bool) :
    Option (MomentDatasetProgram d × List (List (Nat × Rat))) := do
  let layout ← if views then compileMomentPairViews? logical else some (momentReductionIdentity logical)
  let t ← compileMomentReduction? d keyCount key
    (momentReductionFeatures d.vector.elementDomain.vector.elementDomain.row) layout
  let rows := List.ofFn fun i : Fin logical.size =>
    (layout.views i).weights.map fun (j,q) => (j.val,q)
  return (t,rows)

def ffiCompileMomentReductions? {K : Type} (d : MomentGroupedDomain K)
    (keyCount : Option Nat) (key : K → Nat → Nat) (rs : List Value) (views : Bool) :
    Option (MomentDatasetProgram d × List (List (Nat × Rat))) := do
  compileEqualityMoments? d keyCount key (← compileMomentReductions? rs) views

/-- Compile all grouped reductions into one checked moment program.
    Grouped product syntax is lowered to the same sparse pair requests. -/
def ffiCompileGroupedMomentRequests? {A : Type} (d : MomentGroupedDomain A)
    (keyCount : Option Nat) (key : A → Nat → Nat) (requests : Value) (views : Bool) :
    Option (VerifiedTransformation (MomentGroupedDomain A) SymmetricDistance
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

/-- All reductions operate on the same original person records. Direct
    calls preserve request order by an isometric permutation. -/
def ffiCompilePersonMoments? (d : MomentGroupedDomain (List Nat)) (requests : Value)
    (logical : Option Value) : Option (MomentDatasetProgram d × Option Value) := do
  let rs ← momentRequestList? requests
  let original ← logical.elim (some rs) momentRequestList?
  if original.isEmpty then none else
  let calendar ← momentPersonCalendar? d
  let features := momentReductionFeatures d.vector.elementDomain.vector.elementDomain.row
  let sparse := d.vector.elementDomain.maxRows < calendar.slots-1
  let groups ← original.mapM personMomentRequests?
  let groups := if logical.isSome && sparse then groups.map (List.map (personLowerScalarCalendar calendar features))
    else groups
  let workload := groups.flatten
  let pairRequests := workload.filterMap fun | .equality r => some r | _ => none
  let lagRequests := workload.filterMap fun | .lag r => some r | _ => none
  let calendarRequests := workload.filterMap fun | .calendar r => some r | _ => none
  let (pair,pairRows) ← compileEqualityMoments? d none (fun k j => k[j]?.getD 0)
    pairRequests.toArray logical.isSome
  let _ ← if lagRequests.all (fun r => r.all (fun (_,a) => a.valid features.size)) then some () else none
  if logical.isSome then
    let physical ← personSharedCalendarRequests? calendar features rs lagRequests sparse
    let (blocks,checked) ← compileCheckedCalendarViews? calendar.domain physical calendarRequests true
    let p ← calendar.program? blocks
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
    let lag ← compileMomentLagReduction? d features (layout.physical.extract proposals.size layout.physical.size)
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
    return ((pair.append lag).append p,some (.list rows))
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
    return (← ((pair.append lag).append p).reorder? ids,none)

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
  match s with
  | ⟨⟨.momentRows,.symmetric⟩,d,_,_⟩ =>
    if logical.isSome || reductionViews then none else
    if d.vector.size.isSome && d.vector.size != some d.maxRows then none else
    let domain := d.vector.elementDomain
    let blocks ← compileMomentRequests? domain requests
    let t ← makeCertifiedFieldBlocks? domain d.maxRows (blocks.flatMap id) d.vector.size.isSome
    return packTransformation ⟨.momentRows,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t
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
        let (p,views) ← ffiCompilePersonMoments? d requests logical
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
