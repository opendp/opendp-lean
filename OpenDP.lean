module

public import OpenDP.PrivacyDefinitions
public import OpenDP.Transformations
public import OpenDP.Transformations.MomentDecoder
public import OpenDP.Measurements
public import OpenDP.Measurements.Laplace
public import OpenDP.Measurements.Gaussian
public import OpenDP.Measurements.Vector
public import OpenDP.Measurements.StaircaseLInf
public import OpenDP.Measurements.StaircaseContinuousLInf
public import OpenDP.Measurements.StaircaseContinuousL1Privacy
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
public import OpenDP.Dynamic.Core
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

/-- Ordinary requests use the same packed slot-major layout as calendar
    packing. Occupied statistics are evaluated on the original unit. -/
def compileCalendarMomentRequests? (d : MomentCalendarDomain) (requests : Value) :
    Option (List (List (CertifiedCalendarBlock d))) := do
  let zero := momentCalendarZero d
  letI := d.row.memberDecidable zero
  if hz : Domain.member d.row zero then do
    let layout := momentCalendarLayout d
    if hr : ∀ i : Fin layout.fields.size, 0 ≤ (layout.fields[i.val]'i.isLt).radius then do
      let count ← (← requests.first).as .nat
      if count == 0 then none else do
      let rs ← momentArgs? count (← requests.second)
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
          let [arg] ← momentArgs? 1 (← r.second) | none
          let [l,r,h] ← arg.as .natList | none
          if hl : l < d.row.fields.size then
            if hr : r < d.row.fields.size then
              (certifyCalendarLag? d ⟨l,hl⟩ ⟨r,hr⟩ h hz).map (fun b => [b])
            else none
          else none
        else do
          let bs ← compileMomentRequest? layout r
          let lowered ← bs.mapM (fun b => b.lower? hr)
          return lowered.map fun b => CertifiedCalendarBlock.ofUnit
            (b.pullback (momentCalendarPack d zero)
              (fun xs hx => momentCalendarPack_member d zero hz xs hx))
    else none
  else none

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
    let t ← makeCertifiedFieldBlocks? domain d.maxRows physical d.vector.size.isSome
    return packTransformation ⟨.momentRows,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t
      (some (.list views.toArray))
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
  let exact ← z.data.mapM decodeFloat
  let count ← (← rows.first).as .nat
  let rs ← momentArgs? count (← rows.second)
  let rounded ← rs.mapM fun row => do
    let ws ← momentViewWeights? row
    let q ← momentDecodeSparse? exact ws
    let r ← momentDecodeWithError? q
    return r.val
  return .mk .f64Array ⟨rounded.toArray⟩

@[export odp_lean_moment_views]
def ffiMomentViews (t : Packed) : Option Value := t.momentViews

/-- A signed logical lag is checked in its original orientation against
    the ordered descriptors of the actual direct physical contractions.
    No host-supplied transpose or second physical compilation is needed. -/
def checkCalendarLagViews? (d : MomentCalendarDomain)
    (blocks : List (CertifiedCalendarBlock d)) (logical : Value) : Option Value := do
  let layouts ← blocks.mapM (fun b => b.lagLayout.map CalendarLagLayout.terms)
  let terms := layouts.flatten.toArray
  let key (c : CalendarLagCoordinate d) :=
    (c.left.1.val,c.left.2.val,c.right.1.val,c.right.2.val,c.lag)
  let mut offsets : Std.HashMap (Nat × Nat × Nat × Nat × Nat) Nat := {}
  for i in [:terms.size] do
    let c ← terms[i]?
    offsets := offsets.insert (key c) i
  let count ← (← logical.first).as .nat
  let requests ← momentArgs? count (← logical.second)
  let views ← requests.mapM fun r => do
    let kind ← (← r.first).as .nat
    if kind != 5 then none else do
      let [arg] ← momentArgs? 1 (← r.second) | none
      let [l,r,h,rev] ← arg.as .natList | none
      if hl : l < d.row.fields.size then
        if hr : r < d.row.fields.size then
          if h ≥ d.slots || rev > 1 then none else do
          let logical := calendarLagCoordinates d ⟨l,hl⟩ ⟨r,hr⟩ h (rev == 1)
          let spans ← logical.mapM fun c => do
            let i ← offsets[key c]?
            if hi : i < terms.size then
              if he : terms[i] = c then
                let _cert : ∀ xs, terms[i].exact xs = c.exact xs := fun xs => by rw [he]
                some (Value.product (.mk .natList [i,i+1]) (momentViewRatioValue 1))
              else none
            else none
          return .list spans.toArray
        else none
      else none
  return .list views.toArray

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

def ffiCompileMomentReductions? {K : Type} (d : MomentGroupedDomain K)
    (keyCount : Option Nat) (key : K → Nat → Nat) (rs : List Value) (views : Bool) :
    Option (MomentDatasetProgram d × Option Value) := do
  let logical ← compileMomentReductions? rs
  let layout ← if views then compileMomentPairViews? logical else some (momentReductionIdentity logical)
  let t ← compileMomentReduction? d keyCount key
    (momentReductionFeatures d.vector.elementDomain.vector.elementDomain.row) layout
  let rows := (List.ofFn fun i : Fin logical.size =>
    Value.list ((layout.views i).weights.map fun (j,q) =>
      Value.product (.mk .nat j.val) (momentViewRatioValue q)).toArray).toArray
  return (t,if views then some (.list rows) else none)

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
  return (← p.toTransformation?,vs)

/-- Compile the common ordered workload on its declared input geometry.
    Compose before numerical error accounting and noise calibration. -/
def ffiMakeMomentsWith (s : PackedSpace) (requests : Value)
    (lagLogical : Option Value) (reductionViews : Bool := false) : Option Packed := do
  match s with
  | ⟨⟨.momentRows,.symmetric⟩,d,_,_⟩ =>
    if lagLogical.isSome || reductionViews then none else
    if d.vector.size.isSome && d.vector.size != some d.maxRows then none else
    let domain := d.vector.elementDomain
    let blocks ← compileMomentRequests? domain requests
    let t ← makeCertifiedFieldBlocks? domain d.maxRows (blocks.flatMap id) d.vector.size.isSome
    return packTransformation ⟨.momentRows,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t
  | ⟨⟨.momentCalendar,.symmetric⟩,d,_,_⟩ =>
    if reductionViews then none else
    if d.vector.size.isSome && d.vector.size != some d.maxRows then none else
    let domain := d.vector.elementDomain
    let blocks ← compileCalendarMomentRequests? domain requests
    let bs := blocks.flatMap id
    let views ← lagLogical.mapM (checkCalendarLagViews? domain bs)
    let t ← makeCertifiedUnitBlocks? domain d.maxRows
      (bs.map CertifiedCalendarBlock.unit) d.vector.size.isSome
    return packTransformation ⟨.momentCalendar,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t views
  | ⟨⟨.momentGroupedCalendar,.symmetric⟩,d,_,_⟩ =>
    if reductionViews then none else
    if d.vector.size.isSome then none else
    let domain := d.vector.elementDomain
    let blocks ← compileCalendarMomentRequests? domain.calendar requests
    let bs := blocks.flatMap id
    let views ← lagLogical.mapM (checkCalendarLagViews? domain.calendar bs)
    let t ← makeGroupedCalendarBlocks? domain d.maxRows bs
    return packTransformation ⟨.momentGroupedCalendar,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t views
  | ⟨⟨.momentGrouped,.symmetric⟩,d,_,_⟩ =>
    if lagLogical.isSome then none else
    let (t,views) ← ffiCompileGroupedMomentRequests? d (some 1) (fun k _ => k) requests reductionViews
    return packTransformation ⟨.momentGrouped,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t views
  | ⟨⟨.momentShared,.symmetric⟩,d,_,_⟩ =>
    if lagLogical.isSome then none else
    let (t,views) ← ffiCompileGroupedMomentRequests? d none (fun k j => k[j]?.getD 0) requests reductionViews
    return packTransformation ⟨.momentShared,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t views
  | _ => none

@[export odp_lean_make_moments]
def ffiMakeMoments (s : PackedSpace) (requests : Value) : Option Packed :=
  ffiMakeMomentsWith s requests none

@[export odp_lean_compile_reduction_views]
def ffiCompileReductionViews (s : PackedSpace) (requests : Value) : Option Packed :=
  ffiMakeMomentsWith s requests none true

@[export odp_lean_make_calendar_lag_views]
def ffiMakeCalendarLagViews (s : PackedSpace) (requests logical : Value) : Option Packed :=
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
