module

public import OpenDP.PrivacyDefinitions
public import OpenDP.Transformations
public import OpenDP.Measurements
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
    (compact : Bool := false) (off : Float := 1) (cut : List Nat := []) :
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
    if hp : ∀ i : Fin n, (domain.fields[(field i).val]'(field i).isLt).width = p then
      let b ← certifyChannelGram? domain field hp
        (fun (k : Fin (m*m)) i j => momentRowCoordinate sc ((k.val*n+i.val)*n+j.val))
        w u (q[0]?.getD 0) (fun k => selected.isEmpty || selected[k.val]? == some 1) compact off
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

def compileMomentRequest? (domain : MomentFieldDomain) (request : Value) :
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
    compileScatterMoments? domain s i c n d true
  | 9 =>
    let [s,i,c,n,d,o,b] ← momentArgs? 7 args | none
    let values ← o.as .f64Array
    let [off] := values.data.toList | none
    let cut ← b.as .natList
    compileScatterMoments? domain s i c n d true true off cut
  | _ => none

/-- Preserve request boundaries around the common native block compiler. -/
def compileMomentRequests? (domain : MomentFieldDomain) (requests : Value) :
    Option (List (List (CertifiedMomentBlock domain))) := do
  let count ← (← requests.first).as .nat
  if count == 0 then none else
  let rs ← momentArgs? count (← requests.second)
  rs.mapM (compileMomentRequest? domain)

/-- Ordinary requests use the same packed slot-major layout as calendar
    packing. Occupied statistics are evaluated on the original unit. -/
def compileCalendarMomentRequests? (d : MomentCalendarDomain) (requests : Value) :
    Option (List (List (CertifiedCalendarBlock d))) := do
  let zero := d.row.fields.map fun field => (⟨Array.replicate field.width 0⟩ : FloatArray)
  letI := d.row.memberDecidable zero
  if hz : Domain.member d.row zero then do
    let layout := momentCalendarLayout d
    if hr : ∀ i : Fin layout.fields.size, 0 ≤ (layout.fields[i.val]'i.isLt).radius then do
      let count ← (← requests.first).as .nat
      if count == 0 then none else do
      let rs ← momentArgs? count (← requests.second)
      rs.mapM fun r => do
        let kind ← (← r.first).as .nat
        if kind == 4 || kind == 6 || kind == 7 then do
          let args ← momentArgs? (if kind == 4 then 1 else 2) (← r.second)
          let (arg,off,scales) ← match args with
            | [arg] => some (arg,none,none)
            | [arg,scale] => do
              let values ← scale.as .f64Array
              match values.data.toList with
              | [s] => if kind == 6 then some (arg,some s,none) else none
              | [aw,sw,ab,sb] => if kind == 7 then some (arg,none,some (aw,sw,ab,sb)) else none
              | _ => none
            | _ => none
          let fields ← arg.as .natList
          if fields.isEmpty then none else do
            let fs ← fields.mapM fun i =>
              if hi : i < d.row.fields.size then some (⟨i,hi⟩ : Fin d.row.fields.size) else none
            let b ← certifyCalendarCentered? d fs off scales
            return [b]
        else if kind == 5 then do
          let [arg] ← momentArgs? 1 (← r.second) | none
          let [l,r,h] ← arg.as .natList | none
          if hl : l < d.row.fields.size then
            if hr : r < d.row.fields.size then
              (certifyCalendarLag? d ⟨l,hl⟩ ⟨r,hr⟩ h zero hz).map (fun b => [b])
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

/-- All requests compile to the same certified block representation.
    Compose before numerical error accounting and noise calibration. -/
@[export odp_lean_make_moments]
def ffiMakeMoments (s : PackedSpace) (requests : Value) : Option Packed := do
  match s with
  | ⟨⟨.momentRows,.symmetric⟩,d,_,_⟩ =>
    if d.vector.size.isSome && d.vector.size != some d.maxRows then none else
    let domain := d.vector.elementDomain
    let blocks ← compileMomentRequests? domain requests
    let t ← makeCertifiedFieldBlocks? domain d.maxRows (blocks.flatMap id) d.vector.size.isSome
    return packTransformation ⟨.momentRows,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t
  | ⟨⟨.momentCalendar,.symmetric⟩,d,_,_⟩ =>
    if d.vector.size.isSome && d.vector.size != some d.maxRows then none else
    let domain := d.vector.elementDomain
    let blocks ← compileCalendarMomentRequests? domain requests
    let t ← makeCertifiedUnitBlocks? domain d.maxRows
      ((blocks.flatMap id).map CertifiedCalendarBlock.unit) d.vector.size.isSome
    return packTransformation ⟨.momentCalendar,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t
  | ⟨⟨.momentGroupedCalendar,.symmetric⟩,d,_,_⟩ =>
    if d.vector.size.isSome then none else
    let domain := d.vector.elementDomain
    let blocks ← compileCalendarMomentRequests? domain.calendar requests
    let t ← makeGroupedCalendarBlocks? domain d.maxRows (blocks.flatMap id)
    return packTransformation ⟨.momentGroupedCalendar,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t
  | _ => none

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
