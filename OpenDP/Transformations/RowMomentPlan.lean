module

public import OpenDP.Transformations.CompactGram
public import OpenDP.Transformations.MomentQuadratic
public import OpenDP.Transformations.MomentScatter
public import OpenDP.Transformations.MomentTrace
public import OpenDP.Transformations.MomentJoint
public import OpenDP.Transformations.MomentFieldSlices
public import Std.Data.HashMap

public section

namespace OpenDP

set_option warningAsError true

abbrev RowFieldRef := Nat × Nat

def RowFieldRef.index? (ref : RowFieldRef) (d : MomentFieldDomain) :
    Option (MomentFieldIndex d) :=
  if h : ref.1 < d.fields.size then
    if hw : ref.2 < (d.fields[ref.1]'h).width then some ⟨⟨ref.1,h⟩,⟨ref.2,hw⟩⟩
    else none
  else none

theorem RowFieldRef.index_values {ref : RowFieldRef} {d : MomentFieldDomain} {i : MomentFieldIndex d}
    (h : ref.index? d = some i) : (i.1.val,i.2.val) = ref := by
  obtain ⟨a,b⟩ := ref
  unfold RowFieldRef.index? at h
  split at h <;> try contradiction
  split at h <;> cases h
  rfl

/-- Bind terms against this field layout, not the transport layout. The
    caller supplies raw or expanded fields after any role translation. -/
def MomentFieldDomain.bindCoordinates (d : MomentFieldDomain) : RowFieldRef → Option Nat :=
  let slices := momentFieldSlices (d.fields.toList.map (·.width))
  fun ref => do
    let i ← ref.index? d
    let (start,_) ← slices[i.1.val]?
    return start + i.2.val

theorem MomentFieldDomain.bindCoordinates_eq (d : MomentFieldDomain) (ref : RowFieldRef) :
    d.bindCoordinates ref = (ref.index? d).map (fun _ =>
      ((d.fields.toList.take ref.1).map (·.width)).sum + ref.2) := by
  unfold MomentFieldDomain.bindCoordinates
  rw [momentFieldSlices_eq]
  cases h : ref.index? d with
  | none => rfl
  | some i =>
    let widths := d.fields.toList.map (·.width)
    let slices := Array.ofFn (fun k : Fin widths.length => ((widths.take k.val).sum,widths[k]))
    have hi : i.1.val < slices.size := by simp [slices,widths]
    have href := RowFieldRef.index_values h
    change (do let (start,_) ← slices[i.1.val]?; pure (start + i.2.val)) = _
    rw [getElem?_pos slices i.1.val hi]
    simp [slices,widths, ← List.map_take, ← congrArg Prod.fst href, ← congrArg Prod.snd href]

def rowFieldRefs? (ids : List Nat) : Option (List RowFieldRef) :=
  collect ids []
where
  collect : List Nat → List RowFieldRef → Option (List RowFieldRef)
    | [] , refs => some refs.reverse
    | i :: j :: rest, refs => collect rest ((i,j) :: refs)
    | [_], _ => none

inductive RowFieldBlockKind
  | product
  | compact (off : Float)
  | compactTrace (off trace offset : Float)
  | productTrace (trace offset : Float)
  | diagonal
  | slice
  deriving Inhabited

structure RowFieldBlock where
  scale : Float
  fields : List Nat
  kind : RowFieldBlockKind := .product
  deriving Inhabited

structure RowAlignedGroup where
  width : Nat
  products : List (Float × List Nat)

structure RowScatter where
  modes : Nat
  factors : Nat
  fields : List Nat
  scales : Array Float
  coefficients : Array Rat
  selected : Array Bool

structure RowCompactChannels where
  off : Float
  cut : Array Bool

inductive RowMomentRequest
  | fields (blocks : List RowFieldBlock)
  | polynomials (coordinates : List (List (MomentTerm RowFieldRef)))
  | aligned (groups : List RowAlignedGroup)
  | scatter (scatter : RowScatter)
  | channels (scatter : RowScatter) (compact : Option RowCompactChannels := none)

def rowFieldIndex? (d : MomentFieldDomain) (i : Nat) : Option (Fin d.fields.size) :=
  if h : i < d.fields.size then some ⟨i,h⟩ else none

private theorem momentProductIndices_sublist {I : Type} {a b : List (List I)}
    (h : List.Forall₂ List.Sublist a b) :
    List.Sublist (momentProductIndices a) (momentProductIndices b) := by
  induction h with
  | nil => exact List.Sublist.refl _
  | @cons xs ys as bs h _ ih =>
    simp only [momentProductIndices]
    exact (h.flatMap _).trans (List.Sublist.flatMap_right ys (fun i _ => ih.map (i :: ·)))

private theorem momentProductIndices_singletons {I : Type} (xs : List I) :
    momentProductIndices (xs.map fun i => [i]) = [xs] := by
  induction xs <;> simp [momentProductIndices, *]

/-- A whole leading field times selected components. The full tensor occurs
    only in the energy proof, so selecting a high-order monomial costs one
    coordinate per leading component. -/
def rowProductSlice (d : MomentFieldDomain) (scale : Float) (lead : Fin d.fields.size)
    (refs : List (MomentFieldIndex d)) : AngularMomentBlock d :=
  let full : MomentProductBlock d := ⟨scale,lead :: refs.map (·.1)⟩
  let terms := (momentFieldChoices d lead).map (fun i => (⟨scale,i :: refs⟩ : MomentTerm _))
  have sub : List.Sublist terms full.terms := by
    have h : List.Forall₂ List.Sublist (refs.map fun i => [i])
        ((refs.map (·.1)).map (momentFieldChoices d)) := by
      induction refs with
      | nil => exact .nil
      | cons i is ih =>
        refine .cons (List.singleton_sublist.mpr ?_) ih
        exact List.mem_ofFn.mpr ⟨i.2,by cases i; rfl⟩
    have hs := (momentProductIndices_sublist (.cons (List.Sublist.refl (momentFieldChoices d lead)) h)).map
      (fun is => (⟨scale,is⟩ : MomentTerm (MomentFieldIndex d)))
    have he : (momentFieldChoices d lead).flatMap (fun i => [i :: refs]) =
        (momentFieldChoices d lead).map (fun i => i :: refs) := List.map_eq_flatMap.symm
    simpa [full,terms,MomentProductBlock.terms,momentProductIndices,momentProductIndices_singletons,
      he,Function.comp_def] using hs
  have bounded (g : MomentTerm (MomentFieldIndex d) → Rat) :
      (terms.map (fun t => (g t)^2)).sum ≤ (full.terms.map (fun t => (g t)^2)).sum := by
    apply (sub.map _).sum_le_sum
    intro q hq
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hq
    exact sq_nonneg (g t)
  let e : MomentProductEncoding d := ⟨full,terms,
    (fun x => bounded (fun t => t.exact x)),
    (fun x y => bounded (fun t => t.exact x-t.exact y))⟩
  e.angular

def RowFieldBlock.compile? (b : RowFieldBlock) (d : MomentFieldDomain) :
    Option (AngularMomentBlock d) := do
  let _ ← decodeFloat b.scale
  if let .slice := b.kind then
    let lead :: tail := b.fields | none
    return rowProductSlice d b.scale (← rowFieldIndex? d lead)
      (← (← rowFieldRefs? tail).mapM (·.index? d))
  else
    let fields ← b.fields.mapM (rowFieldIndex? d)
    match b.kind with
    | .product => some (MomentProductBlock.angular ⟨b.scale,fields⟩)
    | .productTrace trace offset =>
      let i :: product := fields | none
      makeAngularTraceBlock? (MomentProductBlock.encoding ⟨b.scale,product⟩) i trace offset
    | .compact off =>
      let i :: leading := fields.reverse | none
      return (← makeCompactGramEncoding? d i b.scale off leading.reverse).angular
    | .compactTrace off trace offset =>
      let i :: leading := fields.reverse | none
      let encoding ← makeCompactGramEncoding? d i b.scale off leading.reverse
      makeAngularTraceBlock? encoding i trace offset leading.reverse
    | .diagonal =>
      let [i] := fields | none
      return (momentDiagonalGramEncoding d i b.scale).angular
    | .slice => none

def rowPolynomial? (d : MomentFieldDomain) (terms : List (MomentTerm RowFieldRef)) :
    Option (MomentCoordinate (MomentFieldIndex d)) := do
  return .sum (← terms.mapM fun t => do
    let _ ← decodeFloat t.scale
    return ⟨t.scale, ← t.factors.mapM (·.index? d)⟩)

def RowScatter.selectedAt (s : RowScatter) (k : Nat) : Bool :=
  s.selected.isEmpty || s.selected[k]?.getD false

def RowScatter.compile? (s : RowScatter) (d : MomentFieldDomain)
    (channels : Bool) (compact : Option RowCompactChannels) (logical : Bool) :
    Option (CertifiedMomentBlock d) := do
  let fields ← (s.fields.mapM (rowFieldIndex? d)).map List.toArray
  let n := fields.size
  let first ← fields[0]?
  let p := (d.fields[first.val]'first.isLt).width
  let m := s.modes
  let l := s.factors
  let q := s.coefficients
  let field (i : Fin n) := fields[i.val]'i.isLt
  if hp : ∀ i : Fin n, (d.fields[(field i).val]'(field i).isLt).width = p then
    if channels then do
      if m == 0 || l == 0 || s.scales.size != m*m*n*n || q.size != 1+l*(1+m*n) then none else
      let w (i : Fin l) := q[1+i.val*(1+m*n)]?.getD 0
      let u (k : Fin m) (i : Fin l) (j : Fin n) :=
        q[2+i.val*(1+m*n)+k.val*n+j.val]?.getD 0
      -- Logical views check the unpruned polynomial meaning.
      let partition := if logical then
        (s.scales.toList.map (fun f => |(decodeFloat f).getD 0|)).sum else q[0]?.getD 0
      certifyChannelGram? d field hp
        (fun (k : Fin (m*m)) i j => momentRowCoordinate ⟨s.scales⟩ ((k.val*n+i.val)*n+j.val))
        w u partition (fun k => s.selectedAt k.val) compact.isSome
        (compact.map (·.off) |>.getD 1)
        (fun k => compact.any (fun c => c.cut[k.val]?.getD false))
    else do
      let paired := q.size == 1+m*l*(1+n)
      let stride := if paired then 1+n else 1+2*n
      if s.scales.size != m*n*n || q.size != 1+m*l*stride then none else
      let w (k : Fin m) (i : Fin l) := q[1+(k.val*l+i.val)*stride]?.getD 0
      let u (k : Fin m) (i : Fin l) (j : Fin n) :=
        q[2+(k.val*l+i.val)*stride+j.val]?.getD 0
      let v (k : Fin m) (i : Fin l) (j : Fin n) :=
        if paired then u k i j else q[2+(k.val*l+i.val)*stride+n+j.val]?.getD 0
      certifyScatterModes? d field hp
        (fun (k : Fin m) i j => momentRowCoordinate ⟨s.scales⟩ ((k.val*n+i.val)*n+j.val))
        w u (q[0]?.getD 0) (fun k => s.selectedAt k.val) v
  else none

def RowMomentRequest.compile? (d : MomentFieldDomain) (request : RowMomentRequest)
    (logical : Bool := false) : Option (List (CertifiedMomentBlock d)) := do
  match request with
  | .fields bs => return certifyJointAngularMomentProducts d (← bs.mapM (·.compile? d))
  | .polynomials ps => ps.mapM fun p => do certifyPolynomialCoordinate? d (← rowPolynomial? d p)
  | .aligned gs => gs.mapM fun g => do
    let products ← g.products.mapM fun (scale,ids) => do
      let _ ← decodeFloat scale
      return (⟨scale, ← ids.mapM (rowFieldIndex? d)⟩ : MomentProductBlock d)
    certifyAlignedProductSum? d g.width products
  | .scatter s => return [← s.compile? d false none logical]
  | .channels s compact => return [← s.compile? d true compact logical]

def rowGramOffScale : Float := Float.ofBits 0x3ff6a09e667f3bcc

abbrev RowRequestKey := List (List Int)

private def floatKey (x : Float) : Int := x.toBits.toNat

private def natKeys (xs : List Nat) : List Int := xs.map Int.ofNat

def RowFieldBlock.parameters (b : RowFieldBlock) : Nat × Float × Float × Float :=
  match b.kind with
  | .product => (0,0,0,0)
  | .compact off => (1,off,0,0)
  | .compactTrace off trace offset => (2,off,trace,offset)
  | .productTrace trace offset => (3,0,trace,offset)
  | .diagonal => (4,0,0,0)
  | .slice => (5,0,0,0)

def RowMomentRequest.key (request : RowMomentRequest) : RowRequestKey :=
  match request with
  | .fields bs => let ps := bs.map RowFieldBlock.parameters
    [[0], bs.map (floatKey ∘ RowFieldBlock.scale), natKeys (bs.map (·.fields.length)),
      natKeys (bs.flatMap (·.fields)), natKeys (ps.map (·.1)), ps.map (floatKey ∘ (·.2.1)),
      ps.map (floatKey ∘ (·.2.2.1)), ps.map (floatKey ∘ (·.2.2.2))]
  | .polynomials ps => let ts := ps.flatten
    [[1], natKeys (ps.map List.length), ts.map (floatKey ∘ (·.scale)),
      natKeys (ts.map (·.factors.length)), natKeys (ts.flatMap (·.factors.flatMap fun (i,j) => [i,j]))]
  | .aligned gs => let ps := gs.flatMap (·.products)
    [[2], natKeys (gs.map (·.products.length)), natKeys (gs.map (·.width)),
      ps.map (floatKey ∘ Prod.fst), natKeys (ps.map (·.2.length)), natKeys (ps.flatMap Prod.snd)]
  | .scatter s | .channels s _ =>
    let (kind, tail) : Int × RowRequestKey := match request with
      | .channels _ none => (8, [])
      | .channels _ (some c) => (9, [[floatKey c.off], natKeys (c.cut.toList.map Bool.toNat)])
      | _ => (3, [])
    [[kind], natKeys (s.modes :: s.factors :: s.selected.toList.map Bool.toNat),
      natKeys s.fields, s.scales.toList.map floatKey, s.coefficients.toList.map Rat.num,
      natKeys (s.coefficients.toList.map Rat.den)] ++ tail

def rowMonomialKey {d : MomentFieldDomain} (xs : Multiset (MomentFieldIndex d)) : List Nat :=
  (xs.map (fun i => Nat.pair i.1.val i.2.val)).sort

abbrev RowMonomialIndex := Std.HashMap (List Nat) (Nat × Rat)

def rowMonomial? {d : MomentFieldDomain} (term : MomentCoordinate (MomentFieldIndex d)) :
    Option (List Nat × Rat) := do
  let [(q,xs)] := term.aliasTerms 1 | none
  if q == 0 then none else some (rowMonomialKey xs,q)

def RowMonomialIndex.insertTerm {d : MomentFieldDomain} (index : RowMonomialIndex) (i : Nat)
    (term : MomentCoordinate (MomentFieldIndex d)) : RowMonomialIndex :=
  match rowMonomial? term with
  | some (key,q) =>
    -- Equal magnitudes retain the earlier actual coordinate.
    if index[key]?.all (fun (_,previous) => |q| > |previous|) then index.insert key (i,q) else index
  | none => index

def rowMonomialIndex {d : MomentFieldDomain} (terms : Array (MomentCoordinate (MomentFieldIndex d))) :
    RowMonomialIndex := Id.run do
  let mut result : RowMonomialIndex := {}
  for i in [:terms.size] do
    if let some term := terms[i]? then
      result := result.insertTerm i term
  return result

def RowMonomialIndex.propose? {d : MomentFieldDomain} (index : RowMonomialIndex)
    (term : MomentCoordinate (MomentFieldIndex d)) : Option (Nat × Rat) := do
  let (key,q) ← rowMonomial? term
  let (i,s) ← index[key]?
  return (i,q/s)

private def fieldKey (b : RowFieldBlock) : RowRequestKey :=
  (RowMomentRequest.fields [b]).key

private def RowFieldBlock.isCompact (b : RowFieldBlock) : Bool :=
  match b.kind with | .compact _ => true | _ => false

private def RowFieldBlock.isDiagonal (b : RowFieldBlock) : Bool :=
  match b.kind with | .diagonal => true | _ => false

private def productRequest (bs : List RowFieldBlock) : Bool :=
  !bs.isEmpty && bs.all (fun b => match b.kind with
    | .product => b.scale.isFinite && b.scale != 0
    | _ => false)

private def simpleGram : List RowFieldBlock → Bool
  | [b] => b.fields.length == 1 && (b.isCompact || b.isDiagonal)
  | _ => false

private def gramKey (b : RowFieldBlock) : List Nat := b.scale.toBits.toNat :: b.fields

/-- Round the Euclidean allocation to binary64 using the exact squared norm.
    A nonfinite rounded allocation leaves the original products separate. -/
private def rowFusedScale? (scales : List Float) : Option Float := do
  let squares ← scales.mapM (fun f => (decodeFloat f).map (· ^ 2))
  let q := squares.sum
  let overflow : Rat := (2 : Rat)^1024-2^970
  if q ≥ overflow^2 || q == 0 then none else
  let mut lo := 0
  let mut hi := 0x7fefffffffffffff
  let value (bits : Nat) := (decodeFloat (Float.ofBits bits.toUInt64)).getD 0
  for _ in [:63] do
    if hi-lo ≤ 1 then break
    let mid := (lo+hi)/2
    if (value mid)^2 ≤ q then lo := mid else hi := mid
  let middle := (value lo + value hi)/2
  let bits := if q > middle^2 || (q == middle^2 && hi % 2 == 0) then hi else lo
  if bits == 0 then none else some (Float.ofBits bits.toUInt64)

structure RowViewSpan where
  start : Nat
  stop : Nat
  ratio : Rat
  deriving Inhabited

private def checkedSpans? {d : MomentFieldDomain}
    (physical : Array (MomentCoordinate (MomentFieldIndex d)))
    (logical : List (MomentCoordinate (MomentFieldIndex d))) (positions : List (Nat × Rat)) :
    Option (Array RowViewSpan) := do
  if logical.length != positions.length then none else
  let mut spans : Array RowViewSpan := #[]
  for (term,(i,q)) in logical.zip positions do
    let checked ← certifyMomentAlias? physical term i q
    if let some last := spans.back? then
      if last.stop == checked.index.val && last.ratio == checked.ratio then
        spans := spans.set! (spans.size-1) { last with stop := checked.index.val+1 }
        continue
    spans := spans.push ⟨checked.index.val,checked.index.val+1,checked.ratio⟩
  return spans

private structure FieldAddress where
  offset : Nat
  scale : Float
  inLiteral : Bool := false
  deriving Inhabited

private def FieldAddress.start (a : FieldAddress) (prefixWidth : Nat) : Nat :=
  a.offset + (if a.inLiteral then prefixWidth else 0)

private structure RowFields (d : MomentFieldDomain) where
  leading : List (AngularMomentBlock d)
  literals : Array (List (CertifiedMomentBlock d))
  addresses : Std.HashMap RowRequestKey FieldAddress
  compact : Std.HashMap (List Nat) FieldAddress
  literalStarts : Std.HashMap RowRequestKey (Nat × Nat)
  productAddresses : Std.HashMap (Nat × Nat) FieldAddress
  prefixWidth : Nat
  literalWidth : Nat

private def planRowFields? (d : MomentFieldDomain)
    (requests : Array (RowRequestKey × RowMomentRequest)) : Option (RowFields d) := do
  let mut anchors : Std.HashMap RowRequestKey FieldAddress := {}
  let mut compact : Std.HashMap (List Nat) FieldAddress := {}
  let mut literals := #[]
  let mut literalStarts : Std.HashMap RowRequestKey (Nat × Nat) := {}
  let mut literalWidth := 0
  let mut productOrder : Array (List Nat) := #[]
  let mut products : Std.HashMap (List Nat) (Array (Nat × Nat × RowFieldBlock)) := {}
  let mut grams := #[]
  for i in [:requests.size] do
    let (key,.fields bs) ← requests[i]? | continue
    if productRequest bs then
      for (b,j) in bs.zipIdx do
        if !products.contains b.fields then productOrder := productOrder.push b.fields
        products := products.alter b.fields (fun prev => some ((prev.getD #[]).push (i,j,b)))
    else if simpleGram bs then
      grams := grams.push bs.head!
    else
      let angular ← bs.mapM (·.compile? d)
      let start := literalWidth
      let mut blockOffset := start
      for (b,a) in bs.zip angular do
        let addr : FieldAddress := ⟨blockOffset,b.scale,true⟩
        anchors := anchors.insertIfNew (fieldKey b) addr
        if b.isCompact && b.fields.length == 1 then
          compact := compact.insertIfNew (gramKey b) addr
        blockOffset := blockOffset+a.block.terms.length
      let blocks := certifyJointAngularMomentProducts d angular
      literalWidth := start + (blocks.map (·.terms.length)).sum
      if blockOffset != literalWidth then none else
      literalStarts := literalStarts.insert key (start,literals.size)
      literals := literals.push blocks
  let mut leading : Array (AngularMomentBlock d) := #[]
  let mut prefixWidth := 0
  let mut productAddresses : Std.HashMap (Nat × Nat) FieldAddress := {}
  for fields in productOrder do
    let candidates ← products[fields]?
    let mut pending := #[]
    for (i,j,b) in candidates do
      -- Preserve the norm allocation of distinct explicit product requests.
      if let some addr := if candidates.size == 1 then anchors[fieldKey b]? else none then
        productAddresses := productAddresses.insert (i,j) addr
      else pending := pending.push (i,j,b)
    let fused ← if pending.size > 1 then pure (rowFusedScale? (pending.toList.map (·.2.2.scale)))
      else pure none
    if let some scale := fused then
      let a ← (⟨scale,fields,.product⟩ : RowFieldBlock).compile? d
      for (i,j,_) in pending do
        productAddresses := productAddresses.insert (i,j) ⟨prefixWidth,scale,false⟩
      leading := leading.push a
      prefixWidth := prefixWidth+a.block.terms.length
    else
      for (i,j,b) in pending do
        let a ← b.compile? d
        productAddresses := productAddresses.insert (i,j) ⟨prefixWidth,b.scale,false⟩
        leading := leading.push a
        prefixWidth := prefixWidth+a.block.terms.length
  -- Compact candidates must be known before considering diagonal requests.
  let mut addresses := anchors
  for b in grams do
    if b.isCompact && !addresses.contains (fieldKey b) then
      let a ← b.compile? d
      let addr : FieldAddress := ⟨prefixWidth,b.scale,false⟩
      addresses := addresses.insert (fieldKey b) addr
      compact := compact.insertIfNew (gramKey b) addr
      leading := leading.push a
      prefixWidth := prefixWidth+a.block.terms.length
  for b in grams do
    if b.isDiagonal && !addresses.contains (fieldKey b) && !compact.contains (gramKey b) then
      let a ← b.compile? d
      addresses := addresses.insert (fieldKey b) ⟨prefixWidth,b.scale,false⟩
      leading := leading.push a
      prefixWidth := prefixWidth+a.block.terms.length
  return ⟨leading.toList,literals,addresses,compact,literalStarts,productAddresses,prefixWidth,literalWidth⟩

private def spanPositions (start width : Nat) (ratio : Rat := 1) : List (Nat × Rat) :=
  (List.range width).map (fun i => (start+i,ratio))

private def RowFields.view? {d : MomentFieldDomain} (p : RowFields d)
    (physical : Array (MomentCoordinate (MomentFieldIndex d))) (key : RowRequestKey)
    (i : Nat) (bs : List RowFieldBlock) : Option (Array RowViewSpan) := do
  if let some (start,literalIndex) := p.literalStarts[key]? then
    let start := p.prefixWidth+start
    let terms := (← p.literals[literalIndex]?).flatMap CertifiedMomentBlock.terms
    checkedSpans? physical terms (spanPositions start terms.length)
  else
    let ps ← bs.zipIdx.mapM fun (b,j) => do
      let addr := if productRequest bs then p.productAddresses[(i,j)]? else p.addresses[fieldKey b]?
      if let some a := addr then
        let start := a.start p.prefixWidth
        let block ← b.compile? d
        let ratio ← if b.scale.toBits == a.scale.toBits then some 1 else do
          pure ((← decodeFloat b.scale)/(← decodeFloat a.scale))
        return (block.block.terms, spanPositions start block.block.terms.length ratio)
      else
        let a ← p.compact[gramKey b]?
        let block ← b.compile? d
        let width := block.block.terms.length
        let start := a.start p.prefixWidth
        let positions := (List.range width).map fun j => (start+j*width-j*(j-1)/2, (1 : Rat))
        return (block.block.terms, positions)
    checkedSpans? physical (ps.flatMap Prod.fst) (ps.flatMap Prod.snd)

private def channelKey (s : RowScatter) : RowRequestKey :=
  (RowMomentRequest.channels { s with selected := #[] } none).key

private def RowScatter.pairs (s : RowScatter) : List (Nat × Nat) :=
  ((List.range (s.modes*s.modes)).filter s.selectedAt).map fun k => (k/s.modes,k%s.modes)

private def channelCut (m : Nat) (pairs : List (Nat × Nat)) : Array Bool := Id.run do
  let mut neighbors : Array (List Nat) := Array.replicate m []
  for (i,j) in pairs do
    neighbors := neighbors.modify i (j :: ·)
    neighbors := neighbors.modify j (i :: ·)
  let mut sides : Array (Option Bool) := Array.replicate m none
  for i in [:m] do
    if sides[i]!.isSome then continue
    sides := sides.set! i (some false)
    let mut pending := #[i]
    while !pending.isEmpty do
      let j := pending.back!
      pending := pending.pop
      let side := sides[j]!.getD false
      for k in neighbors[j]! do
        match sides[k]! with
        | some other => if side == other then return #[]
        | none =>
          sides := sides.set! k (some !side)
          pending := pending.push k
  return sides.map (·.getD false)

private structure RowChannelPlan (d : MomentFieldDomain) where
  physical : CertifiedMomentBlock d
  positions : Std.HashMap (Nat × Nat) Nat
  side : Nat

private def planChannels? (d : MomentFieldDomain) (s : RowScatter)
    (pairs : Std.HashSet (Nat × Nat)) : Option (RowChannelPlan d) := do
  let m := s.modes
  let n := s.fields.length
  let l := s.factors
  if s.scales.size != m*m*n*n || s.coefficients.size != 1+l*(1+m*n) then none else
  let activeSet := pairs.toList.foldl (fun acc (a,b) => (acc.insert a).insert b) ({} : Std.HashSet Nat)
  let active := ((List.range m).filter activeSet.contains).toArray
  let indices := if active.isEmpty then (List.range m).toArray else active
  let mut mask := #[]
  let mut scales := #[]
  for i in indices do
    for j in indices do
      mask := mask.push (pairs.contains (i,j))
      let start := (i*m+j)*n*n
      scales := scales ++ s.scales.extract start (start+n*n)
  let mut coefficients := #[← s.coefficients[0]?]
  for t in [:l] do
    let start := 1+t*(1+m*n)
    coefficients := coefficients.push (← s.coefficients[start]?)
    for i in indices do
      coefficients := coefficients ++ s.coefficients.extract (start+1+i*n) (start+1+(i+1)*n)
  let pruned := { s with
    modes := indices.size
    scales := scales
    coefficients := coefficients
    selected := mask }
  let b ← pruned.compile? d true (some ⟨rowGramOffScale,channelCut pruned.modes pruned.pairs⟩) false
  let field ← s.fields.head?
  let width := (← d.fields[field]?).width
  let size := pruned.modes*width
  let mut positions : Std.HashMap (Nat × Nat) Nat := {}
  let mut offset := 0
  for i in [:size] do
    for j in [i:size] do
      if pruned.selectedAt (i/width*pruned.modes+j/width) then
        let key := (indices[i/width]!*width+i%width,indices[j/width]!*width+j%width)
        positions := positions.insert key offset
        offset := offset+1
  if offset != b.terms.length then none else some ⟨b,positions,width⟩

private def RowChannelPlan.view? {d : MomentFieldDomain} (plan : RowChannelPlan d)
    (s : RowScatter) (physical : Array (MomentCoordinate (MomentFieldIndex d))) (start : Nat) :
    Option (Array RowViewSpan) := do
  let logical ← s.compile? d true none true
  let off ← decodeFloat rowGramOffScale
  let p := plan.side
  let positions ← s.pairs.flatMapM fun (a,b) =>
    (List.range p).flatMapM fun i => (List.range p).mapM fun j => do
      let x := a*p+i
      let y := b*p+j
      let index ← plan.positions[(min x y,max x y)]?
      return (start+index, if x == y then 1 else 1/off)
  checkedSpans? physical logical.terms positions

inductive RowMomentView where
  | spans (spans : Array RowViewSpan)
  | sparse (rows : Array (List (Nat × Rat)))

structure RowMomentPlan (d : MomentFieldDomain) where
  blocks : List (CertifiedMomentBlock d)
  terms : Array (MomentCoordinate (MomentFieldIndex d))
  occurrences : List Nat
  views : Array RowMomentView
  basis : Std.HashMap (List Nat) (List (Nat × Rat)) := {}

/-- Choose physical blocks using only the public requests. Retain native
    certificates for all structured encodings and check every reconstructed
    coordinate against its original request. -/
def planRowMoments? (d : MomentFieldDomain) (requests : List RowMomentRequest)
    (includeViews : Bool := true) : Option (RowMomentPlan d) := do
  let keys := requests.map RowMomentRequest.key
  let mut unique : Std.HashMap RowRequestKey RowMomentRequest := {}
  for (key,request) in keys.zip requests do
    unique := unique.insertIfNew key request
  let ordered := (unique.toList.mergeSort (fun a b => compare a.1 b.1 != .gt)).toArray
  let fields ← planRowFields? d ordered
  let mut blocks := (certifyJointAngularMomentProducts d fields.leading).toArray
  if (blocks.toList.map (·.terms.length)).sum != fields.prefixWidth then none else
  for bs in fields.literals do
    blocks := blocks ++ bs.toArray
  let mut width := fields.prefixWidth+fields.literalWidth
  let mut literalRanges : Std.HashMap RowRequestKey (Nat × List (CertifiedMomentBlock d)) := {}
  let mut channelPairs : Std.HashMap RowRequestKey (Std.HashSet (Nat × Nat)) := {}
  let mut channelRequests : Std.HashMap RowRequestKey RowMomentRequest := {}
  let mut structured := #[]
  for (_,request) in ordered do
    match request with
    | .fields _ | .polynomials _ => pure ()
    | .channels s none =>
      let key := channelKey s
      channelRequests := channelRequests.insertIfNew key (.channels { s with selected := #[] } none)
      channelPairs := channelPairs.alter key (fun old =>
        some (s.pairs.foldl (fun acc (a,b) => acc.insert (min a b,max a b)) (old.getD {})))
    | _ => structured := structured.push (request.key,request)
  let mut channels : Std.HashMap RowRequestKey (Nat × RowChannelPlan d) := {}
  let physicalRequests := (structured.toList ++ channelRequests.toList).mergeSort
    (fun a b => compare a.1 b.1 != .gt)
  for (key,request) in physicalRequests do
    match request with
    | .channels s none =>
      let c ← planChannels? d s (← channelPairs[key]?)
      channels := channels.insert key (width,c)
      blocks := blocks.push c.physical
      width := width+c.physical.terms.length
    | _ =>
      let bs ← request.compile? d
      let count := (bs.map (·.terms.length)).sum
      literalRanges := literalRanges.insert key (width,bs)
      blocks := blocks ++ bs.toArray
      width := width+count
  let mut physical := (blocks.toList.flatMap CertifiedMomentBlock.terms).toArray
  let mut polynomialViews : Std.HashMap RowRequestKey (Array RowViewSpan) := {}
  if ordered.any (fun (_,r) => match r with | .polynomials _ => true | _ => false) then
    let mut index := rowMonomialIndex physical
    let mut monomials : Std.HashMap (List Nat) (MomentTerm RowFieldRef) := {}
    let mut logical := #[]
    for (key,request) in ordered do
      if let .polynomials ps := request then
        let terms ← ps.mapM (rowPolynomial? d)
        for (p,term) in ps.zip terms do
          if let [t] := p then
            if let some (factors,q) := rowMonomial? term then
              if !index.contains factors &&
                  monomials[factors]?.all (fun old => |q| > |(decodeFloat old.scale).getD 0|) then
                let refs := t.factors.mergeSort (fun (a,i) (b,j) => a < b || (a == b && i ≤ j))
                monomials := monomials.insert factors { t with factors := refs }
        logical := logical.push (key,terms)
    -- Order missing monomials by identity, so an alias of one of them
    -- cannot change the physical layout by changing its request group.
    for (_,t) in monomials.toList.mergeSort (fun a b => compare a.1 b.1 != .gt) do
      let term ← rowPolynomial? d [t]
      let block ← certifyPolynomialCoordinate? d term
      index := index.insertTerm physical.size term
      physical := physical ++ block.terms.toArray
      blocks := blocks.push block
    for (key,terms) in logical do
      let mut positions := #[]
      for term in terms do
        if let some proposal := index.propose? term then
          positions := positions.push proposal
        else
          let b ← certifyPolynomialCoordinate? d term
          positions := positions.push (physical.size,1)
          physical := physical ++ b.terms.toArray
          blocks := blocks.push b
      if includeViews then
        let rows ← checkedSpans? physical terms positions.toList
        polynomialViews := polynomialViews.insert key rows
  let mut views := #[]
  let mut viewIds : Std.HashMap RowRequestKey Nat := {}
  if includeViews then
    for i in [:ordered.size] do
      let (key,request) ← ordered[i]?
      let spans : Array RowViewSpan ← match request with
        | .fields bs => fields.view? physical key i bs
        | .polynomials _ => polynomialViews[key]?
        | .channels s none => do
          let (start,c) ← channels[channelKey s]?
          c.view? s physical start
        | _ => do
          let (start,bs) ← literalRanges[key]?
          let terms := bs.flatMap CertifiedMomentBlock.terms
          checkedSpans? physical terms (spanPositions start terms.length)
      viewIds := viewIds.insert key views.size
      views := views.push (.spans spans)
  let occurrences ← if includeViews then keys.mapM (fun k => viewIds[k]?) else some []
  return ⟨blocks.toList,physical,occurrences,views,{}⟩

/-- Restrict the candidate to literal unit monomials and ordinary compact
    scalar squares. In particular, an explicit precision allocation or
    a compound polynomial keeps its original interpretation. -/
def RowMomentRequest.jointUnit (d : MomentFieldDomain) (r : RowMomentRequest) : Bool :=
  let unitScalar (i : Nat) := d.fields[i]? == some ⟨1,1,false⟩
  match r with
  | .fields bs =>
    (productRequest bs || simpleGram bs) &&
      bs.all (fun b => b.scale == 1 && b.fields.length ≤ 2 && b.fields.all unitScalar)
  | .polynomials ps => ps.all fun
    | [t] => t.scale == 1 && t.factors.length ≤ 2 &&
        t.factors.all (fun (i,j) => j == 0 && unitScalar i)
    | _ => false
  | _ => false

/-- The distinct pairs of (1,z) precede the existing mass and square
    positions. The inverse uses the same formulas on the released totals,
    with parameters -a/A and -b/B. -/
private def jointDeficitRows (n off : Nat) (a b : Rat) : List (List (Nat × Rat)) := Id.run do
  let q : Rat := n
  let a' := -a/jointMassScale q a
  let b' := -b/jointContrastScale q b
  let squares := List.range n
  let mass := (off,1+q^2*a') :: squares.map (fun j => (off+1+j,-q*a'))
  let rows := squares.map fun i =>
    (off,-q*a') :: squares.map (fun j =>
      (off+1+j,a'-b'+if i == j then jointContrastScale q b' else 0))
  return mass :: rows

/-- Match the complete physical set after ordinary canonicalization and
    sharing. Every old position occurs once and is a unit monomial.
    Reuse the checked ordinary reads to restore all request occurrences. -/
def jointRowMoments? {d : MomentFieldDomain} (plan : RowMomentPlan d) (fixed : Bool) :
    Option (RowMomentPlan d) := do
  let mut keys : Std.HashSet (List Nat) := {}
  let mut fields := #[]
  for term in plan.terms do
    let [(q,fs)] := term.aliasTerms 1 | none
    let key := rowMonomialKey fs
    if q != 1 || keys.contains key then none else
    keys := keys.insert key
    if let [i] := key then
      fields := fields.push (Nat.unpair i).1
  let n := fields.size
  if n < 3 || keys.size != n*(n+3)/2+(if fixed then 0 else 1) then none else
  let ids := fields.toList.mergeSort (· ≤ ·)
  let is ← ids.mapM (fun j => RowFieldRef.index? (j,0) d)
  if hu : ∀ i ∈ is, d.fields[i.1.val]'i.1.isLt = ⟨1,1,false⟩ then
    let logical := jointLogicalTerms is !fixed
    let expected ← logical.mapM rowMonomial?
    if expected.length != keys.size || !expected.all (fun (key,_) => keys.contains key) then none else
    have hm (i) (hi : i ∈ is) : momentFieldMagnitude d i = 1 := by
      simp [momentFieldMagnitude,hu i hi]
    let count := n*(n+1)/2
    let candidate : CertifiedMomentBlock d × List (List (Nat × Rat)) ← (if fixed then do
        let (b,s) ← planJointReplacement? d is hm
        pure (b,(List.range n).map (fun i => [(count+i,1/s)]))
      else do
        let (block,a,b) ← planJointDeficit? d is hm
        pure (block,jointDeficitRows n count a b))
    let (block,tail) := candidate
    let physical := block.terms.toArray
    let proposed := (List.range count).map (fun i => [(i,(1 : Rat))]) ++ tail
    if physical.size != logical.length || logical.length != proposed.length then none else
    let mut basis : Std.HashMap (List Nat) (List (Nat × Rat)) := {}
    for ((term,(key,_)),weights) in (logical.zip expected).zip proposed do
      let weights := weights.filter (fun w => w.2 != 0)
      let weights ← match weights with
        | [(i,q)] => do
          let r ← certifyMomentAlias? physical term i q
          pure [(r.index.val,r.ratio)]
        | _ => do
          let r ← certifyMomentLinearView? physical term weights
          pure (r.weights.map (fun (j,q) => (j.val,q)))
      basis := basis.insert key weights
    let oldRows ← plan.terms.mapM fun t => do
      let (key,_) ← rowMonomial? t
      basis[key]?
    let views : Array RowMomentView ← plan.views.mapM fun
      | .spans spans => do
        let mut rows := #[]
        for span in spans do
          for i in [span.start:span.stop] do
            let row ← oldRows[i]?
            rows := rows.push (row.map (fun (j,q) => (j,span.ratio*q)))
        return .sparse rows
      | .sparse _ => none
    return ⟨[block],physical,plan.occurrences,views,basis⟩
  else none

end OpenDP
