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

def rowGramOffScale : Float := Float.ofBits 0x3ff6a09e667f3bcc

abbrev RowRequestKey := List (List Int)

def RowFieldBlock.parameters (b : RowFieldBlock) : Nat × Float × Float × Float :=
  match b.kind with
  | .product => (0,0,0,0)
  | .compact off => (1,off,0,0)
  | .compactTrace off trace offset => (2,off,trace,offset)
  | .productTrace trace offset => (3,0,trace,offset)
  | .diagonal => (4,0,0,0)
  | .slice => (5,0,0,0)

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

structure RowViewSpan where
  start : Nat
  stop : Nat
  ratio : Rat
  deriving Inhabited

inductive RowMomentView where
  | spans (spans : Array RowViewSpan)
  | sparse (rows : Array (List (Nat × Rat)))

structure RowMomentPlan (d : MomentFieldDomain) where
  blocks : List (CertifiedMomentBlock d)
  terms : Array (MomentCoordinate (MomentFieldIndex d))
  occurrences : List Nat
  views : Array RowMomentView
  basis : Std.HashMap (List Nat) (List (Nat × Rat)) := {}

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
