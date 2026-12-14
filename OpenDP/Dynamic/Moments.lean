module

public import OpenDP.Dynamic.Core

@[expose] public section

namespace OpenDP.Dynamic

set_option warningAsError true

/-- Public row layout. The existing packed float carrier is reused, but
    the domain has its own identity and whole-row symmetric distance. -/
@[export odp_lean_domain_moment_rows]
def ffiDomainMomentRows (widths radii : Value) (maxRows : UInt64) (fixed : UInt8) :
    Option PackedDomain := do
  if fixed > 1 then none else
  let ws ← widths.as .natList
  let rs ← radii.as .f64Array
  let qs ← rs.data.toList.mapM decodeFloat
  if ws.length != qs.length || qs.any (fun r => decide (r < 0)) then none else
  if fixed == 0 && ws.sum == 0 then none else
  let fields := (List.zipWith (fun w q => (⟨w,q⟩ : L2FloatRowDomain)) ws qs).toArray
  return ⟨.momentRows,⟨momentDatasetDomain ⟨fields⟩ maxRows.toNat (fixed == 1)⟩⟩

/-- Reconstruct the actual public layout from a native space descriptor.
    Radii originally enter as finite binary64, hence exact interchange
    through the existing radius code is sufficient. -/
@[export odp_lean_space_moment_layout]
def ffiSpaceMomentLayout (s : PackedSpace) : Option Value :=
  match s with
  | ⟨⟨.momentRows,_⟩,d,_,_⟩ =>
    let fs := d.rows.vector.elementDomain.fields
    some (.list #[
      .mk .natList (fs.toList.map (·.width)),
      .list (fs.map (fun f => .mk .radius f.radius)),
      .mk .nat d.rows.maxRows,
      .mk .bool d.rows.vector.size.isSome])
  | _ => none

private def fieldIndex? (d : MomentFieldDomain) (i : Nat) : Option (Fin d.fields.size) :=
  if h : i < d.fields.size then some ⟨i,h⟩ else none

/-- Parse public blocks, consuming all inputs exactly. Kind zero is a
    complete field product; kind one is a compact Gram of a single field.
    Two binary64 coefficients per block keep the format uniform. -/
private def momentBlocks? (d : MomentFieldDomain) :
    List Nat → List Nat → List Nat → List Float → Option (List (CertifiedMomentBlock d))
  | [], [], [], [] => some []
  | n::ns, kind::ks, ids, scale::off::ss => do
    if ids.length < n || !(decodeFloat scale).isSome then none else
    let fields ← (ids.take n).mapM (fieldIndex? d)
    let block ←
      if kind == 0 then some (MomentProductBlock.certify ⟨scale,fields⟩)
      else if kind == 1 then
        match fields with
        | [i] => makeCompactGramBlock? d i scale off
        | _ => none
      else none
    let rest ← momentBlocks? d ns ks (ids.drop n) ss
    return block :: rest
  | _, _, _, _ => none

@[export odp_lean_make_field_moments]
def ffiMakeFieldMoments (s : PackedSpace) (lengths kinds indices coefficients : Value) :
    Option Packed := do
  match s with
  | ⟨⟨.momentRows,.symmetric⟩,d,_,_⟩ => do
    let ns ← lengths.as .natList
    let ks ← kinds.as .natList
    let ids ← indices.as .natList
    let scales ← coefficients.as .f64Array
    let blocks ← momentBlocks? d.rows.vector.elementDomain ns ks ids scales.data.toList
    let t ← makeCertifiedFieldBlocks? d.rows.vector.elementDomain d.rows.maxRows blocks
      d.rows.vector.size.isSome
    let native := roundL2Stability (flattenMomentInput t)
    if native.inputDomain = d then
      some (packTransformation ⟨.momentRows,.symmetric⟩ ⟨.f64Array,.l2 .f64⟩ native)
    else none
  | _ => none

end OpenDP.Dynamic
