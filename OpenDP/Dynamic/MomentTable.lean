module

public import OpenDP.Dynamic.Interchange

@[expose] public section

set_option warningAsError true

namespace OpenDP.Dynamic

/-! # Native surface of the moment table

`odp_lean_domain_moment_table` declares the table domain and
`odp_lean_value_moment_bounds` encodes a bounds distance. Rows pack through
the existing unsegmented batch encoder (`odp_lean_value_moment_batch` with no
offsets); `odp_lean_space_moment_table_schema` gives the hosts its layout. -/

abbrev MomentWordReader := StateT (List Nat) Option

def MomentWordReader.word : MomentWordReader Nat := do
  let w :: ws ← get | failure
  set ws
  return w

def MomentWordReader.words (n : Nat) : MomentWordReader (List Nat) :=
  (List.range n).mapM fun _ => word

/-- `0` is absent; `1` is followed by the value. -/
def MomentWordReader.optional {α : Type} (r : MomentWordReader α) : MomentWordReader (Option α) := do
  match ← word with
  | 0 => return none
  | 1 => return some (← r)
  | _ => failure

/-- A count, then that many items. Every word must be read. -/
def momentReadAll? {α : Type} (item : MomentWordReader α) (ws : List Nat) : Option (List α) :=
  match (do
    let c ← MomentWordReader.word
    (List.range c).mapM fun _ => item).run ws with
  | some (xs, []) => some xs
  | _ => none

/-- One invariant: lane count `k`, the lanes, an optional key range of `k`
    words, an optional length table (a group count, then `k` key words and a
    length per group), and an optional maximum group length. Key words are
    64-bit two's complement. -/
def MomentWordReader.invariant : MomentWordReader MomentInvariant := do
  let k ← word
  let lanes ← words k
  let keyRange ← optional (words k)
  let lengths ← optional do
    let g ← word
    (List.range g).mapM fun _ => return (← words k, ← word)
  let maxLength ← optional word
  return {lanes, keyRange, lengths, maxLength}

/-- One bound: lane count `k`, the lanes, optional `num_groups` (L0),
    optional `per_group` (L∞), and the exclusive flag (`0` or `1`). -/
def MomentWordReader.bound : MomentWordReader MomentBound := do
  let k ← word
  let lanes ← words k
  let groups ← optional word
  let perGroup ← optional word
  let exclusive ← match ← word with
    | 0 => pure false
    | 1 => pure true
    | _ => failure
  return {lanes, groups, perGroup, exclusive}

/-- Decode one key word exactly as `MomentBatch.decode?` decodes a key column
    of that role, so declared keys and packed keys agree. -/
def momentKeyWord? (kind : MomentDiscreteKind) (w : Nat) : Option Nat :=
  if w ≥ 2^64 then none else
  match kind with
  | .equality => some (momentEqualityKey w.toUInt64)
  | .index => momentIndex? w.toUInt64
  | .factor => some w

def momentInvariantDecodeKeys? (s : MomentInputSchema) (v : MomentInvariant) : Option MomentInvariant := do
  let kinds ← v.lanes.mapM fun l => s.discrete[l]?
  let lengths ← v.lengths.mapM fun t => t.mapM fun (ks,len) => do
    if ks.length != kinds.length then none else
    return (← (ks.zip kinds).mapM fun (w,k) => momentKeyWord? k w, len)
  return {v with lengths}

/-- A table over the fields of a row domain: its `maxRows` is the row cap and
    its fixed size, if any, becomes the length invariant on `[]`. Further
    invariants follow; roles and factor fields are as in
    `odp_lean_domain_moment_batch`. -/
@[export odp_lean_domain_moment_table]
def ffiDomainMomentTable (domain : PackedDomain) (roles invariants : Value) : Option PackedDomain := do
  let ⟨.momentRows,d⟩ := domain | none
  let (kinds,factors) ← momentBatchRoles? roles
  let fields := d.vector.elementDomain.fields
  if factors.eraseDups != factors || !factors.all (fun i => fields[i]?.any (·.width == 1)) ||
      (!factors.isEmpty && factors.length != (kinds.filter (· == 2)).length) then none else
  let row : MomentFieldDomain := ⟨factors.foldl (fun fields i => fields.set! i ⟨0,0,false⟩) fields⟩
  let schema ← MomentInputSchema.ofCodes? (row.fields.toList.map (·.width)) kinds factors
  let extra ← (← momentReadAll? MomentWordReader.invariant (← invariants.as .natList)).mapM
    (momentInvariantDecodeKeys? schema)
  let base := MomentTableDomain.ofRows schema ⟨⟨row, d.vector.size⟩, d.maxRows⟩
  let t ← ({base with invariants := base.invariants ++ extra} : MomentTableDomain).check?
  return ⟨.momentTable,t⟩

/-- A bounds distance for a table space: a count, then the bounds. Every
    grouping must name key columns of the table, so a misspelled column is an
    error rather than a column that reads as constant. -/
@[export odp_lean_value_moment_bounds]
def ffiValueMomentBounds (space : PackedSpace) (words : Value) : Option Value := do
  let ⟨⟨.momentTable,.momentBounds⟩,d,_,_⟩ := space | none
  let bs ← momentReadAll? MomentWordReader.bound (← words.as .natList)
  if !bs.all (fun q => q.lanes.all (· < d.schema.discrete.length)) then none else
  return .mk .momentBounds bs

/-- The packing layout of a table space, in the shape of
    `odp_lean_space_moment_batch_schema` (a table is never segmented). -/
@[export odp_lean_space_moment_table_schema]
def ffiSpaceMomentTableSchema (space : PackedSpace) : Option Value := do
  let ⟨⟨.momentTable,_⟩,d,_,_⟩ := space | none
  let roles := d.schema.discrete.map fun | .equality => 0 | .index => 1 | .factor => 2
  return .product (.mk .bool false)
    (.product (.mk .natList d.schema.fields) (.product (.mk .natList roles) (.mk .natList d.schema.factorFields)))

/-- The table as row data, mapping a bound set to its total row change.
    An oracle bridge to the old row stack, deleted with `MomentBatchDomain.rows`. -/
@[export odp_lean_make_moment_table_rows]
def ffiMakeMomentTableRows (s : PackedSpace) : Option Packed := do
  let ⟨⟨.momentTable,.momentBounds⟩,d,_,_⟩ := s | none
  let t := d.toRows
  some (packTransformation ⟨.momentTable,.momentBounds⟩ ⟨.momentBatch,.symmetric⟩ t)

end OpenDP.Dynamic
