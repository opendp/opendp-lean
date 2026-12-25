module

public import OpenDP.Dynamic.Interchange

@[expose] public section

set_option warningAsError true

namespace OpenDP.Dynamic

/-! # Native surface of the moment table

`odp_lean_domain_moment_table` declares the table domain and
`odp_lean_value_moment_bounds` encodes a bounds distance. Rows pack through
the batch encoder (`odp_lean_value_moment_batch`);
`odp_lean_space_moment_table_schema` gives the hosts its layout. -/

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

/-- A table domain: field widths, L2 radii and nonnegative flags (one per
    field), the row cap, whether the row count is fixed at the cap (it becomes
    the length invariant on `[]`), key roles and factor fields as in
    `odp_lean_value_moment_batch`, and further invariants. -/
@[export odp_lean_domain_moment_table]
def ffiDomainMomentTable (widths radii nonnegative : Value) (maxRows : UInt64) (fixed : UInt8)
    (roles invariants : Value) : Option PackedDomain := do
  let ws ← widths.as .natList
  let rs ← radii.as .f64Array
  let ns ← nonnegative.as .natList
  if fixed > 1 || ws.length != rs.size || ws.length != ns.length then none else
  let fields ← ((ws.zip rs.data.toList).zip ns).mapM fun ((w,r),n) => do
    let q ← decodeFloat r
    if 0 ≤ q && n ≤ 1 then
      some ({width := w, radius := q, nonnegative := n == 1} : L2FloatRowDomain)
    else none
  let (kinds,factors) ← momentBatchRoles? roles
  let fields := fields.toArray
  if factors.eraseDups != factors || !factors.all (fun i => fields[i]?.any (·.width == 1)) ||
      (!factors.isEmpty && factors.length != (kinds.filter (· == 2)).length) then none else
  let row : MomentFieldDomain := ⟨factors.foldl (fun fields i => fields.set! i ⟨0,0,false⟩) fields⟩
  let schema ← MomentInputSchema.ofCodes? (row.fields.toList.map (·.width)) kinds factors
  let extra ← (← momentReadAll? MomentWordReader.invariant (← invariants.as .natList)).mapM
    (momentInvariantDecodeKeys? schema)
  let base := MomentTableDomain.ofRows schema (momentDatasetDomain row maxRows.toNat (fixed == 1))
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

/-- The largest float at most a nonnegative rational (0 below zero). A host
    that clamps a field to this float stays inside the field's radius. -/
def momentFloatBelow (q : Rat) : Float :=
  if q ≤ 0 then 0 else
  let f := momentDecodeRat (min q momentMaxFinite)
  match decodeFloat f with
  | some r => if r ≤ q then f else Float.ofBits (f.toBits - 1)
  | none => 0

/-- The packing layout of a table space: field widths, each field's radius
    rounded down to a float, its nonnegative flag, key roles and factor fields. -/
@[export odp_lean_space_moment_table_schema]
def ffiSpaceMomentTableSchema (space : PackedSpace) : Option Value := do
  let ⟨⟨.momentTable,_⟩,d,_,_⟩ := space | none
  let roles := d.schema.discrete.map fun | .equality => 0 | .index => 1 | .factor => 2
  let radii := d.row.fields.map fun f => momentFloatBelow f.radius
  let nonnegative := d.row.fields.toList.map fun f => if f.nonnegative then 1 else 0
  return .product (.mk .natList d.schema.fields)
    (.product (.mk .f64Array ⟨radii⟩) (.product (.mk .natList nonnegative)
      (.product (.mk .natList roles) (.mk .natList d.schema.factorFields))))

/-- A moment batch as host data: field widths, the row-major numeric buffer,
    and the key columns (one word list per discrete lane). -/
@[export odp_lean_value_as_moment_batch]
def ffiAsMomentBatch (v : Value) : Option Value := do
  let b ← v.as .momentBatch
  return .product (.mk .natList b.schema.fields)
    (.product (.mk .f64Array b.numeric.buffer) (.list (b.discrete.map fun col => .mk .natList col.toList)))

/-- A bounds distance as host words, in the format `odp_lean_value_moment_bounds` reads. -/
@[export odp_lean_value_as_moment_bounds]
def ffiAsMomentBounds (v : Value) : Option Value := do
  let bs ← v.as .momentBounds
  return .mk .natList (bs.length :: bs.flatMap fun q =>
    q.lanes.length :: q.lanes ++ q.groups.elim [0] ([1,·]) ++ q.perGroup.elim [0] ([1,·]) ++
      [if q.exclusive then 1 else 0])

end OpenDP.Dynamic
