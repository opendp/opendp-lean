module

public import TorchLean.Tensor.Rep
public import TorchLean.Tensor.Bytes

@[expose] public section

set_option warningAsError true

namespace OpenDP

/-- Discrete positions are not signed equality keys. In particular, a calendar
    index keeps its order and must not be zigzag encoded. -/
inductive MomentDiscreteKind where
  | equality
  | index
  | factor
  deriving DecidableEq

structure MomentInputSchema where
  fields : List Nat
  discrete : List MomentDiscreteKind
  factorFields : List Nat := []
  deriving DecidableEq

def MomentInputSchema.numericWidth (s : MomentInputSchema) : Nat := s.fields.sum

def MomentInputSchema.ofCodes? (fields kinds : List Nat) (factorFields : List Nat := []) : Option MomentInputSchema := do
  let discrete ← kinds.mapM (fun | 0 => some .equality | 1 => some .index | 2 => some .factor | _ => none)
  if !factorFields.isEmpty && (factorFields.eraseDups != factorFields ||
      factorFields.length != (kinds.filter (· == 2)).length ||
      !factorFields.all (fun i => fields[i]? == some 0)) then none else
  return ⟨fields,discrete,factorFields⟩

def MomentInputSchema.factorLanes (s : MomentInputSchema) : List Nat :=
  s.discrete.zipIdx.filterMap fun (k,i) => if k == .factor then some i else none

def MomentInputSchema.factorLanesFor? (s : MomentInputSchema) (fields : List Nat) : Option (List Nat) := do
  let lanes := s.factorLanes
  if fields.length != lanes.length then none else
  if s.factorFields.isEmpty then some lanes else
  fields.mapM fun i => ((s.factorFields.zip lanes).find? (·.1 == i)).map Prod.snd

def momentOffsetsValid (n : Nat) (os : Array Nat) : Bool :=
  os[0]? == some 0 && os.back? == some n &&
    (Array.range (os.size - 1)).all (fun i => os[i]! ≤ os[i+1]!)

/-- One packed float buffer and one already-decoded column per discrete role.
    Offsets segment whole units; no offsets denotes row adjacency. -/
structure MomentBatch where
  n : Nat
  schema : MomentInputSchema
  numeric : TorchLean.Tensor Float [n,schema.numericWidth]
  discrete : Array (Array Nat)
  offsets : Option (Array Nat)
  aligned : ∀ col ∈ discrete, col.size = n
  roles : discrete.size = schema.discrete.length
  segmented : ∀ os ∈ offsets, momentOffsetsValid n os = true

/-- Read one complete little-endian word. `decode?` checks all lengths first. -/
@[inline] def momentWordLE (bytes : ByteArray) (word : Nat) : UInt64 :=
  TorchLean.Bytes.uint64LE bytes (8*word)

theorem momentWordLE_roundtrip (xs : Array UInt64) {i : Nat} (h : i < xs.size) :
    momentWordLE (TorchLean.Bytes.pushWords ByteArray.empty 8 UInt64.toNat xs) i = xs[i] := by
  apply UInt64.toNat_inj.mp
  rw [momentWordLE, TorchLean.Bytes.toNat_uint64LE]
  have hw := TorchLean.Bytes.wordFromLE_pushWords ByteArray.empty 8 UInt64.toNat xs h
  have hm : xs[i].toNat < 256^8 := xs[i].toNat_lt
  simpa [Nat.mod_eq_of_lt hm] using hw

def momentEqualityKey (w : UInt64) : Nat :=
  if w < 0x8000000000000000 then 2*w.toNat else 2*(~~~w).toNat+1

theorem momentEqualityKey_injective : Function.Injective momentEqualityKey := by
  intro a b h
  unfold momentEqualityKey at h
  split at h <;> split at h
  · exact UInt64.toNat_inj.mp (by omega)
  · omega
  · omega
  · exact UInt64.not_inj.mp (UInt64.toNat_inj.mp (by omega))

def momentIndex? (w : UInt64) : Option Nat :=
  if w < 0x8000000000000000 then some w.toNat else none

def momentWords? (bytes : ByteArray) (start count : Nat)
    (decode : UInt64 → Option Nat) : Option {col : Array Nat // col.size = count} := do
  let col ← Array.ofFnM (n := count) (fun i => decode (momentWordLE bytes (start+i.val)))
  if h : col.size = count then some ⟨col,h⟩ else none

def MomentBatch.decode? (s : MomentInputSchema) (n : Nat) (numeric : FloatArray)
    (keys : ByteArray) (offsetBytes : Option ByteArray) : Option MomentBatch := do
  if keys.size != 8 * (n * s.discrete.length) then none else
  if hn : numeric.size = n * s.numericWidth then
    let cols ← s.discrete.toArray.mapIdxM fun j kind =>
      momentWords? keys (j*n) n (match kind with
        | .equality => some ∘ momentEqualityKey
        | .index => momentIndex?
        -- Unlike a time slot, an invalid position is data for the factor's
        -- declared fallback. Negative words are above every valid level.
        | .factor => some ∘ UInt64.toNat)
    let offsets ← offsetBytes.mapM fun bytes => do
      if bytes.size == 0 || bytes.size % 8 != 0 then none else
      return (← momentWords? bytes 0 (bytes.size / 8) momentIndex?).val
    if ho : ∀ os ∈ offsets, momentOffsetsValid n os = true then
      let cs := cols.map Subtype.val
      if hc : cs.size = s.discrete.length then
        return ⟨n,s,⟨numeric,by change numeric.size = _; simpa [TorchLean.Shape.size] using hn⟩,cs,offsets,
          by
            intro col h
            obtain ⟨c,_,rfl⟩ := Array.mem_map.mp h
            exact c.property,hc,ho⟩
      else none
    else none
  else none

/-- Read one checked row-major coordinate without materializing a row. -/
def MomentBatch.numericAt? (b : MomentBatch) (i j : Nat) : Option Float :=
  if i < b.n && j < b.schema.numericWidth then
    (show FloatArray from b.numeric.buffer)[i*b.schema.numericWidth+j]?
  else none

def MomentBatch.discreteAt? (b : MomentBatch) (i j : Nat) : Option Nat := do
  (← b.discrete[j]?)[i]?

end OpenDP
