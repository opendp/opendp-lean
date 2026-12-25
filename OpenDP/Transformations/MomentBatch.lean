module

public import OpenDP.Transformations.MomentFloat
public import TorchLean.Tensor.Contract
public import TorchLean.Tensor.Reduce.Order
public import Mathlib.Data.Nat.Sqrt
import all Init.Data.FloatArray.Basic
public import Init.Data.List.Scan.Lemmas
public import Init.Data.Array.Lemmas
public import TorchLean.Tensor.Rep
public import TorchLean.Tensor.Bytes

@[expose] public section

/-!
# Moment rows: field domains and the input batch

The row domain of bounded float fields, the input schema and batch decoding, and the row
maps (clipping, factor expansion, derived fields) applied to each row.
-/

/-! ## Bounded float fields -/

namespace OpenDP

set_option warningAsError true

open FloatLib.Floats.Formats.BinaryInterchange
open scoped BigOperators

/-- A row has public width and an exact L2 bound. The enclosing vector
    domain supplies the public row count and multiset adjacency. -/
structure L2FloatRowDomain where
  width : Nat
  radius : Rat
  nonnegative : Bool := false
  deriving DecidableEq

def momentRowCoordinate (xs : FloatArray) (i : Nat) : Float :=
  (xs.get? i).getD 0

def momentRowRat (xs : FloatArray) (i : Nat) : Rat :=
  (decodeFloat (momentRowCoordinate xs i)).getD 0

def L2FloatRowDomain.memberIndexed (d : L2FloatRowDomain) (width : Nat)
    (read : Nat → Float) : Prop :=
  let q := fun i => decodeFloat (read i)
  width = d.width ∧ 0 ≤ d.radius ∧
    (∀ i : Fin d.width, (q i.val).isSome = true) ∧
    (List.ofFn (fun i : Fin d.width => ((q i.val).getD 0)^2)).sum ≤ d.radius^2 ∧
    (d.nonnegative = true → ∀ i : Fin d.width, 0 ≤ (q i.val).getD 0)

@[reducible]
instance : Domain L2FloatRowDomain where
  Carrier := FloatArray
  member d xs :=
    xs.size = d.width ∧ 0 ≤ d.radius ∧
    (∀ i : Fin d.width, (decodeFloat (momentRowCoordinate xs i.val)).isSome = true) ∧
    (List.ofFn (fun i : Fin d.width => (momentRowRat xs i.val)^2)).sum ≤ d.radius^2 ∧
    (d.nonnegative = true → ∀ i : Fin d.width, 0 ≤ momentRowRat xs i.val)

def L2FloatRowDomain.memberIndexedDecidable (d : L2FloatRowDomain) (width : Nat)
    (read : Nat → Float) : Decidable (d.memberIndexed width read) := by
  unfold memberIndexed
  infer_instance

def L2FloatRowDomain.memberDecidable (d : L2FloatRowDomain) (xs : FloatArray) :
    Decidable (Domain.member d xs) :=
  d.memberIndexedDecidable xs.size (momentRowCoordinate xs)

theorem momentRow_decode (domain : L2FloatRowDomain) (xs : FloatArray)
    (hx : Domain.member domain xs) (i : Fin domain.width) :
    decodeFloat (momentRowCoordinate xs i.val) = some (momentRowRat xs i.val) ∧
      |momentRowRat xs i.val| ≤ domain.radius := by
  have hf := hx.2.2.1 i
  have hdec : decodeFloat (momentRowCoordinate xs i.val) =
      some (momentRowRat xs i.val) := by
    unfold momentRowRat
    cases h : decodeFloat (momentRowCoordinate xs i.val) <;> simp_all
  refine ⟨hdec,?_⟩
  have hs := hx.2.2.2.1
  rw [List.sum_ofFn] at hs
  have hsingle : (momentRowRat xs i.val)^2 ≤
      ∑ j : Fin domain.width, (momentRowRat xs j.val)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (momentRowRat xs j.val)) (Finset.mem_univ i)
  apply (sq_le_sq₀ (abs_nonneg _) hx.2.1).mp
  rw [sq_abs]
  exact hsingle.trans hs

/-- A rational candidate for an outward square root. Exact squares
    retain their exact radius; the general candidate uses integer sqrt.
    The constructor checks the candidate before using it. -/
def momentSqrtUpper (q : Rat) : Rat :=
  if q = 0 then 0
  else
    let den : Nat := q.den * 2^53
    let s := Nat.sqrt (q.num.natAbs * q.den * 2^106)
    let r : Rat := (s : Rat) / (den : Rat)
    if r*r = q then r else ((s+1 : Nat) : Rat) / (den : Rat)

/-- Aligned numerical fields with independent exact L2 bounds.
    The outer vector still counts complete rows for symmetric distance. -/
structure MomentFieldDomain where
  fields : Array L2FloatRowDomain
  deriving DecidableEq

abbrev MomentFieldIndex (d : MomentFieldDomain) :=
  (i : Fin d.fields.size) × Fin (d.fields[i.val]'i.isLt).width

def momentField (xs : Array FloatArray) (i : Nat) : FloatArray :=
  (xs[i]?).getD FloatArray.empty

@[reducible]
instance : Domain MomentFieldDomain where
  Carrier := Array FloatArray
  member d xs :=
    xs.size = d.fields.size ∧
    ∀ i : Fin d.fields.size,
      Domain.member (d.fields[i.val]'i.isLt) (momentField xs i.val)

def MomentFieldDomain.memberDecidable (d : MomentFieldDomain) (xs : Array FloatArray) :
    Decidable (Domain.member d xs) := by
  change Decidable (xs.size = d.fields.size ∧ ∀ i : Fin d.fields.size,
    Domain.member (d.fields[i.val]'i.isLt) (momentField xs i.val))
  letI (i : Fin d.fields.size) := (d.fields[i.val]'i.isLt).memberDecidable
    (momentField xs i.val)
  infer_instance

def momentFieldCoordinate (d : MomentFieldDomain) (xs : Array FloatArray)
    (i : MomentFieldIndex d) : Float :=
  momentRowCoordinate (momentField xs i.1.val) i.2.val

def momentFieldMagnitude (d : MomentFieldDomain) (i : MomentFieldIndex d) : Rat :=
  (d.fields[i.1.val]'i.1.isLt).radius

end OpenDP

/-! ## Field slices -/

namespace OpenDP

/-- Public row slices in field order, including zero-width fields. Compute
    the prefix offsets once before binding references or reading a batch. -/
def momentFieldSlices (widths : List Nat) : Array (Nat × Nat) :=
  ((widths.scanl (· + ·) 0).zip widths).toArray

/-- The executable prefix scan agrees with the logical field offsets. -/
theorem momentFieldSlices_eq (widths : List Nat) : momentFieldSlices widths =
    Array.ofFn (fun i : Fin widths.length => ((widths.take i.val).sum,widths[i])) := by
  apply Array.ext
  · simp [momentFieldSlices]
  · intro i hi hj
    simp [momentFieldSlices, List.sum_eq_foldl]

end OpenDP

set_option warningAsError true

/-! ## The input schema and batch -/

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

/-- One packed float buffer and one already-decoded column per discrete role. -/
structure MomentBatch where
  n : Nat
  schema : MomentInputSchema
  numeric : TorchLean.Tensor Float [n,schema.numericWidth]
  discrete : Array (Array Nat)
  aligned : ∀ col ∈ discrete, col.size = n
  roles : discrete.size = schema.discrete.length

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
    (keys : ByteArray) : Option MomentBatch := do
  if keys.size != 8 * (n * s.discrete.length) then none else
  if hn : numeric.size = n * s.numericWidth then
    let cols ← s.discrete.toArray.mapIdxM fun j kind =>
      momentWords? keys (j*n) n (match kind with
        | .equality => some ∘ momentEqualityKey
        | .index => momentIndex?
        -- Unlike a time slot, an invalid position is data for the factor's
        -- declared fallback. Negative words are above every valid level.
        | .factor => some ∘ UInt64.toNat)
    let cs := cols.map Subtype.val
    if hc : cs.size = s.discrete.length then
      return ⟨n,s,⟨numeric,by change numeric.size = _; simpa [TorchLean.Shape.size] using hn⟩,cs,
        by
          intro col h
          obtain ⟨c,_,rfl⟩ := Array.mem_map.mp h
          exact c.property,hc⟩
    else none
  else none

end OpenDP

set_option warningAsError true

/-! ## Field access and row maps -/

namespace OpenDP

/-- Public field offsets within a row. -/
def MomentInputSchema.fieldSlices (s : MomentInputSchema) : Array (Nat × Nat) :=
  momentFieldSlices s.fields

theorem MomentInputSchema.fieldSlices_eq (s : MomentInputSchema) : s.fieldSlices =
    Array.ofFn (fun i : Fin s.fields.length => ((s.fields.take i.val).sum,s.fields[i])) :=
  momentFieldSlices_eq s.fields

def momentFieldsAt (slices : Array (Nat × Nat)) (buf : FloatArray) (base : Nat) : Array FloatArray :=
  slices.map fun (start, width) => ⟨Array.ofFn fun (j : Fin width) => buf[base+start+j.val]!⟩

/-- Logical reference. The slices retain the original encounter order. -/
def MomentBatch.fieldsAt (b : MomentBatch) : Nat → Array FloatArray :=
  let slices := b.schema.fieldSlices
  let width := b.schema.numericWidth
  fun i => momentFieldsAt slices b.numeric.buffer (i*width)

@[inline] def momentPackedCoordinate (slices : Array (Nat × Nat)) (buf : FloatArray)
    (base field col : Nat) : Float :=
  match slices[field]? with
  | some (start,width) => if col < width then buf[base+start+col]! else 0
  | none => 0

theorem momentFieldsAt_coordinate (slices : Array (Nat × Nat)) (buf : FloatArray) (base field col : Nat) :
    momentRowCoordinate (momentField (momentFieldsAt slices buf base) field) col =
      momentPackedCoordinate slices buf base field col := by
  unfold momentField momentRowCoordinate momentFieldsAt momentPackedCoordinate
  rw [Array.getElem?_map]
  cases slices[field]? with
  | none => simp [FloatArray.get?,FloatArray.empty,FloatArray.size,FloatArray.emptyWithCapacity]
  | some sw =>
    rcases sw with ⟨start,width⟩
    by_cases hc : col < width <;> simp [FloatArray.get?,FloatArray.size,FloatArray.get,hc]

theorem MomentBatch.fieldsAt_coordinate (b : MomentBatch) (row : Nat)
    (d : MomentFieldDomain) (i : MomentFieldIndex d) :
    momentFieldCoordinate d (b.fieldsAt row) i =
      momentPackedCoordinate b.schema.fieldSlices b.numeric.buffer (row*b.schema.numericWidth) i.1 i.2 :=
  momentFieldsAt_coordinate _ _ _ _ _

def MomentBatch.keyedAt (b : MomentBatch) (i : Nat) : List Nat × Array FloatArray :=
  (b.discrete.toList.map (·[i]!), b.fieldsAt i)

/-- Read one exact key without materializing the tuple of discrete lanes. -/
@[inline] def MomentBatch.keyAt (b : MomentBatch) (row col fallback : Nat) : Nat :=
  (b.discrete[col]?.map (·[row]!)).getD fallback

theorem MomentBatch.keyAt_eq (b : MomentBatch) (row col fallback : Nat) :
    b.keyAt row col fallback = ((b.keyedAt row).1[col]?).getD fallback := by
  simp [keyAt,keyedAt,List.getElem?_map]

/-- For row adjacency, only factor lanes can affect the row design.
    Equality and calendar roles belong to the separate unit carrier. -/
def MomentBatch.designAt (s : MomentInputSchema) (b : MomentBatch) (i : Nat) :
    List Nat × Array FloatArray :=
  (s.discrete.zipIdx.map (fun (kind,j) => if kind == .factor then b.keyAt i j 0 else 0), b.fieldsAt i)

theorem MomentBatch.designAt_factor (s : MomentInputSchema) (b : MomentBatch) (row lane : Nat)
    (h : s.discrete[lane]? = some .factor) :
    (b.designAt s row).1[lane]? = some (b.keyAt row lane 0) := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp h
  simp [designAt,List.getElem?_map,he,
    List.getElem?_eq_getElem (by simpa using hi : lane < s.discrete.zipIdx.length)]

/-- The indexed traversal shares one initialized reader across the blocks. -/
structure MomentBatchCoordinates (d : MomentFieldDomain) where
  n : Nat
  read : Nat → MomentFieldIndex d → Float

/-- A row-local design has a logical field map and a batch coordinate reader.
    Only the reader runs when the design feeds a moment program. -/
structure MomentBatchRowMap (s : MomentInputSchema) (source target : MomentFieldDomain) where
  row : (List Nat × Array FloatArray) → Array FloatArray
  valid : ∀ x, Domain.member source x.2 → Domain.member target (row x)
  coordinates : MomentBatch → MomentBatchCoordinates target
  count : ∀ b, (coordinates b).n = b.n
  sound : ∀ b, b.schema = s → ∀ j i,
    (coordinates b).read j i = momentFieldCoordinate target (row (b.designAt s j)) i

def MomentBatchRowMap.identity (s : MomentInputSchema) (d : MomentFieldDomain) : MomentBatchRowMap s d d :=
  let slices := s.fieldSlices
  let width := s.numericWidth
  ⟨Prod.snd,fun _ h => h,
    fun b => ⟨b.n,fun row i => momentPackedCoordinate slices b.numeric.buffer (row*width) i.1 i.2⟩,
    fun _ => rfl,
    fun b h row i => by subst s; exact (b.fieldsAt_coordinate row d i).symm⟩

/-- Extend a row map without changing its existing readers. The new field
    can have a more compact indexed representation than its logical array. -/
def MomentBatchRowMap.appendWith {s source target} (m : MomentBatchRowMap s source target)
    (field : L2FloatRowDomain) (eval : Array FloatArray → FloatArray)
    (valid : ∀ x, Domain.member field (eval x))
    (readNew : MomentBatch → Nat → Fin field.width → Float)
    (soundNew : ∀ b, b.schema = s → ∀ j (i : Fin field.width),
      readNew b j i = momentRowCoordinate (eval (m.row (b.designAt s j))) i.val) :
    MomentBatchRowMap s source ⟨target.fields.push field⟩ := by
  let result : MomentFieldDomain := ⟨target.fields.push field⟩
  let read (x : List Nat × Array FloatArray) (i : Fin result.fields.size) :=
    if i.val < target.fields.size then momentField (m.row x) i.val else eval (m.row x)
  let row x := Array.ofFn (read x)
  have get x (i : Fin result.fields.size) : momentField (row x) i.val = read x i := by
    simp [momentField,row]
  have newField (i : Fin result.fields.size) (h : ¬ i.val < target.fields.size) :
      result.fields[i.val] = field := by
    have hi := i.isLt
    change i.val < (target.fields.push field).size at hi
    simp only [Array.size_push] at hi
    have he : i.val = target.fields.size := by omega
    simp [result,he]
  let coordinates (b : MomentBatch) : MomentBatchCoordinates result :=
    let scan := (m.coordinates b).read
    let new := readNew b
    ⟨b.n,fun j i =>
      if h : i.1.val < target.fields.size then
        have eq : result.fields[i.1] = target.fields[i.1.val] := Array.getElem_push_lt h
        scan j ⟨⟨i.1.val,h⟩, i.2.cast (congrArg L2FloatRowDomain.width eq)⟩
      else new j (i.2.cast (congrArg L2FloatRowDomain.width (newField i.1 h)))⟩
  refine ⟨row,fun x hx => ⟨Array.size_ofFn,fun i => ?_⟩,coordinates,fun _ => rfl,fun b hb j i => ?_⟩
  · rw [get]
    change Domain.member result.fields[i.val] (read x i)
    by_cases h : i.val < target.fields.size
    · rw [show result.fields[i.val] = target.fields[i.val] from Array.getElem_push_lt h]
      simpa only [read,ite_eq_left h] using (m.valid x hx).2 ⟨i.val,h⟩
    · rw [newField i h]
      simpa only [read,ite_eq_right h] using valid (m.row x)
  · change (coordinates b).read j i = momentRowCoordinate (momentField (row (b.designAt s j)) i.1) i.2
    rw [get]
    by_cases h : i.1.val < target.fields.size
    · simp only [coordinates,read,dite_eq_left h,ite_eq_left h]
      rw [m.sound b hb]
      rfl
    · simpa only [coordinates,read,dite_eq_right h,ite_eq_right h,Fin.val_cast] using soundNew b hb j
        (i.2.cast (congrArg L2FloatRowDomain.width (newField i.1 h)))

theorem MomentBatchRowMap.appendWith_row {s source target} (m : MomentBatchRowMap s source target)
    (field eval valid readNew soundNew) (x) (hx : Domain.member source x.2) :
    (m.appendWith field eval valid readNew soundNew).row x = (m.row x).push (eval (m.row x)) := by
  have hs := (m.valid x hx).1
  apply Array.ext
  · simp [appendWith,hs]
  · intro i hi hj
    simp only [appendWith,Array.getElem_ofFn]
    by_cases h : i < target.fields.size
    · simp [h,momentField,Array.getElem_push,hs]
    · simp [h,Array.getElem_push,hs]

/-- Cache only the new field shared by the physical moment blocks. -/
def MomentBatchRowMap.append {s source target} (m : MomentBatchRowMap s source target)
    (field : L2FloatRowDomain) (eval : Array FloatArray → FloatArray)
    (valid : ∀ x, Domain.member field (eval x)) :
    MomentBatchRowMap s source ⟨target.fields.push field⟩ :=
  m.appendWith field eval valid (fun b =>
    let derived j := eval (m.row (b.designAt s j))
    let cache := Array.ofFn (n := b.n) fun j : Fin b.n => derived j.val
    fun j i => momentRowCoordinate (if h : j < b.n then cache[j]'(by simpa [cache] using h) else derived j) i.val)
    (fun _ _ _ _ => by simp)

end OpenDP
