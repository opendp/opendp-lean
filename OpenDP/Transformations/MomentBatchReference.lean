module

public import OpenDP.Transformations.MomentBatch
public import OpenDP.Transformations.MomentFieldSlices
public import OpenDP.Transformations.MomentGroupedProgram
import all Init.Data.FloatArray.Basic

@[expose] public section

set_option warningAsError true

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

/-- Check a field slice against exactly the same predicate as a logical row. -/
def momentFieldsMember (d : MomentFieldDomain) (slices : Array (Nat × Nat))
    (buf : FloatArray) (base : Nat) : Prop :=
  slices.size = d.fields.size ∧ ∀ i : Fin d.fields.size,
    match slices[i.val]? with
    | none => Domain.member d.fields[i] (⟨#[]⟩ : FloatArray)
    | some (start,width) => d.fields[i].memberIndexed width
      (fun j => if j < width then buf[base+start+j]! else 0)

theorem momentFieldsMember_iff (d : MomentFieldDomain) (slices : Array (Nat × Nat))
    (buf : FloatArray) (base : Nat) :
    momentFieldsMember d slices buf base ↔ Domain.member d (momentFieldsAt slices buf base) := by
  unfold momentFieldsMember
  change (_ ∧ _) ↔ ((slices.map _).size = _ ∧ _)
  rw [Array.size_map]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  unfold momentFieldsAt momentField
  rw [Array.getElem?_map]
  cases hs : slices[i.val]? with
  | none => rfl
  | some sw =>
    rcases sw with ⟨start,width⟩
    change d.fields[i].memberIndexed width _ ↔ d.fields[i].memberIndexed _ _
    have hr : momentRowCoordinate (⟨Array.ofFn fun j : Fin width => buf[base+start+j.val]!⟩) =
        (fun j => if j < width then buf[base+start+j]! else 0) := by
      funext j
      by_cases hj : j < width <;>
        simp [momentRowCoordinate,FloatArray.get?,FloatArray.size,FloatArray.get,hj]
    simp only [Option.map_some, Option.getD_some, FloatArray.size, Array.size_ofFn]
    exact Iff.of_eq (congrArg (d.fields[i].memberIndexed width) hr.symm)

def momentFieldsMemberDecidable (d : MomentFieldDomain) (slices : Array (Nat × Nat))
    (buf : FloatArray) (base : Nat) : Decidable (momentFieldsMember d slices buf base) := by
  unfold momentFieldsMember
  letI (i : Fin d.fields.size) : Decidable (match slices[i.val]? with
      | none => Domain.member d.fields[i] (⟨#[]⟩ : FloatArray)
      | some (start,width) => d.fields[i].memberIndexed width
        (fun j => if j < width then buf[base+start+j]! else 0)) :=
    match slices[i.val]? with
    | none => d.fields[i].memberDecidable ⟨#[]⟩
    | some (start,width) => d.fields[i].memberIndexedDecidable width
      (fun j => if j < width then buf[base+start+j]! else 0)
  infer_instance

def MomentBatch.rows (b : MomentBatch) : List (Array FloatArray) :=
  (List.range b.n).map b.fieldsAt

def MomentBatch.unitCount (b : MomentBatch) : Nat := (b.offsets.map (·.size)).getD 0 - 1

def MomentBatch.unitStart (b : MomentBatch) (j : Nat) : Nat :=
  ((b.offsets.getD #[])[j]?).getD 0

def MomentBatch.unitSize (b : MomentBatch) (j : Nat) : Nat := b.unitStart (j+1) - b.unitStart j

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

def MomentBatch.designRows (s : MomentInputSchema) (b : MomentBatch) :
    List (List Nat × Array FloatArray) := (List.range b.n).map (b.designAt s)

theorem MomentBatch.designRows_fields (s : MomentInputSchema) (b : MomentBatch) :
    (b.designRows s).map Prod.snd = b.rows := by
  simp [designRows,designAt,rows,List.map_map,Function.comp_def]

def MomentBatch.units (b : MomentBatch) : List (List (List Nat × Array FloatArray)) :=
  (List.range b.unitCount).map fun j => (List.range (b.unitSize j)).map fun k =>
    b.keyedAt (b.unitStart j+k)

/-- Check size before traversing indices, even with zero-width input buffers. -/
def momentIndexedMember {D : Type} [Domain D] (d : MomentDatasetDomain D)
    (n : Nat) (f : Nat → Domain.Carrier D) : Prop :=
  n ≤ d.maxRows ∧ (∀ exact ∈ d.vector.size, n = exact) ∧
    ∀ i : Fin n, Domain.member d.vector.elementDomain (f i.val)

theorem momentIndexedMember_iff {D : Type} [Domain D] (d : MomentDatasetDomain D)
    (n : Nat) (f : Nat → Domain.Carrier D) :
    momentIndexedMember d n f ↔ Domain.member d ((List.range n).map f) := by
  unfold momentIndexedMember
  have h : (∀ i : Fin n, Domain.member d.vector.elementDomain (f i.val)) ↔
      ∀ i ∈ List.range n, Domain.member d.vector.elementDomain (f i) :=
    ⟨fun p i hi => p ⟨i, List.mem_range.mp hi⟩,
     fun p i => p i.val (List.mem_range.mpr i.isLt)⟩
  rw [h]
  change (_ ∧ _ ∧ _) ↔ ((match d.vector.size with | none => True | some k => _ = k) ∧ _) ∧ _
  cases d.vector.size <;> simp [and_comm, and_left_comm]

def momentIndexedMemberDecidable {D : Type} [Domain D] (d : MomentDatasetDomain D)
    (n : Nat) (f : Nat → Domain.Carrier D)
    [dec : ∀ i, Decidable (Domain.member d.vector.elementDomain (f i))] :
    Decidable (momentIndexedMember d n f) :=
  if h : n ≤ d.maxRows then
    if hs : ∀ exact ∈ d.vector.size, n = exact then
      decidable_of_iff (∀ i : Fin n, Domain.member d.vector.elementDomain (f i.val))
        ⟨fun hi => ⟨h,hs,hi⟩, fun hi => hi.2.2⟩
    else isFalse (fun hi => hs hi.2.1)
  else isFalse (fun hi => h hi.1)

/-- Both public domain variants use the same packed interchange type.
    The reference metric counts rows or complete offset slices, never sites. -/
inductive MomentBatchDomain where
  | rows (domain : MomentDatasetDomain MomentFieldDomain) (schema : MomentInputSchema)
  | units (domain : MomentGroupedDomain (List Nat)) (schema : MomentInputSchema)
  deriving DecidableEq

@[reducible] instance : Domain MomentBatchDomain where
  Carrier := MomentBatch
  member
    | .rows d s, b => b.schema = s ∧ b.offsets.isNone = true ∧ Domain.member d b.rows
    | .units d s, b => b.schema = s ∧ b.offsets.isSome = true ∧ Domain.member d b.units

def MomentBatchDomain.memberDecidable (d : MomentBatchDomain) (b : MomentBatch) :
    Decidable (Domain.member d b) := by
  cases d with
  | rows d s =>
    change Decidable (b.schema = s ∧ b.offsets.isNone = true ∧ Domain.member d b.rows)
    let slices := b.schema.fieldSlices
    letI := momentIndexedMemberDecidable d b.n b.fieldsAt
      (dec := fun i =>
        letI := momentFieldsMemberDecidable d.vector.elementDomain slices b.numeric.buffer
          (i*b.schema.numericWidth)
        decidable_of_iff _ (momentFieldsMember_iff _ _ _ _))
    letI : Decidable (Domain.member d b.rows) := decidable_of_iff _ (momentIndexedMember_iff d b.n b.fieldsAt)
    infer_instance
  | units d s =>
    change Decidable (b.schema = s ∧ b.offsets.isSome = true ∧ Domain.member d b.units)
    let inner := d.vector.elementDomain
    let f j k := b.keyedAt (b.unitStart j+k)
    let slices := b.schema.fieldSlices
    let g j := (List.range (b.unitSize j)).map (f j)
    letI (j : Nat) : Decidable (Domain.member inner (g j)) :=
      letI := momentIndexedMemberDecidable inner (b.unitSize j) (f j)
        (dec := fun k => by
          let row := b.unitStart j+k
          let d := inner.vector.elementDomain
          change Decidable (Domain.member d.row (b.fieldsAt row) ∧
            ∀ a ∈ d.time, a.member (b.keyedAt row).1)
          letI : Decidable (Domain.member d.row (b.fieldsAt row)) :=
            letI := momentFieldsMemberDecidable d.row slices b.numeric.buffer (row*b.schema.numericWidth)
            decidable_of_iff _ (momentFieldsMember_iff _ _ _ _)
          letI (a : MomentTimeAxis (List Nat)) : Decidable (a.member (b.keyedAt row).1) := by
            cases a with
            | key col slots =>
              have ht : b.keyAt row col slots < slots ↔
                  (MomentTimeAxis.key col slots).member (b.keyedAt row).1 := by
                rw [b.keyAt_eq]
                rfl
              exact decidable_of_iff _ ht
          infer_instance)
      decidable_of_iff _ (momentIndexedMember_iff _ _ _)
    letI := momentIndexedMemberDecidable d b.unitCount g
    letI : Decidable (Domain.member d b.units) := decidable_of_iff _ (momentIndexedMember_iff d b.unitCount g)
    infer_instance

@[reducible] instance : MetricSpace MomentBatchDomain SymmetricDistance where
  close
    | .rows _ s, _, x, y, k => SymmetricClose (x.designRows s) (y.designRows s) k
    | .units d _, m, x, y, k => MetricSpace.close d m x.units y.units k
  covers (a b : Nat) := ⟨decide (a ≤ b), fun h d _ _ _ hc => by
    cases d <;> exact SymmetricClose.weaken hc (of_decide_eq_true h)⟩

/-- Use the same row adjacency when a checked design map takes logical rows. -/
def MomentBatchDomain.unpackRows (s : MomentInputSchema) (d : MomentDatasetDomain MomentFieldDomain) :
    Transformation MomentBatchDomain SymmetricDistance
      (MomentDatasetDomain MomentFieldDomain) SymmetricDistance :=
  .ofPure (.rows d s) .unit d .unit MomentBatch.rows id trivial trivial
    (fun _ h => h.2.2) (fun x y _ _ _ h => by
      rw [← x.designRows_fields s, ← y.designRows_fields s]
      exact h.mapUnits Prod.snd)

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

structure MomentBatchFieldReader (s : MomentInputSchema) (source : MomentFieldDomain)
    (target : L2FloatRowDomain) where
  field : (List Nat × Array FloatArray) → FloatArray
  valid : ∀ x, Domain.member source x.2 → Domain.member target (field x)
  coordinate : MomentBatch → Nat → Nat → Float
  sound : ∀ b, b.schema = s → ∀ j (i : Fin target.width),
    coordinate b j i.val = momentRowCoordinate (field (b.designAt s j)) i.val

def MomentBatchRowMap.ofFields {s source target}
    (read : (i : Fin target.fields.size) → MomentBatchFieldReader s source target.fields[i]) :
    MomentBatchRowMap s source target := by
  let fields := Array.ofFn fun i => (read i).field
  let access := Array.ofFn fun i => (read i).coordinate
  let row x := fields.map (· x)
  have get x (i : Fin target.fields.size) : momentField (row x) i.val = (read i).field x := by
    simp [momentField,row,fields]
  let coordinates (b : MomentBatch) : MomentBatchCoordinates target :=
    ⟨b.n,fun j i => (access[i.1.val]'(by simp [access])) b j i.2.val⟩
  refine ⟨row,fun x hx => ⟨by simp [row,fields],fun i => by rw [get]; exact (read i).valid x hx⟩,
    coordinates,fun _ => rfl,?_⟩
  intro b hb j i
  simpa only [coordinates,access,Array.getElem_ofFn,momentFieldCoordinate,get] using
    (read i.1).sound b hb j i.2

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

/-- Materialize only the requested output rows. The input row and its keys
    are read on demand, and no intermediate dataset is constructed. -/
def MomentBatch.mapDesignRows (b : MomentBatch) (s : MomentInputSchema)
    (row : (List Nat × Array FloatArray) → Array FloatArray) : List (Array FloatArray) :=
  List.ofFn fun i : Fin b.n => row (b.designAt s i.val)

theorem MomentBatch.mapDesignRows_eq (b : MomentBatch) (s : MomentInputSchema)
    (row : (List Nat × Array FloatArray) → Array FloatArray) :
    b.mapDesignRows s row = (b.designRows s).map row := by
  apply List.ext_getElem
  · simp [mapDesignRows,designRows]
  · intro i hi hj
    simp [mapDesignRows,designRows]

def MomentBatchDomain.designRowsWith (s : MomentInputSchema) (raw : MomentDatasetDomain MomentFieldDomain)
    (target : MomentFieldDomain) (row : (List Nat × Array FloatArray) → Array FloatArray)
    (valid : ∀ x, Domain.member raw.vector.elementDomain x.2 → Domain.member target (row x)) :
    Transformation MomentBatchDomain SymmetricDistance
      (MomentDatasetDomain MomentFieldDomain) SymmetricDistance :=
  let output := {raw with vector := {raw.vector with elementDomain := target}}
  .ofPure (.rows raw s) .unit output .unit (fun b => b.mapDesignRows s row) id trivial trivial
    (fun b hb => by
      have hm := (momentIndexedMember_iff raw b.n b.fieldsAt).mpr hb.2.2
      rw [MomentBatch.mapDesignRows_eq]
      change Domain.member output (((List.range b.n).map (b.designAt s)).map row)
      rw [List.map_map]
      exact (momentIndexedMember_iff output b.n _).mp ⟨hm.1,hm.2.1,fun i => valid _ (hm.2.2 i)⟩)
    (fun x y _ _ _ h => by
      rw [MomentBatch.mapDesignRows_eq,MomentBatch.mapDesignRows_eq]
      exact h.mapUnits row)

def MomentBatchRowMap.toTransformation {s source target}
    (m : MomentBatchRowMap s source target) (n : Nat) (fixed : Bool) :
    Transformation MomentBatchDomain SymmetricDistance
      (MomentDatasetDomain MomentFieldDomain) SymmetricDistance :=
  MomentBatchDomain.designRowsWith s (momentDatasetDomain source n fixed) target m.row m.valid

/-- Change the packed reader while preserving the complete verified chain. -/
def MomentBatchRowMap.run {s source target} (m : MomentBatchRowMap s source target)
    (blocks : List (CertifiedMomentBlock target)) (b : MomentBatch) : FloatArray :=
  let coordinates := m.coordinates b
  ⟨(blocks.flatMap fun p => p.program.runIndexed (fun (row : Fin coordinates.n) => coordinates.read row.val)).toArray⟩

theorem MomentBatchRowMap.run_eq {s source target} (m : MomentBatchRowMap s source target)
    (blocks : List (CertifiedMomentBlock target)) (b : MomentBatch) (h : b.schema = s) :
    m.run blocks b = ⟨(blocks.flatMap fun p => p.program.run (momentFieldCoordinate target)
      ((b.designRows s).map m.row)).toArray⟩ := by
  have hr : (b.designRows s).map m.row = List.ofFn (fun i : Fin b.n => m.row (b.designAt s i.val)) := by
    apply List.ext_getElem
    · simp [MomentBatch.designRows]
    · intro i hi hj
      simp [MomentBatch.designRows]
  rw [hr]
  simp only [run,MomentProgram.run,List.toArray_ofFn,Array.getElem_ofFn]
  congr 2
  apply List.flatMap_congr
  intro p _
  rw [p.program.soundIndexed,p.program.soundIndexed]
  apply List.map_congr_left
  intro _ _
  apply momentPairwiseFold_congr (by simpa using m.count b)
  intro i
  congr 1
  funext j
  exact m.sound b h i.val j

def MomentBatchRowMap.lift {s source target} (m : MomentBatchRowMap s source target)
    (n : Nat) (fixed : Bool) (blocks : List (CertifiedMomentBlock target))
    (t : Transformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
      FloatArrayDomain (L2Distance Rat)) (ht : t.inputDomain = momentDatasetDomain target n fixed)
    (sound : ∀ xs, t.eval xs =
      ⟨(blocks.flatMap fun p => p.program.run (momentFieldCoordinate target) xs).toArray⟩) :
    Transformation MomentBatchDomain SymmetricDistance FloatArrayDomain (L2Distance Rat) :=
  let rows := m.toTransformation n fixed
  have validRun (b : MomentBatch) (h : b.schema = s) : m.run blocks b = t.eval (rows.eval b) := by
    change m.run blocks b = t.eval (b.mapDesignRows s m.row)
    rw [m.run_eq blocks b h,sound,MomentBatch.mapDesignRows_eq]
  .ofPure rows.inputDomain rows.inputMetric t.outputDomain t.outputMetric
    (m.run blocks) t.map rows.inputCompatible t.outputCompatible (fun b h => by
      rw [validRun b h.1]
      exact t.valid (rows.eval b) (by rw [ht]; exact rows.valid b h)) (fun x y k hx hy h => by
      rw [validRun x hx.1,validRun y hy.1]
      have metric : t.inputMetric = rows.outputMetric := by cases t.inputMetric; rfl
      exact t.stable (rows.eval x) (rows.eval y) k
        (by rw [ht]; exact rows.valid x hx) (by rw [ht]; exact rows.valid y hy)
        (by rw [ht,metric]; exact rows.stable x y k hx hy h))

theorem MomentBatchRowMap.lift_eval {s source target} (m : MomentBatchRowMap s source target)
    (n : Nat) (fixed : Bool) (blocks : List (CertifiedMomentBlock target))
    (t : Transformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
      FloatArrayDomain (L2Distance Rat)) (ht : t.inputDomain = momentDatasetDomain target n fixed)
    (sound : ∀ xs, t.eval xs =
      ⟨(blocks.flatMap fun p => p.program.run (momentFieldCoordinate target) xs).toArray⟩)
    (b : MomentBatch) (h : b.schema = s) :
    (m.lift n fixed blocks t ht sound).eval b = t.eval ((m.toTransformation n fixed).eval b) := by
  change m.run blocks b = t.eval (b.mapDesignRows s m.row)
  rw [m.run_eq blocks b h,sound,MomentBatch.mapDesignRows_eq]

theorem MomentBatchRowMap.lift_map {s source target} (m : MomentBatchRowMap s source target)
    (n : Nat) (fixed : Bool) (blocks : List (CertifiedMomentBlock target))
    (t : Transformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
      FloatArrayDomain (L2Distance Rat)) (ht : t.inputDomain = momentDatasetDomain target n fixed)
    (sound : ∀ xs, t.eval xs =
      ⟨(blocks.flatMap fun p => p.program.run (momentFieldCoordinate target) xs).toArray⟩) (k : Nat) :
    (m.lift n fixed blocks t ht sound).map k = t.map ((m.toTransformation n fixed).map k) := rfl

def MomentBatchDomain.liftRowsWith (s : MomentInputSchema)
    (t : Transformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
      FloatArrayDomain (L2Distance Rat))
    (run : MomentBatch → FloatArray) (sound : ∀ b, b.schema = s → run b = t.eval b.rows) :
    Transformation MomentBatchDomain SymmetricDistance FloatArrayDomain (L2Distance Rat) :=
  .ofPure (.rows t.inputDomain s) t.inputMetric t.outputDomain t.outputMetric
    run t.map t.inputCompatible t.outputCompatible
    (fun b h => by rw [sound b h.1]; exact t.valid b.rows h.2.2)
    (fun x y k hx hy h => by
      rw [sound x hx.1, sound y hy.1]
      exact t.stable x.rows y.rows k hx.2.2 hy.2.2 (by
        rw [← x.designRows_fields s, ← y.designRows_fields s]
        exact h.mapUnits Prod.snd))

/-- Execute the original scalar/tensor program on row indices. Only its operands
    change representation; the physical order and floating-point schedule do not. -/
def MomentBatchDomain.runRows (s : MomentInputSchema) {d : MomentFieldDomain}
    (blocks : List (CertifiedMomentBlock d)) (b : MomentBatch) : FloatArray :=
  let slices := s.fieldSlices
  let width := s.numericWidth
  ⟨(blocks.flatMap fun p => p.program.runIndexed (fun (row : Fin b.n) i =>
    momentPackedCoordinate slices b.numeric.buffer (row.val*width) i.1 i.2)).toArray⟩

theorem MomentBatchDomain.runRows_eq (s : MomentInputSchema) {d : MomentFieldDomain}
    (blocks : List (CertifiedMomentBlock d)) (b : MomentBatch) (h : b.schema = s) :
    runRows s blocks b =
      ⟨(blocks.flatMap fun p => p.program.run (momentFieldCoordinate d) b.rows).toArray⟩ := by
  subst s
  have hr : b.rows = List.ofFn (fun i : Fin b.n => b.fieldsAt i.val) := by
    apply List.ext_getElem
    · simp [MomentBatch.rows]
    · intro i hi hj
      simp [MomentBatch.rows]
  rw [hr]
  simp only [runRows, MomentProgram.run, List.toArray_ofFn, Array.getElem_ofFn]
  congr 2
  apply List.flatMap_congr
  intro p _
  have hcoord : (fun (row : Fin b.n) (i : MomentFieldIndex d) =>
      momentPackedCoordinate b.schema.fieldSlices b.numeric.buffer (row.val*b.schema.numericWidth) i.1 i.2) =
      (fun row i => momentFieldCoordinate d (b.fieldsAt row.val) i) := by
    funext row i
    exact (b.fieldsAt_coordinate row.val d i).symm
  rw [hcoord, p.program.soundIndexed, p.program.soundIndexed]
  apply List.map_congr_left
  intro _ _
  exact momentPairwiseFold_congr (by simp) _ _ (fun _ => rfl)

def MomentBatchDomain.liftUnitsWith (s : MomentInputSchema)
    (t : Transformation (MomentGroupedDomain (List Nat)) SymmetricDistance
      FloatArrayDomain (L2Distance Rat))
    (run : MomentBatch → FloatArray) (sound : ∀ b, b.schema = s → run b = t.eval b.units) :
    Transformation MomentBatchDomain SymmetricDistance FloatArrayDomain (L2Distance Rat) :=
  .ofPure (.units t.inputDomain s) t.inputMetric t.outputDomain t.outputMetric
    run t.map t.inputCompatible t.outputCompatible
    (fun b h => by rw [sound b h.1]; exact t.valid b.units h.2.2)
    (fun x y k hx hy h => by
      rw [sound x hx.1, sound y hy.1]
      exact t.stable x.units y.units k hx.2.2 hy.2.2 h)

end OpenDP
