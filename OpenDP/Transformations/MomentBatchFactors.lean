module

public import OpenDP.Transformations.MomentBatchKeys
public import OpenDP.Measurements.MultipleFactorRows
import all Init.Data.FloatArray.Basic

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- Logical scalar marker for the existing formula map. The packed carrier
    uses no numeric values for this field, only a public factor lane. -/
def FitFactor.marker (f : FitFactor) (position : Nat) : FloatArray :=
  let level := if position < f.width then position else f.other
  ⟨#[level.toUInt64.toFloat]⟩

theorem FitFactor.marker_decode (f : FitFactor) (n : Nat) (hw : f.width ≤ 2^53)
    (ho : f.other < f.width) :
    decodeFloat (momentRowCoordinate (f.marker n) 0) =
      some ((if n < f.width then n else f.other : Nat) : Rat) := by
  let k := if n < f.width then n else f.other
  have hk : k < f.width := by dsimp [k]; split <;> assumption
  have hk' : k.toUInt64.toNat = k := by
    change (UInt64.ofNat k).toNat = k
    exact UInt64.toNat_ofNat_of_lt' (by change k < 2^64; omega)
  have h := nativeCount_decode k.toUInt64 (by omega)
  rw [hk'] at h
  simpa [marker,k,momentRowCoordinate,FloatArray.get?,FloatArray.size,FloatArray.get] using h

theorem FitFactor.marker_level (f : FitFactor) (n : Nat) (hw : f.width ≤ 2^53)
    (ho : f.other < f.width) :
    f.level (momentRowCoordinate (f.marker n) 0) = if n < f.width then n else f.other := by
  rw [f.level_eq_packed_position _ _ (f.marker_decode n hw ho)]
  split <;> simp_all

theorem FitFactor.marker_member (f : FitFactor) (n : Nat) (hw : f.width ≤ 2^53)
    (ho : f.other < f.width) (field : L2FloatRowDomain) (h1 : field.width = 1)
    (hr : field.radius = ((f.width-1 : Nat) : Rat)) : Domain.member field (f.marker n) := by
  let k := if n < f.width then n else f.other
  have hk : k ≤ f.width-1 := by dsimp [k]; split <;> omega
  have hb : (k : Rat) ≤ field.radius := by rw [hr]; exact_mod_cast hk
  have hd := f.marker_decode n hw ho
  change decodeFloat (momentRowCoordinate (f.marker n) 0) = some (k : Rat) at hd
  have hf (i : Fin field.width) : i.val = 0 := by have := i.isLt; omega
  have hc (i : Fin field.width) : momentRowRat (f.marker n) i.val = (k : Rat) := by
    simp [momentRowRat,hf i,hd]
  refine ⟨by simp [marker,FloatArray.size,h1],le_trans (Nat.cast_nonneg _) hb,?_,?_,?_⟩
  · intro i
    simp [hf i,hd]
  · simp only [hc, List.ofFn_const, h1, List.replicate_succ, List.replicate_zero,
      List.sum_cons, List.sum_nil, add_zero]
    exact (sq_le_sq₀ (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) hb)).mpr hb
  · intro _ i
    rw [hc]
    exact Nat.cast_nonneg _

abbrev PackedFactorInput := List Nat × Array FloatArray

def packedFactorField? (raw : MomentFieldDomain) (tag : MomentInputSchema)
    (bindings : List (FitFactor × Nat)) (i : Nat) (field : L2FloatRowDomain) :
    Option (MomentBatchFieldReader tag raw field) := do
  if let some (f,lane) := bindings.find? (fun b => b.1.column == i) then
    let read x := f.marker (x.1[lane]?.getD f.other)
    if h : (tag.discrete[lane]? = some .factor ∧ tag.fields[i]? = some 0) ∧
        field.width = 1 ∧ field.radius = ((f.width-1 : Nat) : Rat) ∧
        f.width ≤ 2^53 ∧ f.other < f.width then
      some ⟨read,fun _ _ => f.marker_member _ h.2.2.2.1 h.2.2.2.2 _ h.2.1 h.2.2.1,
        fun b row j => momentRowCoordinate (f.marker (b.keyAt row lane 0)) j,
        fun b _ row j => by simp [read,b.designAt_factor tag row lane h.1.1]⟩
    else none
  else
    if hi : i < raw.fields.size then
      if hf : raw.fields[i] = field then
        let slices := tag.fieldSlices
        let width := tag.numericWidth
        some ⟨fun x => momentField x.2 i, fun x hx => hf ▸ hx.2 ⟨i,hi⟩,
          fun b row j => momentPackedCoordinate slices b.numeric.buffer (row*width) i j,
          fun b h row j => by
            subst tag
            exact (momentFieldsAt_coordinate slices b.numeric.buffer (row*width) i j.val).symm⟩
      else none
    else none

/-- Check the complete packed-to-logical field layout before applying the
    canonical formula expansion. Discrete keys remain exact. -/
def packedFactorMarkers? (src dst : MomentFieldDomain) (s : MomentInputSchema)
    (fs : FitFactorSet) (lanes : List Nat) : Option (MomentBatchRowMap s src dst) := do
  if !fs.validSlot dst || fs.factors.length != lanes.length || lanes.eraseDups != lanes ||
      s.fields != src.fields.toList.map (·.width) || src.fields.size != dst.fields.size then none else
  let read (i : Fin dst.fields.size) := packedFactorField? src s (fs.factors.zip lanes) i.val dst.fields[i.val]
  -- Validate only public fields at planning time.
  if hr : ∀ i, (read i).isSome then
    some (MomentBatchRowMap.ofFields (fun i => (read i).get (hr i)))
  else none

def packedFactorRow? (src dst : MomentFieldDomain) (s : MomentInputSchema)
    (fs : FitFactorSet) (lanes : List Nat) :
    Option {row : PackedFactorInput → Array FloatArray //
      ∀ x, Domain.member src x.2 → Domain.member dst (row x)} := do
  let m ← packedFactorMarkers? src dst s fs lanes
  return ⟨m.row,m.valid⟩

def FitFactor.packedLevel (f : FitFactor) (position : Nat) : Nat :=
  if position < f.width then position else f.other

theorem FitFactor.packedLevel_lt (f : FitFactor) (position : Nat) (h : f.other < f.width) :
    f.packedLevel position < f.width := by
  unfold packedLevel
  split <;> assumption

/-- The indicator component is read by comparison with the integer lane.
    The logical reference uses the same one-hot field for its norm bound. -/
def packedIndicatorField? (raw : MomentFieldDomain) (s : MomentInputSchema)
    (f : FitFactor) (lane : Nat) (field : L2FloatRowDomain) :
    Option (MomentBatchFieldReader s raw field) := do
  if h : s.discrete[lane]? = some .factor ∧ f.other < f.width ∧ f.field = field then
    have hw : field.width = f.width := by rw [← h.2.2]; rfl
    let read (x : PackedFactorInput) := f.indicators (f.packedLevel (x.1[lane]?.getD f.other))
    return ⟨read,fun x _ => h.2.2 ▸ f.indicators_member _ (f.packedLevel_lt _ h.2.1),
      fun b row j => if j = f.packedLevel (b.keyAt row lane 0) then 1 else 0,
      fun b _ row j => by
        simp only [read,b.designAt_factor s row lane h.1,Option.getD_some]
        exact (f.indicators_coordinate _ _ (hw ▸ j.isLt)).symm⟩
  else none

def packedFactorDesign? (raw logical target : MomentFieldDomain) (s : MomentInputSchema)
    (fs : FitFactorSet) (lanes : List Nat) : Option (MomentBatchRowMap s raw target) := do
  if !fs.validSlot logical || fs.factors.length != lanes.length || lanes.eraseDups != lanes ||
      s.fields != raw.fields.toList.map (·.width) || raw.fields.size != logical.fields.size ||
      target != fs.fields logical then none else
  let bindings := fs.factors.zip lanes
  let read (i : Fin target.fields.size) : Option (MomentBatchFieldReader s raw target.fields[i]) := do
    if h : i.val < logical.fields.size then
      if logical.fields[i.val] != target.fields[i.val] then none else
      packedFactorField? raw s bindings i.val target.fields[i.val]
    else
      let (f,lane) ← bindings[i.val-logical.fields.size]?
      packedIndicatorField? raw s f lane target.fields[i.val]
  if h : ∀ i, (read i).isSome then some (MomentBatchRowMap.ofFields (fun i => (read i).get (h i)))
  else none

/-- Append indicators using just the decoded level per row. Reading the
    marker through the existing map also handles numeric fallback codes. -/
def FitFactor.appendBatch? (f : FitFactor) {s raw target}
    (m : MomentBatchRowMap s raw target) : Option (MomentBatchRowMap s raw (f.fields target)) := do
  if h : f.other < f.width then
    if hc : f.column < target.fields.size then
      if hw : 0 < target.fields[f.column].width then
        let idx : MomentFieldIndex target := ⟨⟨f.column,hc⟩,⟨0,hw⟩⟩
        let levels (b : MomentBatch) :=
          let read := (m.coordinates b).read
          let level j := f.level (read j idx)
          let cache := Array.ofFn (n := b.n) fun j : Fin b.n => level j.val
          fun j => if hj : j < b.n then cache[j]'(by simpa [cache] using hj) else level j
        return m.appendWith f.field f.row (fun x => f.row_member x h)
          (fun b => let level := levels b; fun j i => if i.val = level j then 1 else 0)
          (fun b hb j i => by
            have eq : levels b j = f.level ((m.coordinates b).read j idx) := by
              simp [levels]
            dsimp only
            rw [eq,m.sound b hb]
            exact (f.indicators_coordinate _ _ i.isLt).symm)
      else none
    else none
  else none

/-- Row-local conversion preserves add/remove and replacement bounds even
    when only a factor lane changes. -/
def makePackedFactorRows? (raw logical : MomentDatasetDomain MomentFieldDomain)
    (s : MomentInputSchema) (fs : FitFactorSet) (lanes : List Nat) :
    Option (Transformation MomentBatchDomain SymmetricDistance
      (MomentDatasetDomain MomentFieldDomain) SymmetricDistance) := do
  let ⟨row,hrow⟩ ← packedFactorRow? raw.vector.elementDomain logical.vector.elementDomain s fs lanes
  if h : raw.maxRows = logical.maxRows ∧ raw.vector.size = logical.vector.size then
    some (.ofPure (.rows raw s) .unit logical .unit
      (fun b => (List.range b.n).map (row ∘ b.designAt s)) id trivial trivial (fun b hb => by
        have hm := (momentIndexedMember_iff raw b.n b.fieldsAt).mpr hb.2.2
        apply (momentIndexedMember_iff logical b.n (row ∘ b.designAt s)).mp
        exact ⟨h.1 ▸ hm.1, by simpa only [← h.2] using hm.2.1,
          fun i => hrow (b.designAt s i) (hm.2.2 i)⟩)
      (fun x y k _ _ hc => by
        change SymmetricClose (x.designRows s) (y.designRows s) k at hc
        change SymmetricClose ((List.range x.n).map (row ∘ x.designAt s))
          ((List.range y.n).map (row ∘ y.designAt s)) k
        simpa only [MomentBatch.designRows,List.map_map] using hc.mapUnits row))
  else none

end OpenDP
