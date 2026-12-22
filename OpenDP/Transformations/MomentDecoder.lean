module

public import OpenDP.Transformations.MomentTerms
public import OpenDP.Numerics.Interchange
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Rational

@[expose] public section

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- Round an exact rational view value once. This is postprocessing of the
    released vector; its range check is not a restriction on the ideal noise
    law or on the transformation's original input domain. -/
def momentDecodeRat (q : Rat) : Float :=
  Numerics.toFloat (Model.ofRat FloatFormat.binary64 q)

/-- In range, the executable decoder implements nearest-even rounding. -/
theorem momentDecodeRat_roundAt (q : Rat) (hq : |q| ≤ momentMaxFinite) :
    ∃ r : Rat, decodeFloat (momentDecodeRat q) = some r ∧
      (r : ℝ) = Model.roundAt FloatFormat.binary64 (q : ℝ) := by
  let m := Model.ofRat FloatFormat.binary64 q
  have hrange : |(q : ℝ)| ≤ (Model.posMaxFinite FloatFormat.binary64).toReal := by
    rw [← momentMaxFinite_real]
    exact_mod_cast hq
  have hm : m.isFinite = true := Model.isFinite_ofRat q (by decide) hrange
  have he : Numerics.ofFloat (momentDecodeRat q) = m :=
    Numerics.ofFloat_toFloat m (Model.isNaN_eq_false_of_isFinite_eq_true m hm)
  have hfinite : (Numerics.ofFloat (momentDecodeRat q)).isFinite = true := by
    rw [he]
    exact hm
  obtain ⟨r,hr,hreal⟩ := nativeFloat_decode_of_finite _ hfinite
  rw [he] at hreal
  exact ⟨r, hr, hreal.symm.trans (Model.toReal_ofRat_eq_roundAt q (by decide) hm)⟩

/-- The rounding certificate depends on the actual decoded magnitude, not
    the pre-noise transformation bounds. It also covers subnormal results. -/
theorem momentDecodeRat_error (q : Rat) (hq : |q| ≤ momentMaxFinite) :
    ∃ r : Rat, decodeFloat (momentDecodeRat q) = some r ∧
      |r-q| ≤ momentRoundoff*|q|+momentUnderflow := by
  obtain ⟨r,hr,hround⟩ := momentDecodeRat_roundAt q hq
  have h := (Model.mixedError_roundAt FloatFormat.binary64 (q : ℝ)).bound
  rw [← hround, ← Model.unitRoundoffIn_nearest, ← Model.underflowErrorIn_nearest,
    ← momentRoundoff_real, ← momentUnderflow_real] at h
  exact ⟨r,hr,by exact_mod_cast h⟩

/-- Exact evaluation of a sparse row. An unavailable input affects only rows
    that read it; neither coefficients nor intermediate sums are rounded. -/
def momentReadSparse? (read : Nat → Option Rat) : List (Nat × Rat) → Option Rat
  | [] => some 0
  | (j,q)::ws => do
    let v ← read j
    let rest ← momentReadSparse? read ws
    return q*v+rest

/-- Exact evaluation on decoded finite release coordinates. -/
def momentDecodeSparse? (z : Array Rat) (row : List (Nat × Rat)) : Option Rat :=
  momentReadSparse? (z[·]?) row

/-- In-range sparse rows use the very coefficients and indices in the
    ideal view. The exact accumulator has no floating-point error. -/
theorem momentDecodeSparse_exact (z : Array Rat) (ws : List (Fin z.size × Rat)) :
    momentDecodeSparse? z (ws.map fun (j,q) => (j.val,q)) =
      some ((ws.map fun (j,q) => q*z[j.val]).sum) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rcases w with ⟨j,q⟩
    unfold momentDecodeSparse? at ih ⊢
    simp [momentReadSparse?,ih]

/-- Reject overflow of the logical view, rather than saturating an estimand.
    Successful decoding has an explicit magnitude-dependent error bound. -/
def momentDecodeWithError? (q : Rat) : Option
    { r : Float // ∃ v : Rat, decodeFloat r = some v ∧
      |v-q| ≤ momentRoundoff*|q|+momentUnderflow } :=
  if h : |q| ≤ momentMaxFinite then some ⟨momentDecodeRat q,momentDecodeRat_error q h⟩
  else none

/-- Apply the binary64 boundary to a single row, allowing callers to keep
    per-row failures instead of rejecting an entire projection. -/
def momentRoundSparse? (exact : Array Rat) (row : List (Nat × Rat)) : Option Float := do
  return (← momentDecodeWithError? (← momentDecodeSparse? exact row)).val

/-- Combine coefficients that refer to the same physical coordinate before
    computing any norm. Decoder aliases are not independent noise sources. -/
def momentSparseAdjoint (rows : Array (List (Nat × Rat))) (weights : Array Rat)
    (start : Nat := 0) : Std.HashMap Nat Rat := Id.run do
  let mut m : Std.HashMap Nat Rat := {}
  for j in [:min weights.size (rows.size-start)] do
    let g := weights[j]!
    for (i,q) in rows[start+j]! do
      m := m.insert i (m[i]?.getD 0 + q*g)
  return m

/-- Squared norm of the induced physical coefficients, without sorting or
    materializing a dense vector. A contiguous row span needs no copy. -/
def momentSparseAdjointEnergy (rows : Array (List (Nat × Rat))) (weights : Array Rat)
    (start : Nat := 0) : Rat :=
  (momentSparseAdjoint rows weights start).fold (fun s _ q => s+q*q) 0

/-- NaN denotes an unavailable logical statistic in a tagged release.
    Infinities are malformed; physical draws must contain only finite values. -/
def momentUnavailableSlot : Float := Float.ofBits 0x7ff8000000000000

def momentSlotValid (x : Float) : Bool := x.isFinite || x.isNaN

/-- Apply the same rounding boundary whether the slots are serialized or
    immediately read by a consumer. Keep failure local to the decoded row. -/
def momentMapRoundedSlots (exact : Array Rat) (rows : List (List (Nat × Rat)))
    (read : Option Float → α) : Array α :=
  rows.toArray.map fun row => read (momentRoundSparse? exact row)

/-- Decode a finite physical draw into logical slots. The quiet NaN is an
    unavailability marker in the retained summary, never a numeric estimate.
    A finite selected subset can still be read at the same rounding boundary. -/
def momentDecodeSparseSlots? (release : FloatArray) (rows : List (List (Nat × Rat))) :
    Option FloatArray := do
  let exact ← release.data.mapM decodeFloat
  return ⟨momentMapRoundedSlots exact rows (·.getD momentUnavailableSlot)⟩

/-- Strict read of a checked block of rational view rows. -/
def momentRoundSparseRows? (exact : Array Rat) (rows : List (List (Nat × Rat))) : Option FloatArray := do
  return ⟨(← rows.mapM (momentRoundSparse? exact)).toArray⟩

def momentDecodeSparseRows? (release : FloatArray) (rows : List (List (Nat × Rat))) :
    Option FloatArray := do
  momentRoundSparseRows? (← release.data.mapM decodeFloat) rows

/-- The physical Gaussian carrier and the ordered logical decoder are
    independent of the estimator. Logical slots may alias physical ones. -/
structure MomentReleaseLayout where
  physicalWidth : Nat
  rows : Array (List (Nat × Rat))
  deriving BEq

def MomentReleaseLayout.physical? (l : MomentReleaseLayout) (draw : FloatArray) : Option (Array Rat) :=
  if draw.size != l.physicalWidth then none else draw.data.mapM decodeFloat

/-- Target indices are relative to the visible view, never the root.
    An absent root map denotes the full root (identity). -/
structure MomentReleaseSelection where
  visibleToRoot : Option (Array Nat)
  targetToVisible : List Nat

def MomentReleaseSelection.read? (s : MomentReleaseSelection) (root : Nat → Option α) : Option (List α) :=
  s.targetToVisible.mapM fun i => do
    let j ← s.visibleToRoot.elim (some i) (fun view => view[i]?)
    root j

def MomentReleaseSelection.readArray? (s : MomentReleaseSelection) (root : Array α)
    (limit : Option Nat := none) : Option (Array α) :=
  (s.read? (fun i => if limit.all (i < ·) then root[i]? else none)).map List.toArray

/-- Compose checked schema lookups through the visible schema. With no
    explicit view, the target is selected directly from the source. -/
def MomentReleaseSelection.bindView? (source : σ) (visible : Option σ) (target : σ)
    (select : σ → σ → Option (List Nat)) : Option MomentReleaseSelection := do
  let targetToVisible ← select (visible.getD source) target
  let visibleToRoot ← visible.mapM (fun view => (select source view).map List.toArray)
  return ⟨visibleToRoot,targetToVisible⟩

def MomentReleaseLayout.select? (l : MomentReleaseLayout) (s : MomentReleaseSelection)
    (limit : Option Nat := none) : Option MomentReleaseLayout := do
  let rows ← s.readArray? l.rows limit
  return { l with rows }

def MomentReleaseLayout.rounded? (l : MomentReleaseLayout) (draw : FloatArray) : Option FloatArray := do
  let exact ← l.physical? draw
  return ⟨l.rows.map fun row => (momentRoundSparse? exact row).getD momentUnavailableSlot⟩

private theorem getElem?_of_mapM {read : Nat → Option α} {indices : List Nat} {slots : List α}
    (h : indices.mapM read = some slots) (i : Nat) : slots[i]? = indices[i]?.bind read := by
  induction indices generalizing slots i with
  | nil => simp at h; subst slots; rfl
  | cons j js ih =>
    cases hj : read j <;> cases hs : js.mapM read <;> simp [List.mapM_cons,hj,hs] at h
    subst slots
    cases i with
    | zero => simp [hj]
    | succ i => simpa using ih hs i

/-- Selecting from the materialized view agrees with following its root map,
    including failed reads and the original root limit. -/
theorem MomentReleaseLayout.select_nested (root view : MomentReleaseLayout)
    (visible target : List Nat) (limit : Option Nat)
    (h : root.select? ⟨none,visible⟩ limit = some view) :
    view.select? ⟨none,target⟩ = root.select? ⟨some visible.toArray,target⟩ limit := by
  let read := fun i => if limit.all (i < ·) then root.rows[i]? else none
  cases hs : visible.mapM read with
  | none => simp [select?,MomentReleaseSelection.readArray?,MomentReleaseSelection.read?,read,hs] at h
  | some slots =>
    simp [select?,MomentReleaseSelection.readArray?,MomentReleaseSelection.read?,read,hs] at h
    subst view
    have lookup (i : Nat) : slots.toArray[i]? = visible.toArray[i]?.bind read := by
      simpa using getElem?_of_mapM hs i
    simp [select?,MomentReleaseSelection.readArray?,MomentReleaseSelection.read?,lookup,read]

private theorem mapM_option_map (indices : List Nat) (read : Nat → Option α) (f : α → β) :
    indices.mapM (fun i => (read i).map f) = (indices.mapM read).map (List.map f) := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.mapM_cons,ih]
    cases read i <;> cases rest.mapM read <;> rfl

theorem MomentReleaseSelection.readArray_map (s : MomentReleaseSelection) (root : Array α)
    (limit : Option Nat) (f : α → β) :
    s.readArray? (root.map f) limit = (s.readArray? root limit).map (·.map f) := by
  let read (i : Nat) := (s.visibleToRoot.elim (some i) (fun view => view[i]?)).bind
    (fun j => if limit.all (j < ·) then root[j]? else none)
  have lookup (i : Nat) : (s.visibleToRoot.elim (some i) (fun view => view[i]?)).bind
      (fun j => if limit.all (j < ·) then (root.map f)[j]? else none) = (read i).map f := by
    unfold read
    cases s.visibleToRoot.elim (some i) (fun view => view[i]?) with
    | none => rfl
    | some j => by_cases h : limit.all (j < ·) <;> simp [h]
  simp only [readArray?,read?,show (fun i => do
    let j ← s.visibleToRoot.elim (some i) (fun view => view[i]?)
    if limit.all (j < ·) then (root.map f)[j]? else none) = fun i => (read i).map f from funext lookup]
  change Option.map List.toArray (s.targetToVisible.mapM (fun i => (read i).map f)) =
    ((s.targetToVisible.mapM read).map List.toArray).map (·.map f)
  simp only [mapM_option_map,Option.map_map,Function.comp_def,List.map_toArray]

/-- Selecting a rounded cache gives the same floats as selecting the decoder
    first, including the very same quiet NaN for each unavailable slot. -/
theorem MomentReleaseLayout.select_rounded (root : MomentReleaseLayout) (s : MomentReleaseSelection)
    (limit : Option Nat) (draw : FloatArray) :
    (do
      let cache ← root.rounded? draw
      return FloatArray.mk (← s.readArray? cache.data limit)) =
    (do
      let view ← root.select? s limit
      view.rounded? draw) := by
  have physical (rows) : ({root with rows}).physical? draw = root.physical? draw := rfl
  cases hp : root.physical? draw <;> cases hs : s.readArray? root.rows limit <;>
    simp [rounded?,select?,physical,hp,hs,MomentReleaseSelection.readArray_map]

/-- Rounded caches and physical decoders share slot selection. The kind keeps
    each consumer's numerical boundary explicit. -/
inductive MomentReleaseKind where
  | rounded
  | physical

def MomentReleaseKind.Backing : MomentReleaseKind → Type
  | .rounded => FloatArray
  | .physical => MomentReleaseLayout

structure BoundMomentRelease (Schema : Type) (kind : MomentReleaseKind) where
  schema : Schema
  backing : kind.Backing

def BoundMomentRelease.select? {kind : MomentReleaseKind} (source : BoundMomentRelease σ kind)
    (target : τ) (selection : MomentReleaseSelection) (limit : Option Nat := none) :
    Option (BoundMomentRelease τ kind) :=
  match kind,source with
  | .rounded,⟨_,slots⟩ => do
    return ⟨target,⟨← selection.readArray? slots.data limit⟩⟩
  | .physical,⟨_,layout⟩ => do
    return ⟨target, ← layout.select? selection limit⟩

end OpenDP
