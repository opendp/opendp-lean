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

/-- Decode a finite physical draw into logical slots. The quiet NaN is an
    unavailability marker in the retained summary, never a numeric estimate.
    A finite selected subset can still be read at the same rounding boundary. -/
def momentDecodeSparseSlots? (release : FloatArray) (rows : List (List (Nat × Rat))) :
    Option FloatArray := do
  let exact ← release.data.mapM decodeFloat
  return ⟨(rows.map fun row => (momentRoundSparse? exact row).getD momentUnavailableSlot).toArray⟩

/-- Shared native decoder for a checked block of rational view rows. -/
def momentDecodeSparseRows? (release : FloatArray) (rows : List (List (Nat × Rat))) :
    Option FloatArray := do
  let exact ← release.data.mapM decodeFloat
  let rounded ← rows.mapM (momentRoundSparse? exact)
  return ⟨rounded.toArray⟩

end OpenDP
