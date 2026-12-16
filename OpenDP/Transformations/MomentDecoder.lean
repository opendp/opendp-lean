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

/-- Exact evaluation of a sparse row on decoded finite release coordinates.
    There is no floating-point accumulation or coefficient rounding. -/
def momentDecodeSparse? (z : Array Rat) : List (Nat × Rat) → Option Rat
  | [] => some 0
  | (j,q)::ws => do
    let v ← z[j]?
    let rest ← momentDecodeSparse? z ws
    return q*v+rest

/-- In-range sparse rows use the very coefficients and indices in the
    ideal view. The exact accumulator has no floating-point error. -/
theorem momentDecodeSparse_exact (z : Array Rat) (ws : List (Fin z.size × Rat)) :
    momentDecodeSparse? z (ws.map fun (j,q) => (j.val,q)) =
      some ((ws.map fun (j,q) => q*z[j.val]).sum) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rcases w with ⟨j,q⟩
    simp [momentDecodeSparse?,ih]

/-- Reject overflow of the logical view, rather than saturating an estimand.
    Successful decoding has an explicit magnitude-dependent error bound. -/
def momentDecodeWithError? (q : Rat) : Option
    { r : Float // ∃ v : Rat, decodeFloat r = some v ∧
      |v-q| ≤ momentRoundoff*|q|+momentUnderflow } :=
  if h : |q| ≤ momentMaxFinite then some ⟨momentDecodeRat q,momentDecodeRat_error q h⟩
  else none

/-- Shared native decoder for a checked block of rational view rows. -/
def momentDecodeSparseRows? (release : FloatArray) (rows : List (List (Nat × Rat))) :
    Option FloatArray := do
  let exact ← release.data.mapM decodeFloat
  let rounded ← rows.mapM fun ws => do
    let q ← momentDecodeSparse? exact ws
    return (← momentDecodeWithError? q).val
  return ⟨rounded.toArray⟩

end OpenDP
