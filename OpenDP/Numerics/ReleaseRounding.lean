module

public import OpenDP.Numerics
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Rational
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Exact

@[expose] public section

namespace OpenDP.Numerics

open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- Saturation is part of the release semantics, rather than a failed
    sampling attempt. This also keeps the output domain finite. -/
def maxFiniteRat : Rat :=
  (Model.toRat? (Model.posMaxFinite FloatFormat.binary64)).getD 0

theorem maxFiniteRat_real :
    (maxFiniteRat : ℝ) = Model.toReal (Model.posMaxFinite FloatFormat.binary64) :=
  Model.cast_toRat_eq_toReal _

theorem maxFiniteRat_nonneg : 0 ≤ maxFiniteRat := by
  have h := Model.toReal_posMaxFinite_nonneg FloatFormat.binary64
  rw [← maxFiniteRat_real] at h
  exact_mod_cast h

def clampRelease (q : Rat) : Rat :=
  max (-maxFiniteRat) (min maxFiniteRat q)

/-- There is no distinction between the two zeros in the release
    semantics. Canonicalize before comparing the endpoint encodings. -/
def canonicalZero (x : Binary64) : Binary64 :=
  if Model.isZero x then Model.zero FloatFormat.binary64 false else x

theorem canonicalZero_real (x : Binary64) :
    Model.toReal (canonicalZero x) = Model.toReal x := by
  unfold canonicalZero
  split
  · rename_i h
    rw [Model.toReal_zero,Model.toReal_eq_zero_of_isZero x h]
  · rfl

theorem canonicalZero_eq (x y : Binary64)
    (hx : Model.isFinite x = true) (hy : Model.isFinite y = true)
    (h : Model.toReal x = Model.toReal y) :
    canonicalZero x = canonicalZero y := by
  by_cases hz : Model.toReal x = 0
  · have hzx := (Model.isZero_eq_true_iff_toReal_eq_zero x hx).2 hz
    have hzy := (Model.isZero_eq_true_iff_toReal_eq_zero y hy).2 (h.symm.trans hz)
    simp [canonicalZero,hzx,hzy]
  · rw [Model.eq_of_toReal_eq_of_nonzero h hz]

def roundRelease (q : Rat) : Binary64 :=
  canonicalZero (Model.ofRat FloatFormat.binary64 (clampRelease q))

private theorem clamped_finite (q : Rat) :
    Model.isFinite (Model.ofRat FloatFormat.binary64 (clampRelease q)) = true := by
  apply Model.isFinite_ofRat _ (by decide)
  rw [← maxFiniteRat_real,abs_le]
  have h : -(maxFiniteRat : ℝ) ≤ (maxFiniteRat : ℝ) := by
    have hn : 0 ≤ (maxFiniteRat : ℝ) := by exact_mod_cast maxFiniteRat_nonneg
    linarith
  unfold clampRelease
  push_cast
  exact ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

/-- The reference semantics is nearest-even rounding of the saturated
    real, with zero interpreted as the canonical positive encoding. -/
noncomputable def releaseReal (x : ℝ) : ℝ :=
  Model.roundAt FloatFormat.binary64
    (max (-(maxFiniteRat : ℝ)) (min (maxFiniteRat : ℝ) x))

theorem roundRelease_real (q : Rat) :
    Model.toReal (roundRelease q) = releaseReal (q : ℝ) := by
  rw [roundRelease,canonicalZero_real,Model.toReal_ofRat_eq_roundAt _
    (by decide) (clamped_finite q)]
  simp [releaseReal,clampRelease]

theorem releaseReal_mono : Monotone releaseReal := by
  intro x y h
  exact Model.roundAt_mono _ (max_le_max le_rfl (min_le_min le_rfl h))

/-- A decision depends only on the public rounding function, not on
    the width or the history of the enclosing interval. -/
def roundReleaseInterval (lo hi : Rat) : Option Binary64 :=
  let a := roundRelease lo
  let b := roundRelease hi
  if a = b then some a else none

theorem roundReleaseInterval_sound (lo hi : Rat) (x : ℝ) (r : Binary64)
    (hl : (lo : ℝ) ≤ x) (hh : x ≤ (hi : ℝ))
    (h : roundReleaseInterval lo hi = some r) :
    Model.toReal r = releaseReal x := by
  change (if roundRelease lo = roundRelease hi then some (roundRelease lo) else none) = some r at h
  split at h
  · rename_i he
    have hr := Option.some.inj h
    subst r
    have hval := congrArg Model.toReal he
    rw [roundRelease_real,roundRelease_real] at hval
    rw [roundRelease_real]
    exact le_antisymm (releaseReal_mono hl) ((releaseReal_mono hh).trans_eq hval.symm)
  · contradiction

/-- Real equality suffices for agreement of the canonical encodings,
    including at zero. -/
theorem roundRelease_eq_of_real_eq (p q : Rat)
    (h : releaseReal (p : ℝ) = releaseReal (q : ℝ)) :
    roundRelease p = roundRelease q := by
  unfold roundRelease
  apply canonicalZero_eq _ _ (clamped_finite p) (clamped_finite q)
  rw [Model.toReal_ofRat_eq_roundAt _ (by decide) (clamped_finite p),
    Model.toReal_ofRat_eq_roundAt _ (by decide) (clamped_finite q)]
  simpa [releaseReal,clampRelease] using h

end OpenDP.Numerics
