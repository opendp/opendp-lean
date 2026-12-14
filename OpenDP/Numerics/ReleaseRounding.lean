module

public import OpenDP.Numerics
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Rational
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Exact

@[expose] public section

namespace OpenDP.Numerics

open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- A release format has the usual IEEE nearest-even semantics. This
    restriction is needed by the existing FloatLib rounding theorems. -/
abbrev ReleaseFormat := { f : FloatFormat // f.isIEEE = true }

def release64 : ReleaseFormat := ⟨FloatFormat.binary64, by decide⟩
def release32 : ReleaseFormat := ⟨FloatFormat.binary32, by decide⟩

/-- Saturation is part of the release semantics, rather than a failed
    sampling attempt. This also keeps the output domain finite. -/
def maxFiniteRat (fmt : ReleaseFormat) : Rat :=
  (Model.toRat? (Model.posMaxFinite fmt.val)).getD 0

theorem maxFiniteRat_real (fmt : ReleaseFormat) :
    (maxFiniteRat fmt : ℝ) = Model.toReal (Model.posMaxFinite fmt.val) :=
  Model.cast_toRat_eq_toReal _

theorem maxFiniteRat_nonneg (fmt : ReleaseFormat) : 0 ≤ maxFiniteRat fmt := by
  have h := Model.toReal_posMaxFinite_nonneg fmt.val
  rw [← maxFiniteRat_real fmt] at h
  exact_mod_cast h

def clampRelease (fmt : ReleaseFormat) (q : Rat) : Rat :=
  max (-maxFiniteRat fmt) (min (maxFiniteRat fmt) q)

/-- There is no distinction between the two zeros in the release
    semantics. Canonicalize before comparing the endpoint encodings. -/
def canonicalZero {fmt : FloatFormat} (x : Model fmt) : Model fmt :=
  if Model.isZero x then Model.zero fmt false else x

theorem canonicalZero_real {fmt : FloatFormat} (x : Model fmt) :
    Model.toReal (canonicalZero x) = Model.toReal x := by
  unfold canonicalZero
  split
  · rename_i h
    rw [Model.toReal_zero,Model.toReal_eq_zero_of_isZero x h]
  · rfl

theorem canonicalZero_eq {fmt : FloatFormat} (x y : Model fmt)
    (hx : Model.isFinite x = true) (hy : Model.isFinite y = true)
    (h : Model.toReal x = Model.toReal y) :
    canonicalZero x = canonicalZero y := by
  by_cases hz : Model.toReal x = 0
  · have hzx := (Model.isZero_eq_true_iff_toReal_eq_zero x hx).2 hz
    have hzy := (Model.isZero_eq_true_iff_toReal_eq_zero y hy).2 (h.symm.trans hz)
    simp [canonicalZero,hzx,hzy]
  · rw [Model.eq_of_toReal_eq_of_nonzero h hz]

def roundRelease (fmt : ReleaseFormat) (q : Rat) : Model fmt.val :=
  canonicalZero (Model.ofRat fmt.val (clampRelease fmt q))

private theorem clamped_finite (fmt : ReleaseFormat) (q : Rat) :
    Model.isFinite (Model.ofRat fmt.val (clampRelease fmt q)) = true := by
  apply Model.isFinite_ofRat _ fmt.property
  rw [← maxFiniteRat_real fmt,abs_le]
  have h : -(maxFiniteRat fmt : ℝ) ≤ (maxFiniteRat fmt : ℝ) := by
    have hn : 0 ≤ (maxFiniteRat fmt : ℝ) := by exact_mod_cast maxFiniteRat_nonneg fmt
    linarith
  unfold clampRelease
  push_cast
  exact ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

/-- The reference semantics is nearest-even rounding of the saturated
    real, with zero interpreted as the canonical positive encoding. -/
noncomputable def releaseReal (fmt : ReleaseFormat) (x : ℝ) : ℝ :=
  Model.roundAt fmt.val
    (max (-(maxFiniteRat fmt : ℝ)) (min (maxFiniteRat fmt : ℝ) x))

theorem roundRelease_real (fmt : ReleaseFormat) (q : Rat) :
    Model.toReal (roundRelease fmt q) = releaseReal fmt (q : ℝ) := by
  rw [roundRelease,canonicalZero_real,Model.toReal_ofRat_eq_roundAt _
    fmt.property (clamped_finite fmt q)]
  simp [releaseReal,clampRelease]

theorem releaseReal_mono (fmt : ReleaseFormat) :
    Monotone (fun x => releaseReal fmt x) := by
  intro x y h
  exact Model.roundAt_mono _ (max_le_max le_rfl (min_le_min le_rfl h))

/-- A decision depends only on the public rounding function, not on
    the width or the history of the enclosing interval. -/
def roundReleaseInterval (fmt : ReleaseFormat) (lo hi : Rat) : Option (Model fmt.val) :=
  let a := roundRelease fmt lo
  let b := roundRelease fmt hi
  if a = b then some a else none

theorem roundReleaseInterval_sound (fmt : ReleaseFormat) (lo hi : Rat) (x : ℝ)
     (r : Model fmt.val)
    (hl : (lo : ℝ) ≤ x) (hh : x ≤ (hi : ℝ))
    (h : roundReleaseInterval fmt lo hi = some r) :
    Model.toReal r = releaseReal fmt x := by
  change (if roundRelease fmt lo = roundRelease fmt hi then some (roundRelease fmt lo) else none) = some r at h
  split at h
  · rename_i he
    have hr := Option.some.inj h
    subst r
    have hval := congrArg Model.toReal he
    rw [roundRelease_real fmt lo,roundRelease_real fmt hi] at hval
    rw [roundRelease_real fmt lo]
    exact le_antisymm (releaseReal_mono fmt hl) ((releaseReal_mono fmt hh).trans_eq hval.symm)
  · contradiction

/-- Real equality suffices for agreement of the canonical encodings,
    including at zero. -/
theorem roundRelease_eq_of_real_eq (fmt : ReleaseFormat) (p q : Rat)
    (h : releaseReal fmt (p : ℝ) = releaseReal fmt (q : ℝ)) :
    roundRelease fmt p = roundRelease fmt q := by
  unfold roundRelease
  apply canonicalZero_eq _ _ (clamped_finite fmt p) (clamped_finite fmt q)
  rw [Model.toReal_ofRat_eq_roundAt _ fmt.property (clamped_finite fmt p),
    Model.toReal_ofRat_eq_roundAt _ fmt.property (clamped_finite fmt q)]
  simpa [releaseReal,clampRelease] using h

end OpenDP.Numerics
