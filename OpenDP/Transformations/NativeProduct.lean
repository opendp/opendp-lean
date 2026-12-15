module

public import OpenDP.Transformations.NativeReduction
import FloatLib.Floats.Formats.IEEE754.Native.CanonicalArithmetic
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.MixedError.Attribute
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.DivisionSemantics

@[expose] public section

namespace OpenDP

set_option warningAsError true

open FloatLib.Floats.Formats.BinaryInterchange

/-- Native multiplication follows the same nearest-even model as addition. -/
theorem nativeFloatMul (x y : Float) :
    Numerics.ofFloat (x * y) = Model.mul (Numerics.ofFloat x) (Numerics.ofFloat y) := by
  have encode (z : Float) : Numerics.ofFloat z = Model.ofFloatModel z.toModel := by
    change Model.ofNatBits (Model.toNatBits (Model.ofFloatModel z.toModel)) = _
    exact Model.ofNatBits_toNatBits _
  rw [encode (x * y), encode x, encode y]
  change Model.ofFloatModel (Float.Model.mul x.toModel y.toModel) = _
  rw [Float.Model.mul, Model.ofFloatModel_pack]
  have h := Model.mul_eq_ofModel_mul (by decide)
    (Model.isModelCanonical_ofFloatModel x.toModel)
    (Model.isModelCanonical_ofFloatModel y.toModel)
  rw [Model.toModel_ofFloatModel, Model.toModel_ofFloatModel] at h
  exact h.symm

/-- A product within the finite range has a finite decoded result.
    Unlike addition, multiplication needs an absolute underflow term. -/
theorem nativeFloatMul_error (x y : Float) (a b : Rat)
    (ha : decodeFloat x = some a) (hb : decodeFloat y = some b)
    (hlimit : |(a : ℝ) * (b : ℝ)| ≤
      (Model.posMaxFinite FloatFormat.binary64).toReal) :
    ∃ q : Rat, decodeFloat (x * y) = some q ∧
      |(q : ℝ) - (a : ℝ) * (b : ℝ)| ≤
        Model.unitRoundoffIn FloatFormat.binary64 .nearest * |(a : ℝ) * (b : ℝ)| +
        Model.underflowErrorIn FloatFormat.binary64 .nearest := by
  obtain ⟨hx,hxr⟩ := nativeFloat_decode_real x a ha
  obtain ⟨hy,hyr⟩ := nativeFloat_decode_real y b hb
  have hr : |(Numerics.ofFloat x).toReal * (Numerics.ofFloat y).toReal| ≤
      (Model.posMaxFinite FloatFormat.binary64).toReal := by
    rwa [hxr,hyr]
  have hf : (Numerics.ofFloat (x * y)).isFinite = true := by
    rw [nativeFloatMul]
    exact (Model.mul_finite_roundAt (mode := .nearest) (by decide) hx hy hr).1
  obtain ⟨q,hq,hqr⟩ := nativeFloat_decode_of_finite _ hf
  refine ⟨q,hq,?_⟩
  have he := Model.abs_toReal_mul_sub_le_mode (mode := .nearest) (by decide) hx hy hr
  rwa [← nativeFloatMul,hqr,hxr,hyr] at he

/-- An approximate product of two bounded inputs. These are public bounds
    used both to certify the next multiplication and the final reduction. -/
theorem nativeFloatMul_bounded (x y : Float) (a b : Rat) (A B : ℝ)
    (ha : decodeFloat x = some a) (hb : decodeFloat y = some b)
    (hA : |(a : ℝ)| ≤ A) (hB : |(b : ℝ)| ≤ B)
    (hlimit : A * B ≤ (Model.posMaxFinite FloatFormat.binary64).toReal) :
    ∃ q : Rat, decodeFloat (x * y) = some q ∧
      |(q : ℝ) - (a : ℝ) * (b : ℝ)| ≤
        Model.unitRoundoffIn FloatFormat.binary64 .nearest * (A * B) +
        Model.underflowErrorIn FloatFormat.binary64 .nearest ∧
      |(q : ℝ)| ≤
        A * B + Model.unitRoundoffIn FloatFormat.binary64 .nearest * (A * B) +
        Model.underflowErrorIn FloatFormat.binary64 .nearest := by
  have hp : |(a : ℝ) * (b : ℝ)| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul hA hB (abs_nonneg _) ((abs_nonneg _).trans hA)
  obtain ⟨q,hq,he⟩ := nativeFloatMul_error x y a b ha hb (hp.trans hlimit)
  have he' := he.trans (add_le_add
    (mul_le_mul_of_nonneg_left hp
      (Model.unitRoundoffIn_pos FloatFormat.binary64 .nearest).le) le_rfl)
  refine ⟨q,hq,he',?_⟩
  calc
    |(q : ℝ)| ≤ |(q : ℝ) - (a : ℝ) * (b : ℝ)| + |(a : ℝ) * (b : ℝ)| := by
      simpa only [sub_add_cancel] using abs_add_le
        ((q : ℝ) - (a : ℝ) * (b : ℝ)) ((a : ℝ) * (b : ℝ))
    _ ≤ _ := by linarith

/-- The finite division used by normalization has the same native
    binary64 semantics as the FloatLib quotient. -/
theorem nativeFloatDiv (x y : Float) :
    Numerics.ofFloat (x / y) = Model.div (Numerics.ofFloat x) (Numerics.ofFloat y) := by
  have encode (z : Float) : Numerics.ofFloat z = Model.ofFloatModel z.toModel := by
    change Model.ofNatBits (Model.toNatBits (Model.ofFloatModel z.toModel)) = _
    exact Model.ofNatBits_toNatBits _
  rw [encode (x / y), encode x, encode y]
  change Model.ofFloatModel (Float.Model.div x.toModel y.toModel) = _
  rw [Float.Model.div, Model.ofFloatModel_pack]
  have h := Model.div_eq_ofModel_div (by decide)
    (Model.isModelCanonical_ofFloatModel x.toModel)
    (Model.isModelCanonical_ofFloatModel y.toModel)
  rw [Model.toModel_ofFloatModel, Model.toModel_ofFloatModel] at h
  exact h.symm

theorem nativeFloatSub (x y : Float) (hy : (Numerics.ofFloat y).isFinite = true) :
    Numerics.ofFloat (x - y) = Model.sub (Numerics.ofFloat x) (Numerics.ofFloat y) := by
  have encode (z : Float) : Numerics.ofFloat z = Model.ofFloatModel z.toModel := by
    change Model.ofNatBits (Model.toNatBits (Model.ofFloatModel z.toModel)) = _
    exact Model.ofNatBits_toNatBits _
  rw [encode (x - y), encode x, encode y]
  change Model.ofFloatModel (Float.Model.sub x.toModel y.toModel) = _
  rw [Float.Model.sub, Model.ofFloatModel_pack]
  have hyn : (Model.ofFloatModel y.toModel).isNaN = false := by
    rw [← encode y]
    exact Model.isNaN_eq_false_of_isFinite_eq_true _ hy
  have h := Model.sub_eq_ofModel_sub_of_not_isNaN_right (by decide)
    (Model.isModelCanonical_ofFloatModel x.toModel) hyn
  rw [Model.toModel_ofFloatModel, Model.toModel_ofFloatModel] at h
  exact h.symm

theorem nativeFloatDiv_error (x y : Float) (a b : Rat)
    (ha : decodeFloat x = some a) (hb : decodeFloat y = some b)
    (hb0 : b ≠ 0)
    (hlimit : |(a : ℝ) / (b : ℝ)| ≤
      (Model.posMaxFinite FloatFormat.binary64).toReal) :
    ∃ q : Rat, decodeFloat (x / y) = some q ∧
      |(q : ℝ) - (a : ℝ) / (b : ℝ)| ≤
        Model.unitRoundoffIn FloatFormat.binary64 .nearest * |(a : ℝ) / (b : ℝ)| +
        Model.underflowErrorIn FloatFormat.binary64 .nearest := by
  obtain ⟨hx,hxr⟩ := nativeFloat_decode_real x a ha
  obtain ⟨hy,hyr⟩ := nativeFloat_decode_real y b hb
  have hy0 : (Numerics.ofFloat y).isZero = false := by
    cases hzero : (Numerics.ofFloat y).isZero with
    | false => rfl
    | true =>
      have hz := Model.toReal_eq_zero_of_isZero _ hzero
      rw [hyr] at hz
      exact False.elim (hb0 (by exact_mod_cast hz))
  have hr : |(Numerics.ofFloat x).toReal / (Numerics.ofFloat y).toReal| ≤
      (Model.posMaxFinite FloatFormat.binary64).toReal := by
    rwa [hxr,hyr]
  have hf := Model.isFinite_div_of_abs_div_le_posMaxFinite
    (Numerics.ofFloat x) (Numerics.ofFloat y) (by decide) hx hy hy0 hr
  obtain ⟨q,hq,hqr⟩ := nativeFloat_decode_of_finite (x / y)
    (by rw [nativeFloatDiv]; exact hf)
  have he := Model.abs_roundAt_sub_le_mode FloatFormat.binary64
    ((Numerics.ofFloat x).toReal / (Numerics.ofFloat y).toReal) .nearest
  rw [← Model.toReal_div_eq_roundAt _ _ (by decide) hy hf,
    ← nativeFloatDiv,hqr,hxr,hyr] at he
  exact ⟨q,hq,he⟩

theorem nativeFloatSub_error (x y : Float) (a b : Rat)
    (ha : decodeFloat x = some a) (hb : decodeFloat y = some b)
    (hlimit : |(a : ℝ) - (b : ℝ)| ≤
      (Model.posMaxFinite FloatFormat.binary64).toReal) :
    ∃ q : Rat, decodeFloat (x - y) = some q ∧
      |(q : ℝ) - ((a : ℝ) - (b : ℝ))| ≤
        Model.unitRoundoffIn FloatFormat.binary64 .nearest * |(a : ℝ) - (b : ℝ)| := by
  obtain ⟨hx,hxr⟩ := nativeFloat_decode_real x a ha
  obtain ⟨hy,hyr⟩ := nativeFloat_decode_real y b hb
  have hr : |(Numerics.ofFloat x).toReal - (Numerics.ofFloat y).toReal| ≤
      (Model.posMaxFinite FloatFormat.binary64).toReal := by
    rwa [hxr,hyr]
  have hf : (Numerics.ofFloat (x-y)).isFinite = true := by
    rw [nativeFloatSub x y hy]
    exact (Model.sub_finite_roundAt (mode := .nearest) (by decide) hx hy hr).1
  obtain ⟨q,hq,hqr⟩ := nativeFloat_decode_of_finite _ hf
  have he := Model.abs_toReal_sub_sub_le_mode (mode := .nearest) (by decide) hx hy hr
  rw [← nativeFloatSub x y hy,hqr,hxr,hyr] at he
  exact ⟨q,hq,he⟩

end OpenDP
