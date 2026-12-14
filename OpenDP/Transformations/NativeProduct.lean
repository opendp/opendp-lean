module

public import OpenDP.Transformations.NativeReduction
import FloatLib.Floats.Formats.IEEE754.Native.CanonicalArithmetic
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.MixedError.Attribute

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

end OpenDP
