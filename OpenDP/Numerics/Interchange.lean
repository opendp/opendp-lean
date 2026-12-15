module

public import OpenDP.Numerics.Definitions
public import FloatLib.Floats.Formats.IEEE754.Native.Model

@[expose] public section

namespace OpenDP.Numerics

open FloatLib.Floats.Formats.BinaryInterchange

/-- The native encoding preserves every non-NaN model word, including
    signed zeros, subnormals and infinities. Lean canonicalizes NaNs. -/
theorem ofFloat_toFloat (x : Binary64) (hx : Model.isNaN x = false) :
    ofFloat (toFloat x) = x := by
  have hw : x.toNatBits.toUInt64.toBitVec = Model.toModelBits x := by
    let bits : BitVec 64 := x.bits
    change BitVec.ofNat 64 bits.toNat = bits
    apply BitVec.toNat_inj.mp
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bits.isLt]
  have hc : Model.IsModelCanonical x := by
    constructor
    intro he hm
    have he' : Model.expField x = FloatFormat.expAllOnesNat FloatFormat.binary64 := by
      rw [← Model.unpackExponent_toNat x,he,Model.toNat_neg_one_exponentBits]
    have hm' : Model.fracField x ≠ 0 := by
      intro h
      apply hm
      apply BitVec.toNat_inj.mp
      rw [Model.unpackMantissa_toNat x,h,BitVec.toNat_zero]
    have hn : Model.isNaN x = true := by
      change Model.IEEE.isNaN x = true
      simp [Model.IEEE.isNaN,he',hm']
    rw [hx] at hn
    contradiction
  calc
    ofFloat (toFloat x) =
        Model.ofFloatModel (Float.Model.ofBits x.toNatBits.toUInt64) :=
      Model.ofNatBits_toNatBits _
    _ = Model.ofFloatModel (Model.toFloatModel x) := by
      unfold Float.Model.ofBits Model.toFloatModel Model.toModel
      rw [hw]
      rfl
    _ = x := (Model.ofFloatModel_toFloatModel x).trans (Model.canonicalizeModel_eq_self x hc)

end OpenDP.Numerics
