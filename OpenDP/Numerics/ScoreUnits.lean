module

public import OpenDP.Numerics
public import FloatLib.Floats.Formats.BinaryInterchange.Dyadic.Decode

@[expose] public section

namespace OpenDP.Numerics

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics

set_option warningAsError true
set_option exponentiation.threshold 2048

/-- A common unit for finite binary32 and binary64 scores, including
    subnormals. The resulting integers are internal, not ABI types. -/
def scoreUnit : Rat := (2 : Rat) ^ (-1074 : Int)

def dyadicScoreUnits (d : FloatLib.Numerics.Dyadic) : Int :=
  d.signedSignificand * (2 : Int) ^ (d.exponent + 1074).toNat

theorem dyadicScoreUnits_exact (d : FloatLib.Numerics.Dyadic)
    (h : -1074 ≤ d.exponent) :
    (dyadicScoreUnits d : Rat) * scoreUnit = d.toRat := by
  unfold dyadicScoreUnits scoreUnit FloatLib.Numerics.Dyadic.toRat
  push_cast
  rw [Rat.ofInt_eq_cast]
  have he : ((d.exponent + 1074).toNat : Int) = d.exponent + 1074 :=
    Int.toNat_of_nonneg (by omega)
  rw [mul_assoc, ← zpow_natCast (2 : Rat), ← zpow_add₀ (by norm_num : (2 : Rat) ≠ 0), he]
  congr 2
  omega

def modelScoreUnits {fmt : FloatFormat} (x : Model fmt) : Option Int :=
  (Model.toDyadic? x).map dyadicScoreUnits

/-- Exact decoding at the binary64 subnormal unit. The format
    conditions are public constants for the two supported carriers. -/
theorem modelScoreUnits_exact {fmt : FloatFormat} (x : Model fmt)
    (hi : fmt.isIEEE = true)
    (hs : -1074 ≤ FloatFormat.ieeeMinSubnormalExponent fmt)
    (ho : FloatFormat.ieeeNormalMantissaExpOffset fmt ≤ 1075) :
    (modelScoreUnits x).map (fun z => (z : Rat)*scoreUnit) = Model.toRat? x := by
  unfold modelScoreUnits Model.toRat?
  cases hd : Model.toDyadic? x with
  | none => rfl
  | some d =>
    have he : Model.ieeeToDyadic? x = some d := by
      simpa only [Model.toDyadic?,hi,ite_true] using hd
    have h : -1074 ≤ d.exponent := by
      rcases Model.ieeeToDyadic?_eq_some_cases he with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨hn,rfl⟩
      · change -1074 ≤ (0 : Int)
        omega
      · exact hs
      · change -1074 ≤ (Model.expField x : Int) -
          (FloatFormat.ieeeNormalMantissaExpOffset fmt : Int)
        omega
    exact congrArg some (dyadicScoreUnits_exact d h)

theorem binary64ScoreUnits_exact (x : Model FloatFormat.binary64) :
    (modelScoreUnits x).map (fun z => (z : Rat)*scoreUnit) = Model.toRat? x :=
  modelScoreUnits_exact x (by decide) (by decide) (by decide)

theorem binary32ScoreUnits_exact (x : Model FloatFormat.binary32) :
    (modelScoreUnits x).map (fun z => (z : Rat)*scoreUnit) = Model.toRat? x :=
  modelScoreUnits_exact x (by decide) (by decide) (by decide)

theorem scoreUnit_pos : 0 < scoreUnit := by
  unfold scoreUnit
  positivity

end OpenDP.Numerics
