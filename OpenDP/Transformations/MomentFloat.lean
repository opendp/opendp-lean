module

public import OpenDP.Transformations.NativeReduction
public import OpenDP.Transformations.BoundedVectorSum
public import TorchLean.Tensor.Reduce.ReduceOrder
import FloatLib.Floats.Formats.IEEE754.Native.Model
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.LeanModel.Compare
import all Init.Data.FloatArray.Basic
import FloatLib.Floats.Formats.IEEE754.Native.CanonicalArithmetic
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.MixedError.Attribute
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.DivisionSemantics
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.ExactRational
import FloatLib.Floats.Formats.IEEE754.Native.Integer.FromInt
public import OpenDP.Numerics.Interchange
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Rational

@[expose] public section

/-!
# Float moments: the dataset domain, rounding and decoding

The numerical base of the moment stack. Released coordinates are binary64; proofs read them
as rationals through `decodeFloat`, with the rounding allowances defined here.
-/

/-! ## Pairwise float folds -/

namespace OpenDP

set_option warningAsError true

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (ReductionTree)
open TorchLean.Tensor (ReduceOrder)
open scoped BigOperators

theorem momentPairwiseFold_congr {a b : Nat} (h : a = b) (u : Fin a → Float) (v : Fin b → Float)
    (hv : ∀ i, u i = v (i.cast h)) :
    ReduceOrder.pairwise.fold a (· + ·) 0 u = ReduceOrder.pairwise.fold b (· + ·) 0 v := by
  subst b
  exact congrArg _ (funext hv)

/-- Combine coordinate error budgets in L2 without an extra factor of
    dimension. The caller supplies a public upper bound on their norm. -/
theorem momentError_norm {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℝ ι) (e : ι → ℝ) (E : ℝ)
    (hE : 0 ≤ E) (he : ∀ i, |x i - y i| ≤ e i)
    (hs : ∑ i, (e i)^2 ≤ E^2) :
    ‖x - y‖ ≤ E := by
  apply (sq_le_sq₀ (norm_nonneg _) hE).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  apply le_trans _ hs
  apply Finset.sum_le_sum
  intro i _
  change (x i - y i)^2 ≤ (e i)^2
  rw [← sq_abs (x i - y i)]
  exact pow_le_pow_left₀ (abs_nonneg _) (he i) 2

end OpenDP

/-! ## Closeness of finite moment vectors -/

namespace OpenDP

set_option warningAsError true

open scoped BigOperators

private theorem zipWith_ofFn {A B C : Type} {n : Nat}
    (f : A → B → C) (x : Fin n → A) (y : Fin n → B) :
    List.zipWith f (List.ofFn x) (List.ofFn y) =
      List.ofFn (fun i => f (x i) (y i)) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.ofFn_succ, List.zipWith_cons_cons, ih]

/-- Interpret a finite native moment vector in the proof-only Euclidean
    space. Its squared distance is exactly the metric consumed by the
    existing vector Gaussian mechanism, not a second numerical metric. -/
theorem finiteMomentVector_close {n : Nat} (x y : Fin n → Float)
    (a b : Fin n → Rat) (R : Rat) (hR : 0 ≤ R)
    (hx : ∀ i, decodeFloat (x i) = some (a i))
    (hy : ∀ i, decodeFloat (y i) = some (b i))
    (h : ‖(WithLp.toLp 2 (fun i => (a i : ℝ)) : EuclideanSpace ℝ (Fin n)) -
          (WithLp.toLp 2 (fun i => (b i : ℝ)) : EuclideanSpace ℝ (Fin n))‖ ≤ (R : ℝ)) :
    floatVectorClose 2 (List.ofFn x) (List.ofFn y) R := by
  have hrad (i : Fin n) : floatCoordinateRadius (x i) (y i) = some |a i - b i| := by
    rw [floatCoordinateRadius_eq]
    change (match decodeFloat (x i), decodeFloat (y i) with
      | some a, some b => some |a-b|
      | none, none => if FloatCarrier.encode (x i) = FloatCarrier.encode (y i) then some 0 else none
      | _, _ => none) = _
    rw [hx i,hy i]
  change 0 ≤ R ∧ (List.ofFn x).length = (List.ofFn y).length ∧
    floatVectorCompatible (List.ofFn x) (List.ofFn y) ∧
    floatVectorCost 2 (List.ofFn x) (List.ofFn y) ≤ R^2
  refine ⟨hR,by simp,?_,?_⟩
  · intro u v hm
    change (u,v) ∈ List.zipWith Prod.mk (List.ofFn x) (List.ofFn y) at hm
    rw [zipWith_ofFn] at hm
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hm
    cases hi
    rw [hrad]
    rfl
  · unfold floatVectorCost
    rw [zipWith_ofFn, List.sum_ofFn]
    have he (i : Fin n) : floatCoordinateCost (x i) (y i)^2 = (a i - b i)^2 := by
      rw [floatCoordinateCost, hrad]
      change |a i - b i|^2 = _
      exact sq_abs _
    simp_rw [he]
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [EuclideanSpace.real_norm_sq_eq] at hs
    change (∑ i, ((a i : ℝ) - (b i : ℝ))^2) ≤ (R : ℝ)^2 at hs
    exact_mod_cast hs

end OpenDP

/-! ## The moment dataset domain -/

namespace OpenDP

set_option warningAsError true

open FloatLib.Floats.Formats.BinaryInterchange
open scoped BigOperators

private theorem decodedFloat_not_nan (x : Float) (q : Rat)
    (h : decodeFloat x = some q) : x.isNaN = false := by
  have hf := (nativeFloat_decode_real x q h).1
  have hn := Model.isNaN_eq_false_of_isFinite_eq_true _ hf
  have hmodel : Numerics.ofFloat x = Model.ofFloatModel x.toModel := by
    change Model.ofNatBits (Model.toNatBits (Model.ofFloatModel x.toModel)) = _
    exact Model.ofNatBits_toNatBits _
  rw [hmodel, ← Model.isNaN_toModel (by decide), Model.toModel_ofFloatModel] at hn
  exact hn

/-- A public upper bound on the number of rows, independent of whether
    the exact row count is public. This restricts the existing vector
    domain and retains its multiset adjacency. -/
structure MomentDatasetDomain (D : Type) where
  vector : VectorDomain D
  maxRows : Nat
  deriving DecidableEq

def momentDatasetDomain (domain : D) (n : Nat) (fixed : Bool) : MomentDatasetDomain D :=
  ⟨⟨domain, if fixed then some n else none⟩,n⟩

/-- One backend invocation returns a fixed-width array, not a function
    which may rerun the backend once per coordinate. -/
abbrev MomentOutput (k : Nat) := {v : Array Float // v.size = k}

def momentOutputAt (v : MomentOutput k) (i : Fin k) : Float :=
  v.val[i.val]'(by rw [v.property]; exact i.isLt)

theorem momentOutput_toList (v : MomentOutput k) :
    v.val.toList = List.ofFn (momentOutputAt v) := by
  apply List.ext_getElem
  · simp [v.property]
  · intro i hi hj
    simp [momentOutputAt]

end OpenDP

/-! ## Native float products -/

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

/-! ## Scaled monomials and rounding constants -/

namespace OpenDP

set_option warningAsError true

open FloatLib.Floats.Formats.BinaryInterchange
open scoped BigOperators

/-- One publicly selected coordinate of a moment workload. The scale
    supplies count/mass, precision allocation, and public constants.
    Repeated indices represent powers; weight is an ordinary row field.
    The constructor may restrict the degree without changing the kernel. -/
structure MomentMonomial (I : Type) where
  scale : Float
  factors : List I

def MomentMonomial.exact (t : MomentMonomial I) (row : I → Rat) : Rat :=
  t.factors.foldl (fun acc i => acc * row i) ((decodeFloat t.scale).getD 0)

/-- Public rational constants for binary64's mixed multiplication error. -/
def momentRoundoff : Rat := 1 / 2^53
def momentUnderflow : Rat := 1 / 2^1075
def momentMaxFinite : Rat := (2^53 - 1) * 2^971

theorem momentRoundoff_real :
    (momentRoundoff : ℝ) = Model.unitRoundoffIn FloatFormat.binary64 .nearest := by
  symm
  norm_num [momentRoundoff, Model.unitRoundoffIn, Model.IEEERoundingMode.halfUlps,
    Model.unitRoundoffAt_eq, FloatFormat.binary64]

theorem momentUnderflow_real :
    (momentUnderflow : ℝ) = Model.underflowErrorIn FloatFormat.binary64 .nearest := by
  rw [Model.underflowErrorIn_nearest, Model.underflowErrorAt_eq]
  change (↑(1 / 2^1075 : Rat) : ℝ) = (2 : ℝ) ^ (-1075 : Int)
  rw [zpow_neg]
  push_cast
  exact one_div _

theorem momentMaxFinite_real :
    (momentMaxFinite : ℝ) = (Model.posMaxFinite FloatFormat.binary64).toReal := by
  symm
  rw [Model.toReal_posMaxFinite_of_eq .binary64 (significand := 9007199254740991)
    (exponent := 971) (by decide) (by decide)]
  set_option exponentiation.threshold 2048 in
    norm_num [momentMaxFinite]

/-- Addition of finite native values has relative error, including
    subnormal results, and needs no separate underflow term. -/
theorem nativeMomentAdd_error (x y : Float) (a b : Rat)
    (ha : decodeFloat x = some a) (hb : decodeFloat y = some b)
    (hlimit : |a+b| ≤ momentMaxFinite) :
    ∃ q : Rat, decodeFloat (x+y) = some q ∧
      |q-(a+b)| ≤ momentRoundoff * |a+b| := by
  obtain ⟨hx,hxr⟩ := nativeFloat_decode_real x a ha
  obtain ⟨hy,hyr⟩ := nativeFloat_decode_real y b hb
  have hr : |(Numerics.ofFloat x).toReal + (Numerics.ofFloat y).toReal| ≤
      (Model.posMaxFinite FloatFormat.binary64).toReal := by
    rw [hxr,hyr,← momentMaxFinite_real]
    exact_mod_cast hlimit
  have hf : (Numerics.ofFloat (x+y)).isFinite = true := by
    rw [nativeFloatAdd]
    exact (Model.add_finite_roundAt (mode := .nearest) (by decide) hx hy hr).1
  obtain ⟨q,hq,hqr⟩ := nativeFloat_decode_of_finite _ hf
  have he := Model.abs_toReal_add_sub_le_mode (mode := .nearest) (by decide) hx hy hr
  rw [← nativeFloatAdd,hqr,hxr,hyr,← momentRoundoff_real] at he
  exact ⟨q,hq,by exact_mod_cast he⟩

/-- An occupancy count is converted with a native integer cast, not a
    rational conversion or a rounded sum of arbitrary weights. -/
theorem nativeCount_decode (n : UInt64) (hn : n.toNat ≤ 2^53) :
    decodeFloat n.toFloat = some (n.toNat : Rat) := by
  have hmodel : Numerics.ofFloat n.toFloat = Model.ofRat FloatFormat.binary64 (n.toNat : Rat) := by
    have h : Numerics.ofFloat n.toFloat = Model.ofFloatModel n.toFloat.toModel := by
      change Model.ofNatBits (Model.toNatBits (Model.ofFloatModel n.toFloat.toModel)) = _
      exact Model.ofNatBits_toNatBits _
    rw [h]
    change Model.ofFloatModel (Float.Model.pack
      (Float.Model.UnpackedFloat.ofInt Float.Model.Format.binary64 (n.toNat : Int))) = _
    rw [Model.ofFloatModel_pack]
    change Model.ofModel FloatFormat.binary64
      (Float.Model.UnpackedFloat.ofInt FloatFormat.binary64.toModel (n.toNat : Int)) = _
    rw [Model.ofModel_ofInt_eq_roundRat FloatFormat.binary64 (by decide)]
    have hcast : ((n.toNat : Int) : Rat) = (n.toNat : Rat) := by norm_cast
    rw [hcast,FloatLib.Numerics.SignedRat.negative_ofRat]
    have hnonneg : ¬ (n.toNat : Rat) < 0 := not_lt.mpr (Nat.cast_nonneg _)
    simp only [hnonneg,decide_false,Rat.num_natCast,Int.natAbs_natCast,Rat.den_natCast]
    simpa using Model.roundRat_eq_ofRat FloatFormat.binary64 false n.toNat 1
      (by decide) (fun _ => rfl)
  change (Numerics.ofFloat n.toFloat).toRat? = _
  rw [hmodel]
  apply Model.toRat?_ofRat_natCast (by decide)
  · change (n.toNat : ℝ) ≤ 2^53
    exact_mod_cast hn
  · rw [← momentMaxFinite_real]
    have hmax : (2^53 : Rat) ≤ momentMaxFinite := by
      set_option exponentiation.threshold 2048 in
        norm_num [momentMaxFinite]
    exact_mod_cast (show (n.toNat : Rat) ≤ momentMaxFinite from
      (by exact_mod_cast hn : (n.toNat : Rat) ≤ 2^53).trans hmax)

end OpenDP

/-! ## Decoding released floats -/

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

/-- Reject overflow of the logical view, rather than saturating an estimand.
    Successful decoding has an explicit magnitude-dependent error bound. -/
def momentDecodeWithError? (q : Rat) : Option
    { r : Float // ∃ v : Rat, decodeFloat r = some v ∧
      |v-q| ≤ momentRoundoff*|q|+momentUnderflow } :=
  if h : |q| ≤ momentMaxFinite then some ⟨momentDecodeRat q,momentDecodeRat_error q h⟩
  else none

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

private theorem mapM_option_map (indices : List Nat) (read : Nat → Option α) (f : α → β) :
    indices.mapM (fun i => (read i).map f) = (indices.mapM read).map (List.map f) := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.mapM_cons,ih]
    cases read i <;> cases rest.mapM read <;> rfl

set_option maxHeartbeats 1000000 in
/-- A vector of exact coordinates needs only one rounding allowance per
    coordinate, independent of the exact arithmetic used to obtain them. -/
theorem momentRoundedVector_error {k : Nat} (v : Fin k → Rat) (M K : Rat)
    (hmag : ∀ i, |v i| ≤ M) (hlimit : M ≤ momentMaxFinite)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hk : (k : Rat) ≤ K^2) :
    ∃ q : Fin k → Rat,
      (∀ i, decodeFloat (momentDecodeRat (v i)) = some (q i)) ∧
      ‖(WithLp.toLp 2 (fun i => (q i : ℝ)) : EuclideanSpace ℝ (Fin k)) -
        WithLp.toLp 2 (fun i => (v i : ℝ))‖ ≤
          ((K*(momentRoundoff*M+momentUnderflow) : Rat) : ℝ) := by
  let e := momentRoundoff*M+momentUnderflow
  have he : 0 ≤ e := by
    dsimp [e]
    exact add_nonneg (mul_nonneg (by norm_num [momentRoundoff]) hM) (by
      unfold momentUnderflow; positivity)
  have hc (i : Fin k) := momentDecodeRat_error (v i) ((hmag i).trans hlimit)
  choose q hq herror using hc
  refine ⟨q,hq,?_⟩
  have hE : 0 ≤ K*e := mul_nonneg hK he
  change _ ≤ ((K*e : Rat) : ℝ)
  apply momentError_norm _ _ (fun _ => (e : ℝ)) ((K*e : Rat) : ℝ)
    (by exact_mod_cast hE)
  · intro i
    change |(q i : ℝ)-(v i : ℝ)| ≤ (e : ℝ)
    have hround : 0 ≤ momentRoundoff := by norm_num [momentRoundoff]
    have hmul : momentRoundoff * |v i| ≤ momentRoundoff*M :=
      mul_le_mul_of_nonneg_left (hmag i) hround
    have hb : |q i-v i| ≤ e := (herror i).trans (add_le_add hmul (le_refl momentUnderflow))
    exact_mod_cast hb
  · have hbudget : (k : Rat)*e^2 ≤ (K*e)^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hk (sq_nonneg e)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact_mod_cast hbudget

end OpenDP
