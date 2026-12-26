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

/-! ## L2 error budgets -/

namespace OpenDP

set_option warningAsError true

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (ReductionTree)
open TorchLean.Tensor (ReduceOrder)
open scoped BigOperators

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
