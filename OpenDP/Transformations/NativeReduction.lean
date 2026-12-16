module

public import OpenDP.Transformations.FloatReduction
public import OpenDP.Transformations.FloatBounds
public import OpenDP.Transformations.BoundedFloatSum
import FloatLib.Floats.Formats.IEEE754.Native.CanonicalArithmetic
import FloatLib.Numerics.Exact.Dyadic.Arithmetic.Proof
import all Init.Data.FloatArray.Basic

@[expose] public section

namespace OpenDP

set_option warningAsError true

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (ReductionTree)

private theorem nativeFloatModel (x : Float) :
    Numerics.ofFloat x = Model.ofFloatModel x.toModel := by
  change Model.ofNatBits (Model.toNatBits (Model.ofFloatModel x.toModel)) = _
  exact Model.ofNatBits_toNatBits _

/-- Native addition follows the nearest-even model, including exceptional
    results. This uses canonical native words rather than configured storage. -/
theorem nativeFloatAdd (x y : Float) :
    Numerics.ofFloat (x + y) = Model.add (Numerics.ofFloat x) (Numerics.ofFloat y) := by
  rw [nativeFloatModel (x + y), nativeFloatModel x, nativeFloatModel y]
  change Model.ofFloatModel (Float.Model.add x.toModel y.toModel) = _
  rw [Float.Model.add, Model.ofFloatModel_pack]
  have h := Model.add_eq_ofModel_add (by decide)
    (Model.isModelCanonical_ofFloatModel x.toModel)
    (Model.isModelCanonical_ofFloatModel y.toModel)
  rw [Model.toModel_ofFloatModel, Model.toModel_ofFloatModel] at h
  exact h.symm

/-- Any native addition tree has exactly the encoded evaluation of that
    schedule. A packed kernel must separately establish its schedule. -/
theorem nativeReduction_eq (t : ReductionTree Float) :
    Numerics.ofFloat (t.eval (· + ·) id) =
      (t.map Numerics.ofFloat).eval Model.add id := by
  induction t with
  | leaf x => rfl
  | node a b ha hb =>
    simp only [ReductionTree.eval, ReductionTree.map, nativeFloatAdd, ha, hb]

/-- The native packed fold executes one binary64 addition per input. -/
def nativeLeftSum (xs : FloatArray) : Float :=
  xs.foldl (· + ·) 0

theorem nativeLeftSum_schedule (xs : FloatArray) :
    Numerics.ofFloat (nativeLeftSum xs) =
      ((ReductionTree.leftChain 0 xs.data.toList).map Numerics.ofFloat).eval
        Model.add id := by
  rw [← nativeReduction_eq, ReductionTree.eval_leftChain, nativeLeftSum,
    packedFold, ← Array.foldl_toList]
  rfl

/-- Bound the absolute-input budget directly from the leaf count. -/
theorem reductionSumAbs_le {fmt : FloatFormat} (t : ReductionTree (Model fmt))
    (C : ℝ) (h : ∀ x ∈ t.leaves, |Model.toReal x| ≤ C) :
    t.sumAbs Model.toReal ≤ (t.leaves.length : ℝ) * C := by
  rw [ReductionTree.sumAbs, ReductionTree.eval_add_eq_sum]
  generalize t.leaves = xs at *
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Lift the rational decoder to the real interpretation used by error
    analysis. In particular, no finite result is silently replaced by zero. -/
theorem nativeFloat_decode_real (x : Float) (q : Rat)
    (h : decodeFloat x = some q) :
    (Numerics.ofFloat x).isFinite = true ∧
      (Numerics.ofFloat x).toReal = (q : ℝ) := by
  change (Numerics.ofFloat x).toRat? = some q at h
  exact ⟨Model.Algebraic.isFinite_of_toRat?_eq_some h,
    Model.Algebraic.toReal_of_toRat?_eq_some h⟩

/-- A finite native reduction result has an exact rational coordinate,
    suitable for the existing continuous-noise constructors. -/
theorem nativeFloat_decode_of_finite (x : Float)
    (h : (Numerics.ofFloat x).isFinite = true) :
    ∃ q : Rat, decodeFloat x = some q ∧
      (Numerics.ofFloat x).toReal = (q : ℝ) := by
  obtain ⟨q,hq,hr⟩ := Model.Algebraic.exists_toRat?_of_isFinite h
  exact ⟨q,hq,hr⟩

theorem nativeFloat_decode_zero : decodeFloat (0 : Float) = some 0 := by
  change some (FloatLib.Numerics.Dyadic.mk
    (Model.ofNatBits (fmt := FloatFormat.binary64) 0).signBit 0 0).toRat = some 0
  rw [FloatLib.Numerics.Dyadic.toRat_mk_zero]

/-- A native list left fold stays finite and has bounded absolute error
    under public bounds on input length and exact input magnitude. The
    extra leaf in the magnitude budget is the public zero seed. -/
theorem nativeListSum_error (xs : List Float) (n : Nat) (C : Rat)
    (hC : 0 ≤ C) (hs : xs.length ≤ n)
    (hb : ∀ x ∈ xs, ∃ q : Rat, decodeFloat x = some q ∧ |q| ≤ C)
    (hsmall : 2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest ≤ 1)
    (hlimit : (1 + 2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest) *
      ((n : ℝ) + 1) * (C : ℝ) ≤ (Model.posMaxFinite FloatFormat.binary64).toReal) :
    ∃ q : Rat, decodeFloat (xs.foldl (· + ·) 0) = some q ∧
      |(q : ℝ) - ((xs.map (fun x => (decodeFloat x).getD 0)).sum : Rat)| ≤
        2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest *
          ((n : ℝ) + 1) * (C : ℝ) := by
  let t := (ReductionTree.leftChain (0 : Float) xs).map Numerics.ofFloat
  have hleaves : t.leaves = ((0 : Float) :: xs).map Numerics.ofFloat := by
    simp [t, ReductionTree.leaves_leftChain]
  have hz := nativeFloat_decode_zero
  have hinputs (x : Numerics.Binary64) (hx : x ∈ t.leaves) :
      ∃ q : Rat, x.toRat? = some q ∧ |q| ≤ C := by
    rw [hleaves] at hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨0,hz,by simpa using hC⟩
    · exact hb y hy
  have hfinite (x : Numerics.Binary64) (hx : x ∈ t.leaves) :
      x.isFinite = true := by
    obtain ⟨q,hq,_⟩ := hinputs x hx
    exact Model.Algebraic.isFinite_of_toRat?_eq_some hq
  have hmag (x : Numerics.Binary64) (hx : x ∈ t.leaves) : |x.toReal| ≤ (C : ℝ) := by
    obtain ⟨q,hq,hqC⟩ := hinputs x hx
    rw [Model.Algebraic.toReal_of_toRat?_eq_some hq]
    exact_mod_cast hqC
  have hd : t.depth ≤ n := by
    simpa [t, ReductionTree.depth_leftChain] using hs
  have hlen : t.leaves.length ≤ n + 1 := by
    rw [hleaves, List.length_map, List.length_cons]
    exact Nat.add_le_add_right hs 1
  have ha : t.sumAbs Model.toReal ≤ ((n : ℝ) + 1) * (C : ℝ) := by
    apply (reductionSumAbs_le t (C : ℝ) hmag).trans
    apply mul_le_mul_of_nonneg_right _ (by exact_mod_cast hC)
    exact_mod_cast hlen
  obtain ⟨hr,he⟩ := reductionLinearCertificate t n (((n : ℝ) + 1) * (C : ℝ))
    (by decide) hfinite hd ha hsmall (by simpa only [mul_assoc] using hlimit)
  have schedule : Numerics.ofFloat (xs.foldl (· + ·) 0) = t.eval Model.add id := by
    change Numerics.ofFloat (xs.foldl (· + ·) 0) =
      ((ReductionTree.leftChain (0 : Float) xs).map Numerics.ofFloat).eval Model.add id
    rw [← nativeReduction_eq, ReductionTree.eval_leftChain]
    rfl
  have hresult : (Numerics.ofFloat (xs.foldl (· + ·) 0)).isFinite = true := by
    rw [schedule]
    exact (Model.ReductionTree.InRange.finiteEval (by decide) hr).isFinite_eval
  obtain ⟨q,hq,hqr⟩ := nativeFloat_decode_of_finite _ hresult
  refine ⟨q,hq,?_⟩
  have hdecode (x : Float) (hx : x ∈ xs) :
      (Numerics.ofFloat x).toReal = (((decodeFloat x).getD 0 : Rat) : ℝ) := by
    obtain ⟨r,hr,_⟩ := hb x hx
    rw [hr]
    exact (nativeFloat_decode_real x r hr).2
  have hsum : (t.leaves.map Model.toReal).sum =
      (((xs.map (fun x => (decodeFloat x).getD 0)).sum : Rat) : ℝ) := by
    rw [hleaves, List.map_map, List.map_cons, List.sum_cons]
    change (Numerics.ofFloat (0 : Float)).toReal + _ = _
    rw [(nativeFloat_decode_real 0 0 hz).2]
    push_cast
    rw [zero_add]
    congr 1
    simp only [List.map_map]
    apply List.map_congr_left
    exact hdecode
  rw [hsum, ← schedule, hqr] at he
  simpa only [mul_assoc] using he

/-- A native packed left fold stays finite and has bounded absolute error
    under public bounds on input length and exact input magnitude. The
    extra leaf in the magnitude budget is the public zero seed. -/
theorem nativeLeftSum_error (xs : FloatArray) (n : Nat) (C : Rat)
    (hC : 0 ≤ C) (hs : xs.size ≤ n)
    (hb : ∀ x ∈ xs.data.toList, ∃ q : Rat, decodeFloat x = some q ∧ |q| ≤ C)
    (hsmall : 2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest ≤ 1)
    (hlimit : (1 + 2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest) *
      ((n : ℝ) + 1) * (C : ℝ) ≤ (Model.posMaxFinite FloatFormat.binary64).toReal) :
    ∃ q : Rat, decodeFloat (nativeLeftSum xs) = some q ∧
      |(q : ℝ) - ((xs.data.toList.map (fun x => (decodeFloat x).getD 0)).sum : Rat)| ≤
        2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest *
          ((n : ℝ) + 1) * (C : ℝ) := by
  have hs' : xs.data.toList.length ≤ n := by
    simpa using (show xs.data.size ≤ n from hs)
  simpa only [nativeLeftSum, packedFold, ← Array.foldl_toList] using
    nativeListSum_error xs.data.toList n C hC hs' hb hsmall hlimit

/-- Native sum with a public roundoff allowance. Fixed size reuses the
    existing domain descriptor; no data-dependent error is exposed. -/
def makeNativeFloatSum (lo hi : Float) (a b : Rat)
    (ha : decodeFloat lo = some a) (hb : decodeFloat hi = some b)
    (n : Nat) (E : Rat)
    (hsmall : 2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest ≤ 1)
    (hlimit : (1 + 2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest) *
      ((n : ℝ) + 1) * (↑(max |a| |b|) : ℝ) ≤
      (Model.posMaxFinite FloatFormat.binary64).toReal)
    (hE : 2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest *
      ((n : ℝ) + 1) * (↑(max |a| |b|) : ℝ) ≤ (E : ℝ)) :
    VerifiedTransformation FloatArrayDomain SymmetricDistance RatDomain RatAbsoluteDistance where
  inputDomain := ⟨{bounds := ⟨some lo,some hi⟩},some n⟩
  inputMetric := .unit
  outputDomain := {}
  outputMetric := .unit
  eval xs := (decodeFloat (nativeLeftSum xs)).getD 0
  map (d : Nat) := (d : Rat) * max |a| |b| + 2 * E
  inputCompatible := True.intro
  outputCompatible := True.intro
  valid _ _ := ⟨True.intro,True.intro⟩
  stable (xs : FloatArray) (ys : FloatArray) (d : Nat) hx hy hxy := by
    let C := max |a| |b|
    have hC : 0 ≤ C := (abs_nonneg a).trans (le_max_left _ _)
    let exactSum := makeBoundedFloatSum lo hi a b ha hb (some n)
    have err (zs : FloatArray) (hz : Domain.member exactSum.inputDomain zs) :
        |(decodeFloat (nativeLeftSum zs)).getD 0 - exactFloatSum zs| ≤ E := by
      have hsize : zs.size = n := hz.1
      obtain ⟨r,hr,he⟩ := nativeLeftSum_error zs n C hC hsize.le
        (boundedFloatArray_decode lo hi a b ha hb zs hz) hsmall hlimit
      rw [exactFloatSum_eq,hr]
      change |r - (zs.data.toList.map (fun x => (decodeFloat x).getD 0)).sum| ≤ E
      exact_mod_cast he.trans hE
    have h := exactSum.stable xs ys d hx hy hxy
    change |exactFloatSum xs - exactFloatSum ys| ≤ (d : Rat) * C at h
    change |(decodeFloat (nativeLeftSum xs)).getD 0 -
      (decodeFloat (nativeLeftSum ys)).getD 0| ≤ (d : Rat) * C + 2 * E
    have hx' := abs_le.mp (err xs hx)
    have hy' := abs_le.mp (err ys hy)
    have h' := abs_le.mp h
    apply abs_le.mpr
    constructor <;> linarith

private theorem binary64Roundoff :
    Model.unitRoundoffIn FloatFormat.binary64 .nearest = ((1 / 2^53 : Rat) : ℝ) := by
  norm_num [Model.unitRoundoffIn, Model.IEEERoundingMode.halfUlps,
    Model.unitRoundoffAt_eq, FloatFormat.binary64]

private theorem binary64MaxFinite :
    (Model.posMaxFinite FloatFormat.binary64).toReal =
      (((2^53 - 1) * 2^971 : Rat) : ℝ) := by
  rw [Model.toReal_posMaxFinite_of_eq .binary64 (significand := 9007199254740991)
    (exponent := 971) (by decide) (by decide)]
  set_option exponentiation.threshold 2048 in
    norm_num

/-- Compute the certificates using public rational arithmetic only. -/
def makeNativeFloatSum? (lo hi : Float) (n : Nat) :
    Option (VerifiedTransformation FloatArrayDomain SymmetricDistance RatDomain RatAbsoluteDistance) :=
  match ha : decodeFloat lo, hb : decodeFloat hi with
  | some a, some b =>
    let C := max |a| |b|
    let k : Rat := 2 * (n : Rat) * (1 / 2^53)
    let A : Rat := ((n : Rat) + 1) * C
    if hsmall : k ≤ 1 then
      if hlimit : (1 + k) * A ≤ (2^53 - 1) * 2^971 then
        some (makeNativeFloatSum lo hi a b ha hb n (k * A)
          (by
            rw [binary64Roundoff]
            have h : (↑k : ℝ) ≤ (↑(1 : Rat) : ℝ) := Rat.cast_le.mpr hsmall
            dsimp only [k] at h
            simpa only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one] using h)
          (by
            rw [binary64Roundoff, binary64MaxFinite]
            have h : (↑((1 + k) * A) : ℝ) ≤
                (↑((2^53 - 1) * 2^971 : Rat) : ℝ) := Rat.cast_le.mpr hlimit
            dsimp only [k, A, C] at h
            simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat,
              Rat.cast_natCast, mul_assoc] using h)
          (by
            rw [binary64Roundoff]
            dsimp only [k, A, C]
            simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat,
              Rat.cast_natCast, mul_assoc, le_refl]))
      else none
    else none
  | _, _ => none

end OpenDP
