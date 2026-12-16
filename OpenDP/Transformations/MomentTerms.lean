module

public import OpenDP.Transformations.NativeProduct
public import OpenDP.Transformations.MomentTransformation
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.MixedError.Attribute
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.ExactRational
import FloatLib.Floats.Formats.IEEE754.Native.Integer.FromInt

@[expose] public section

namespace OpenDP

set_option warningAsError true

open FloatLib.Floats.Formats.BinaryInterchange
open scoped BigOperators

/-- One publicly selected coordinate of a moment workload. The scale
    supplies count/mass, precision allocation, and public constants.
    Repeated indices represent powers; weight is an ordinary row field.
    The constructor may restrict the degree without changing the kernel. -/
structure MomentTerm (I : Type) where
  scale : Float
  factors : List I

/-- The data domain will supply the exact meaning and magnitude of the
    row coordinates. No private-dependent indexing or term selection. -/
def MomentTerm.eval (t : MomentTerm I) (row : I → Float) : Float :=
  t.factors.foldl (fun acc i => acc * row i) t.scale

def MomentTerm.exact (t : MomentTerm I) (row : I → Rat) : Rat :=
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

/-- Ideal magnitude, rounded magnitude, and absolute error.
    This is public constructor-time data, not a runtime numerical type. -/
structure MomentBounds where
  ideal : Rat
  rounded : Rat
  error : Rat

def MomentBounds.Valid (b : MomentBounds) : Prop :=
  0 ≤ b.ideal ∧ 0 ≤ b.rounded ∧ 0 ≤ b.error

/-- The depth includes the zero seed, but the absolute-input budget does not. -/
def momentPairwiseFactor (n : Nat) : Rat := 2 * (Nat.clog 2 (n + 1) : Rat) * momentRoundoff

def momentPairwiseError (n : Nat) (b : MomentBounds) : Rat :=
  momentPairwiseFactor n * ((n : Rat) * b.rounded) + (n : Rat) * b.error

def momentPairwiseRange (n : Nat) (b : MomentBounds) : Rat :=
  (1 + momentPairwiseFactor n) * ((n : Rat) * b.rounded)

theorem momentPairwiseFactor_real (n : Nat) :
    (momentPairwiseFactor n : ℝ) =
      2 * (Nat.clog 2 (n + 1) : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest := by
  simp [momentPairwiseFactor, momentRoundoff_real]

theorem momentPairwiseError_real (n : Nat) (b : MomentBounds) :
    (momentPairwiseError n b : ℝ) =
      2 * (Nat.clog 2 (n + 1) : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest *
        ((n : ℝ) * (b.rounded : ℝ)) + (n : ℝ) * (b.error : ℝ) := by
  simp [momentPairwiseError, momentPairwiseFactor_real]

theorem momentPairwiseRange_real (n : Nat) (b : MomentBounds) :
    (momentPairwiseRange n b : ℝ) =
      (1 + 2 * (Nat.clog 2 (n + 1) : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest) *
        ((n : ℝ) * (b.rounded : ℝ)) := by
  simp [momentPairwiseRange, momentPairwiseFactor_real]

/-- Product certificates compose even when both operands are rounded
    results of earlier tensor operations. -/
def MomentBounds.mul? (a b : MomentBounds) : Option MomentBounds :=
  let p := a.rounded * b.rounded
  let e := momentRoundoff * p + momentUnderflow
  if p ≤ momentMaxFinite then
    some ⟨a.ideal * b.ideal, p + e,
      a.error * b.rounded + a.ideal * b.error + e⟩
  else none

theorem MomentBounds.mul_valid (a b c : MomentBounds)
    (ha : a.Valid) (hb : b.Valid) (hc : a.mul? b = some c) : c.Valid := by
  simp only [MomentBounds.mul?] at hc
  split at hc
  next _ =>
    cases hc
    obtain ⟨hi,hr,he⟩ := ha
    obtain ⟨hi',hr',he'⟩ := hb
    have hu : 0 ≤ momentRoundoff := by norm_num [momentRoundoff]
    have ht : 0 ≤ momentUnderflow := by unfold momentUnderflow; positivity
    exact ⟨by positivity,by positivity,by positivity⟩
  next _ => contradiction

theorem MomentBounds.mul_sound (a b c : MomentBounds)
    (ha : a.Valid) (hb : b.Valid) (hc : a.mul? b = some c)
    (x y : Float) (u v r s : Rat)
    (hx : decodeFloat x = some r) (hy : decodeFloat y = some s)
    (hu : |u| ≤ a.ideal) (hv : |v| ≤ b.ideal)
    (hr : |r| ≤ a.rounded) (hs : |s| ≤ b.rounded)
    (he : |r-u| ≤ a.error) (hf : |s-v| ≤ b.error) :
    c.Valid ∧ |u*v| ≤ c.ideal ∧
      ∃ q : Rat, decodeFloat (x*y) = some q ∧
        |q| ≤ c.rounded ∧ |q-u*v| ≤ c.error := by
  simp only [MomentBounds.mul?] at hc
  split at hc
  next hp =>
    cases hc
    obtain ⟨ha1,ha2,ha3⟩ := ha
    obtain ⟨hb1,hb2,hb3⟩ := hb
    have hu0 : 0 ≤ momentRoundoff := by norm_num [momentRoundoff]
    have ht : 0 ≤ momentUnderflow := by
      unfold momentUnderflow
      positivity
    have hmul := mul_nonneg ha2 hb2
    have hepos := add_nonneg (mul_nonneg hu0 hmul) ht
    have hmax : (a.rounded : ℝ) * (b.rounded : ℝ) ≤
        (Model.posMaxFinite FloatFormat.binary64).toReal := by
      rw [← momentMaxFinite_real, ← Rat.cast_mul]
      exact_mod_cast hp
    obtain ⟨q,hq,hqe,hqb⟩ := nativeFloatMul_bounded x y r s
      (a.rounded : ℝ) (b.rounded : ℝ) hx hy
      (by exact_mod_cast hr) (by exact_mod_cast hs) hmax
    rw [← momentRoundoff_real, ← momentUnderflow_real] at hqe hqb
    have herror : |q-r*s| ≤ momentRoundoff * (a.rounded*b.rounded) + momentUnderflow := by
      exact_mod_cast hqe
    have hround : |q| ≤ a.rounded*b.rounded +
        (momentRoundoff * (a.rounded*b.rounded) + momentUnderflow) := by
      have h : |(q : ℝ)| ≤ (a.rounded : ℝ) * (b.rounded : ℝ) +
          ((momentRoundoff : ℝ) * ((a.rounded : ℝ) * (b.rounded : ℝ)) +
            (momentUnderflow : ℝ)) := by linarith
      exact_mod_cast h
    refine ⟨⟨mul_nonneg ha1 hb1,add_nonneg hmul hepos,
      add_nonneg (add_nonneg (mul_nonneg ha3 hb2) (mul_nonneg ha1 hb3)) hepos⟩,
      ?_,q,hq,hround,?_⟩
    · rw [abs_mul]
      exact mul_le_mul hu hv (abs_nonneg _) ha1
    · have hprod : |r*s-u*v| ≤ a.error*b.rounded+a.ideal*b.error := by
        rw [show r*s-u*v = (r-u)*s+u*(s-v) by ring]
        apply (abs_add_le _ _).trans
        rw [abs_mul,abs_mul]
        exact add_le_add
          (mul_le_mul he hs (abs_nonneg _) ha3)
          (mul_le_mul hu hf (abs_nonneg _) ha1)
      exact (abs_sub_le q (r*s) (u*v)).trans (by linarith only [herror,hprod])
  next _ => contradiction

def MomentBounds.exact (m : Rat) : MomentBounds := ⟨m,m,0⟩

def MomentBounds.step (b : MomentBounds) (m : Rat) : Option MomentBounds :=
  b.mul? (MomentBounds.exact m)

theorem MomentBounds.step_sound (b c : MomentBounds) (m : Rat)
    (hm : 0 ≤ m) (hv : b.Valid) (hc : b.step m = some c)
    (x y : Float) (a r s : Rat)
    (hx : decodeFloat x = some r) (hy : decodeFloat y = some s)
    (ha : |a| ≤ b.ideal) (hr : |r| ≤ b.rounded)
    (he : |r-a| ≤ b.error) (hs : |s| ≤ m) :
    c.Valid ∧ |a*s| ≤ c.ideal ∧
      ∃ q : Rat, decodeFloat (x*y) = some q ∧
        |q| ≤ c.rounded ∧ |q-a*s| ≤ c.error :=
  b.mul_sound (MomentBounds.exact m) c hv ⟨hm,hm,le_rfl⟩ hc
    x y a s r s hx hy ha hs hr hs he (by simp [MomentBounds.exact])

/-- Certificate construction examines only public bounds and indices.
    Each input may itself be a certified approximate coordinate. -/
def MomentTerm.boundsFor? (t : MomentTerm I) (input : I → MomentBounds) :
    Option MomentBounds := do
  let s ← decodeFloat t.scale
  t.factors.foldlM (fun b i => b.mul? (input i)) (MomentBounds.exact |s|)

theorem MomentTerm.boundsFor_sound (t : MomentTerm I) (input : I → MomentBounds)
    (hm : ∀ i, (input i).Valid) (b : MomentBounds) (hb : t.boundsFor? input = some b)
    (x : I → Float) (a r : I → Rat)
    (hx : ∀ i, decodeFloat (x i) = some (r i))
    (ha : ∀ i, |a i| ≤ (input i).ideal)
    (hr : ∀ i, |r i| ≤ (input i).rounded)
    (he : ∀ i, |r i-a i| ≤ (input i).error) :
    b.Valid ∧ |t.exact a| ≤ b.ideal ∧
      ∃ q : Rat, decodeFloat (t.eval x) = some q ∧
        |q| ≤ b.rounded ∧ |q-t.exact a| ≤ b.error := by
  unfold MomentTerm.boundsFor? at hb
  cases hs : decodeFloat t.scale with
  | none => simp [hs] at hb
  | some scale =>
    simp only [hs] at hb
    have loop (is : List I) (c d : MomentBounds) (f : Float) (v z : Rat)
        (hc : c.Valid) (hf : decodeFloat f = some z)
        (hv : |v| ≤ c.ideal) (hz : |z| ≤ c.rounded) (herr : |z-v| ≤ c.error)
        (hd : is.foldlM (fun b i => b.mul? (input i)) c = some d) :
        d.Valid ∧ |is.foldl (fun w i => w * a i) v| ≤ d.ideal ∧
          ∃ q : Rat, decodeFloat (is.foldl (fun w i => w * x i) f) = some q ∧
            |q| ≤ d.rounded ∧ |q-is.foldl (fun w i => w * a i) v| ≤ d.error := by
      induction is generalizing c f v z with
      | nil =>
        simp only [List.foldlM_nil] at hd
        cases hd
        exact ⟨hc,hv,z,hf,hz,herr⟩
      | cons i is ih =>
        simp only [List.foldlM_cons] at hd
        cases hstep : c.mul? (input i) with
        | none => simp [hstep] at hd
        | some e =>
          simp only [hstep] at hd
          obtain ⟨hv',ha',q,hq,hb',he'⟩ := c.mul_sound (input i) e hc (hm i) hstep
            f (x i) v (a i) z (r i) hf (hx i) hv (ha i) hz (hr i) herr (he i)
          exact ih e (f*x i) (v*a i) q hv' hq ha' hb' he' hd
    unfold MomentTerm.eval MomentTerm.exact
    rw [hs]
    exact loop t.factors (MomentBounds.exact |scale|) b t.scale scale scale
      ⟨abs_nonneg _,abs_nonneg _,le_rfl⟩ hs le_rfl le_rfl (by simp [MomentBounds.exact]) hb

def MomentTerm.bounds? (t : MomentTerm I) (mag : I → Rat) :
    Option MomentBounds :=
  t.boundsFor? (fun i => MomentBounds.exact (mag i))

theorem MomentTerm.bounds_sound (t : MomentTerm I) (mag : I → Rat)
    (hm : ∀ i, 0 ≤ mag i) (b : MomentBounds) (hb : t.bounds? mag = some b)
    (x : I → Float) (a : I → Rat)
    (hx : ∀ i, decodeFloat (x i) = some (a i))
    (ha : ∀ i, |a i| ≤ mag i) :
    b.Valid ∧ |t.exact a| ≤ b.ideal ∧
      ∃ q : Rat, decodeFloat (t.eval x) = some q ∧
        |q| ≤ b.rounded ∧ |q-t.exact a| ≤ b.error :=
  t.boundsFor_sound (fun i => MomentBounds.exact (mag i))
    (fun i => ⟨hm i,hm i,le_rfl⟩) b hb x a a hx ha ha
    (fun _ => by simp [MomentBounds.exact])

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

def MomentBounds.add? (a b : MomentBounds) : Option MomentBounds :=
  let p := a.rounded+b.rounded
  let e := momentRoundoff*p
  if p ≤ momentMaxFinite then
    some ⟨a.ideal+b.ideal,p+e,a.error+b.error+e⟩
  else none

theorem MomentBounds.add_result_sound (a b c : MomentBounds)
    (ha : a.Valid) (hb : b.Valid) (hc : a.add? b = some c)
    (value : Float) (u v r s : Rat)
    (hvalue : |r+s| ≤ momentMaxFinite →
      ∃ q : Rat, decodeFloat value = some q ∧
        |q-(r+s)| ≤ momentRoundoff*|r+s|)
    (hu : |u| ≤ a.ideal) (hv : |v| ≤ b.ideal)
    (hr : |r| ≤ a.rounded) (hs : |s| ≤ b.rounded)
    (he : |r-u| ≤ a.error) (hf : |s-v| ≤ b.error) :
    c.Valid ∧ |u+v| ≤ c.ideal ∧
      ∃ q : Rat, decodeFloat value = some q ∧
        |q| ≤ c.rounded ∧ |q-(u+v)| ≤ c.error := by
  simp only [MomentBounds.add?] at hc
  split at hc
  next hlimit =>
    cases hc
    obtain ⟨ha1,ha2,ha3⟩ := ha
    obtain ⟨hb1,hb2,hb3⟩ := hb
    have hroundoff : 0 ≤ momentRoundoff := by norm_num [momentRoundoff]
    have hmag := (abs_add_le r s).trans (add_le_add hr hs)
    obtain ⟨q,hq,herr⟩ := hvalue (hmag.trans hlimit)
    have hround := herr.trans (mul_le_mul_of_nonneg_left hmag hroundoff)
    refine ⟨⟨add_nonneg ha1 hb1,add_nonneg (add_nonneg ha2 hb2)
      (mul_nonneg hroundoff (add_nonneg ha2 hb2)),
      add_nonneg (add_nonneg ha3 hb3) (mul_nonneg hroundoff (add_nonneg ha2 hb2))⟩,
      (abs_add_le u v).trans (add_le_add hu hv),q,hq,?_,?_⟩
    · calc
        |q| ≤ |q-(r+s)|+|r+s| := by
          simpa only [sub_add_cancel] using abs_add_le (q-(r+s)) (r+s)
        _ ≤ _ := by linarith only [hround,hmag]
    · have hd : |(r+s)-(u+v)| ≤ a.error+b.error := by
        rw [show r+s-(u+v) = (r-u)+(s-v) by ring]
        exact (abs_add_le _ _).trans (add_le_add he hf)
      exact (abs_sub_le q (r+s) (u+v)).trans (by linarith only [hround,hd])
  next _ => contradiction

theorem MomentBounds.add_sound (a b c : MomentBounds)
    (ha : a.Valid) (hb : b.Valid) (hc : a.add? b = some c)
    (x y : Float) (u v r s : Rat)
    (hx : decodeFloat x = some r) (hy : decodeFloat y = some s)
    (hu : |u| ≤ a.ideal) (hv : |v| ≤ b.ideal)
    (hr : |r| ≤ a.rounded) (hs : |s| ≤ b.rounded)
    (he : |r-u| ≤ a.error) (hf : |s-v| ≤ b.error) :
    c.Valid ∧ |u+v| ≤ c.ideal ∧
      ∃ q : Rat, decodeFloat (x+y) = some q ∧
        |q| ≤ c.rounded ∧ |q-(u+v)| ≤ c.error := by
  exact a.add_result_sound b c ha hb hc (x+y) u v r s
    (nativeMomentAdd_error x y r s hx hy) hu hv hr hs he hf

theorem MomentBounds.sub_sound (a b c : MomentBounds)
    (ha : a.Valid) (hb : b.Valid) (hc : a.add? b = some c)
    (x y : Float) (u v r s : Rat)
    (hx : decodeFloat x = some r) (hy : decodeFloat y = some s)
    (hu : |u| ≤ a.ideal) (hv : |v| ≤ b.ideal)
    (hr : |r| ≤ a.rounded) (hs : |s| ≤ b.rounded)
    (he : |r-u| ≤ a.error) (hf : |s-v| ≤ b.error) :
    c.Valid ∧ |u-v| ≤ c.ideal ∧
      ∃ q : Rat, decodeFloat (x-y) = some q ∧
        |q| ≤ c.rounded ∧ |q-(u-v)| ≤ c.error := by
  have hvalue (h : |r + -s| ≤ momentMaxFinite) :
      ∃ q : Rat, decodeFloat (x-y) = some q ∧
        |q-(r + -s)| ≤ momentRoundoff*|r + -s| := by
    have hlimit : |(r : ℝ)-(s : ℝ)| ≤
        (Model.posMaxFinite FloatFormat.binary64).toReal := by
      rw [← momentMaxFinite_real]
      exact_mod_cast (show |r-s| ≤ momentMaxFinite from by simpa only [sub_eq_add_neg] using h)
    obtain ⟨q,hq,he⟩ := nativeFloatSub_error x y r s hx hy hlimit
    rw [← momentRoundoff_real] at he
    exact ⟨q,hq,by
      rw [← sub_eq_add_neg]
      exact_mod_cast he⟩
  have hneg : |-s - -v| = |s-v| := by
    rw [show -s - -v = -(s-v) by ring,abs_neg]
  simpa only [← sub_eq_add_neg] using
    (a.add_result_sound b c ha hb hc (x-y) u (-v) r (-s) hvalue
      hu (by simpa only [abs_neg] using hv) hr
      (by simpa only [abs_neg] using hs) he (by rwa [hneg]))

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

/-- A bounded calendar length permits lossless conversion of its
    occupied count to a positive normalization divisor. Empty units
    use denominator one; the mask still contributes no observations. -/
def momentOccupancyDivisor (count : Nat) : Float :=
  (max 1 count).toUInt64.toFloat

theorem momentOccupancyDivisor_decode (count : Nat) (h : count ≤ 2^53) :
    decodeFloat (momentOccupancyDivisor count) = some ((max 1 count : Nat) : Rat) := by
  have hb : max 1 count ≤ 2^53 := max_le (by decide) h
  have hc : max 1 count < 2^64 := hb.trans_lt (by decide)
  have hcast : (max 1 count).toUInt64.toNat = max 1 count := by
    change (max 1 count) % 2^64 = max 1 count
    exact Nat.mod_eq_of_lt hc
  unfold momentOccupancyDivisor
  simpa only [hcast] using nativeCount_decode (max 1 count).toUInt64 (by rwa [hcast])

/-- Normalize a computed coordinate by an exactly represented positive
    divisor. The divisor may depend on occupancy, provided its lower
    bound is public. Error in the numerator and one quotient rounding
    are charged separately; no private rational evaluation is needed. -/
def MomentBounds.normalize? (a : MomentBounds) (lower : Rat) : Option MomentBounds :=
  let p := a.rounded/lower
  let e := momentRoundoff*p+momentUnderflow
  if 0 < lower ∧ p ≤ momentMaxFinite then
    some ⟨a.ideal/lower,p+e,a.error/lower+e⟩
  else none

theorem MomentBounds.normalize_sound (a c : MomentBounds) (lower : Rat)
    (ha : a.Valid) (hc : a.normalize? lower = some c)
    (x y : Float) (u r s : Rat)
    (hx : decodeFloat x = some r) (hy : decodeFloat y = some s)
    (hs : lower ≤ s) (hu : |u| ≤ a.ideal) (hr : |r| ≤ a.rounded)
    (he : |r-u| ≤ a.error) :
    c.Valid ∧ |u/s| ≤ c.ideal ∧
      ∃ q : Rat, decodeFloat (x/y) = some q ∧
        |q| ≤ c.rounded ∧ |q-u/s| ≤ c.error := by
  simp only [MomentBounds.normalize?] at hc
  split at hc
  next h =>
    cases hc
    obtain ⟨hlo,hmax⟩ := h
    obtain ⟨ha1,ha2,ha3⟩ := ha
    have hpos : 0 < s := hlo.trans_le hs
    have hdiv (v b : Rat) (hv : |v| ≤ b) : |v/s| ≤ b/lower := by
      rw [abs_div,abs_of_pos hpos]
      exact (div_le_div_of_nonneg_right hv hpos.le).trans
        (div_le_div_of_nonneg_left ((abs_nonneg v).trans hv) hlo hs)
    have hmag := hdiv r a.rounded hr
    have hroundoff : 0 ≤ momentRoundoff := by norm_num [momentRoundoff]
    have hunderflow : 0 ≤ momentUnderflow := by unfold momentUnderflow; positivity
    have hlim : |(r : ℝ)/(s : ℝ)| ≤ (Model.posMaxFinite FloatFormat.binary64).toReal := by
      rw [← momentMaxFinite_real]
      exact_mod_cast hmag.trans hmax
    obtain ⟨q,hq,hqerr⟩ := nativeFloatDiv_error x y r s hx hy (ne_of_gt hpos) hlim
    rw [← momentRoundoff_real,← momentUnderflow_real] at hqerr
    have herr : |q-r/s| ≤ momentRoundoff * |r/s| + momentUnderflow := by
      exact_mod_cast hqerr
    have hround := herr.trans (add_le_add
      (mul_le_mul_of_nonneg_left hmag hroundoff) le_rfl)
    refine ⟨⟨div_nonneg ha1 hlo.le,by positivity,by positivity⟩,
      hdiv u a.ideal hu,q,hq,?_,?_⟩
    · calc
        |q| ≤ |q-r/s|+|r/s| := by
          simpa only [sub_add_cancel] using abs_add_le (q-r/s) (r/s)
        _ ≤ _ := by linarith only [hround,hmag]
    · have hd : |r/s-u/s| ≤ a.error/lower := by
        rw [← sub_div]
        exact hdiv (r-u) a.error he
      exact (abs_sub_le q (r/s) (u/s)).trans (by linarith only [hround,hd])
  next _ => contradiction

/-- A selected coordinate is a monomial or a public addition tree.
    Ordinary product workloads keep exactly their original evaluation.
    Trace and other scalar precision coordinates reuse the same monomials
    and the same outer reduction schedule. -/
inductive MomentCoordinate (I : Type) where
  | term (t : MomentTerm I)
  | add (a b : MomentCoordinate I)
  | scale (a : MomentCoordinate I) (s : Float)

def MomentCoordinate.eval (c : MomentCoordinate I) (row : I → Float) : Float :=
  match c with
  | .term t => t.eval row
  | .add a b => a.eval row+b.eval row
  | .scale a s => a.eval row*s

def MomentCoordinate.exact (c : MomentCoordinate I) (row : I → Rat) : Rat :=
  match c with
  | .term t => t.exact row
  | .add a b => a.exact row+b.exact row
  | .scale a s => a.exact row*(decodeFloat s).getD 0

def MomentCoordinate.boundsFor? (c : MomentCoordinate I) (input : I → MomentBounds) : Option MomentBounds :=
  match c with
  | .term t => t.boundsFor? input
  | .add a b => do
    let x ← a.boundsFor? input
    let y ← b.boundsFor? input
    x.add? y
  | .scale a s => do
    let x ← a.boundsFor? input
    let q ← decodeFloat s
    x.step |q|

theorem MomentCoordinate.boundsFor_sound (c : MomentCoordinate I) (input : I → MomentBounds)
    (hm : ∀ i, (input i).Valid) (b : MomentBounds) (hb : c.boundsFor? input = some b)
    (x : I → Float) (a r : I → Rat)
    (hx : ∀ i, decodeFloat (x i) = some (r i))
    (ha : ∀ i, |a i| ≤ (input i).ideal)
    (hr : ∀ i, |r i| ≤ (input i).rounded)
    (he : ∀ i, |r i-a i| ≤ (input i).error) :
    b.Valid ∧ |c.exact a| ≤ b.ideal ∧
      ∃ q : Rat, decodeFloat (c.eval x) = some q ∧
        |q| ≤ b.rounded ∧ |q-c.exact a| ≤ b.error := by
  induction c generalizing b with
  | term t => exact t.boundsFor_sound input hm b hb x a r hx ha hr he
  | add l r ihl ihr =>
    cases hl : l.boundsFor? input with
    | none => simp [MomentCoordinate.boundsFor?,hl] at hb
    | some bl =>
      cases hr : r.boundsFor? input with
      | none => simp [MomentCoordinate.boundsFor?,hl,hr] at hb
      | some br =>
        have hc : bl.add? br = some b := by
          simpa [MomentCoordinate.boundsFor?,hl,hr] using hb
        obtain ⟨hvl,hil,ql,hql,hml,hel⟩ := ihl bl hl
        obtain ⟨hvr,hir,qr,hqr,hmr,her⟩ := ihr br hr
        exact bl.add_sound br b hvl hvr hc (l.eval x) (r.eval x)
          (l.exact a) (r.exact a) ql qr hql hqr hil hir hml hmr hel her
  | scale c s ih =>
    cases hc : c.boundsFor? input with
    | none => simp [MomentCoordinate.boundsFor?,hc] at hb
    | some bc =>
      cases hs : decodeFloat s with
      | none => simp [MomentCoordinate.boundsFor?,hc,hs] at hb
      | some q =>
        have hstep : bc.step |q| = some b := by
          simpa [MomentCoordinate.boundsFor?,hc,hs] using hb
        obtain ⟨hv,hi,v,hv',hm',he'⟩ := ih bc hc
        simpa only [MomentCoordinate.eval,MomentCoordinate.exact,hs,Option.getD_some] using
          bc.step_sound b |q| (abs_nonneg q) hv hstep (c.eval x) s
            (c.exact a) v q hv' hs hi hm' he' (le_refl _)

def MomentCoordinate.bounds? (c : MomentCoordinate I) (mag : I → Rat) :
    Option MomentBounds :=
  c.boundsFor? (fun i => MomentBounds.exact (mag i))

theorem MomentCoordinate.bounds_sound (c : MomentCoordinate I) (mag : I → Rat)
    (hm : ∀ i, 0 ≤ mag i) (b : MomentBounds) (hb : c.bounds? mag = some b)
    (x : I → Float) (a : I → Rat)
    (hx : ∀ i, decodeFloat (x i) = some (a i))
    (ha : ∀ i, |a i| ≤ mag i) :
    b.Valid ∧ |c.exact a| ≤ b.ideal ∧
      ∃ q : Rat, decodeFloat (c.eval x) = some q ∧
        |q| ≤ b.rounded ∧ |q-c.exact a| ≤ b.error :=
  c.boundsFor_sound (fun i => MomentBounds.exact (mag i))
    (fun i => ⟨hm i,hm i,le_rfl⟩) b hb x a a hx ha ha
    (fun _ => by simp [MomentBounds.exact])

/-- Sum a public list of monomials. The empty sum is the zero term. -/
def MomentCoordinate.sum (ts : List (MomentTerm I)) : MomentCoordinate I :=
  match ts with
  | [] => .term ⟨0,[]⟩
  | [t] => .term t
  | t :: u :: us => .add (.term t) (sum (u::us))

theorem MomentCoordinate.sum_exact (ts : List (MomentTerm I)) (x : I → Rat) :
    (MomentCoordinate.sum ts).exact x = (ts.map (fun t => t.exact x)).sum := by
  induction ts with
  | nil =>
    have hz : decodeFloat (0 : Float) = some 0 := by
      change some (FloatLib.Numerics.Dyadic.mk
        (Model.ofNatBits (fmt := FloatFormat.binary64) 0).signBit 0 0).toRat = some 0
      rw [FloatLib.Numerics.Dyadic.toRat_mk_zero]
    simp [MomentCoordinate.sum,MomentCoordinate.exact,MomentTerm.exact,hz]
  | cons t ts ih =>
    cases ts with
    | nil => simp [MomentCoordinate.sum,MomentCoordinate.exact]
    | cons u us =>
      change t.exact x + (MomentCoordinate.sum (u::us)).exact x =
        t.exact x + (((u::us).map (fun q => q.exact x)).sum)
      rw [ih]

end OpenDP
