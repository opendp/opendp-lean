module

public import OpenDP.Transformations.NativeProduct
public import OpenDP.Transformations.MomentTransformation

@[expose] public section

namespace OpenDP

set_option warningAsError true

open FloatLib.Floats.Formats.BinaryInterchange
open scoped BigOperators

/-- One publicly selected coordinate of a moment workload. The scale
    supplies count/mass, precision allocation, and public constants.
    Repeated indices represent powers; weight is an ordinary row field.
    The constructor may restrict the degree without changing the kernel. -/
structure MomentTerm (width : Nat) where
  scale : Float
  factors : List (Fin width)

/-- The data domain will supply the exact meaning and magnitude of the
    row coordinates. No private-dependent indexing or term selection. -/
def MomentTerm.eval (t : MomentTerm width) (row : Fin width → Float) : Float :=
  t.factors.foldl (fun acc i => acc * row i) t.scale

def MomentTerm.exact (t : MomentTerm width) (row : Fin width → Rat) : Rat :=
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

def MomentBounds.step (b : MomentBounds) (m : Rat) : Option MomentBounds :=
  let p := b.rounded * m
  let e := momentRoundoff * p + momentUnderflow
  if p ≤ momentMaxFinite then
    some ⟨b.ideal * m, p + e, b.error * m + e⟩
  else none

theorem MomentBounds.step_sound (b c : MomentBounds) (m : Rat)
    (hm : 0 ≤ m) (hv : b.Valid) (hc : b.step m = some c)
    (x y : Float) (a r s : Rat)
    (hx : decodeFloat x = some r) (hy : decodeFloat y = some s)
    (ha : |a| ≤ b.ideal) (hr : |r| ≤ b.rounded)
    (he : |r-a| ≤ b.error) (hs : |s| ≤ m) :
    c.Valid ∧ |a*s| ≤ c.ideal ∧
      ∃ q : Rat, decodeFloat (x*y) = some q ∧
        |q| ≤ c.rounded ∧ |q-a*s| ≤ c.error := by
  simp only [MomentBounds.step] at hc
  split at hc
  next hp =>
    cases hc
    have hu : 0 ≤ momentRoundoff := by norm_num [momentRoundoff]
    have ht : 0 ≤ momentUnderflow := by
      unfold momentUnderflow
      positivity
    have hvalid : b.Valid := hv
    obtain ⟨hi,hb,he0⟩ := hvalid
    have hmul : 0 ≤ b.rounded * m := mul_nonneg hb hm
    have hepos := add_nonneg (mul_nonneg hu hmul) ht
    have hmax : (b.rounded : ℝ) * (m : ℝ) ≤
        (Model.posMaxFinite FloatFormat.binary64).toReal := by
      rw [← momentMaxFinite_real, ← Rat.cast_mul]
      exact_mod_cast hp
    obtain ⟨q,hq,hqe,hqb⟩ := nativeFloatMul_bounded x y r s
      (b.rounded : ℝ) (m : ℝ) hx hy
      (by exact_mod_cast hr) (by exact_mod_cast hs) hmax
    rw [← momentRoundoff_real, ← momentUnderflow_real] at hqe hqb
    have herror : |q-r*s| ≤ momentRoundoff * (b.rounded*m) + momentUnderflow := by
      exact_mod_cast hqe
    have hround : |q| ≤ b.rounded*m + (momentRoundoff * (b.rounded*m) + momentUnderflow) := by
      have h : |(q : ℝ)| ≤ (b.rounded : ℝ) * (m : ℝ) +
          ((momentRoundoff : ℝ) * ((b.rounded : ℝ) * (m : ℝ)) +
            (momentUnderflow : ℝ)) := by linarith
      exact_mod_cast h
    refine ⟨⟨mul_nonneg hi hm,add_nonneg hmul hepos,
      add_nonneg (mul_nonneg he0 hm) hepos⟩,?_,q,hq,hround,?_⟩
    · rw [abs_mul]
      exact mul_le_mul ha hs (abs_nonneg _) hi
    · calc
        |q-a*s| ≤ |q-r*s| + |r*s-a*s| := abs_sub_le _ _ _
        _ ≤ momentRoundoff * (b.rounded*m) + momentUnderflow + b.error*m := by
          apply add_le_add herror
          rw [← sub_mul, abs_mul]
          exact mul_le_mul he hs (abs_nonneg _) he0
        _ = _ := by ring
  next _ => contradiction

/-- Certificate construction only examines public scale, coordinate bounds,
    and selected indices. It cannot fail on private data. -/
def MomentTerm.bounds? (t : MomentTerm width) (mag : Fin width → Rat) :
    Option MomentBounds := do
  let s ← decodeFloat t.scale
  t.factors.foldlM (fun b i => b.step (mag i)) ⟨|s|,|s|,0⟩

theorem MomentTerm.bounds_sound (t : MomentTerm width) (mag : Fin width → Rat)
    (hm : ∀ i, 0 ≤ mag i) (b : MomentBounds) (hb : t.bounds? mag = some b)
    (x : Fin width → Float) (a : Fin width → Rat)
    (hx : ∀ i, decodeFloat (x i) = some (a i))
    (ha : ∀ i, |a i| ≤ mag i) :
    b.Valid ∧ |t.exact a| ≤ b.ideal ∧
      ∃ q : Rat, decodeFloat (t.eval x) = some q ∧
        |q| ≤ b.rounded ∧ |q-t.exact a| ≤ b.error := by
  unfold MomentTerm.bounds? at hb
  cases hs : decodeFloat t.scale with
  | none => simp [hs] at hb
  | some s =>
    simp only [hs] at hb
    have loop (is : List (Fin width)) (c d : MomentBounds) (f : Float) (v r : Rat)
        (hc : c.Valid) (hf : decodeFloat f = some r)
        (hv : |v| ≤ c.ideal) (hr : |r| ≤ c.rounded) (he : |r-v| ≤ c.error)
        (hd : is.foldlM (fun z i => z.step (mag i)) c = some d) :
        d.Valid ∧ |is.foldl (fun z i => z * a i) v| ≤ d.ideal ∧
          ∃ q : Rat, decodeFloat (is.foldl (fun z i => z * x i) f) = some q ∧
            |q| ≤ d.rounded ∧ |q-is.foldl (fun z i => z * a i) v| ≤ d.error := by
      induction is generalizing c f v r with
      | nil =>
        simp only [List.foldlM_nil] at hd
        cases hd
        exact ⟨hc,hv,r,hf,hr,he⟩
      | cons i is ih =>
        simp only [List.foldlM_cons] at hd
        cases hstep : c.step (mag i) with
        | none => simp [hstep] at hd
        | some e =>
          simp only [hstep] at hd
          obtain ⟨hv',ha',q,hq,hb',he'⟩ := c.step_sound e (mag i) (hm i) hc hstep
            f (x i) v r (a i) hf (hx i) hv hr he (ha i)
          exact ih e (f*x i) (v*a i) q hv' hq ha' hb' he' hd
    unfold MomentTerm.eval MomentTerm.exact
    rw [hs]
    exact loop t.factors ⟨|s|,|s|,0⟩ b t.scale s s
      ⟨abs_nonneg _,abs_nonneg _,le_rfl⟩ hs le_rfl le_rfl (by simp) hb

end OpenDP
