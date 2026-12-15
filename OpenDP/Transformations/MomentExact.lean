module

public import OpenDP.Transformations.SelectedMoments
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Rational
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.HalfUlp

@[expose] public section

namespace OpenDP

set_option warningAsError true

open FloatLib.Floats.Formats.BinaryInterchange
open scoped BigOperators

/-- The exact reference backend rounds only the final aggregate. Private
    division, centering, and summation occur over executable rationals. -/
def exactMomentFloat (q : Rat) : Float :=
  Numerics.toFloat (Model.ofRat FloatFormat.binary64 q)

theorem exactMomentFloat_model (q : Rat) :
    Numerics.ofFloat (exactMomentFloat q) = Model.ofRat FloatFormat.binary64 q := by
  let m := Model.ofRat FloatFormat.binary64 q
  have h : m.toNatBits < 2^64 := m.toNatBits_lt_two_pow
  change Model.ofNatBits (Float.ofBits m.toNatBits.toUInt64).toBits.toNat = m
  rw [Float.toBits_ofBits]
  have hb : m.toNatBits.toUInt64.toNat = m.toNatBits := by
    simp [Nat.toUInt64,UInt64.toNat_ofNat,Nat.mod_eq_of_lt h]
  rw [hb,Model.ofNatBits_toNatBits]

theorem exactMomentFloat_error (q : Rat) (h : |q| ≤ momentMaxFinite) :
    ∃ a : Rat, decodeFloat (exactMomentFloat q) = some a ∧
      |a-q| ≤ momentRoundoff * |q| + momentUnderflow := by
  have hrange : |(q : ℝ)| ≤ (Model.posMaxFinite FloatFormat.binary64).toReal := by
    rw [← momentMaxFinite_real]
    exact_mod_cast h
  have hf := Model.isFinite_ofRat q (by decide) hrange
  obtain ⟨a,ha,har⟩ := nativeFloat_decode_of_finite (exactMomentFloat q)
    (by rw [exactMomentFloat_model]; exact hf)
  have he := (Model.abs_toReal_ofRat_sub_le q (by decide) hf).trans
    (Model.halfUlpAt_le FloatFormat.binary64 (q : ℝ))
  rw [← exactMomentFloat_model,har] at he
  refine ⟨a,ha,?_⟩
  rw [← Model.unitRoundoffIn_nearest,← Model.underflowErrorIn_nearest,
    ← momentRoundoff_real,← momentUnderflow_real] at he
  exact_mod_cast he

def exactMomentSum {A : Type} {k : Nat} (row : A → Fin k → Rat)
    (xs : List A) : Fin k → Rat :=
  fun i => (xs.map (fun x => row x i)).sum

def exactMoments {A : Type} {k : Nat} (row : A → Fin k → Rat)
    (xs : List A) : MomentOutput k :=
  ⟨Array.ofFn (fun i => exactMomentFloat (exactMomentSum row xs i)),by simp⟩

private theorem exactMomentSum_bound {A : Type} {k : Nat}
    (row : A → Fin k → Rat) (xs : List A) (i : Fin k) (C : Rat)
    (h : ∀ x ∈ xs, |row x i| ≤ C) :
    |exactMomentSum row xs i| ≤ (xs.length : Rat)*C := by
  induction xs with
  | nil => simp [exactMomentSum]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [exactMomentSum,List.map_cons,List.sum_cons,List.length_cons,
      Nat.cast_add,Nat.cast_one] at *
    exact (abs_add_le _ _).trans (by linarith)

private theorem exactMomentSum_real {A : Type} {k : Nat}
    (row : A → Fin k → Rat) (xs : List A) (i : Fin k) :
    (exactMomentSum row xs i : ℝ) =
      ((xs.map (fun x => (WithLp.toLp 2 (fun j => (row x j : ℝ)) :
        EuclideanSpace ℝ (Fin k)))).sum) i := by
  induction xs with
  | nil => simp [exactMomentSum]
  | cons x xs ih =>
    simp only [exactMomentSum,List.map_cons,List.sum_cons,Rat.cast_add] at ih ⊢
    simpa [ih]

/-- Reuse the same end-to-end verified moment transformation with an
    exact-rational backend. The caller proves only ideal norm and
    replacement bounds. The public rounding budget is derived here. -/
def makeExactMoments? {D : Type} [Domain D] {k : Nat}
    (domain : MomentDatasetDomain D) (row : Domain.Carrier D → Fin k → Rat)
    (C Dmax : Rat) (hC : 0 ≤ C) (hD : 0 ≤ Dmax)
    (hrow : ∀ x, Domain.member domain.vector.elementDomain x →
      ‖(WithLp.toLp 2 (fun i => (row x i : ℝ)) : EuclideanSpace ℝ (Fin k))‖ ≤ (C : ℝ))
    (hpair : ∀ x y, Domain.member domain.vector.elementDomain x →
      Domain.member domain.vector.elementDomain y →
      ‖(WithLp.toLp 2 (fun i => (row x i : ℝ)) : EuclideanSpace ℝ (Fin k)) -
        (WithLp.toLp 2 (fun i => (row y i : ℝ)) : EuclideanSpace ℝ (Fin k))‖ ≤ (Dmax : ℝ)) :
    Option (VerifiedTransformation (MomentDatasetDomain D) SymmetricDistance
      FloatArrayDomain (L2Distance Rat)) :=
  let B := (domain.maxRows : Rat)*C
  let e := momentRoundoff*B + momentUnderflow
  let E := momentSqrtUpper ((k : Rat)*e^2)
  if hB : B ≤ momentMaxFinite then
    if hE : 0 ≤ E ∧ (k : Rat)*e^2 ≤ E^2 then
      some (makeCertifiedMoments domain (exactMoments row) C Dmax E hC hD hE.1 (by
        let ideal (x : Domain.Carrier D) : EuclideanSpace ℝ (Fin k) :=
          WithLp.toLp 2 (fun i => (row x i : ℝ))
        refine ⟨ideal,hrow,hpair,?_⟩
        intro xs hx
        have hb (i : Fin k) : |exactMomentSum row xs i| ≤ B := by
          refine (exactMomentSum_bound row xs i C ?_).trans ?_
          · intro x hmem
            have hn := hrow x (hx.1.2 x hmem)
            have hcoord : |(row x i : ℝ)| ≤ ‖ideal x‖ := by
              apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
              rw [sq_abs,EuclideanSpace.real_norm_sq_eq]
              exact Finset.single_le_sum (fun j _ => sq_nonneg (ideal x j)) (Finset.mem_univ i)
            exact_mod_cast hcoord.trans hn
          · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx.2) hC
        have hr (i : Fin k) := exactMomentFloat_error (exactMomentSum row xs i) ((hb i).trans hB)
        choose a ha he using hr
        refine ⟨a,?_,?_⟩
        · intro i
          simpa [momentOutputAt,exactMoments] using ha i
        · apply momentError_norm _ _ (fun _ => (e : ℝ)) E (by exact_mod_cast hE.1)
          · intro i
            change |(a i : ℝ) - ((xs.map ideal).sum) i| ≤ (e : ℝ)
            rw [← exactMomentSum_real row xs i]
            have hu : 0 ≤ momentRoundoff := by norm_num [momentRoundoff]
            have hh := (he i).trans (add_le_add
              (mul_le_mul_of_nonneg_left (hb i) hu) le_rfl)
            exact_mod_cast hh
          · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
            exact_mod_cast hE.2))
    else none
  else none

end OpenDP
