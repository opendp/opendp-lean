module

public import OpenDP.Metrics
public import OpenDP.Measures
public import OpenDP.Samplers.Laplace
public meta import Mathlib.Tactic.Linarith

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- Exact integer addition; there is no output rounding or overflow. -/
def laplaceAt (num den : Nat) (hn : 0 < num) (hd : 0 < den) (x : Int) : Sampler Int :=
  Sampler.map (fun z => x+z) (Sampler.discreteLaplace num den hn hd)

theorem laplaceAt_normalized (num den : Nat) (hn : 0 < num) (hd : 0 < den) (x : Int) :
    (laplaceAt num den hn hd x).Normalized :=
  Sampler.map_normalized _ _ (Sampler.discreteLaplace_normalized _ _ _ _)

noncomputable def laplaceMass (p : Sampler Nat) (x : Int)
    (event : Int → Bool) (ab : Nat × Nat) : ℝ≥0∞ :=
  if event (x + ((ab.1 : Int)-(ab.2 : Int))) then p.law ab.1 * p.law ab.2 else 0

theorem laplaceAt_mass (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x : Int) (event : Int → Bool) :
    Law.mass (laplaceAt num den hn hd x).law event =
      ∑' ab, laplaceMass (Sampler.laplaceMagnitude num den hn hd) x event ab := by
  unfold laplaceAt Sampler.discreteLaplace
  simp only [Sampler.map, mass_bind_pure]
  unfold Law.mass laplaceMass
  apply tsum_congr
  rintro ⟨a,b⟩
  rw [Sampler.pair_law]
  rfl

/-- Shift one magnitude by the input difference. The shift preserves
    the release and changes its probability by the exact privacy factor. -/
theorem laplaceAt_distance (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x : Int) (k : Nat) (event : Int → Bool) :
    let c := ENNReal.ofReal (Real.exp ((den : ℝ)*(k : ℝ)/num))
    Law.mass (laplaceAt num den hn hd x).law event ≤
      c * Law.mass (laplaceAt num den hn hd (x+k)).law event ∧
    Law.mass (laplaceAt num den hn hd (x+k)).law event ≤
      c * Law.mass (laplaceAt num den hn hd x).law event := by
  dsimp only
  let p := Sampler.laplaceMagnitude num den hn hd
  let c := ENNReal.ofReal (Real.exp ((den : ℝ)*(k : ℝ)/num))
  have hs (a : Nat) : p.law a = c * p.law (a+k) :=
    Sampler.laplaceMagnitude_shift num den hn hd a k
  simp only [laplaceAt_mass]
  change (∑' ab, laplaceMass p x event ab) ≤ c * (∑' ab, laplaceMass p (x+k) event ab) ∧
      (∑' ab, laplaceMass p (x+k) event ab) ≤ c * (∑' ab, laplaceMass p x event ab)
  constructor
  · let shift : Nat × Nat → Nat × Nat := fun ab => (ab.1,ab.2+k)
    have hi : Function.Injective shift := by
      rintro ⟨a,b⟩ ⟨u,v⟩ h
      simp [shift] at h
      simp [h]
    calc
      _ = ∑' ab, c * laplaceMass p (x+k) event (shift ab) := by
        apply tsum_congr
        rintro ⟨a,b⟩
        have he : x+(k : Int)+((a : Int)-((b+k : Nat) : Int)) = x+((a : Int)-(b : Int)) := by
          push_cast
          omega
        simp only [laplaceMass,shift,he]
        split
        · conv_lhs => rw [hs b]
          ac_rfl
        · simp
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl (tsum_comp_le_tsum_of_injective hi _)
  · let shift : Nat × Nat → Nat × Nat := fun ab => (ab.1+k,ab.2)
    have hi : Function.Injective shift := by
      rintro ⟨a,b⟩ ⟨u,v⟩ h
      simp [shift] at h
      simp [h]
    calc
      _ = ∑' ab, c * laplaceMass p x event (shift ab) := by
        apply tsum_congr
        rintro ⟨a,b⟩
        have he : x+(((a+k : Nat) : Int)-(b : Int)) = x+(k : Int)+((a : Int)-(b : Int)) := by
          push_cast
          omega
        simp only [laplaceMass,shift,he]
        split
        · conv_lhs => rw [hs a]
          ac_rfl
        · simp
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl (tsum_comp_le_tsum_of_injective hi _)

theorem laplaceAt_bound (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x y : Int) (d : Nat) (h₁ : x ≤ y+(d : Int)) (h₂ : y ≤ x+(d : Int))
    (event : Int → Bool) :
    Law.mass (laplaceAt num den hn hd x).law event ≤
      ENNReal.ofReal (Real.exp ((den : ℝ)*(d : ℝ)/num)) *
        Law.mass (laplaceAt num den hn hd y).law event := by
  have hcoef (k : Nat) (hk : k ≤ d) :
      ENNReal.ofReal (Real.exp ((den : ℝ)*(k : ℝ)/num)) ≤
        ENNReal.ofReal (Real.exp ((den : ℝ)*(d : ℝ)/num)) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by positivity)) (by positivity)
  by_cases h : x ≤ y
  · let k := (y-x).toNat
    have he : y = x+(k : Int) := by dsimp [k]; omega
    have hk : k ≤ d := by dsimp [k]; omega
    have hb := (laplaceAt_distance num den hn hd x k event).1
    rw [← he] at hb
    exact hb.trans (mul_le_mul' (hcoef k hk) le_rfl)
  · let k := (x-y).toNat
    have he : x = y+(k : Int) := by dsimp [k]; omega
    have hk : k ≤ d := by dsimp [k]; omega
    have hb := (laplaceAt_distance num den hn hd y k event).2
    rw [← he] at hb
    exact hb.trans (mul_le_mul' (hcoef k hk) le_rfl)

/-- Positive rational scale, unbounded integer carrier, and a single
    outward rounding of the exact sensitivity/scale quotient. -/
def makeDiscreteLaplace (domain : IntDomain Int) (metric : AbsoluteDistance)
    (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    Measurement (IntDomain Int) AbsoluteDistance Int where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := True.intro
  eval := laplaceAt num den hn hd
  map d := PrivacyGuarantee.pureDP (Numerics.roundUp ((den : Rat)*(d : Rat)/num))
  normalized x _ := laplaceAt_normalized num den hn hd x
  private' x y d _ _ h := by
    apply PrivacyGuarantee.pureDP_sound
    · apply MaxDivergence.of_exp_bound
      · positivity
      · intro event
        have hb := laplaceAt_bound num den hn hd x y d h.1 h.2 event
        push_cast
        exact hb
    · apply MaxDivergence.of_exp_bound
      · positivity
      · intro event
        have hb := laplaceAt_bound num den hn hd y x d h.2 h.1 event
        push_cast
        exact hb

/-- A finite positive binary64 scale is an exact positive rational.
    The denominator invariant is supplied by Rat, not a second runtime check.
    Reject zero, negative scales, infinities and NaNs. -/
def makeDiscreteLaplaceFloat (domain : IntDomain Int) (metric : AbsoluteDistance) (scale : Float) :
    Option (Measurement (IntDomain Int) AbsoluteDistance Int) := do
  let s ← Model.toRat? (Numerics.ofFloat scale)
  if h : 0 < s.num.toNat then
    some (makeDiscreteLaplace domain metric s.num.toNat s.den h s.den_pos)
  else none

end OpenDP
