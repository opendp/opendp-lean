module

public import OpenDP.Measurements.RandomizedResponse
public meta import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Linarith
public meta import Mathlib.InformationTheory.Coding.Kraft
public meta import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open scoped ENNReal

set_option warningAsError true

namespace OpenDP

open Compact (Sampler)

/-- Fixed-parameter fixture uses the general constructor and the same measure. -/
def randomizedResponse : Measurement BoolDomain DiscreteDistance Bool :=
  makeRandomizedResponse64 (3 * Sampler.bernoulliGrid / 4) (by decide) (by decide)

/-- The difference of independent geometric draws has the two-sided
    geometric law. Clamp the released count at zero by postprocessing. -/
def noisyCount (x : Nat) : Sampler Nat :=
  (Sampler.pair Sampler.geom Sampler.geom).bind fun (a,b) =>
    Sampler.pure (x+a-b)

noncomputable def countMass (x : Nat) (event : Nat → Bool) (ab : Nat × Nat) : ℝ≥0∞ :=
  if event (x+ab.1-ab.2) then Sampler.geom.law ab.1 * Sampler.geom.law ab.2 else 0

theorem noisyCount_mass (x : Nat) (event : Nat → Bool) :
    Law.mass (noisyCount x).law event = ∑' ab, countMass x event ab := by
  rw [noisyCount,mass_bind_pure]
  unfold Law.mass
  apply tsum_congr
  rintro ⟨a,b⟩
  rw [Sampler.pair_law]
  rfl

/-- An injective shift of one noise draw preserves the released value and
    costs exactly a factor two in probability. No convolution formula. -/
theorem noisyCount_step (x : Nat) (event : Nat → Bool) :
    Law.mass (noisyCount x).law event ≤ 2 * Law.mass (noisyCount (x+1)).law event ∧
    Law.mass (noisyCount (x+1)).law event ≤ 2 * Law.mass (noisyCount x).law event := by
  simp only [noisyCount_mass]
  constructor
  · let shift : Nat × Nat → Nat × Nat := fun ab => (ab.1,ab.2+1)
    have hs : Function.Injective shift := by
      rintro ⟨a,b⟩ ⟨c,d⟩ h
      simp [shift] at h
      simp [h]
    calc
      _ = ∑' ab, 2 * countMass (x+1) event (shift ab) := by
        apply tsum_congr
        rintro ⟨a,b⟩
        have he : x+1+a-(b+1) = x+a-b := by omega
        simp only [countMass,shift,he]
        split
        · rw [← Sampler.geom_two_succ b]
          ac_rfl
        · simp
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl (tsum_comp_le_tsum_of_injective hs _)
  · let shift : Nat × Nat → Nat × Nat := fun ab => (ab.1+1,ab.2)
    have hs : Function.Injective shift := by
      rintro ⟨a,b⟩ ⟨c,d⟩ h
      simp [shift] at h
      simp [h]
    calc
      _ = ∑' ab, 2 * countMass x event (shift ab) := by
        apply tsum_congr
        rintro ⟨a,b⟩
        have he : x+(a+1)-b = x+1+a-b := by omega
        simp only [countMass,shift,he]
        split
        · rw [← Sampler.geom_two_succ a]
          ac_rfl
        · simp
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl (tsum_comp_le_tsum_of_injective hs _)

theorem noisyCount_distance (x k : Nat) (event : Nat → Bool) :
    Law.mass (noisyCount x).law event ≤ ((2^k : Nat) : ℝ≥0∞) *
      Law.mass (noisyCount (x+k)).law event ∧
    Law.mass (noisyCount (x+k)).law event ≤ ((2^k : Nat) : ℝ≥0∞) *
      Law.mass (noisyCount x).law event := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := noisyCount_step (x+k) event
    constructor
    · calc
        _ ≤ ((2^k : Nat) : ℝ≥0∞) * Law.mass (noisyCount (x+k)).law event := ih.1
        _ ≤ ((2^k : Nat) : ℝ≥0∞) * (2 * Law.mass (noisyCount (x+k+1)).law event) :=
          mul_le_mul' le_rfl hs.1
        _ = _ := by simp only [pow_succ,Nat.cast_mul,Nat.cast_ofNat,Nat.add_assoc,mul_assoc]
    · calc
        _ ≤ 2 * Law.mass (noisyCount (x+k)).law event := hs.2
        _ ≤ 2 * (((2^k : Nat) : ℝ≥0∞) * Law.mass (noisyCount x).law event) :=
          mul_le_mul' le_rfl ih.2
        _ = _ := by
          simp only [pow_succ,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
          exact mul_left_comm _ _ _

theorem noisyCount_bound (x y a b : Nat) (h₁ : x ≤ y+a) (h₂ : y ≤ x+b)
    (event : Nat → Bool) :
    Law.mass (noisyCount x).law event ≤ ((2^(max a b) : Nat) : ℝ≥0∞) *
      Law.mass (noisyCount y).law event := by
  by_cases h : x ≤ y
  · have he : y = x+(y-x) := by omega
    have hk : y-x ≤ max a b := by omega
    have hm : (2^(y-x) : Nat) ≤ 2^(max a b) := Nat.pow_le_pow_right (by decide) hk
    have hm' : ((2^(y-x) : Nat) : ℝ≥0∞) ≤ ((2^(max a b) : Nat) : ℝ≥0∞) := by exact_mod_cast hm
    have hp := (noisyCount_distance x (y-x) event).1
    rw [← he] at hp
    exact hp.trans (mul_le_mul' hm' le_rfl)
  · have he : x = y+(x-y) := by omega
    have hk : x-y ≤ max a b := by omega
    have hm : (2^(x-y) : Nat) ≤ 2^(max a b) := Nat.pow_le_pow_right (by decide) hk
    have hm' : ((2^(x-y) : Nat) : ℝ≥0∞) ≤ ((2^(max a b) : Nat) : ℝ≥0∞) := by exact_mod_cast hm
    have hp := (noisyCount_distance y (x-y) event).2
    rw [← he] at hp
    exact hp.trans (mul_le_mul' hm' le_rfl)

def discreteLaplaceCount : Measurement (IntDomain Nat) DirectionalDistance Nat where
  inputDomain := {}
  inputMetric := .unit
  inputCompatible := True.intro
  eval := noisyCount
  map (d : Nat × Nat) := PrivacyGuarantee.pureDP
    (Numerics.roundUp ((max d.1 d.2 : Nat) * Numerics.logUpper 2))
  normalized x _ := Sampler.normalized_bind _ _
    (Sampler.pair_normalized _ _ Sampler.geom_normalized Sampler.geom_normalized)
    fun _ => Sampler.pure_normalized _
  private' (x : Nat) (y : Nat) (d : Nat × Nat) _ _ h := by
    have hlog : (2 : ℝ) ≤ Real.exp (Numerics.logUpper 2 : ℝ) := by
      simpa using Numerics.logUpper_sound 2 (by decide)
    have hnonneg : 0 ≤ Numerics.logUpper 2 := by
      have he : Real.exp 0 ≤ Real.exp (Numerics.logUpper 2 : ℝ) := by
        rw [Real.exp_zero]
        linarith
      exact_mod_cast Real.exp_le_exp.mp he
    have hc : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (Numerics.logUpper 2 : ℝ)) := by
      simpa using ENNReal.ofReal_le_ofReal hlog
    let k := max d.1 d.2
    have hk : ((2^k : Nat) : ℝ≥0∞) ≤
        ENNReal.ofReal (Real.exp (((k : Rat)*Numerics.logUpper 2 : Rat) : ℝ)) := by
      push_cast
      rw [Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_nonneg _)]
      exact pow_le_pow_left' hc _
    apply PrivacyGuarantee.pureDP_sound
    · apply MaxDivergence.of_exp_bound
      · positivity
      · intro event
        exact (noisyCount_bound x y d.1 d.2 h.1 h.2 event).trans (mul_le_mul' hk le_rfl)
    · apply MaxDivergence.of_exp_bound
      · positivity
      · intro event
        have hb := noisyCount_bound y x d.2 d.1 h.2 h.1 event
        rw [max_comm d.2 d.1] at hb
        exact hb.trans (mul_le_mul' hk le_rfl)

end OpenDP
