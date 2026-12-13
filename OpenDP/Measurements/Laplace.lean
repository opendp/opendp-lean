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

/-- The executable location shift is a bijection of the integer carrier. -/
theorem laplaceAt_law (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x z : Int) :
    (laplaceAt num den hn hd x).law z =
      (Sampler.discreteLaplace num den hn hd).law (z-x) := by
  let e : Int ≃ Int :=
    { toFun := fun u => x+u
      invFun := fun u => u-x
      left_inv := fun u => by dsimp; omega
      right_inv := fun u => by dsimp; omega }
  exact Sampler.map_equiv_law e _ z

/-- Split the release law at an integer threshold. The positive side
    starts at the threshold and the negative side ends one below it. -/
theorem laplaceAt_upper_tail (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x : Int) (k : Nat) :
    Law.mass (laplaceAt num den hn hd x).law (fun z => decide (x+(k : Int) ≤ z)) =
      (ENNReal.ofReal (Real.exp (-(den : ℝ)/num)))^k /
        (1+ENNReal.ofReal (Real.exp (-(den : ℝ)/num))) := by
  classical
  let e : Nat ⊕ Nat ≃ Int :=
    Sampler.intSignEquiv.trans
      { toFun := fun u => x+(k : Int)+u
        invFun := fun u => u-(x+(k : Int))
        left_inv := fun u => by dsimp; omega
        right_inv := fun u => by dsimp; omega }
  unfold Law.mass
  rw [← e.tsum_eq, Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  have hpos (n : Nat) : e (.inl n) = x+((n+k : Nat) : Int) := by
    change x+(k : Int)+(n : Int) = _
    push_cast
    omega
  have hneg (n : Nat) : e (.inr n) = x+(k : Int)-((n+1 : Nat) : Int) := by
    change x+(k : Int)+Int.negSucc n = _
    omega
  simp only [hpos,hneg]
  have h1 (n : Nat) : x+(k : Int) ≤ x+((n+k : Nat) : Int) := by omega
  have h2 (n : Nat) : ¬ x+(k : Int) ≤ x+(k : Int)-((n+1 : Nat) : Int) := by omega
  simp only [h1,h2,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false,tsum_zero,add_zero,laplaceAt_law]
  have hs (n : Nat) : x+((n+k : Nat) : Int)-x = ((n+k : Nat) : Int) := by omega
  simp only [hs]
  exact Sampler.discreteLaplace_tail num den hn hd k

theorem laplaceAt_lower_tail (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x : Int) (k : Nat) :
    Law.mass (laplaceAt num den hn hd x).law (fun z => decide (z ≤ x-(k : Int))) =
      (ENNReal.ofReal (Real.exp (-(den : ℝ)/num)))^k /
        (1+ENNReal.ofReal (Real.exp (-(den : ℝ)/num))) := by
  classical
  let e : Int ≃ Int :=
    { toFun := fun z => 2*x-z
      invFun := fun z => 2*x-z
      left_inv := fun z => by dsimp; omega
      right_inv := fun z => by dsimp; omega }
  unfold Law.mass
  rw [← e.tsum_eq]
  calc
    _ = Law.mass (laplaceAt num den hn hd x).law (fun z => decide (x+(k : Int) ≤ z)) := by
      unfold Law.mass
      apply tsum_congr
      intro z
      have he : e z ≤ x-(k : Int) ↔ x+(k : Int) ≤ z := by
        change 2*x-z ≤ x-(k : Int) ↔ _
        omega
      have hsym : (laplaceAt num den hn hd x).law (e z) =
          (laplaceAt num den hn hd x).law z := by
        rw [laplaceAt_law,laplaceAt_law]
        have h : e z-x = -(z-x) := by change 2*x-z-x = _; omega
        rw [h,Sampler.discreteLaplace_neg]
      by_cases h : x+(k : Int) ≤ z
      · simp [h,he.mpr h,hsym]
      · simp [h,show ¬ e z ≤ x-(k : Int) from fun hh => h (he.mp hh)]
    _ = _ := laplaceAt_upper_tail num den hn hd x k

/-- The privacy-loss cutoff for two integer locations. A threshold m
    between the locations has loss rate(k-2m); the next integer is below it.
    These inequalities are the only floor-arithmetic facts needed to
    identify the maximizing half-line. -/
theorem laplaceCutoff (k m : Nat) (e rate : ℝ)
    (hrate : 0 < rate) (hm : m ≤ k)
    (he : 0 ≤ e)
    (hlo : e ≤ rate*((k : ℝ)-2*(m : ℝ)))
    (hhi : rate*((k : ℝ)-2*((m : ℝ)+1)) ≤ e)
    (z : Int) :
    ((z ≤ (m : Int)) →
      e ≤ rate*(((z-(k : Int)).natAbs : ℝ)-(z.natAbs : ℝ))) ∧
    (((m : Int) < z) →
      rate*(((z-(k : Int)).natAbs : ℝ)-(z.natAbs : ℝ)) ≤ e) := by
  constructor
  · intro hz
    by_cases hz0 : z ≤ 0
    · have h1 : (z-(k : Int)).natAbs = ((k : Int)-z).toNat := by omega
      have h2 : z.natAbs = (-z).toNat := by omega
      rw [h1,h2]
      have hc : (((k : Int)-z).toNat : ℝ) = (k : ℝ)-(z : ℝ) := by
        have hi : (((k : Int)-z).toNat : Int) = (k : Int)-z := by omega
        exact_mod_cast hi
      have hz' : ((-z).toNat : ℝ) = -(z : ℝ) := by
        have hi : ((-z).toNat : Int) = -z := by omega
        exact_mod_cast hi
      rw [hc,hz']
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
      nlinarith
    · have hzk : z ≤ (k : Int) := by omega
      have h1 : ((z-(k : Int)).natAbs : Int) = (k : Int)-z := by omega
      have h2 : (z.natAbs : Int) = z := by omega
      have h1' : ((z-(k : Int)).natAbs : ℝ) = (k : ℝ)-(z : ℝ) := by
        have hcast := congrArg (fun t : Int => (t : ℝ)) h1
        simp only [Int.cast_natCast,Int.cast_sub] at hcast
        exact hcast
      have h2' : (z.natAbs : ℝ) = (z : ℝ) := by
        have hcast := congrArg (fun t : Int => (t : ℝ)) h2
        simp only [Int.cast_natCast,Int.cast_sub] at hcast
        exact hcast
      rw [h1',h2']
      have hz' : (z : ℝ) ≤ (m : ℝ) := by exact_mod_cast hz
      nlinarith
  · intro hz
    by_cases hzk : (k : Int) ≤ z
    · have h1 : ((z-(k : Int)).natAbs : Int) = z-(k : Int) := by omega
      have h2 : (z.natAbs : Int) = z := by omega
      have h1' : ((z-(k : Int)).natAbs : ℝ) = (z : ℝ)-(k : ℝ) := by
        have hcast := congrArg (fun t : Int => (t : ℝ)) h1
        simp only [Int.cast_natCast,Int.cast_sub] at hcast
        exact hcast
      have h2' : (z.natAbs : ℝ) = (z : ℝ) := by
        have hcast := congrArg (fun t : Int => (t : ℝ)) h2
        simp only [Int.cast_natCast,Int.cast_sub] at hcast
        exact hcast
      rw [h1',h2']
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
      nlinarith
    · have h1 : ((z-(k : Int)).natAbs : Int) = (k : Int)-z := by omega
      have h2 : (z.natAbs : Int) = z := by omega
      have h1' : ((z-(k : Int)).natAbs : ℝ) = (k : ℝ)-(z : ℝ) := by
        have hcast := congrArg (fun t : Int => (t : ℝ)) h1
        simp only [Int.cast_natCast,Int.cast_sub] at hcast
        exact hcast
      have h2' : (z.natAbs : ℝ) = (z : ℝ) := by
        have hcast := congrArg (fun t : Int => (t : ℝ)) h2
        simp only [Int.cast_natCast,Int.cast_sub] at hcast
        exact hcast
      rw [h1',h2']
      have hz' : (m : ℝ)+1 ≤ (z : ℝ) := by
        have hi : (m : Int)+1 ≤ z := by omega
        exact_mod_cast hi
      nlinarith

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
