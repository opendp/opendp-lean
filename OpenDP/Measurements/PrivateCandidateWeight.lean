module

public import OpenDP.Measurements.PrivateCandidateMaximum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

theorem maximumWeight_ne_top (l u : ℝ≥0∞) (hl : l ≠ ∞) (hu : u ≠ ∞)
    (n : Nat) : maximumWeight l u n ≠ ∞ := by
  induction n with
  | zero => simp [maximumWeight]
  | succ n ih =>
    rw [maximumWeight]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top hu,ENNReal.mul_ne_top hl ih⟩

/-- The real polynomial obtained from the discrete divided difference.
    This also holds on the diagonal l=u, where no quotient is defined. -/
theorem maximumWeight_toReal_step (l u : ℝ≥0∞) (hl : l ≠ ∞) (hu : u ≠ ∞)
    (n : Nat) :
    (maximumWeight l u (n+1)).toReal =
      u.toReal^(n+1)+l.toReal*(maximumWeight l u n).toReal := by
  rw [maximumWeight,ENNReal.toReal_add (ENNReal.pow_ne_top hu)
    (ENNReal.mul_ne_top hl (maximumWeight_ne_top l u hl hu n)),
    ENNReal.toReal_mul,ENNReal.toReal_pow]

theorem maximumWeight_toReal_sub_mul (l u : ℝ≥0∞) (hl : l ≠ ∞) (hu : u ≠ ∞)
    (n : Nat) :
    (u.toReal-l.toReal)*(maximumWeight l u n).toReal =
      u.toReal^(n+1)-l.toReal^(n+1) := by
  induction n with
  | zero => simp [maximumWeight]
  | succ n ih =>
    rw [maximumWeight_toReal_step l u hl hu n,mul_add,
      show (u.toReal-l.toReal)*(l.toReal*(maximumWeight l u n).toReal) =
        l.toReal*((u.toReal-l.toReal)*(maximumWeight l u n).toReal) by ring,ih]
    rw [pow_succ _ (n+1),pow_succ _ (n+1)]
    ring

theorem maximumWeight_toReal_diag (u : ℝ≥0∞) (hu : u ≠ ∞) (n : Nat) :
    (maximumWeight u u n).toReal = (n+1 : ℝ)*u.toReal^n := by
  induction n with
  | zero => simp [maximumWeight]
  | succ n ih =>
    rw [maximumWeight_toReal_step u u hu hu n,ih,pow_succ]
    push_cast
    ring

/-- A uniform interpolation of the strict and inclusive CDFs gives the
    fixed-count weight. Integration here is an analytical identity for a
    polynomial; no auxiliary continuous randomness enters the mechanism. -/
theorem maximumWeight_integral (l u : ℝ≥0∞) (hl : l ≠ ∞) (hu : u ≠ ∞)
    (n : Nat) :
    (maximumWeight l u n).toReal =
      ∫ t : ℝ in (0 : ℝ)..1, (n+1 : ℝ)*
        (l.toReal+(u.toReal-l.toReal)*t)^n := by
  let a := l.toReal
  let b := u.toReal
  change _ = ∫ t : ℝ in (0 : ℝ)..1, (n+1 : ℝ)*(a+(b-a)*t)^n
  by_cases hab : a = b
  · have hlu : l = u := by
      calc
        l = ENNReal.ofReal l.toReal := (ENNReal.ofReal_toReal hl).symm
        _ = ENNReal.ofReal u.toReal := congrArg ENNReal.ofReal hab
        _ = u := ENNReal.ofReal_toReal hu
    subst l
    rw [maximumWeight_toReal_diag u hu]
    simp [a,b]
  · have hdiff : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    let f : ℝ → ℝ := fun t => (a+(b-a)*t)^(n+1)
    let g : ℝ → ℝ := fun t => (n+1 : ℝ)*(a+(b-a)*t)^n
    have hd (t : ℝ) : HasDerivAt f ((b-a)*g t) t := by
      have h := ((hasDerivAt_const t a).add (hasDerivAt_const_mul (x := t) (b-a))).pow (n+1)
      convert h using 1
      simp [g]
      ring
    have hcont : Continuous (fun t => (b-a)*g t) := by dsimp [g]; fun_prop
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) (fun t _ => hd t) (hcont.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul] at hi
    have hf : f 1-f 0 = b^(n+1)-a^(n+1) := by
      simp [f]
    rw [hf] at hi
    change _ = ∫ t in (0 : ℝ)..1, g t
    have hw := maximumWeight_toReal_sub_mul l u hl hu n
    change (b-a)*(maximumWeight l u n).toReal = _ at hw
    exact mul_left_cancel₀ hdiff (hw.trans hi.symm)


/-- A finite first moment justifies summing the fixed-count integral
    identities. The derivative series is evaluated only on [0,1]. -/
theorem randomMaximumWeight_integral (count : Compact.Sampler Nat) (l u : ℝ≥0∞)
    (hl : l ≤ u) (hu : u ≤ 1) (g : ℝ → ℝ)
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasSum (fun n : Nat => (n+1 : ℝ)*(count.law (n+1)).toReal*x^n) (g x)) :
    randomMaximumWeight count l u ≠ ∞ ∧
      (randomMaximumWeight count l u).toReal =
        ∫ t : ℝ in (0 : ℝ)..1, g (l.toReal+(u.toReal-l.toReal)*t) := by
  have huf : u ≠ ∞ := ne_top_of_le_ne_top (by simp) hu
  have hlf : l ≠ ∞ := ne_top_of_le_ne_top huf hl
  let a := l.toReal
  let b := u.toReal
  let c : Nat → ℝ := fun n => (n+1 : ℝ)*(count.law (n+1)).toReal
  let x : ℝ → ℝ := fun t => a+(b-a)*t
  have hab : a ≤ b := ENNReal.toReal_mono huf hl
  have hb : b ≤ 1 := by
    simpa [b] using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hu
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hx (t : ℝ) (ht : t ∈ Set.uIoc (0 : ℝ) 1) : x t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have h0 := ht.1.le
    have h1 := ht.2
    dsimp [x]
    constructor
    · exact add_nonneg ha (mul_nonneg (sub_nonneg.mpr hab) h0)
    · calc
        a+(b-a)*t ≤ a+(b-a)*1 :=
          add_le_add_right (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hab)) a
        _ = b := by ring
        _ ≤ 1 := hb
  have hc : Summable c := by
    simpa [c] using (hg 1 (by simp)).summable
  have hc0 (n : Nat) : 0 ≤ c n := by dsimp [c]; positivity
  let F : Nat → ℝ → ℝ := fun n t => c n*(x t)^n
  have hF (n : Nat) : Continuous (F n) := by dsimp [F,x]; fun_prop
  have hs : HasSum (fun n : Nat => ∫ t in (0 : ℝ)..1, F n t)
      (∫ t in (0 : ℝ)..1, g (x t)) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => c n)
    · exact fun n => (hF n).aestronglyMeasurable
    · intro n
      exact Filter.Eventually.of_forall fun t ht => by
        have hxt := hx t ht
        have hp := pow_nonneg hxt.1 n
        have hp1 : x t ^ n ≤ 1 := pow_le_one₀ hxt.1 hxt.2
        dsimp [F]
        rw [abs_of_nonneg (mul_nonneg (hc0 n) hp)]
        exact mul_le_of_le_one_right (hc0 n) hp1
    · exact Filter.Eventually.of_forall fun _ _ => hc
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun t ht => hg (x t) (hx t ht)
  have hterm (n : Nat) :
      (∫ t in (0 : ℝ)..1, F n t) =
        (count.law (n+1)*maximumWeight l u n).toReal := by
    rw [ENNReal.toReal_mul,maximumWeight_integral l u hlf huf n,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [F,c,x,a,b]
    ring
  have hsum : HasSum (fun n : Nat => (count.law (n+1)*maximumWeight l u n).toReal)
      (∫ t in (0 : ℝ)..1, g (x t)) := by
    simpa only [hterm] using hs
  have hfinite (n : Nat) : count.law (n+1)*maximumWeight l u n ≠ ∞ :=
    ENNReal.mul_ne_top
      (ne_top_of_le_ne_top (by simp) (Compact.Sampler.law_le_one count (n+1)))
      (maximumWeight_ne_top l u hlf huf n)
  constructor
  · unfold randomMaximumWeight
    have hh := hsum.summable.tsum_ofReal_ne_top
    have he : (fun n : Nat => ENNReal.ofReal (count.law (n+1)*maximumWeight l u n).toReal) =
        (fun n : Nat => count.law (n+1)*maximumWeight l u n) := by
      funext n
      exact ENNReal.ofReal_toReal (hfinite n)
    rw [he] at hh
    exact hh
  · unfold randomMaximumWeight
    rw [ENNReal.tsum_toReal_eq hfinite,hsum.tsum_eq]

end OpenDP
