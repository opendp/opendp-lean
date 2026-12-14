module

public import OpenDP.Measurements.ZeroScale
public import OpenDP.Measures
public import OpenDP.Samplers.Gaussian
public meta import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public meta import Mathlib.Analysis.PSeries
public meta import Mathlib.Analysis.SumIntegralComparisons
public import OpenDP.Numerics

@[expose] public section

open scoped ENNReal Real Topology FourierTransform
open Filter Asymptotics

namespace OpenDP

open Compact (Sampler)
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

noncomputable def gaussianWeight (c u z : ℝ) : ℝ :=
  Real.exp (-c*(z-u)^2)

noncomputable def gaussianPartition (c u : ℝ) : ℝ≥0∞ :=
  ∑' z : Int, ENNReal.ofReal (gaussianWeight c u z)

private theorem gaussianWeight_summable (c : ℝ) (hc : 0 < c) (u : ℝ) :
    Summable fun n : Int => gaussianWeight c u n := by
  have hdec : (fun x : ℝ => (gaussianWeight c u x : ℂ)) =O[cocompact ℝ]
      (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
    have hn : (-(c : ℂ)).re < 0 := by simpa using neg_lt_zero.mpr hc
    have h := (cexp_neg_quadratic_isLittleO_abs_rpow_cocompact hn
      (2*(c : ℂ)*(u : ℂ)) (-2)).isBigO.const_mul_left (Complex.exp (-(c : ℂ)*(u : ℂ)^2))
    convert h using 1
    funext x
    simp only [gaussianWeight,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_mul,
      Complex.ofReal_pow,Complex.ofReal_sub]
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [← Complex.summable_ofReal]
  exact summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    (hdec.comp_tendsto Int.tendsto_coe_cofinite)

/-- The lattice sum of a shifted Gaussian is maximized at zero.
    Poisson summation gives a Fourier series with nonnegative real
    coefficients and unit-modulus phases. -/
private theorem gaussianPartition_bounds_pi (a : ℝ) (ha : 0 < a) (u : ℝ) :
    (∑' n : Int, gaussianWeight (Real.pi*a) (-u) n) ≤
      (∑' n : Int, gaussianWeight (Real.pi*a) 0 n) ∧
    1/a^(1/2 : ℝ) ≤ ∑' n : Int, gaussianWeight (Real.pi*a) 0 n := by
  let f : ℝ → ℂ := fun x => Complex.exp (-(Real.pi : ℂ)*(a : ℂ)*(x : ℂ)^2)
  let g : ℝ → ℝ := fun x => 1 / a^(1/2 : ℝ) * Real.exp (-Real.pi/a*x^2)
  have hF : 𝓕 f = fun x : ℝ => 1/(a : ℂ)^(1/2 : ℂ) *
      Complex.exp (-(Real.pi : ℂ)/(a : ℂ)*(x : ℂ)^2) :=
    fourier_gaussian_pi (by simpa using ha)
  have hfg : 𝓕 f = fun x : ℝ => (g x : ℂ) := by
    rw [hF]
    funext x
    simp only [g,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_exp,Complex.ofReal_cpow ha.le,Complex.ofReal_ofNat,
      Complex.ofReal_neg,Complex.ofReal_pow]
  have h1 : 0 < ((Real.pi : ℂ)*(a : ℂ)).re := by
    simpa only [← Complex.ofReal_mul,Complex.ofReal_re] using mul_pos Real.pi_pos ha
  have h2 : 0 < ((Real.pi : ℂ)/(a : ℂ)).re := by
    simpa only [← Complex.ofReal_div,Complex.ofReal_re] using div_pos Real.pi_pos ha
  have hf : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
    simpa only [f,neg_mul] using (isLittleO_exp_neg_mul_sq_cocompact h1 (-2)).isBigO
  have hFf : (𝓕 f) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
    rw [hF]
    simpa only [neg_div] using
      (isLittleO_exp_neg_mul_sq_cocompact h2 (-2)).isBigO.const_mul_left
        (1/(a : ℂ)^(1/2 : ℂ))
  have hs : Summable fun n : Int => (𝓕 f) (n : ℝ) :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (hFf.comp_tendsto Int.tendsto_coe_cofinite)
  have hphase (n : Int) : ‖fourier n (u : UnitAddCircle)‖ = 1 :=
    Circle.norm_coe _
  have hn (n : Int) : ‖(𝓕 f) (n : ℝ)‖ = g n := by
    rw [hfg,Complex.norm_real,Real.norm_of_nonneg (by dsimp [g]; positivity)]
  have hS : Summable fun n : Int => ‖(𝓕 f) (n : ℝ) * fourier n (u : UnitAddCircle)‖ := by
    simpa only [norm_mul,hphase,mul_one] using hs.norm
  have hpoint (v : ℝ) (n : Int) :
      (gaussianWeight (Real.pi*a) (-v) n : ℂ) = f (v+n) := by
    simp only [gaussianWeight,f,sub_neg_eq_add,Complex.ofReal_exp,Complex.ofReal_mul,
      Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_intCast]
    congr 1
    ring
  have hshift : Complex.ofReal (∑' n : Int, gaussianWeight (Real.pi*a) (-u) n) =
      ∑' n : Int, f (u+n) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr (hpoint u)
  have hpoisson (v : ℝ) := Real.tsum_eq_tsum_fourier_of_rpow_decay
    (f := f) (by dsimp [f]; fun_prop) one_lt_two hf hFf v
  have hcenter : (∑' n : Int, f n) = ∑' n : Int, (g n : ℂ) := by
    simpa only [zero_add,show ((0 : ℝ) : UnitAddCircle) = 0 from rfl,
      fourier_eval_zero,mul_one,hfg] using hpoisson 0
  have hc : (∑' n : Int, g n) = ∑' n : Int, gaussianWeight (Real.pi*a) 0 n := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum,Complex.ofReal_tsum,← hcenter]
    apply tsum_congr
    intro n
    simpa only [neg_zero,zero_add] using (hpoint 0 n).symm
  constructor
  · calc
      _ = ‖∑' n : Int, f (u+n)‖ := by
        rw [← hshift,Complex.norm_real]
        exact (Real.norm_of_nonneg (tsum_nonneg fun n : Int =>
          show 0 ≤ gaussianWeight (Real.pi*a) (-u) n from Real.exp_nonneg _)).symm
      _ = ‖∑' n : Int, (𝓕 f) (n : ℝ) * fourier n (u : UnitAddCircle)‖ :=
        congrArg norm (hpoisson u)
      _ ≤ ∑' n : Int, ‖(𝓕 f) (n : ℝ) * fourier n (u : UnitAddCircle)‖ :=
        norm_tsum_le_tsum_norm hS
      _ = ∑' n : Int, g n := by simp only [norm_mul,hphase,mul_one,hn]
      _ = _ := hc
  · rw [← hc]
    have hsg : Summable (fun n : Int => g n) := by
      simpa only [hn] using hs.norm
    have h := hsg.le_tsum 0 (fun n _ => by dsimp [g]; positivity)
    simpa [g] using h

theorem gaussianPartition_le (c : ℝ) (hc : 0 < c) (u : ℝ) :
    gaussianPartition c u ≤ gaussianPartition c 0 := by
  have h := (gaussianPartition_bounds_pi (c/Real.pi) (div_pos hc Real.pi_pos) (-u)).1
  have he : Real.pi*(c/Real.pi) = c := by field_simp
  simp only [he,neg_neg] at h
  have hsum (v : ℝ) : ENNReal.ofReal (∑' n : Int, gaussianWeight c v n) =
      ∑' n : Int, ENNReal.ofReal (gaussianWeight c v n) :=
    ENNReal.ofReal_tsum_of_nonneg (fun n : Int => show 0 ≤ gaussianWeight c v n from Real.exp_nonneg _)
      (gaussianWeight_summable c hc v)
  unfold gaussianPartition
  rw [← hsum u,← hsum 0]
  exact ENNReal.ofReal_le_ofReal h

/-- The centered lattice normalizer dominates the continuous integral.
    This is the zero-frequency term of the same Poisson summation proof. -/
theorem gaussianPartition_lower (c : ℝ) (hc : 0 < c) :
    ENNReal.ofReal (Real.sqrt (Real.pi/c)) ≤ gaussianPartition c 0 := by
  have h := (gaussianPartition_bounds_pi (c/Real.pi) (div_pos hc Real.pi_pos) 0).2
  have he : Real.pi*(c/Real.pi) = c := by field_simp
  rw [he] at h
  have he' : 1/(c/Real.pi)^(1/2 : ℝ) = Real.sqrt (Real.pi/c) := by
    rw [← Real.sqrt_eq_rpow,Real.sqrt_div hc.le,Real.sqrt_div Real.pi_pos.le]
    field_simp
  rw [he'] at h
  unfold gaussianPartition
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n : Int => show 0 ≤ gaussianWeight c 0 n from Real.exp_nonneg _)
    (gaussianWeight_summable c hc 0)]
  exact ENNReal.ofReal_le_ofReal h

def gaussianAt (num den : Nat) (hn : 0 < num) (hd : 0 < den) (x : Int) : Sampler Int :=
  Sampler.map (fun z => x+z) (Sampler.discreteGaussian num den hn hd)

theorem gaussianAt_law (num den : Nat) (hn : 0 < num) (hd : 0 < den) (x z : Int) :
    (gaussianAt num den hn hd x).law z = (Sampler.discreteGaussian num den hn hd).law 0 *
      ENNReal.ofReal (gaussianWeight ((den : ℝ)^2/(2*(num : ℝ)^2)) x z) := by
  let e : Int ≃ Int :=
    ⟨fun a => x+a,fun b => b-x,fun a => by change x+a-x=a; omega,fun b => by change x+(b-x)=b; omega⟩
  change (Sampler.map e _).law z = _
  rw [Sampler.map_equiv_law]
  change (Sampler.discreteGaussian num den hn hd).law (z-x) = _
  rw [Sampler.discreteGaussian_law]
  unfold gaussianWeight
  push_cast
  congr 3
  ring


open MeasureTheory in
/-- The Gaussian integral above an arbitrary real cutoff, expressed using
    FloatLib's error-function specification. -/
theorem gaussianTailIntegral (c a : ℝ) (hc : 0 < c) :
    (∫ x in Set.Ioi a, Real.exp (-c*x^2)) =
      Real.sqrt (Real.pi/c)*(FloatLib.Numerics.erfc (Real.sqrt c*a)/2) := by
  have hunit (u : ℝ) : (∫ x in Set.Ioi u, Real.exp (-x^2)) =
      Real.sqrt Real.pi/2*FloatLib.Numerics.erfc u := by
    let g (x : ℝ) := Real.sqrt Real.pi/2*FloatLib.Numerics.erf x
    have hd (x : ℝ) : HasDerivAt g (Real.exp (-x^2)) x := by
      have h := (FloatLib.Numerics.hasDerivAt_erf x).const_mul (Real.sqrt Real.pi/2)
      have he : Real.sqrt Real.pi/2*(2/Real.sqrt Real.pi*Real.exp (-x^2)) =
          Real.exp (-x^2) := by field_simp
      rwa [he] at h
    have hg : Tendsto g atTop (𝓝 (Real.sqrt Real.pi/2)) := by
      simpa [g] using FloatLib.Numerics.tendsto_erf_atTop.const_mul (Real.sqrt Real.pi/2)
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => hd x)
      (fun x _ => Real.exp_nonneg _) hg]
    unfold g FloatLib.Numerics.erfc
    ring
  have hfun : (fun x : ℝ => Real.exp (-c*x^2)) =
      fun x => Real.exp (-(Real.sqrt c*x)^2) := by
    funext x
    rw [mul_pow,Real.sq_sqrt hc.le,neg_mul]
  rw [hfun,integral_comp_mul_left_Ioi (fun x : ℝ => Real.exp (-x^2)) a
    (Real.sqrt_pos.mpr hc),hunit,Real.sqrt_div Real.pi_pos.le]
  simp only [smul_eq_mul]
  ring

/-- A rigorous one-sided standard-normal upper-tail evaluation. Rational
    argument reduction rounds the standardized cutoff down, and erfcx
    avoids cancellation in the small-probability regime. -/
def gaussianTailUpper (r : Rat) : Rat :=
  let x := min 12 (r*(7071067811865475/10000000000000000 : Rat))
  min (1/2) (Numerics.shiftedExpUpper (-x^2) *
    max 0 (FloatLib.Numerics.Enclosure.erfcx x 64).hi/2)

theorem gaussianTailUpper_sound (r : Rat) (hr : 0 ≤ r) :
    FloatLib.Numerics.erfc (Real.sqrt (1/2)*(r : ℝ))/2 ≤ (gaussianTailUpper r : ℝ) := by
  let a : Rat := 7071067811865475/10000000000000000
  let x := min 12 (r*a)
  have ha : (a : ℝ) ≤ Real.sqrt (1/2) := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)
    have hn := Real.sqrt_nonneg (1/2)
    have hb : (a : ℝ)^2 ≤ 1/2 := by norm_num [a]
    have ha0 : 0 ≤ (a : ℝ) := by norm_num [a]
    exact (sq_le_sq₀ ha0 hn).mp (hb.trans_eq h.symm)
  have hr' : 0 ≤ (r : ℝ) := by exact_mod_cast hr
  have hx : (x : ℝ) ≤ Real.sqrt (1/2)*(r : ℝ) := by
    dsimp [x]
    rw [Rat.cast_min,Rat.cast_mul]
    exact (min_le_right _ _).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ha hr')
  have hm : FloatLib.Numerics.erfc (Real.sqrt (1/2)*(r : ℝ)) ≤ FloatLib.Numerics.erfc x := by
    unfold FloatLib.Numerics.erfc
    exact sub_le_sub_left (FloatLib.Numerics.strictMono_erf.monotone hx) _
  have hpos : 0 ≤ FloatLib.Numerics.erfcx x := (FloatLib.Numerics.erfcx_pos _).le
  have he : FloatLib.Numerics.erfc x =
      Real.exp (-(x : ℝ)^2)*FloatLib.Numerics.erfcx x := by
    rw [FloatLib.Numerics.erfcx,← mul_assoc,← Real.exp_add]
    simp
  have hE := Numerics.shiftedExpUpper_sound (-x^2)
  push_cast at hE
  have hB := ((FloatLib.Numerics.Enclosure.converges_erfcx x).contains 64).2
  unfold gaussianTailUpper
  change _ ≤ ((min (1/2) (Numerics.shiftedExpUpper (-x^2) *
    max 0 (FloatLib.Numerics.Enclosure.erfcx x 64).hi/2) : Rat) : ℝ)
  push_cast
  apply le_min
  · have hh := FloatLib.Numerics.erf_nonneg (mul_nonneg (Real.sqrt_nonneg (1/2 : ℝ)) hr')
    unfold FloatLib.Numerics.erfc
    linarith
  · apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).2
    exact hm.trans (he.le.trans (mul_le_mul hE (hB.trans (le_max_right _ _)) hpos
      ((Real.exp_nonneg _).trans hE)))

/-- A shift of the standardized Gaussian tail preserves the tangent
    exponential decay at the initial cutoff. -/
theorem gaussianTail_shift (u v : ℝ) (hu : 0 ≤ u) (hv : u ≤ v) :
    FloatLib.Numerics.erfc (Real.sqrt (1/2)*v)/2 ≤
      (FloatLib.Numerics.erfc (Real.sqrt (1/2)*u)/2)*Real.exp (-u*(v-u)) := by
  have hanti : AntitoneOn FloatLib.Numerics.erfcx (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun y _ => (FloatLib.Numerics.hasDerivAt_erfcx y).continuousAt.continuousWithinAt)
      (fun y _ => (FloatLib.Numerics.hasDerivAt_erfcx y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [(FloatLib.Numerics.hasDerivAt_erfcx y).deriv]
    have hm := FloatLib.Numerics.mul_erfcx_le (x := y) (interior_subset hy)
    have he : 2 / Real.sqrt Real.pi = 2 * (1 / Real.sqrt Real.pi) := by ring
    rw [he]
    linarith
  let a := Real.sqrt (1/2)*u
  let b := Real.sqrt (1/2)*v
  have ha : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg _) hu
  have hab : a ≤ b := mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)
  have he (x : ℝ) : FloatLib.Numerics.erfc x =
      Real.exp (-x^2)*FloatLib.Numerics.erfcx x := by
    rw [FloatLib.Numerics.erfcx,← mul_assoc,← Real.exp_add]
    simp
  change FloatLib.Numerics.erfc b/2 ≤ (FloatLib.Numerics.erfc a/2)*Real.exp (-u*(v-u))
  rw [he a,he b]
  have hsq : (Real.sqrt (1/2 : ℝ))^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hexp : Real.exp (-b^2) ≤ Real.exp (-a^2)*Real.exp (-u*(v-u)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [a,b]
    rw [mul_pow,mul_pow,hsq]
    nlinarith only [sq_nonneg (v-u)]
  have h := mul_le_mul hexp (hanti ha (ha.trans hab) hab)
    (FloatLib.Numerics.erfcx_pos _).le
    (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  calc
    _ ≤ (Real.exp (-a^2)*Real.exp (-u*(v-u))*FloatLib.Numerics.erfcx a)/2 :=
      div_le_div_of_nonneg_right h (by norm_num)
    _ = _ := by ring

/-- The translated discrete Gaussian tail is an ordinary nonnegative
    lattice sum, with its original normalizer. -/
theorem gaussianAt_upper_tail (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x : Int) (k : Nat) :
    Law.mass (gaussianAt num den hn hd x).law (fun z => decide (x+(k : Int) ≤ z)) =
      (Sampler.discreteGaussian num den hn hd).law 0 *
        ∑' n : Nat, ENNReal.ofReal (Real.exp (-((den : ℝ)^2/(2*(num : ℝ)^2))*
          ((n+k : Nat) : ℝ)^2)) := by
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
  simp only [h1,h2,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false,tsum_zero,add_zero]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [gaussianAt_law]
  unfold gaussianWeight
  push_cast
  congr 3
  ring

/-- Moving the cutoff further into the tail reduces each lattice term
    by at least the tangent exponential factor at the original cutoff. -/
theorem gaussianAt_upper_tail_shift (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x : Int) (k r : Nat) :
    Law.mass (gaussianAt num den hn hd x).law (fun z => decide (x+((k+r : Nat) : Int) ≤ z)) ≤
      ENNReal.ofReal (Real.exp (-((den : ℝ)^2/(2*(num : ℝ)^2))*(2*(k : ℝ)*(r : ℝ)+(r : ℝ)^2))) *
        Law.mass (gaussianAt num den hn hd x).law (fun z => decide (x+(k : Int) ≤ z)) := by
  let c : ℝ := (den : ℝ)^2/(2*(num : ℝ)^2)
  let C := (Sampler.discreteGaussian num den hn hd).law 0
  let w := ENNReal.ofReal (Real.exp (-c*(2*(k : ℝ)*(r : ℝ)+(r : ℝ)^2)))
  rw [gaussianAt_upper_tail,gaussianAt_upper_tail]
  change C * (∑' n : Nat, ENNReal.ofReal (Real.exp (-c*((n+(k+r) : Nat) : ℝ)^2))) ≤
    w*(C*(∑' n : Nat, ENNReal.ofReal (Real.exp (-c*((n+k : Nat) : ℝ)^2))))
  rw [← mul_assoc,mul_comm w C,mul_assoc]
  apply mul_le_mul' le_rfl
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro n
  dsimp [w]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  push_cast
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have h : 0 ≤ 2*(n : ℝ)*r := by positivity
  nlinarith only [mul_nonneg hc h]

theorem gaussianAt_lower_tail (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x : Int) (k : Nat) :
    Law.mass (gaussianAt num den hn hd x).law (fun z => decide (z ≤ x-(k : Int))) =
      Law.mass (gaussianAt num den hn hd x).law (fun z => decide (x+(k : Int) ≤ z)) := by
  classical
  let e : Int ≃ Int :=
    { toFun := fun z => 2*x-z
      invFun := fun z => 2*x-z
      left_inv := fun z => by dsimp; omega
      right_inv := fun z => by dsimp; omega }
  unfold Law.mass
  rw [← e.tsum_eq]
  apply tsum_congr
  intro z
  have he : e z ≤ x-(k : Int) ↔ x+(k : Int) ≤ z := by
    change 2*x-z ≤ x-(k : Int) ↔ _
    omega
  have hsym : (gaussianAt num den hn hd x).law (e z) =
      (gaussianAt num den hn hd x).law z := by
    rw [gaussianAt_law,gaussianAt_law]
    unfold gaussianWeight
    change _ * ENNReal.ofReal (Real.exp (-_ * (((2*x-z : Int) : ℝ)-(x : ℝ))^2)) = _
    push_cast
    congr 3
    ring
  by_cases h : x+(k : Int) ≤ z
  · simp [h,he.mpr h,hsym]
  · simp [h,show ¬ e z ≤ x-(k : Int) from fun hh => h (he.mp hh)]

theorem gaussianPartition_normalized (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    (Sampler.discreteGaussian num den hn hd).law 0 *
      gaussianPartition ((den : ℝ)^2/(2*(num : ℝ)^2)) 0 = 1 := by
  let c : ℝ := (den : ℝ)^2/(2*(num : ℝ)^2)
  let p := gaussianAt num den hn hd 0
  have hp : p.Normalized := Sampler.map_normalized _ _
    (Sampler.discreteGaussian_normalized num den hn hd)
  rw [gaussianPartition,← ENNReal.tsum_mul_left]
  calc
    _ = ∑' z : Int, p.law z := by
      apply tsum_congr
      intro z
      simpa only [Int.cast_zero] using (gaussianAt_law num den hn hd 0 z).symm
    _ = 1 := hp

open MeasureTheory in
/-- Integral comparison and the zero-frequency lower bound on the
    normalizer give the continuous Gaussian upper bound at k-1. -/
theorem gaussianAt_upper_tail_integral (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x : Int) (k : Nat) :
    Law.mass (gaussianAt num den hn hd x).law (fun z => decide (x+((k+1 : Nat) : Int) ≤ z)) ≤
      ENNReal.ofReal (FloatLib.Numerics.erfc
        (Real.sqrt ((den : ℝ)^2/(2*(num : ℝ)^2))*(k : ℝ))/2) := by
  let c : ℝ := (den : ℝ)^2/(2*(num : ℝ)^2)
  let C := (Sampler.discreteGaussian num den hn hd).law 0
  let f (z : ℝ) := Real.exp (-c*z^2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hanti : AntitoneOn f (Set.Ici (k : ℝ)) := by
    intro a ha b hb hab
    apply Real.exp_le_exp.mpr
    have ha0 : 0 ≤ a := (Nat.cast_nonneg k).trans ha
    have h := pow_le_pow_left₀ ha0 hab 2
    exact mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hc.le)
  have hint : IntegrableOn f (Set.Ioi (k : ℝ)) :=
    (integrable_exp_neg_mul_sq hc).integrableOn
  have hs := hanti.tsum_comp_add_le_integral k hint (fun z _ => Real.exp_nonneg _)
  have hsum : Summable (fun n : Nat => f ((n+(k+1) : Nat) : ℝ)) := by
    have h := gaussianWeight_summable c hc 0
    have hinj : Function.Injective (fun n : Nat => ((n+(k+1) : Nat) : Int)) := by
      intro a b h
      exact Nat.add_right_cancel (Int.ofNat.inj h)
    simpa [gaussianWeight,f,Function.comp_def] using h.comp_injective hinj
  have hI : (∑' n : Nat, f ((n+(k+1) : Nat) : ℝ)) ≤
      Real.sqrt (Real.pi/c)*(FloatLib.Numerics.erfc (Real.sqrt c*k)/2) := by
    rw [← gaussianTailIntegral c k hc]
    simpa only [Nat.add_assoc] using hs
  have hZ : C * ENNReal.ofReal (Real.sqrt (Real.pi/c)) ≤ 1 := by
    exact (mul_le_mul' le_rfl (gaussianPartition_lower c hc)).trans
      (gaussianPartition_normalized num den hn hd).le
  rw [gaussianAt_upper_tail]
  change C * (∑' n : Nat, ENNReal.ofReal (f ((n+(k+1) : Nat) : ℝ))) ≤ _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => Real.exp_nonneg _) hsum]
  calc
    _ ≤ C * ENNReal.ofReal (Real.sqrt (Real.pi/c)*
          (FloatLib.Numerics.erfc (Real.sqrt c*k)/2)) :=
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hI)
    _ = (C * ENNReal.ofReal (Real.sqrt (Real.pi/c))) *
          ENNReal.ofReal (FloatLib.Numerics.erfc (Real.sqrt c*k)/2) := by
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),mul_assoc]
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul' hZ
        (le_refl (ENNReal.ofReal (FloatLib.Numerics.erfc (Real.sqrt c*k)/2)))

/-- The Renyi integrand is a Gaussian with a shifted real center times
    exp(c*alpha*(alpha-1)*(x-y)^2). -/
private theorem gaussianMoment (C : ℝ≥0∞) (hC0 : C ≠ 0) (hCt : C ≠ ∞)
    (c x y z alpha : ℝ) :
    (C * ENNReal.ofReal (gaussianWeight c x z))^alpha *
        (C * ENNReal.ofReal (gaussianWeight c y z))^(1-alpha) =
      C * ENNReal.ofReal (Real.exp (c*alpha*(alpha-1)*(x-y)^2)) *
        ENNReal.ofReal (gaussianWeight c (alpha*x+(1-alpha)*y) z) := by
  rw [ENNReal.mul_rpow_of_ne_top hCt (by simp),
    ENNReal.mul_rpow_of_ne_top hCt (by simp)]
  calc
    _ = (C^alpha * C^(1-alpha)) * ((ENNReal.ofReal (gaussianWeight c x z))^alpha *
        (ENNReal.ofReal (gaussianWeight c y z))^(1-alpha)) := by ac_rfl
    _ = _ := by
      rw [← ENNReal.rpow_add alpha (1-alpha) hC0 hCt,
        show alpha+(1-alpha) = 1 by ring,ENNReal.rpow_one]
      unfold gaussianWeight
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
        ← Real.exp_mul,← Real.exp_mul,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      rw [mul_assoc C,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      congr 2
      ring

/-- Exact rho = sensitivity^2/(2*sigma^2), with no floating rounding. -/
def gaussianRho (num den d : Nat) : Rat :=
  (d : Rat)*d*den*den/(2*(num : Rat)*num)

theorem gaussianAt_zCDP (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x y : Int) (d : Nat) (h₁ : x ≤ y+(d : Int)) (h₂ : y ≤ x+(d : Int)) :
    ZCDP.Holds (gaussianRho num den d) (gaussianAt num den hn hd x).law
      (gaussianAt num den hn hd y).law := by
  let p := Sampler.discreteGaussian num den hn hd
  let C := p.law 0
  let c : ℝ := (den : ℝ)^2/(2*(num : ℝ)^2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hweight : C * gaussianPartition c 0 = 1 := gaussianPartition_normalized num den hn hd
  have hC0 : C ≠ 0 := by
    intro h
    rw [h,zero_mul] at hweight
    exact zero_ne_one hweight
  have hCt : C ≠ ∞ := ne_top_of_le_ne_top (by simp) (Sampler.law_le_one p 0)
  have hp (a z : Int) : (gaussianAt num den hn hd a).law z =
      C * ENNReal.ofReal (gaussianWeight c a z) := gaussianAt_law num den hn hd a z
  have hx : (x : ℝ) ≤ (y : ℝ)+d := by exact_mod_cast h₁
  have hy : (y : ℝ) ≤ (x : ℝ)+d := by exact_mod_cast h₂
  have hs : ((x : ℝ)-(y : ℝ))^2 ≤ (d : ℝ)^2 := by
    apply sq_le_sq.mpr
    rw [show |(d : ℝ)| = d from abs_of_nonneg (Nat.cast_nonneg d),abs_le]
    constructor <;> linarith
  have hR : c*((x : ℝ)-(y : ℝ))^2 ≤ (gaussianRho num den d : ℝ) := by
    calc
      _ ≤ c*(d : ℝ)^2 := mul_le_mul_of_nonneg_left hs hc.le
      _ = _ := by unfold gaussianRho; dsimp [c]; push_cast; ring
  refine ⟨by unfold gaussianRho; positivity,fun z => ⟨
    ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ z),
    ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ z)⟩,?_⟩
  intro alpha ha
  let E := ENNReal.ofReal (Real.exp (c*alpha*(alpha-1)*((x : ℝ)-(y : ℝ))^2))
  let u := alpha*(x : ℝ)+(1-alpha)*(y : ℝ)
  calc
    _ = ∑' z : Int, C * E * ENNReal.ofReal (gaussianWeight c u z) := by
      apply tsum_congr
      intro z
      rw [hp x z,hp y z]
      have h := gaussianMoment C hC0 hCt c (x : ℝ) (y : ℝ) z alpha
      dsimp only [E,u]
      exact h
    _ = (C*E) * gaussianPartition c u := by rw [gaussianPartition,ENNReal.tsum_mul_left]
    _ ≤ (C*E) * gaussianPartition c 0 := mul_le_mul' le_rfl (gaussianPartition_le c hc u)
    _ = E := by rw [mul_comm C E,mul_assoc,hweight,mul_one]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      calc
        _ = (c*((x : ℝ)-(y : ℝ))^2)*alpha*(alpha-1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hR (by linarith)) (by linarith)

def makeDiscreteGaussian [LE A] [IntegerCarrier A] [ExactRatCast Q] (domain : IntDomain A)
    (metric : AbsoluteDistance Q) (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    VerifiedMeasurement (IntDomain A) (AbsoluteDistance Q) A :=
  let m : VerifiedMeasurement (IntDomain A) AbsoluteDistance Int := {
    inputDomain := domain
    inputMetric := .unit
    inputCompatible := True.intro
    eval x := gaussianAt num den hn hd (IntegerCarrier.embed x)
    map d := PrivacyGuarantee.zCDP (gaussianRho num den d)
    normalized x _ := Sampler.map_normalized _ _ (Sampler.discreteGaussian_normalized _ _ _ _)
    private' x y d _ _ h := by
      have h := (integralRadiusClose_nat d (integerAbsoluteClose x y)).mp h
      exact PrivacyGuarantee.zCDP_sound _ _ _ (gaussianAt_zCDP num den hn hd (IntegerCarrier.embed x) (IntegerCarrier.embed y) d h.1 h.2)
        (gaussianAt_zCDP num den hn hd (IntegerCarrier.embed y) (IntegerCarrier.embed x) d h.2 h.1)
  }
  (m.postprocess (IntegerCarrier.release domain.carrierBounds)).withDistance metric integralRadius True.intro
    (by
      intro x y d r hr h
      change Q at d
      change Nat at r
      change integralRadiusClose d (integerAbsoluteClose x y) at h
      change integralRadiusClose r (integerAbsoluteClose x y)
      exact (integralRadiusClose_nat r _).2 (integralRadiusClose_of_some hr h))

def makeDiscreteGaussianFloat [LE A] [IntegerCarrier A] [ExactRatCast Q] (domain : IntDomain A)
    (metric : AbsoluteDistance Q) (scale : Float) :
    Option (VerifiedMeasurement (IntDomain A) (AbsoluteDistance Q) A) :=
  match decodeFloat scale with
  | none => none
  | some s =>
    integerNoiseAtScale s (fun _ => makeZeroInteger domain metric)
      (makeDiscreteGaussian domain metric)

end OpenDP
