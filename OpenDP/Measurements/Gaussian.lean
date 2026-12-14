module

public import OpenDP.Metrics
public import OpenDP.Measures
public import OpenDP.Samplers.Gaussian
public meta import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public meta import Mathlib.Analysis.PSeries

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
private theorem gaussianPartition_le_pi (a : ℝ) (ha : 0 < a) (u : ℝ) :
    (∑' n : Int, gaussianWeight (Real.pi*a) (-u) n) ≤
      ∑' n : Int, gaussianWeight (Real.pi*a) 0 n := by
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
  calc
    _ = ‖∑' n : Int, f (u+n)‖ := by
      rw [← hshift,Complex.norm_real]
      exact (Real.norm_of_nonneg (tsum_nonneg fun n : Int =>
        show 0 ≤ gaussianWeight (Real.pi*a) (-u) n from Real.exp_nonneg _)).symm
    _ = ‖∑' n : Int, (𝓕 f) (n : ℝ) * fourier n (u : UnitAddCircle)‖ :=
      congrArg norm (hpoisson u)
    _ ≤ ∑' n : Int, ‖(𝓕 f) (n : ℝ) * fourier n (u : UnitAddCircle)‖ :=
      norm_tsum_le_tsum_norm hS
    _ = ∑' n : Int, g n := by simp only [norm_mul,hphase,mul_one,hn]
    _ = _ := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_tsum,Complex.ofReal_tsum,← hcenter]
      apply tsum_congr
      intro n
      simpa only [neg_zero,zero_add] using (hpoint 0 n).symm

theorem gaussianPartition_le (c : ℝ) (hc : 0 < c) (u : ℝ) :
    gaussianPartition c u ≤ gaussianPartition c 0 := by
  have h := gaussianPartition_le_pi (c/Real.pi) (div_pos hc Real.pi_pos) (-u)
  have he : Real.pi*(c/Real.pi) = c := by field_simp
  simp only [he,neg_neg] at h
  have hsum (v : ℝ) : ENNReal.ofReal (∑' n : Int, gaussianWeight c v n) =
      ∑' n : Int, ENNReal.ofReal (gaussianWeight c v n) :=
    ENNReal.ofReal_tsum_of_nonneg (fun n : Int => show 0 ≤ gaussianWeight c v n from Real.exp_nonneg _)
      (gaussianWeight_summable c hc v)
  unfold gaussianPartition
  rw [← hsum u,← hsum 0]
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

/-- A Gaussian tail sampled on a positive lattice step is bounded by
    the geometric series of its first successive ratio. Keeping the
    step explicit also permits coarse-grid tail enclosures. -/
theorem gaussianTail_geometric (rate : ℝ) (hr : 0 ≤ rate) (k step : Nat) :
    (∑' n : Nat, ENNReal.ofReal
      (Real.exp (-rate*((k : ℝ)+(n : ℝ)*step)^2))) ≤
      ENNReal.ofReal (Real.exp (-rate*(k : ℝ)^2)) *
        (1-ENNReal.ofReal (Real.exp (-rate*(step : ℝ)*(2*(k : ℝ)+step))))⁻¹ := by
  let a := ENNReal.ofReal (Real.exp (-rate*(k : ℝ)^2))
  let r := ENNReal.ofReal (Real.exp (-rate*(step : ℝ)*(2*(k : ℝ)+step)))
  change _ ≤ a*(1-r)⁻¹
  rw [← ENNReal.tsum_geometric,← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro n
  have hn : (n : ℝ) ≤ (n : ℝ)^2 := by
    cases n with
    | zero => simp
    | succ n =>
      push_cast
      nlinarith [sq_nonneg (n : ℝ),Nat.cast_nonneg (α := ℝ) n]
  have hs : 0 ≤ rate*(step : ℝ)^2 := by positivity
  have h := mul_le_mul_of_nonneg_left hn hs
  have he : -rate*((k : ℝ)+(n : ℝ)*step)^2 ≤
      -rate*(k : ℝ)^2+(n : ℝ)*(-rate*(step : ℝ)*(2*(k : ℝ)+step)) := by
    calc
      _ = -rate*(k : ℝ)^2+(n : ℝ)*(-rate*(step : ℝ)*(2*(k : ℝ)+step))+
        (rate*(step : ℝ)^2*(n : ℝ)-rate*(step : ℝ)^2*(n : ℝ)^2) := by ring
      _ ≤ _ := by linarith only [h]
  dsimp [a,r]
  rw [← ENNReal.ofReal_pow (Real.exp_nonneg _) ,← Real.exp_nat_mul,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr he)

/-- Integer location shifts preserve normalization. -/
theorem gaussianAt_normalized (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x : Int) : (gaussianAt num den hn hd x).Normalized :=
  Sampler.map_normalized _ _ (Sampler.discreteGaussian_normalized _ _ _ _)

/-- The discrete Gaussian privacy loss is affine in the release. An integer
    cutoff bracketing epsilon therefore gives the maximizing hockey-stick event. -/
theorem gaussianAt_hockeyStick (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (k : Nat) (m : Int) (e : ℝ)
    (hlo : e ≤ ((den : ℝ)^2/(2*(num : ℝ)^2))*(k : ℝ)*((k : ℝ)-2*(m : ℝ)))
    (hhi : ((den : ℝ)^2/(2*(num : ℝ)^2))*(k : ℝ)*((k : ℝ)-2*((m : ℝ)+1)) ≤ e)
    (event : Int → Bool) :
    let p : Law Int := (gaussianAt num den hn hd 0).law
    let q : Law Int := (gaussianAt num den hn hd (k : Int)).law
    let c := ENNReal.ofReal (Real.exp e)
    let cut : Int → Bool := fun z => decide (z ≤ m)
    p.mass event ≤ c*q.mass event+(p.mass cut-c*q.mass cut) := by
  dsimp only
  let rate : ℝ := (den : ℝ)^2/(2*(num : ℝ)^2)
  let p : Law Int := (gaussianAt num den hn hd 0).law
  let q : Law Int := (gaussianAt num den hn hd (k : Int)).law
  let c := ENNReal.ofReal (Real.exp e)
  let C := (Sampler.discreteGaussian num den hn hd).law 0
  have hr : 0 ≤ rate*(k : ℝ) := by dsimp [rate]; positivity
  have hp (z : Int) : p z = C*ENNReal.ofReal (Real.exp (-rate*(z : ℝ)^2)) := by
    dsimp [p]
    rw [gaussianAt_law]
    simp [gaussianWeight,rate,C]
  have hq (z : Int) : c*q z =
      C*ENNReal.ofReal (Real.exp (e-rate*((z : ℝ)-(k : ℝ))^2)) := by
    dsimp [q]
    rw [gaussianAt_law]
    change ENNReal.ofReal (Real.exp e)*(C*ENNReal.ofReal
      (Real.exp (-rate*((z : ℝ)-((k : Int) : ℝ))^2))) = _
    rw [Int.cast_natCast,show e-rate*((z : ℝ)-(k : ℝ))^2 =
        e+(-rate*((z : ℝ)-(k : ℝ))^2) by ring,
      Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    ac_rfl
  change p.mass event ≤ c*q.mass event+
    (p.mass (fun z => decide (z ≤ m))-c*q.mass (fun z => decide (z ≤ m)))
  apply Law.mass_maximizer p q (gaussianAt_normalized num den hn hd _) c (by simp [c])
  · intro z hz
    have hz' : (z : ℝ) ≤ (m : ℝ) := by exact_mod_cast (of_decide_eq_true hz : z ≤ m)
    have h := hlo.trans (mul_le_mul_of_nonneg_left
      (show (k : ℝ)-2*(m : ℝ) ≤ (k : ℝ)-2*(z : ℝ) by linarith) hr)
    change e ≤ rate*(k : ℝ)*((k : ℝ)-2*(z : ℝ)) at h
    rw [hq,hp]
    have hpoly : rate*(k : ℝ)*((k : ℝ)-2*(z : ℝ)) =
        rate*((z : ℝ)-(k : ℝ))^2-rate*(z : ℝ)^2 := by ring
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [h,hpoly])))
  · intro z hz
    have hi : m+1 ≤ z := by have h : ¬ z ≤ m := of_decide_eq_false hz; omega
    have hz' : (m : ℝ)+1 ≤ (z : ℝ) := by exact_mod_cast hi
    have h := (mul_le_mul_of_nonneg_left
      (show (k : ℝ)-2*(z : ℝ) ≤ (k : ℝ)-2*((m : ℝ)+1) by linarith) hr).trans hhi
    rw [hq,hp]
    have hpoly : rate*(k : ℝ)*((k : ℝ)-2*(z : ℝ)) =
        rate*((z : ℝ)-(k : ℝ))^2-rate*(z : ℝ)^2 := by ring
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [h,hpoly])))

theorem gaussianAt_profile_bound (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x y : Int) (d : Nat) (h₁ : x ≤ y+(d : Int)) (h₂ : y ≤ x+(d : Int))
    (c delta : ℝ≥0∞) (hc : 1 ≤ c) (hf : c ≠ ∞)
    (h : ∀ event, Law.mass (gaussianAt num den hn hd 0).law event ≤
      c*Law.mass (gaussianAt num den hn hd (d : Int)).law event+delta)
    (event : Int → Bool) :
    Law.mass (gaussianAt num den hn hd x).law event ≤
      c*Law.mass (gaussianAt num den hn hd y).law event+delta := by
  apply Law.locationProfile_bound (fun a => (gaussianAt num den hn hd a).law) _ _
    (fun a => gaussianAt_normalized num den hn hd a) x y d h₁ h₂ c delta hc hf h event
  · intro a z
    rw [gaussianAt_law,gaussianAt_law]
    unfold gaussianWeight
    push_cast
    rw [sub_zero]
  · intro u v huv
    rw [gaussianAt_law,gaussianAt_law]
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    simp only [Int.cast_zero,sub_zero]
    have hsquare (z : Int) : (z.natAbs : ℝ)^2 = (z : ℝ)^2 := by
      by_cases h : 0 ≤ z
      · have h' : (z.natAbs : Int) = z := by omega
        have hc := congrArg (fun t : Int => (t : ℝ)) h'
        simp only [Int.cast_natCast] at hc
        rw [hc]
      · have h' : (z.natAbs : Int) = -z := by omega
        have hc := congrArg (fun t : Int => (t : ℝ)) h'
        simp only [Int.cast_natCast,Int.cast_neg] at hc
        rw [hc,neg_sq]
    have hle : (u.natAbs : ℝ) ≤ (v.natAbs : ℝ) := by exact_mod_cast huv
    have hs : (u : ℝ)^2 ≤ (v : ℝ)^2 := by
      rw [← hsquare u,← hsquare v]
      nlinarith [Nat.cast_nonneg (α := ℝ) u.natAbs]
    exact mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr (by positivity))

/-- The unnormalized positive part of the likelihood-ratio difference.
    Discard points outside its support using exact rational comparisons. -/
def gaussianLossUpper (r e : Rat) (d : Nat) (z : Int) : Rat :=
  let a := -r*(z : Rat)^2
  let b := e-r*((z : Rat)-d)^2
  if a ≤ b then 0 else max 0 (Numerics.shiftedExpUpper a-Numerics.shiftedExpLower b)

private theorem gaussianLossUpper_nonneg (r e : Rat) (d : Nat) (z : Int) :
    0 ≤ gaussianLossUpper r e d z := by
  unfold gaussianLossUpper
  dsimp only
  split
  · exact le_rfl
  · exact le_max_left _ _

private theorem gaussianLossUpper_sound (r e : Rat) (d : Nat) (z : Int) :
    ENNReal.ofReal (Real.exp (-(r : ℝ)*(z : ℝ)^2)) -
      ENNReal.ofReal (Real.exp ((e : ℝ)-(r : ℝ)*((z : ℝ)-d)^2)) ≤
      slack (gaussianLossUpper r e d z) := by
  unfold gaussianLossUpper
  dsimp only
  split
  · rename_i h
    have h' := (Rat.cast_le (K := ℝ)).2 h
    push_cast at h'
    rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h'))]
    exact bot_le
  · have ha := Numerics.shiftedExpUpper_sound (-r*(z : Rat)^2)
    have hb := Numerics.shiftedExpLower_sound (e-r*((z : Rat)-d)^2)
    rw [← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    push_cast at ha hb ⊢
    exact (sub_le_sub ha hb).trans (le_max_right _ _)

private theorem gaussianExpLower_nonneg (x : Rat) : 0 ≤ Numerics.shiftedExpLower x := by
  unfold Numerics.shiftedExpLower
  split
  · exact le_max_left _ _
  · exact le_rfl

/-- Finite interval [-n,n-1], represented by the same sign enumeration
    used by the integer sampler. -/
def gaussianPrefix (f : Int → Rat) (n : Nat) : Rat :=
  ∑ j ∈ Finset.range n, (f (j : Int)+f (Int.negSucc j))

private theorem gaussianPrefix_slack (f : Int → Rat) (hf : ∀ z, 0 ≤ f z) (n : Nat) :
    slack (gaussianPrefix f n) =
      ∑ j ∈ Finset.range n, (slack (f (j : Int))+slack (f (Int.negSucc j))) := by
  unfold gaussianPrefix slack
  push_cast
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro j _
    rw [ENNReal.ofReal_add (by exact_mod_cast hf (j : Int))
      (by exact_mod_cast hf (Int.negSucc j))]
  · intro j _
    exact add_nonneg (by exact_mod_cast hf (j : Int)) (by exact_mod_cast hf (Int.negSucc j))

private theorem gaussianIntSum (f : Int → ℝ≥0∞) :
    (∑' z : Int,f z) = ∑' j : Nat,(f (j : Int)+f (Int.negSucc j)) := by
  rw [← Sampler.intSignEquiv.tsum_eq,
    Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable,← tsum_add]
  rfl

/-- Geometric upper bound with a rational, certified ratio. -/
private theorem gaussianRemainder_sound (r : Rat) (hr : 0 ≤ r) (n : Nat)
    (h : Numerics.shiftedExpUpper (-r*(2*(n : Rat)+1)) < 1) :
    (∑' j : Nat,ENNReal.ofReal (Real.exp (-(r : ℝ)*((n : ℝ)+(j : ℝ))^2))) ≤
      slack (Numerics.shiftedExpUpper (-r*(n : Rat)^2) /
        (1-Numerics.shiftedExpUpper (-r*(2*(n : Rat)+1)))) := by
  let a := Numerics.shiftedExpUpper (-r*(n : Rat)^2)
  let b := Numerics.shiftedExpUpper (-r*(2*(n : Rat)+1))
  have ha := Numerics.shiftedExpUpper_sound (-r*(n : Rat)^2)
  have hb := Numerics.shiftedExpUpper_sound (-r*(2*(n : Rat)+1))
  change Real.exp ((-r*(n : Rat)^2 : Rat) : ℝ) ≤ (a : ℝ) at ha
  change Real.exp ((-r*(2*(n : Rat)+1) : Rat) : ℝ) ≤ (b : ℝ) at hb
  push_cast at ha hb
  have hb0 : 0 ≤ (b : ℝ) := (Real.exp_nonneg _).trans hb
  have hb' : b < 1 := h
  have hb1 : 0 < 1-(b : ℝ) := sub_pos.mpr (by exact_mod_cast hb')
  have hd : slack (1-b) ≤ 1-ENNReal.ofReal (Real.exp (-(r : ℝ)*(2*(n : ℝ)+1))) := by
    unfold slack
    push_cast
    rw [ENNReal.ofReal_sub _ hb0,ENNReal.ofReal_one]
    exact tsub_le_tsub_left (ENNReal.ofReal_le_ofReal hb) _
  have hg := gaussianTail_geometric (r : ℝ) (by exact_mod_cast hr) n 1
  simp only [Nat.cast_one,mul_one] at hg
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-(r : ℝ)*(n : ℝ)^2)) *
        (1-ENNReal.ofReal (Real.exp (-(r : ℝ)*(2*(n : ℝ)+1))))⁻¹ := hg
    _ ≤ slack a * (slack (1-b))⁻¹ :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal ha) (ENNReal.inv_le_inv.mpr hd)
    _ = _ := by
      change slack a * (slack (1-b))⁻¹ = slack (a/(1-b))
      unfold slack
      push_cast
      rw [ENNReal.ofReal_div_of_pos hb1,div_eq_mul_inv]

/-- Bounded work: at most 256 terms on either side of zero. For larger
    scales use the independent zCDP certificate instead. -/
def gaussianDeltaBound (num den d : Nat) (e : Rat) : Rat :=
  let r : Rat := (den : Rat)^2/(2*(num : Rat)^2)
  let n := 8*(num/den+1)
  if n ≤ 256 then
    let lo := gaussianPrefix (fun z => Numerics.shiftedExpLower (-r*(z : Rat)^2)) n
    let b := Numerics.shiftedExpUpper (-r*(2*(n : Rat)+1))
    if 0 < lo ∧ b < 1 then
      let hi := gaussianPrefix (gaussianLossUpper r e d) n
      let rem := Numerics.shiftedExpUpper (-r*(n : Rat)^2)/(1-b)
      (hi+2*rem)/lo
    else 1
  else 1

set_option maxHeartbeats 2000000 in
theorem gaussianDeltaBound_endpoint (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (d : Nat) (e : Rat) (event : Int → Bool) :
    Law.mass (gaussianAt num den hn hd 0).law event ≤
      ENNReal.ofReal (Real.exp (e : ℝ))*Law.mass (gaussianAt num den hn hd (d : Int)).law event+
        slack (gaussianDeltaBound num den d e) := by
  let p : Law Int := (gaussianAt num den hn hd 0).law
  let q : Law Int := (gaussianAt num den hn hd (d : Int)).law
  let c := ENNReal.ofReal (Real.exp (e : ℝ))
  let C := (Sampler.discreteGaussian num den hn hd).law 0
  let r : Rat := (den : Rat)^2/(2*(num : Rat)^2)
  let n := 8*(num/den+1)
  let w (z : Int) := ENNReal.ofReal (Real.exp (-(r : ℝ)*(z : ℝ)^2))
  let v (z : Int) := ENNReal.ofReal (Real.exp ((e : ℝ)-(r : ℝ)*((z : ℝ)-d)^2))
  let f (z : Int) := w z-v z
  have hp : p.IsProbability := gaussianAt_normalized num den hn hd 0
  have hC : C ≠ ∞ := ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ _)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hpz (z : Int) : p z = C*w z := by
    dsimp [p,w,C,r]
    rw [gaussianAt_law]
    simp [gaussianWeight]
  have hqz (z : Int) : c*q z = C*v z := by
    dsimp [q]
    rw [gaussianAt_law]
    let rate : ℝ := (den : ℝ)^2/(2*(num : ℝ)^2)
    have hr' : (r : ℝ) = rate := by dsimp [r,rate]; push_cast; rfl
    change ENNReal.ofReal (Real.exp (e : ℝ))*(C*ENNReal.ofReal
      (Real.exp (-rate*((z : ℝ)-((d : Int) : ℝ))^2))) =
      C*ENNReal.ofReal (Real.exp ((e : ℝ)-(r : ℝ)*((z : ℝ)-d)^2))
    rw [Int.cast_natCast,hr',show (e : ℝ)-rate*((z : ℝ)-(d : ℝ))^2 =
        (e : ℝ)+(-rate*((z : ℝ)-(d : ℝ))^2) by ring,
      Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    ac_rfl
  change p.mass event ≤ c*q.mass event+slack (gaussianDeltaBound num den d e)
  unfold gaussianDeltaBound
  dsimp only
  split
  · split
    · rename_i h
      let lo := gaussianPrefix (fun z => Numerics.shiftedExpLower (-r*(z : Rat)^2)) n
      let hi := gaussianPrefix (gaussianLossUpper r e d) n
      let b := Numerics.shiftedExpUpper (-r*(2*(n : Rat)+1))
      let rem := Numerics.shiftedExpUpper (-r*(n : Rat)^2)/(1-b)
      have hvalid : 0 < lo ∧ b < 1 := h
      have hlo : slack lo ≤ ∑' z : Int,w z := by
        rw [gaussianIntSum]
        unfold lo
        rw [gaussianPrefix_slack _ (fun _ => gaussianExpLower_nonneg _) n]
        refine (Finset.sum_le_sum ?_).trans (sum_le_tsum (Finset.range n))
        intro j _
        apply add_le_add <;> apply ENNReal.ofReal_le_ofReal <;>
          simpa only [Rat.cast_mul,Rat.cast_neg,Rat.cast_pow,Rat.cast_intCast] using
            Numerics.shiftedExpLower_sound _
      have hnorm : C*(∑' z : Int,w z) = 1 := by
        rw [← ENNReal.tsum_mul_left]
        calc
          _ = ∑' z,p z := tsum_congr fun z => (hpz z).symm
          _ = 1 := hp
      have hClo : C*slack lo ≤ 1 := (mul_le_mul' le_rfl hlo).trans_eq hnorm
      have hCbound : C ≤ (slack lo)⁻¹ := ENNReal.le_inv_iff_mul_le.mpr hClo
      have hprefix : (∑ j ∈ Finset.range n,(f (j : Int)+f (Int.negSucc j))) ≤ slack hi := by
        unfold hi
        rw [gaussianPrefix_slack _ (gaussianLossUpper_nonneg r e d) n]
        apply Finset.sum_le_sum
        intro j _
        exact add_le_add (gaussianLossUpper_sound r e d _) (gaussianLossUpper_sound r e d _)
      have htail : (∑' j : Nat,(f ((j+n : Nat) : Int)+f (Int.negSucc (j+n)))) ≤
          2*slack rem := by
        have hrem := gaussianRemainder_sound r hr n hvalid.2
        calc
          _ ≤ ∑' j : Nat, 2*ENNReal.ofReal (Real.exp (-(r : ℝ)*((n : ℝ)+(j : ℝ))^2)) := by
            apply tsum_le_tsum
            intro j
            rw [two_mul]
            apply add_le_add
            · exact (tsub_le_self : f ((j+n : Nat) : Int) ≤ w ((j+n : Nat) : Int)).trans
                (by dsimp [w]; push_cast; rw [add_comm (j : ℝ)])
            · apply (tsub_le_self : f (Int.negSucc (j+n)) ≤ w (Int.negSucc (j+n))).trans
              apply ENNReal.ofReal_le_ofReal
              apply Real.exp_le_exp.mpr
              have hsq : ((n : ℝ)+(j : ℝ))^2 ≤ ((Int.negSucc (j+n) : Int) : ℝ)^2 := by
                push_cast
                nlinarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) j]
              exact mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr (by exact_mod_cast hr))
          _ ≤ _ := by rw [ENNReal.tsum_mul_left]; exact mul_le_mul' le_rfl hrem
      have hsplit :
          (∑' z : Int,f z) =
            (∑ j ∈ Finset.range n,(f (j : Int)+f (Int.negSucc j)))+
              ∑' j : Nat,(f ((j+n : Nat) : Int)+f (Int.negSucc (j+n))) := by
        rw [gaussianIntSum]
        exact (CompleteLattice.summable.sum_add_tsum_nat_add' (k := n)).symm
      have hsum : (∑' z : Int,f z) ≤ slack hi+2*slack rem :=
        hsplit.le.trans (add_le_add hprefix htail)
      have hdiff : (∑' z : Int,(p z-c*q z)) = C*(∑' z : Int,f z) := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro z
        rw [hpz,hqz,ENNReal.mul_sub (fun _ _ => hC)]
      have hhi0 : 0 ≤ hi := Finset.sum_nonneg fun _ _ =>
        add_nonneg (gaussianLossUpper_nonneg _ _ _ _) (gaussianLossUpper_nonneg _ _ _ _)
      have hrem0 : 0 ≤ rem := by
        dsimp [rem]
        apply div_nonneg
        · exact_mod_cast (Real.exp_nonneg _).trans (Numerics.shiftedExpUpper_sound (-r*(n : Rat)^2))
        · exact sub_nonneg.mpr hvalid.2.le
      have hnum : slack hi+2*slack rem = slack (hi+2*rem) := by
        unfold slack
        push_cast
        rw [ENNReal.ofReal_add (by exact_mod_cast hhi0) (by positivity),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),ENNReal.ofReal_ofNat]
      have hres : (∑' z : Int,(p z-c*q z)) ≤ slack ((hi+2*rem)/lo) := by
        rw [hdiff]
        rw [hnum] at hsum
        calc
          _ ≤ (slack lo)⁻¹*slack (hi+2*rem) := mul_le_mul' hCbound hsum
          _ = _ := by
            unfold slack
            push_cast
            rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hvalid.1),div_eq_mul_inv,mul_comm]
      calc
        _ ≤ c*q.mass event+(∑' z : Int,(p z-c*q z)) := by
          unfold Law.mass
          rw [← ENNReal.tsum_mul_left,← tsum_add]
          apply tsum_le_tsum
          intro z
          cases hz : event z
          · simp [hz]
          · simp only [hz,ite_true]
            exact le_add_tsub
        _ ≤ _ := add_le_add le_rfl hres
    · exact (p.mass_le_one_of_probability hp event).trans (by simp [slack])
  · exact (p.mass_le_one_of_probability hp event).trans (by simp [slack])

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
  have hnorm := Sampler.discreteGaussian_normalized num den hn hd
  change (∑' z, p.law z) = 1 at hnorm
  have hweight : C * gaussianPartition c 0 = 1 := by
    calc
      _ = ∑' z : Int, C * ENNReal.ofReal (gaussianWeight c 0 z) := by
        rw [gaussianPartition,ENNReal.tsum_mul_left]
      _ = ∑' z, p.law z := by
        apply tsum_congr
        intro z
        change _ = (Sampler.discreteGaussian num den hn hd).law z
        rw [Sampler.discreteGaussian_law]
        dsimp [gaussianWeight,c,C,p]
        rw [sub_zero]
        congr 3
        ring
      _ = 1 := hnorm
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

def makeDiscreteGaussian (domain : IntDomain Int) (metric : AbsoluteDistance)
    (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    Measurement (IntDomain Int) AbsoluteDistance Int where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := True.intro
  eval := gaussianAt num den hn hd
  map d := PrivacyGuarantee.zCDP (gaussianRho num den d)
  normalized x _ := Sampler.map_normalized _ _ (Sampler.discreteGaussian_normalized _ _ _ _)
  private' x y d _ _ h := by
    exact PrivacyGuarantee.zCDP_sound _ _ _ (gaussianAt_zCDP num den hn hd x y d h.1 h.2)
      (gaussianAt_zCDP num den hn hd y x d h.2 h.1)

def makeDiscreteGaussianFloat (domain : IntDomain Int) (metric : AbsoluteDistance) (scale : Float) :
    Option (Measurement (IntDomain Int) AbsoluteDistance Int) := do
  let s ← Model.toRat? (Numerics.ofFloat scale)
  if h : 0 < s.num.toNat then
    some (makeDiscreteGaussian domain metric s.num.toNat s.den h s.den_pos)
  else none

end OpenDP
