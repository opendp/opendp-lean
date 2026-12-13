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

/-- Bounding a block of h consecutive weights by its two endpoint
    weights gives a scale-independent summation grid. -/
theorem gaussianTail_blocks (rate : ℝ) (hr : 0 ≤ rate) (k h : Nat) (hh : 0 < h) :
    let weight (n : Nat) := ENNReal.ofReal (Real.exp (-rate*(n : ℝ)^2))
    (h : ℝ≥0∞)*(∑' j : Nat,weight (k+j*h+h-1)) ≤
      (∑' n : Nat,weight (k+n)) ∧
    (∑' n : Nat,weight (k+n)) ≤ (h : ℝ≥0∞)*(∑' j : Nat,weight (k+j*h)) := by
  dsimp only
  let w (n : Nat) := ENNReal.ofReal (Real.exp (-rate*(n : ℝ)^2))
  have hm (a b : Nat) (hab : a ≤ b) : w b ≤ w a := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left
      (sq_le_sq.mpr (by simpa only [abs_of_nonneg (Nat.cast_nonneg _)] using
        (show (a : ℝ) ≤ (b : ℝ) by exact_mod_cast hab))) (neg_nonpos.mpr hr)
  let e : Nat × Fin h ≃ Nat :=
    { toFun := fun x => x.1*h+x.2.val
      invFun := fun n => (n/h,⟨n%h,Nat.mod_lt _ hh⟩)
      left_inv := by
        rintro ⟨j,r⟩
        have hr := r.isLt
        apply Prod.ext
        · change (j*h+r.val)/h = j
          rw [Nat.mul_comm j h,Nat.mul_add_div hh,Nat.div_eq_of_lt hr,add_zero]
        · apply Fin.ext
          change (j*h+r.val)%h = r.val
          rw [Nat.mul_comm j h,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]
      right_inv := by
        intro n
        change n/h*h+n%h = n
        rw [Nat.mul_comm,add_comm,Nat.mod_add_div] }
  have hs : (∑' n : Nat,w (k+n)) = ∑' j : Nat,∑' r : Fin h,w (k+j*h+r.val) := by
    rw [← e.tsum_eq,ENNReal.tsum_prod]
    rfl
  have hc (f : Nat → ℝ≥0∞) : (h : ℝ≥0∞)*(∑' j : Nat,f j) =
      ∑' j : Nat,∑' _r : Fin h,f j := by
    rw [ENNReal.tsum_mul_left]
    apply tsum_congr
    intro j
    simp [tsum_fintype,Finset.sum_const,nsmul_eq_mul]
  change (h : ℝ≥0∞)*(∑' j : Nat,w (k+j*h+h-1)) ≤
      (∑' n : Nat,w (k+n)) ∧
    (∑' n : Nat,w (k+n)) ≤ (h : ℝ≥0∞)*(∑' j : Nat,w (k+j*h))
  rw [hs,hc,hc]
  constructor <;> apply tsum_le_tsum <;> intro j <;> apply tsum_le_tsum <;> intro r
  · exact hm _ _ (by have := r.isLt; omega)
  · exact hm _ _ (by omega)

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
