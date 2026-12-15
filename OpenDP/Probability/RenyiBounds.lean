module

public import OpenDP.Probability.Divergence
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public meta import Mathlib.Analysis.MeanInequalities
public meta import Mathlib.Tactic.FieldSimp
public meta import Mathlib.Tactic.Positivity

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

/-- Log of the sharp pointwise coefficient for a single Rényi order. -/
noncomputable def renyiLogFactor (a eps : ℝ) : ℝ :=
  (a-1)*(Real.log ((a-1)/a)-eps)-Real.log a

/-- Weighted AM-GM proves the pointwise hockey-stick bound. The weights
    1/a and (a-1)/a give the Balle–Canonne correction without optimization
    over events or a numerical maximization. -/
private theorem renyiPoint_real (a eps p q : ℝ) (ha : 1 < a)
    (hp : 0 < p) (hq : 0 < q) :
    p ≤ Real.exp eps*q + Real.exp (renyiLogFactor a eps)*p^a*q^(1-a) := by
  let w : ℝ := 1/a
  let v : ℝ := (a-1)/a
  let u := a*Real.log p+(1-a)*Real.log q+(a-1)*(Real.log v-eps)
  let z := eps+Real.log q-Real.log v
  have ha0 : 0 < a := by linarith
  have hw : 0 < w := by dsimp [w]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hsum : w+v=1 := by dsimp [w,v]; field_simp; ring
  have h := Real.geom_mean_le_arith_mean2_weighted hw.le hv.le
    (Real.exp_nonneg u) (Real.exp_nonneg z) hsum
  rw [← Real.exp_mul,← Real.exp_mul,← Real.exp_add] at h
  have hl : u*w+z*v = Real.log p := by
    dsimp [u,z,w,v]
    field_simp
    ring
  rw [hl,Real.exp_log hp] at h
  have h1 : w*Real.exp u =
      Real.exp (renyiLogFactor a eps)*p^a*q^(1-a) := by
    calc
      _ = Real.exp (-Real.log a+u) := by
        simp [w,one_div,Real.exp_add,Real.exp_neg,Real.exp_log ha0]
      _ = Real.exp (renyiLogFactor a eps+Real.log p*a+Real.log q*(1-a)) := by
        congr 1
        dsimp [renyiLogFactor,u,v]
        ring
      _ = _ := by rw [Real.exp_add,Real.exp_add,Real.rpow_def_of_pos hp,
        Real.rpow_def_of_pos hq]
  have h2 : v*Real.exp z = Real.exp eps*q := by
    calc
      _ = Real.exp (Real.log v+z) := by rw [Real.exp_add,Real.exp_log hv]
      _ = Real.exp (eps+Real.log q) := by congr 1; dsimp [z]; ring
      _ = _ := by rw [Real.exp_add,Real.exp_log hq]
  rw [h1,h2,add_comm] at h
  exact h

private theorem renyiPoint (a eps : ℝ) (ha : 1 < a) (p q : ℝ≥0∞)
    (hp : p ≠ ∞) (hq : q ≠ ∞) :
    p ≤ ENNReal.ofReal (Real.exp eps)*q +
      ENNReal.ofReal (Real.exp (renyiLogFactor a eps))*(p^a*q^(1-a)) := by
  by_cases hp0 : p = 0
  · simp [hp0]
  by_cases hq0 : q = 0
  · have hpa : p^a ≠ 0 := ne_of_gt (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hp0) hp)
    have hk : ENNReal.ofReal (Real.exp (renyiLogFactor a eps)) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
    rw [hq0,ENNReal.zero_rpow_of_neg (by linarith : 1-a<0),ENNReal.mul_top hpa,
      ENNReal.mul_top hk]
    simp
  have hp' := ENNReal.toReal_pos hp0 hp
  have hq' := ENNReal.toReal_pos hq0 hq
  have h := ENNReal.ofReal_le_ofReal (renyiPoint_real a eps p.toReal q.toReal ha hp' hq')
  rw [ENNReal.ofReal_toReal hp,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (Real.exp_nonneg _),ENNReal.ofReal_toReal hq,
    ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (renyiLogFactor a eps)*p.toReal^a),
    ENNReal.ofReal_mul (Real.exp_nonneg _),← ENNReal.ofReal_rpow_of_pos hp',
    ← ENNReal.ofReal_rpow_of_pos hq',ENNReal.ofReal_toReal hp,ENNReal.ofReal_toReal hq] at h
  simpa only [mul_assoc] using h

/-- One Rényi order implies a bound for every event, not just point
    events. The correction is retained in log space. -/
theorem renyiMoment_event_bound (p q : Law A) (a eps logMoment : ℝ) (ha : 1 < a)
    (hfinite : ∀ x, p x ≠ ∞ ∧ q x ≠ ∞)
    (hmoment : (∑' x, p x^a*q x^(1-a)) ≤ ENNReal.ofReal (Real.exp logMoment))
    (event : A → Bool) :
    p.mass event ≤ ENNReal.ofReal (Real.exp eps)*q.mass event +
      ENNReal.ofReal (Real.exp (logMoment+renyiLogFactor a eps)) := by
  let k := ENNReal.ofReal (Real.exp (renyiLogFactor a eps))
  let e := ENNReal.ofReal (Real.exp eps)
  let m (x : A) := p x^a*q x^(1-a)
  calc
    _ ≤ ∑' x, (e*(if event x then q x else 0)+k*m x) := by
      change (∑' x, if event x then p x else 0) ≤ _
      apply tsum_le_tsum
      intro x
      cases hx : event x
      · simp [hx]
      · simpa [hx,e,k,m] using renyiPoint a eps ha (p x) (q x) (hfinite x).1 (hfinite x).2
    _ = e*q.mass event+k*(∑' x, m x) := by
      rw [tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,Law.mass]
    _ ≤ e*q.mass event+k*ENNReal.ofReal (Real.exp logMoment) :=
      add_le_add le_rfl (mul_le_mul' le_rfl hmoment)
    _ = _ := by dsimp [k,e]; rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,add_comm (renyiLogFactor a eps)]

/-- The tangent inequality for x^a on the nonnegative reals. -/
theorem rpow_tangent (a x c : ℝ) (ha : 1 < a) (hx : 0 ≤ x) (hc : 0 < c) :
    c^a+a*c^(a-1)*(x-c) ≤ x^a := by
  have h := one_add_mul_self_le_rpow_one_add
    (s := x/c-1) (by linarith [div_nonneg hx hc.le]) ha.le
  rw [show 1+(x/c-1) = x/c by ring,Real.div_rpow hx hc.le] at h
  have hm := (le_div_iff₀ (Real.rpow_pos_of_pos hc a)).mp h
  rw [Real.rpow_sub_one hc.ne' a]
  calc
    _ = (1+a*(x/c-1))*c^a := by field_simp
    _ ≤ _ := hm

/-- Asoodeh's tangent bound. Adding the linear term to both sides
    allows summation without subtracting extended nonnegative reals. -/
private theorem asoodehPoint_real (a c p q : ℝ) (ha : 1 < a) (hc : 1 < c)
    (hp : 0 ≤ p) (hq : 0 < q) (event : Bool) :
    (if event then a*(c^(a-1)-1)*p else 0)+a*p ≤
      p^a*q^(1-a)+(a-1)*q+(if event then a*(c^(a-1)-1)*c*q else 0) := by
  let x := p/q
  let k := a*(c^(a-1)-1)
  have hx : 0 ≤ x := div_nonneg hp hq.le
  have h1 := rpow_tangent a x 1 ha hx (by norm_num)
  have h2 := rpow_tangent a x c ha hx (by linarith)
  have h3 := rpow_tangent a c 1 ha (by linarith) (by norm_num)
  simp only [Real.one_rpow,mul_one] at h1 h3
  have h : (if event then k*x else 0)+a*x ≤
      x^a+(a-1)+(if event then k*c else 0) := by
    cases event
    · simp only [Bool.false_eq_true,ite_false,zero_add,add_zero]
      linarith
    · simp only [ite_true]
      dsimp [k]
      nlinarith only [h2,h3]
  have hm := mul_le_mul_of_nonneg_right h hq.le
  have hmom : x^a*q = p^a*q^(1-a) := by
    dsimp [x]
    rw [Real.div_rpow hp hq.le,Real.rpow_sub hq,Real.rpow_one]
    ring
  calc
    _ = ((if event then k*x else 0)+a*x)*q := by
      cases event <;> simp [x,k] <;> field_simp
    _ ≤ _ := hm
    _ = _ := by
      rw [add_mul,add_mul,hmom]
      cases event <;> simp [k]

private theorem asoodehPoint (a c : ℝ) (ha : 1 < a) (hc : 1 < c)
    (p q : ℝ≥0∞) (hp : p ≠ ∞) (hq : q ≠ ∞) (event : Bool) :
    let k := ENNReal.ofReal (a*(c^(a-1)-1))
    (if event then k*p else 0)+ENNReal.ofReal a*p ≤
      p^a*q^(1-a)+ENNReal.ofReal (a-1)*q+
        (if event then k*ENNReal.ofReal c*q else 0) := by
  dsimp only
  by_cases hp0 : p = 0
  · simp [hp0]
  by_cases hq0 : q = 0
  · have hpa : p^a ≠ 0 := ne_of_gt (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hp0) hp)
    rw [hq0,ENNReal.zero_rpow_of_neg (by linarith : 1-a<0),ENNReal.mul_top hpa]
    simp
  have hp' := ENNReal.toReal_pos hp0 hp
  have hq' := ENNReal.toReal_pos hq0 hq
  have hk : 0 ≤ a*(c^(a-1)-1) := mul_nonneg (by linarith)
    (sub_nonneg.mpr (Real.one_lt_rpow hc (by linarith : 0 < a-1)).le)
  have ha' : 0 ≤ a := by linarith
  have ha1 : 0 ≤ a-1 := by linarith
  have hc' : 0 ≤ c := by linarith
  have h := ENNReal.ofReal_le_ofReal (asoodehPoint_real a c p.toReal q.toReal ha hc hp'.le hq' event)
  cases event <;> simp only [Bool.false_eq_true,ite_false,ite_true,zero_add,add_zero] at h ⊢
  · rw [ENNReal.ofReal_mul ha',ENNReal.ofReal_toReal hp,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ p.toReal^a),
      ← ENNReal.ofReal_rpow_of_pos hp',← ENNReal.ofReal_rpow_of_pos hq',
      ENNReal.ofReal_toReal hp,ENNReal.ofReal_toReal hq,
      ENNReal.ofReal_mul ha1,ENNReal.ofReal_toReal hq] at h
    exact h
  · rw [ENNReal.ofReal_add (mul_nonneg hk hp'.le) (mul_nonneg ha' hp'.le),
      ENNReal.ofReal_mul hk,ENNReal.ofReal_mul ha',ENNReal.ofReal_toReal hp,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ p.toReal^a),
      ← ENNReal.ofReal_rpow_of_pos hp',← ENNReal.ofReal_rpow_of_pos hq',
      ENNReal.ofReal_toReal hp,ENNReal.ofReal_toReal hq,
      ENNReal.ofReal_mul ha1,ENNReal.ofReal_toReal hq,
      ENNReal.ofReal_mul (mul_nonneg hk hc'),ENNReal.ofReal_mul hk,
      ENNReal.ofReal_toReal hq] at h
    rw [← ENNReal.ofReal_mul ha',
      show ENNReal.ofReal (a*p.toReal) = ENNReal.ofReal a*p by
        rw [ENNReal.ofReal_mul ha',ENNReal.ofReal_toReal hp]] at h
    exact h

/-- The Asoodeh moment bound for normalized laws. This proof does not
    require a finite output space or strictly positive point masses. -/
theorem asoodehMoment_event_bound (p q : Law A) (a c logMoment : ℝ)
    (ha : 1 < a) (hc : 1 < c) (hp : p.IsProbability) (hq : q.IsProbability)
    (hfinite : ∀ x, p x ≠ ∞ ∧ q x ≠ ∞)
    (hmoment : (∑' x, p x^a*q x^(1-a)) ≤ ENNReal.ofReal (Real.exp logMoment))
    (event : A → Bool) :
    p.mass event ≤ ENNReal.ofReal c*q.mass event +
      ENNReal.ofReal ((Real.exp logMoment-1)/(a*(c^(a-1)-1))) := by
  let k := a*(c^(a-1)-1)
  let K := ENNReal.ofReal k
  have hk : 0 < k := mul_pos (by linarith) (sub_pos.mpr
    (Real.one_lt_rpow hc (by linarith : 0 < a-1)))
  have ha' : 0 ≤ a := by linarith
  have ha1 : 0 ≤ a-1 := by linarith
  have hc' : 0 ≤ c := by linarith
  have hsum : K*p.mass event+ENNReal.ofReal a ≤
      ENNReal.ofReal (Real.exp logMoment)+ENNReal.ofReal (a-1)+
        K*ENNReal.ofReal c*q.mass event := by
    calc
      _ = ∑' x, (K*(if event x then p x else 0)+ENNReal.ofReal a*p x) := by
        rw [tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,Law.mass,hp,mul_one]
      _ ≤ ∑' x, (p x^a*q x^(1-a)+ENNReal.ofReal (a-1)*q x+
          (K*ENNReal.ofReal c)*(if event x then q x else 0)) := by
        apply tsum_le_tsum
        intro x
        have h := asoodehPoint a c ha hc (p x) (q x) (hfinite x).1 (hfinite x).2 (event x)
        cases hx : event x <;> simpa [hx,K,k] using h
      _ = (∑' x, p x^a*q x^(1-a))+ENNReal.ofReal (a-1)+K*ENNReal.ofReal c*q.mass event := by
        rw [tsum_add,tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,Law.mass,hq,mul_one]
      _ ≤ _ := add_le_add (add_le_add hmoment le_rfl) le_rfl
  have hpfin : p.mass event ≠ ∞ := ne_top_of_le_ne_top (by simp)
    (p.mass_le_one_of_probability hp event)
  have hqfin : q.mass event ≠ ∞ := ne_top_of_le_ne_top (by simp)
    (q.mass_le_one_of_probability hq event)
  have hh := ENNReal.toReal_mono
    (show ENNReal.ofReal (Real.exp logMoment)+ENNReal.ofReal (a-1)+
        K*ENNReal.ofReal c*q.mass event ≠ ∞ from
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨by simp,by simp⟩,
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp [K]) (by simp)) hqfin⟩) hsum
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp [K]) hpfin) (by simp),
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨by simp,by simp⟩)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp [K]) (by simp)) hqfin),
    ENNReal.toReal_add (by simp) (by simp)] at hh
  simp only [ENNReal.toReal_mul,K,ENNReal.toReal_ofReal hk.le,
    ENNReal.toReal_ofReal ha',ENNReal.toReal_ofReal ha1,
    ENNReal.toReal_ofReal hc',ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hh
  have hr : (p.mass event).toReal ≤ c*(q.mass event).toReal+(Real.exp logMoment-1)/k := by
    have h := (le_div_iff₀ hk).mpr (show
      ((p.mass event).toReal-c*(q.mass event).toReal)*k ≤ Real.exp logMoment-1 by
        nlinarith only [hh])
    linarith
  have h := ENNReal.ofReal_le_ofReal (hr.trans
    (add_le_add le_rfl (le_max_right 0 ((Real.exp logMoment-1)/k))))
  rw [ENNReal.ofReal_toReal hpfin,ENNReal.ofReal_add (by positivity) (le_max_left _ _),
    ENNReal.ofReal_mul hc',ENNReal.ofReal_toReal hqfin] at h
  have hm : ENNReal.ofReal (max 0 ((Real.exp logMoment-1)/k)) =
      ENNReal.ofReal ((Real.exp logMoment-1)/k) := by
    by_cases h : 0 ≤ (Real.exp logMoment-1)/k
    · rw [max_eq_right h]
    · rw [max_eq_left (le_of_not_ge h),ENNReal.ofReal_zero,
        ENNReal.ofReal_of_nonpos (le_of_not_ge h)]
  rw [hm] at h
  exact h

end OpenDP
