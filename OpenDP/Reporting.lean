module

public import OpenDP.Measures
public import FloatLib.Floats.Formats.BinaryInterchange.Operations.Compare.EReal
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public meta import Mathlib.Analysis.MeanInequalities

@[expose] public section

open scoped ENNReal

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (RationalInterval)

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

theorem ZCDP.event_bound (rho : Rat) (p q : Law A) (h : ZCDP.Holds rho p q)
    (a eps : ℝ) (ha : 1 < a) (event : A → Bool) :
    p.mass event ≤ ENNReal.ofReal (Real.exp eps)*q.mass event +
      ENNReal.ofReal (Real.exp ((rho : ℝ)*a*(a-1)+renyiLogFactor a eps)) :=
  renyiMoment_event_bound p q a eps ((rho : ℝ)*a*(a-1)) ha h.2.1 (h.2.2 a ha) event

theorem RenyiRepresentation.event_bound (b : RenyiRepresentation) (p q : Law A)
    (h : b.Holds p q) (hp : ∀ event, p.mass event ≤ 1)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : b.curve xs = some ys) (i : Fin xs.size) (a g : Rat)
    (ha : Model.toRat? xs[i] = some a) (ha1 : 1 < a)
    (hg : Model.toRat? ys[i] = some g) (eps : ℝ) (event : A → Bool) :
    p.mass event ≤ ENNReal.ofReal (Real.exp eps)*q.mass event +
      ((1-slack b.delta)*ENNReal.ofReal
        (Real.exp (((a : ℝ)-1)*(g : ℝ)+renyiLogFactor a eps))+slack b.delta) := by
  apply WithMixture.event_bound b.delta p q _ h hp _ _ ?_ event
  intro pg qg hgood event
  have hreal : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have hg' := decode_epsilon _ _ hg
  exact renyiMoment_event_bound pg qg a eps (((a : ℝ)-1)*(g : ℝ)) hreal hgood.1
    ((hgood.2 xs ys hy i a ha ha1).2.2 (g : ℝ) hg'.le) event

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

/-- The Asoodeh bound for one actually sampled RDP order. -/
theorem RenyiRepresentation.asoodeh_bound (b : RenyiRepresentation) (p q : Law A)
    (h : b.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : b.curve xs = some ys) (i : Fin xs.size) (a g : Rat)
    (ha : Model.toRat? xs[i] = some a) (ha1 : 1 < a)
    (hg : Model.toRat? ys[i] = some g) (eps : ℝ) (he : 0 < eps) (event : A → Bool) :
    p.mass event ≤ ENNReal.ofReal (Real.exp eps)*q.mass event +
      ((1-slack b.delta)*ENNReal.ofReal
        ((Real.exp (((a : ℝ)-1)*(g : ℝ))-1)/
          ((a : ℝ)*(Real.exp (((a : ℝ)-1)*eps)-1)))+slack b.delta) := by
  have hm := WithMixture.withProbability b.delta p q _ h hp hq
  apply WithMixture.event_bound b.delta p q _ hm (p.mass_le_one_of_probability hp) _ _ ?_ event
  intro pg qg hgood event
  have hreal : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have hc : 1 < Real.exp eps := by simpa using Real.exp_lt_exp.mpr he
  have hg' := decode_epsilon _ _ hg
  have hb := asoodehMoment_event_bound pg qg a (Real.exp eps) (((a : ℝ)-1)*(g : ℝ))
    hreal hc hgood.1 hgood.2.1 hgood.2.2.1
    ((hgood.2.2.2 xs ys hy i a ha ha1).2.2 (g : ℝ) hg'.le) event
  rwa [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,mul_comm eps] at hb

/-- The same fixed-order bound applies to the good mixture components.
    This is the mathematical core of approximate zCDP reporting. -/
theorem ZCDPRepresentation.event_bound (b : ZCDPRepresentation) (p q : Law A)
    (h : b.Holds p q) (hp : ∀ event, p.mass event ≤ 1)
    (a eps : ℝ) (ha : 1 < a) (event : A → Bool) :
    p.mass event ≤ ENNReal.ofReal (Real.exp eps)*q.mass event +
      ((1-slack b.delta)*ENNReal.ofReal
        (Real.exp ((b.rho : ℝ)*a*(a-1)+renyiLogFactor a eps))+slack b.delta) :=
  WithMixture.event_bound b.delta p q (ZCDP.Holds b.rho) h.2 hp _ _
    (fun pg qg hg => ZCDP.event_bound b.rho pg qg hg a eps ha) event

/-- The stable executable formula is precisely the mathematical
    fixed-order log-delta bound. -/
theorem fixedOrder_eq (a g eps : Rat) (ha : 1 < a) :
    Numerics.fixedOrder Numerics.exact a g eps =
      ((a : ℝ)-1)*(g : ℝ)+renyiLogFactor a eps := by
  have ha0 : 0 < a := by linarith
  have hreal : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hlog : Real.log (((a : ℝ)-1)/(a : ℝ)) =
      Real.log ((a : ℝ)-1)-Real.log (a : ℝ) :=
    Real.log_div (by linarith) (by linarith)
  have hplus : (1+(a-1) : Rat) = a := by ring
  have hdiv : (1+ -(1/a) : Rat) = (a-1)/a := by
    field_simp
    ring
  by_cases hs : a-1 ≤ 1
  · simp only [Numerics.fixedOrder,Numerics.exact,decide_eq_true hs,hplus]
    unfold renyiLogFactor
    push_cast
    rw [hlog]
    ring
  · simp only [Numerics.fixedOrder,Numerics.exact,decide_eq_false hs,hdiv]
    unfold renyiLogFactor
    push_cast
    rw [hlog]
    ring

theorem fixedOrder_zCDP_eq (rho a eps : Rat) (ha : 1 < a) :
    Numerics.fixedOrder Numerics.exact a (rho*a) eps =
      (rho : ℝ)*(a : ℝ)*((a : ℝ)-1)+renyiLogFactor a eps := by
  rw [fixedOrder_eq _ _ _ ha]
  push_cast
  ring

/-- Certify a single order by comparing an upper log-delta enclosure
    with a lower enclosure of the requested log delta. No exponential
    underflow or binary64 conversion is involved in this comparison. -/
def zCDPAllowsAt (rho eps delta a : Rat) : Bool :=
  if 1 < a ∧ 0 < delta then
    let hi := (Numerics.fixedOrder (Numerics.certified 80) a (rho*a) eps).hi
    let lo := (FloatLib.Numerics.Enclosure.logInterval (RationalInterval.point delta) 80).lo
    decide (hi ≤ lo)
  else false

theorem zCDPAllowsAt_sound (rho eps delta a : Rat) (h : zCDPAllowsAt rho eps delta a = true) :
    1 < a ∧ 0 < delta ∧
      Real.exp ((rho : ℝ)*(a : ℝ)*((a : ℝ)-1)+renyiLogFactor a eps) ≤ (delta : ℝ) := by
  unfold zCDPAllowsAt at h
  split at h
  next hv =>
    have hcmp : (Numerics.fixedOrder (Numerics.certified 80) a (rho*a) eps).hi ≤
        (FloatLib.Numerics.Enclosure.logInterval (RationalInterval.point delta) 80).lo :=
      of_decide_eq_true h
    have hi := (Numerics.fixedOrder_sound a (rho*a) eps hv.1 80).2
    have hlo := (FloatLib.Numerics.Enclosure.contains_logInterval hv.2
      (FloatLib.Numerics.RationalInterval.contains_point delta) 80).1
    rw [fixedOrder_zCDP_eq rho a eps hv.1] at hi
    have hcmp' : ((Numerics.fixedOrder (Numerics.certified 80) a (rho*a) eps).hi : ℝ) ≤
        ((FloatLib.Numerics.Enclosure.logInterval (RationalInterval.point delta) 80).lo : ℝ) := by
      exact_mod_cast hcmp
    have hle := hi.trans (hcmp'.trans hlo)
    refine ⟨hv.1,hv.2,?_⟩
    have hpos : (0 : ℝ) < (delta : ℝ) := by exact_mod_cast hv.2
    calc
      _ ≤ Real.exp (Real.log (delta : ℝ)) := Real.exp_le_exp.mpr hle
      _ = _ := Real.exp_log hpos
  next => simp at h

/-- Sound certificate at a supplied rational order. Searching for a useful
    order is independent of the mathematical and numerical proofs. -/
theorem ZCDP.approxDPAt (rho eps a : Rat) (b : ApproxDP) (p q : Law A)
    (h : ZCDP.Holds rho p q) (he : Model.toRat? b.epsilon = some eps)
    (he0 : 0 ≤ eps) (hd : b.delta ≤ 1)
    (hc : zCDPAllowsAt rho eps b.delta a = true) : b.Holds p q := by
  obtain ⟨ha,hdelta,hbound⟩ := zCDPAllowsAt_sound rho eps b.delta a hc
  have hreal := decode_epsilon _ _ he
  refine ⟨Model.isNaN_eq_false_of_isFinite_eq_true _
    (Model.Algebraic.isFinite_of_toRat?_eq_some he),by rw [hreal]; exact_mod_cast he0,
    hdelta.le,hd,?_⟩
  intro e hE event
  have hle : (eps : ℝ) ≤ e := by rw [hreal] at hE; exact_mod_cast hE
  have hpriv := ZCDP.event_bound rho p q h (a : ℝ) eps (by exact_mod_cast ha) event
  exact hpriv.trans (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hle)) le_rfl)
    (ENNReal.ofReal_le_ofReal hbound))

/-- Search in log2(alpha-1), shared by the specialized forward and
    inverse zCDP objectives. Search is outside the certificate. -/
def searchOrder (negative : Float → Float → Bool) : Float := Id.run do
  let mut lo : Float := -52
  let mut hi : Float := 1023
  for _ in [:64] do
    let mid := lo+(hi-lo)/2
    let t := Float.exp2 mid
    if negative t (1+t) then lo := mid else hi := mid
  return 1+Float.exp2 hi

def zCDPOrder (rho eps : Rat) : Float :=
  let r := Numerics.toFloat (Numerics.roundUp rho)
  let e := Numerics.toFloat (Numerics.roundUp eps)
  searchOrder fun t a =>
    decide (t*r+r/2-e/2+Numerics.approxLog1p (-(1/a))/2 < 0)

def zCDPInverseOrder (rho logDelta : Rat) : Float :=
  let r := Float.sqrt (Numerics.toFloat (Numerics.roundUp rho))
  let l := Numerics.toFloat (Numerics.roundUp logDelta)
  searchOrder fun t _ =>
    decide (t*r < Float.sqrt (max 0 (-l-Numerics.approxLog1p t)))

/-- A finite-query log-delta upper bound. Quantifying over finite upper
    bounds also gives the correct meaning to negative infinity. -/
def LogDeltaHolds (eps : Rat) (b : Numerics.Binary64) (p q : Law A) : Prop :=
  Model.isNaN b = false ∧
    ∀ l : ℝ, Model.toEReal b ≤ (l : EReal) → ∀ event,
      p.mass event ≤ ENNReal.ofReal (Real.exp (eps : ℝ))*q.mass event +
        ENNReal.ofReal (Real.exp l)

private theorem logDeltaTrivial_sound (eps : Rat) (p q : Law A)
    (hp : ∀ event, p.mass event ≤ 1) :
    LogDeltaHolds eps (Model.posZero FloatFormat.binary64) p q := by
  refine ⟨Model.isNaN_eq_false_of_isFinite_eq_true _ (Model.isFinite_posZero _),?_⟩
  intro l hl event
  have hz : Model.toEReal (Model.posZero FloatFormat.binary64) = 0 := by
    rw [Model.toEReal_eq_coe_toReal_of_isFinite _ (Model.isFinite_posZero _),Model.toReal_posZero]
    rfl
  rw [hz] at hl
  have hln : 0 ≤ l := by exact_mod_cast hl
  have h : 1 ≤ ENNReal.ofReal (Real.exp l) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by simpa using Real.exp_le_exp.mpr hln)
  exact (hp event).trans (h.trans (le_add_left le_rfl))

/-- Select either certified candidate, without relying on the accuracy of
    the selection for soundness. -/
def tighterBound (a b : Numerics.Binary64) : Numerics.Binary64 :=
  if Numerics.toFloat a ≤ Numerics.toFloat b then a else b

private theorem tighterBound_sound (P : Numerics.Binary64 → Prop)
    (a b : Numerics.Binary64) (ha : P a) (hb : P b) :
    P (tighterBound a b) := by
  unfold tighterBound
  split
  · exact ha
  · exact hb

theorem tighterLog_sound (eps : Rat) (a b : Numerics.Binary64) (p q : Law A)
    (ha : LogDeltaHolds eps a p q) (hb : LogDeltaHolds eps b p q) :
    LogDeltaHolds eps (tighterBound a b) p q :=
  tighterBound_sound (fun v => LogDeltaHolds eps v p q) a b ha hb

/-- Transfer a real bound on the mixture slack to event mass. -/
theorem mixtureSlack_le (d : Rat) (hd : 0 ≤ d) (hd1 : d ≤ 1) (x y : ℝ)
    (h : (1-(d : ℝ))*Real.exp x+(d : ℝ) ≤ y) :
    (1-slack d)*ENNReal.ofReal (Real.exp x)+slack d ≤ ENNReal.ofReal y := by
  have hd' : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1' : (d : ℝ) ≤ 1 := by exact_mod_cast hd1
  have hnonneg : 0 ≤ 1-(d : ℝ) := sub_nonneg.mpr hd1'
  have hh := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_add (mul_nonneg hnonneg (Real.exp_nonneg _)) hd',
    ENNReal.ofReal_mul hnonneg,ENNReal.ofReal_sub 1 hd',ENNReal.ofReal_one] at hh
  exact hh

/-- Certify any finite Rényi-order bound, including its mixture slack. -/
def fixedOrderLogDelta (d a g eps : Rat) : Option Numerics.Binary64 :=
  if 1 < a then
    (Numerics.mixtureLogUpper d (Numerics.fixedOrder (Numerics.certified 80) a g eps).hi).map Numerics.roundUp
  else none

theorem fixedOrderLogDelta_sound (d a g eps : Rat) (v : Numerics.Binary64)
    (p q : Law A) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (h : 1 < a → ∀ event, p.mass event ≤ ENNReal.ofReal (Real.exp (eps : ℝ))*q.mass event +
      ((1-slack d)*ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(g : ℝ)+renyiLogFactor a eps))+slack d))
    (hv : fixedOrderLogDelta d a g eps = some v) : LogDeltaHolds eps v p q := by
  unfold fixedOrderLogDelta at hv
  by_cases hgt : 1 < a
  · let x := (Numerics.fixedOrder (Numerics.certified 80) a g eps).hi
    cases hy : Numerics.mixtureLogUpper d x with
    | none => simp [hgt,x,hy] at hv
    | some y =>
      have he : Numerics.roundUp y = v := by simpa [hgt,x,hy] using hv
      subst v
      refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),?_⟩
      intro l hl event
      have hx := (Numerics.fixedOrder_sound a g eps hgt 80).2
      rw [fixedOrder_eq a g eps hgt] at hx
      have hl' : (y : ℝ) ≤ l := by exact_mod_cast (Numerics.roundUp_sound y).trans hl
      have hd1' : (d : ℝ) ≤ 1 := by exact_mod_cast hd1
      have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (sub_nonneg.mpr hd1')
      have hmix := Numerics.mixtureLogUpper_sound d x y hy
      have hslack : (1-(d : ℝ))*Real.exp
            (((a : ℝ)-1)*(g : ℝ)+renyiLogFactor a eps)+(d : ℝ) ≤ Real.exp l :=
        (add_le_add_left hm _).trans (hmix.trans (Real.exp_le_exp.mpr hl'))
      exact (h hgt event).trans (add_le_add le_rfl (mixtureSlack_le d hd hd1 _ _ hslack))
  · simp [hgt] at hv

def ZCDPRepresentation.logDeltaAt (b : ZCDPRepresentation) (eps : Rat) : Option Numerics.Binary64 := do
  let a ← Model.toRat? (Numerics.ofFloat (zCDPOrder b.rho eps))
  fixedOrderLogDelta b.delta a (b.rho*a) eps

theorem ZCDPRepresentation.logDeltaAt_sound (b : ZCDPRepresentation) (eps : Rat) (v : Numerics.Binary64)
    (p q : Law A) (h : b.Holds p q) (hp : ∀ event, p.mass event ≤ 1)
    (hv : b.logDeltaAt eps = some v) :
    LogDeltaHolds eps v p q := by
  unfold ZCDPRepresentation.logDeltaAt at hv
  cases ha : Model.toRat? (Numerics.ofFloat (zCDPOrder b.rho eps)) with
  | none => simp [ha] at hv
  | some a =>
    apply fixedOrderLogDelta_sound b.delta a (b.rho*a) eps v p q h.2.1 h.2.2.1 ?_
      (by simpa [ha] using hv)
    intro hgt event
    have he := b.event_bound p q h hp a eps (by exact_mod_cast hgt) event
    push_cast
    rw [show ((a : ℝ)-1)*((b.rho : ℝ)*(a : ℝ)) = (b.rho : ℝ)*(a : ℝ)*((a : ℝ)-1) by ring]
    exact he

/-- Certify the Asoodeh candidate with the same mixture arithmetic as the
    Balle–Canonne candidate. Failure leaves the other certificate intact. -/
def asoodehLogDelta (d a g eps : Rat) : Option Numerics.Binary64 := do
  let x ← Numerics.asoodehLogCore a g eps
  let y ← Numerics.mixtureLogUpper d x
  return Numerics.roundUp y

theorem asoodehLogDelta_sound (d a g eps : Rat) (v : Numerics.Binary64)
    (p q : Law A) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (h : 1 < a → 0 < eps → ∀ event, p.mass event ≤
      ENNReal.ofReal (Real.exp (eps : ℝ))*q.mass event +
      ((1-slack d)*ENNReal.ofReal ((Real.exp (((a : ℝ)-1)*(g : ℝ))-1)/
        ((a : ℝ)*(Real.exp (((a : ℝ)-1)*(eps : ℝ))-1)))+slack d))
    (hv : asoodehLogDelta d a g eps = some v) : LogDeltaHolds eps v p q := by
  unfold asoodehLogDelta at hv
  cases hx : Numerics.asoodehLogCore a g eps with
  | none => simp [hx] at hv
  | some x =>
    cases hy : Numerics.mixtureLogUpper d x with
    | none => simp [hx,hy] at hv
    | some y =>
      have he : Numerics.roundUp y = v := by simpa [hx,hy] using hv
      subst v
      obtain ⟨ha,he,hx'⟩ := Numerics.asoodehLogCore_sound a g eps x hx
      refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),?_⟩
      intro l hl event
      have hl' : (y : ℝ) ≤ l := by exact_mod_cast (Numerics.roundUp_sound y).trans hl
      have hmix := (Numerics.mixtureLogUpper_sound d x y hy).trans (Real.exp_le_exp.mpr hl')
      exact (h ha he event).trans (add_le_add le_rfl
        ((add_le_add (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hx')) le_rfl).trans
          (mixtureSlack_le d hd hd1 _ _ hmix)))

/-- Evaluate an already sampled RDP curve at one candidate index. -/
def RenyiRepresentation.logDeltaAtOrder (b : RenyiRepresentation)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (i : Fin xs.size) (eps : Rat) : Option Numerics.Binary64 := do
  let a ← Model.toRat? xs[i.val]
  let g ← Model.toRat? ys[i.val]
  let bc ← fixedOrderLogDelta b.delta a g eps
  return tighterBound bc ((asoodehLogDelta b.delta a g eps).getD bc)

theorem RenyiRepresentation.logDeltaAtOrder_sound (b : RenyiRepresentation)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (i : Fin xs.size) (eps : Rat) (v : Numerics.Binary64) (p q : Law A)
    (h : b.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (hy : b.curve xs = some ys) (hv : b.logDeltaAtOrder xs ys i eps = some v) :
    LogDeltaHolds eps v p q := by
  unfold RenyiRepresentation.logDeltaAtOrder at hv
  cases ha : Model.toRat? xs[i.val] with
  | none => simp [ha] at hv
  | some a =>
    cases hg : Model.toRat? ys[i.val] with
    | none => simp [ha,hg] at hv
    | some g =>
      cases hb : fixedOrderLogDelta b.delta a g eps with
      | none => simp [ha,hg,hb] at hv
      | some bc =>
        have hc : LogDeltaHolds eps bc p q :=
          fixedOrderLogDelta_sound b.delta a g eps bc p q h.1 h.2.1
            (fun hgt event => b.event_bound p q h (p.mass_le_one_of_probability hp)
              xs ys hy i a g ha hgt hg eps event) hb
        cases hs : asoodehLogDelta b.delta a g eps with
        | none =>
          have he : tighterBound bc bc = v := by simpa [ha,hg,hb,hs] using hv
          rw [← he]
          exact tighterLog_sound eps _ _ p q hc hc
        | some ac =>
          have he : tighterBound bc ac = v := by simpa [ha,hg,hb,hs] using hv
          rw [← he]
          exact tighterLog_sound eps _ _ p q hc
            (asoodehLogDelta_sound b.delta a g eps ac p q h.1 h.2.1
              (fun hgt heps event => b.asoodeh_bound p q h hp hq xs ys hy i a g ha hgt hg eps
                (by exact_mod_cast heps) event) hs)

/-- Direct certificates retain their exact zero-delta endpoint. Queries
    below the certificate epsilon are left to a later tight conversion. -/
def ApproxDP.logDeltaAt (b : ApproxDP) (eps : Rat) : Option Numerics.Binary64 := do
  let e ← Model.toRat? b.epsilon
  if e ≤ eps then
    if b.delta = 0 then some (Model.negInf FloatFormat.binary64)
    else if 0 < b.delta then some (Numerics.upper
      (FloatLib.Numerics.Enclosure.logInterval (RationalInterval.point b.delta) 80))
    else none
  else none

theorem ApproxDP.logDeltaAt_sound (b : ApproxDP) (eps : Rat) (l : Numerics.Binary64)
    (p q : Law A) (h : b.Holds p q) (hl : b.logDeltaAt eps = some l) :
    LogDeltaHolds eps l p q := by
  unfold ApproxDP.logDeltaAt at hl
  cases he : Model.toRat? b.epsilon with
  | none => simp [he] at hl
  | some e =>
    by_cases hle : e ≤ eps
    · have hE : Model.toEReal b.epsilon ≤ ((eps : ℝ) : EReal) := by
        rw [decode_epsilon _ _ he]
        exact_mod_cast hle
      have hpriv := h.2.2.2.2 (eps : ℝ) hE
      by_cases hd : b.delta = 0
      · have hval : Model.negInf FloatFormat.binary64 = l := by simpa [he,hle,hd] using hl
        subst l
        refine ⟨by decide,?_⟩
        intro x _ event
        exact (hpriv event).trans (add_le_add le_rfl (by simp [slack,hd]))
      · have hdpos : 0 < b.delta := lt_of_le_of_ne h.2.2.1 (Ne.symm hd)
        have hval : Numerics.upper
            (FloatLib.Numerics.Enclosure.logInterval (RationalInterval.point b.delta) 80) = l := by
          simpa [he,hle,hd,hdpos] using hl
        subst l
        refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),?_⟩
        intro x hx event
        have hu := Numerics.upper_sound _
          (FloatLib.Numerics.Enclosure.contains_logInterval hdpos
            (FloatLib.Numerics.RationalInterval.contains_point b.delta) 80)
        have hlog : Real.log (b.delta : ℝ) ≤ x := by exact_mod_cast hu.trans hx
        have hδ : (b.delta : ℝ) ≤ Real.exp x := by
          calc
            _ = Real.exp (Real.log (b.delta : ℝ)) := (Real.exp_log (by exact_mod_cast hdpos)).symm
            _ ≤ _ := Real.exp_le_exp.mpr hlog
        exact (hpriv event).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hδ))
    · simp [he,hle] at hl

def DirectionalGuarantee.logDeltaAt (g : DirectionalGuarantee) (eps : Rat) : Numerics.Binary64 :=
  tighterBound
    ((g.approxDP.bind fun b => b.logDeltaAt eps).getD (Model.posZero FloatFormat.binary64))
    ((g.zcdp.bind fun b => b.logDeltaAt eps).getD (Model.posZero FloatFormat.binary64))

theorem DirectionalGuarantee.logDeltaAt_sound (g : DirectionalGuarantee) (eps : Rat) (p q : Law A)
    (hg : g.Holds p q) (hp : ∀ event, p.mass event ≤ 1) :
    LogDeltaHolds eps (g.logDeltaAt eps) p q := by
  unfold DirectionalGuarantee.logDeltaAt
  apply tighterLog_sound
  · cases h : g.approxDP with
    | none => simpa [h] using logDeltaTrivial_sound eps p q hp
    | some b =>
      cases hb : b.logDeltaAt eps with
      | none => simpa [h,hb] using logDeltaTrivial_sound eps p q hp
      | some l => simpa [h,hb] using ApproxDP.logDeltaAt_sound b eps l p q (hg.1 b h) hb
  · cases h : g.zcdp with
    | none => simpa [h] using logDeltaTrivial_sound eps p q hp
    | some b =>
      cases hb : b.logDeltaAt eps with
      | none => simpa [h,hb] using logDeltaTrivial_sound eps p q hp
      | some l => simpa [h,hb] using b.logDeltaAt_sound eps l p q (hg.2.2.2.1 b h) hp hb

/-- Convert a profile's core log bound to a finite upper bound. At negative
    infinity use a bound relative to the positive additive slack. -/
def profileCoreUpper (d : Rat) (v : Numerics.Binary64) : Option Rat :=
  match Model.toRat? v with
  | some r => some r
  | none =>
    if v = Model.negInf FloatFormat.binary64 then some (Numerics.logUpper d-80)
    else none

private theorem profileCoreUpper_sound (d : Rat) (v : Numerics.Binary64) (r : Rat)
    (h : profileCoreUpper d v = some r) :
    Model.toEReal v ≤ ((r : ℝ) : EReal) := by
  cases hv : Model.toRat? v with
  | some x =>
    have he : x = r := by simpa [profileCoreUpper,hv] using h
    subst r
    exact (decode_epsilon _ _ hv).le
  | none =>
    by_cases hn : v = Model.negInf FloatFormat.binary64
    · rw [hn,Model.toEReal_negInf _ (by decide)]
      exact bot_le
    · simp [profileCoreUpper,hv,hn] at h

/-- Profile slack is additive, not a mixture weight. -/
def addProfileSlack (d : Rat) (v : Numerics.Binary64) : Numerics.Binary64 :=
  if d = 0 then v
  else match profileCoreUpper d v with
    | some r => Numerics.roundUp (Numerics.logAddUpper (Numerics.logUpper d) r)
    | none => Model.posInf FloatFormat.binary64

theorem addProfileSlack_sound (eps d : Rat) (v : Numerics.Binary64) (p q : Law A)
    (hd : 0 ≤ d) (hn : Model.isNaN v = false)
    (h : ∀ l : ℝ, Model.toEReal v ≤ (l : EReal) → ∀ event,
      p.mass event ≤ ENNReal.ofReal (Real.exp (eps : ℝ))*q.mass event +
        (slack d+ENNReal.ofReal (Real.exp l))) :
    LogDeltaHolds eps (addProfileSlack d v) p q := by
  unfold addProfileSlack
  by_cases hz : d = 0
  · rw [ite_eq_left hz]
    refine ⟨hn,?_⟩
    intro l hl event
    simpa [hz,slack] using h l hl event
  · rw [ite_eq_right hz]
    cases hr : profileCoreUpper d v with
    | none =>
      refine ⟨Model.isNaN_posInf _,?_⟩
      intro l hl
      rw [Model.toEReal_posInf _ (by decide)] at hl
      simp at hl
    | some r =>
      refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),?_⟩
      intro l hl event
      have hl' : (Numerics.logAddUpper (Numerics.logUpper d) r : ℝ) ≤ l := by
        exact_mod_cast (Numerics.roundUp_sound _).trans hl
      have hd' : 0 < d := lt_of_le_of_ne hd (Ne.symm hz)
      have hsum := (add_le_add (Numerics.logUpper_sound d hd') (le_refl (Real.exp (r : ℝ)))).trans
        ((Numerics.logAddUpper_sound (Numerics.logUpper d) r).trans (Real.exp_le_exp.mpr hl'))
      have hh := ENNReal.ofReal_le_ofReal hsum
      rw [ENNReal.ofReal_add (by exact_mod_cast hd) (Real.exp_nonneg _)] at hh
      exact (h r (profileCoreUpper_sound d v r hr) event).trans (add_le_add le_rfl hh)

/-- Evaluate the analytical profile once for the entire batch. -/
def DirectionalGuarantee.profileLogBatch (g : DirectionalGuarantee) : Curve := fun xs => do
  let b ← g.profile
  let ys ← b.logDelta xs
  return Vector.ofFn fun i => addProfileSlack b.deltaSlack ys[i.val]

theorem DirectionalGuarantee.profileLogBatch_sound (g : DirectionalGuarantee) (p q : Law A)
    (hg : g.Holds p q) (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : g.profileLogBatch xs = some ys) (i : Fin xs.size) (eps : Rat)
    (he : Model.toRat? xs[i] = some eps) (he0 : 0 ≤ eps) :
    LogDeltaHolds eps ys[i] p q := by
  cases h : g.profile with
  | none => simp [DirectionalGuarantee.profileLogBatch,h] at hy
  | some b =>
    cases hb : b.logDelta xs with
    | none => simp [DirectionalGuarantee.profileLogBatch,h,hb] at hy
    | some vs =>
      have hys : Vector.ofFn (fun j : Fin xs.size => addProfileSlack b.deltaSlack vs[j.val]) = ys := by
        simpa [DirectionalGuarantee.profileLogBatch,h,hb] using hy
      change LogDeltaHolds eps ys[i.val] p q
      rw [← hys,Vector.getElem_ofFn]
      have heReal := decode_epsilon _ _ he
      have hn : Model.isNaN xs[i] = false :=
        Model.isNaN_eq_false_of_isFinite_eq_true _ (Model.Algebraic.isFinite_of_toRat?_eq_some he)
      have heNonneg : 0 ≤ Model.toEReal xs[i] := by rw [heReal]; exact_mod_cast he0
      have hprofile := hg.2.1 b h
      have hbound := hprofile.2.2 xs vs hb i hn heNonneg
      exact addProfileSlack_sound eps b.deltaSlack _ p q hprofile.1 hbound.1
        (fun l hl => (hbound.2.2 l hl).1 (eps : ℝ) heReal.le)

/-- Sample a prefix of the octave grid, expanding only when a query
    has not yet bracketed a useful order. -/
def renyiOrders (count : Nat) : Array Numerics.Binary64 :=
  ((#[(-52 : Float),-12,-8,-4,0,4,8].extract 0 count) ++
    (Array.range (min (count-7) 253)).map (fun (i : Nat) => (12 : Float)+4*Nat.toFloat i)).map
      (fun t => Numerics.ofFloat (1+Float.exp2 t))

def selectRenyiOrder (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (score : Float → Float → Float) : Option (Fin xs.size) := Id.run do
  let mut best : Option (Fin xs.size) := none
  let mut bound : Float := Float.inf
  for i in List.finRange xs.size do
    let a := Numerics.toFloat xs[i.val]
    let g := Numerics.toFloat ys[i.val]
    if 1.0 < a && a < Float.inf && 0.0 ≤ g && g < Float.inf then
      let value := score a g
      if value < bound then
        best := some i
        bound := value
  return best

/-- The proof field is erased. Retain the actual successful callback batch
    because curve bounds may depend on the other queries in that batch. -/
structure RenyiSample (b : RenyiRepresentation) where
  orders : Array Numerics.Binary64
  values : Vector Numerics.Binary64 orders.size
  evaluated : b.curve orders = some values

def sampleRenyi (b : RenyiRepresentation) (xs : Array Numerics.Binary64) : Option (RenyiSample b) :=
  match h : b.curve xs with
  | none => none
  | some ys => some ⟨xs,ys,h⟩

structure RenyiCandidate (b : RenyiRepresentation) where
  sample : RenyiSample b
  index : Fin sample.orders.size

def RenyiCandidate.score (c : RenyiCandidate b) (score : Float → Float → Float) : Float :=
  score (Numerics.toFloat c.sample.orders[c.index.val]) (Numerics.toFloat c.sample.values[c.index.val])

def bestRenyiCandidate (samples : Array (RenyiSample b)) (score : Float → Float → Float) :
    Option (RenyiCandidate b) := Id.run do
  let mut best := none
  let mut value := Float.inf
  for sample in samples do
    if let some i := selectRenyiOrder sample.orders sample.values score then
      let c : RenyiCandidate b := ⟨sample,i⟩
      let v := c.score score
      if v < value then
        value := v
        best := some c
  return best

/-- Midpoint on the log(alpha-1) scale, without overflowing a product. -/
def renyiMidpoint (a b : Float) : Float :=
  1+Float.exp ((Float.log (a-1)+Float.log (b-1))/2)

/-- Refine on both sides of each winner. Preserve its neighboring orders
    even if the curve value is infinite there (finite support boundary).
    The next callback sees one sorted, deduplicated batch. -/
def refineRenyiOrders (sample : RenyiSample b) (scores : Array (Float → Float → Float)) :
    Array Numerics.Binary64 := Id.run do
  let mut probes : Array Float := #[]
  let mut refined := false
  for score in scores do
    if let some i := selectRenyiOrder sample.orders sample.values score then
      let a := Numerics.toFloat sample.orders[i.val]
      let lo := Numerics.toFloat sample.orders[i.val-1]!
      let hi := Numerics.toFloat sample.orders[min (i.val+1) (sample.orders.size-1)]!
      probes := probes.push lo |>.push a |>.push hi
      let l := renyiMidpoint lo a
      let r := renyiMidpoint a hi
      if lo < l && l < a then
        probes := probes.push l
        refined := true
      if a < r && r < hi then
        probes := probes.push r
        refined := true
  if !refined then return #[]
  let mut unique : Array Float := #[]
  for a in probes.qsort (fun a b => decide (a < b)) do
    if unique.back? != some a then unique := unique.push a
  return unique.map Numerics.ofFloat

/-- Search quality is independent of the certificate. Keep sampled batches
    rather than re-evaluating the winner in a different callback context. -/
def searchRenyi (b : RenyiRepresentation) (scores : Array (Float → Float → Float)) :
    Array (RenyiSample b) := Id.run do
  if scores.isEmpty then return #[]
  if let some orders := b.reportGrid then
    let some sample := sampleRenyi b orders | return #[]
    return #[sample]
  let some first := sampleRenyi b (renyiOrders 7) | return #[]
  let mut current := first
  let mut samples := #[first]
  -- The sampled objective may be nonconvex because the callback only
  -- supplies upper bounds. This stopping rule affects tightness, not soundness.
  while current.orders.size < 260 &&
      (scores.all (fun score => (selectRenyiOrder current.orders current.values score).isNone) ||
        scores.any (fun score =>
          match selectRenyiOrder current.orders current.values score with
          | none => false
          | some i => i.val+1 == current.orders.size)) do
    let some next := sampleRenyi b (renyiOrders (2*current.orders.size)) | break
    samples := samples.push next
    current := next
  for _ in [:40] do
    let orders := refineRenyiOrders current scores
    if orders.isEmpty then break
    let some next := sampleRenyi b orders | break
    samples := samples.push next
    current := next
  return samples

def renyiLogScore (eps : Rat) : Float → Float → Float :=
  let e := Numerics.toFloat (Numerics.roundUp eps)
  fun a g => Numerics.fixedOrder Numerics.approximate a g e

/-- Heuristic log(1-exp(-x)) for positive x. Near zero, use its
    first-order expansion rather than subtracting nearly equal floats. -/
def approxLogExpm1Correction (x : Float) : Float :=
  if x < 1e-5 then Float.log x-x/2
  else Numerics.approxLog1p (-Float.exp (-x))

def asoodehLogScore (eps : Rat) : Float → Float → Float :=
  let e := Numerics.toFloat (Numerics.roundUp eps)
  fun a g =>
    let t := a-1
    let x := t*g
    let y := t*e
    if 0.0 < g && g < e && 0.0 < x && 0.0 < y then
      t*(g-e)+approxLogExpm1Correction x-Float.log a-approxLogExpm1Correction y
    else Float.inf

def bestLogScore (eps : Rat) : Float → Float → Float :=
  let bc := renyiLogScore eps
  let ac := asoodehLogScore eps
  fun a g => min (bc a g) (ac a g)

def RenyiRepresentation.logDeltaAtSamples (b : RenyiRepresentation)
    (samples : Array (RenyiSample b)) (eps : Rat) : Option Numerics.Binary64 := do
  let c ← bestRenyiCandidate samples (bestLogScore eps)
  b.logDeltaAtOrder c.sample.orders c.sample.values c.index eps

theorem RenyiRepresentation.logDeltaAtSamples_sound (b : RenyiRepresentation)
    (samples : Array (RenyiSample b)) (eps : Rat) (v : Numerics.Binary64)
    (p q : Law A) (h : b.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (hv : b.logDeltaAtSamples samples eps = some v) : LogDeltaHolds eps v p q := by
  unfold RenyiRepresentation.logDeltaAtSamples at hv
  cases hc : bestRenyiCandidate samples (bestLogScore eps) with
  | none => simp [hc] at hv
  | some c =>
    exact b.logDeltaAtOrder_sound c.sample.orders c.sample.values c.index eps v p q h hp hq
      c.sample.evaluated (by simpa [hc] using hv)

def renyiLogSamples (b : RenyiRepresentation) (xs : Array Numerics.Binary64) :
    Array (RenyiSample b) :=
  searchRenyi b (xs.flatMap fun x =>
    let e := (Model.toRat? x).getD 0
    #[renyiLogScore e,asoodehLogScore e])

/-- A native Rényi certificate takes precedence for reporting. A zCDP-only
    guarantee can supply its linear curve on demand, without retaining
    redundant callbacks through composition. -/
def DirectionalGuarantee.reportingRenyi (g : DirectionalGuarantee) : Option RenyiRepresentation :=
  g.renyi.orElse (fun _ => if g.zcdp.isSome then g.compositionRenyi else none)

theorem DirectionalGuarantee.reportingRenyi_sound (g : DirectionalGuarantee)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (b : RenyiRepresentation) (hb : g.reportingRenyi = some b) : b.Holds p q := by
  cases hr : g.renyi with
  | some c =>
    have he : c = b := by simpa [DirectionalGuarantee.reportingRenyi,hr] using hb
    subst b
    exact hg.2.2.1 c hr
  | none =>
    by_cases hz : g.zcdp.isSome = true
    · exact g.compositionRenyi_sound p q hg hp hq b
        (by simpa [DirectionalGuarantee.reportingRenyi,hr,hz] using hb)
    · simp [DirectionalGuarantee.reportingRenyi,hr,hz] at hb

/-- Sample the shared Rényi orders once, then evaluate every query. -/
def renyiReportingBatch (g : DirectionalGuarantee)
    (sample : (b : RenyiRepresentation) → Array Numerics.Binary64 → Array (RenyiSample b))
    (eval : (b : RenyiRepresentation) → Array (RenyiSample b) → Rat → Option Numerics.Binary64)
    (fallback : Numerics.Binary64) : Curve := fun xs => do
  let b ← g.reportingRenyi
  let samples := sample b xs
  return Vector.ofFn fun i =>
    (eval b samples ((Model.toRat? xs[i.val]).getD 0)).getD fallback

private theorem renyiReportingBatch_sound (g : DirectionalGuarantee)
    (sample : (b : RenyiRepresentation) → Array Numerics.Binary64 → Array (RenyiSample b))
    (eval : (b : RenyiRepresentation) → Array (RenyiSample b) → Rat → Option Numerics.Binary64)
    (fallback : Numerics.Binary64) (P : Numerics.Binary64 → Prop)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : renyiReportingBatch g sample eval fallback xs = some ys)
    (i : Fin xs.size) (q : Rat) (hq : Model.toRat? xs[i.val] = some q)
    (hf : P fallback)
    (hs : ∀ b, g.reportingRenyi = some b → ∀ v, eval b (sample b xs) q = some v → P v) :
    P ys[i.val] := by
  unfold renyiReportingBatch at hy
  cases hb : g.reportingRenyi with
  | none => simp [hb] at hy
  | some b =>
    have hys : Vector.ofFn (fun j : Fin xs.size =>
        (eval b (sample b xs) ((Model.toRat? xs[j.val]).getD 0)).getD fallback) = ys := by
      simpa [hb] using hy
    rw [← hys,Vector.getElem_ofFn]
    simp only [hq,Option.getD_some]
    cases hv : eval b (sample b xs) q with
    | none => simpa [hv] using hf
    | some v => simpa [hv] using hs b hb v hv

def DirectionalGuarantee.renyiLogBatch (g : DirectionalGuarantee) : Curve :=
  renyiReportingBatch g renyiLogSamples RenyiRepresentation.logDeltaAtSamples
    (Model.posZero FloatFormat.binary64)

theorem DirectionalGuarantee.renyiLogBatch_sound (g : DirectionalGuarantee) (p q : Law A)
    (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : g.renyiLogBatch xs = some ys) (i : Fin xs.size) (eps : Rat)
    (he : Model.toRat? xs[i.val] = some eps) : LogDeltaHolds eps ys[i.val] p q :=
  renyiReportingBatch_sound g _ _ _ (fun v => LogDeltaHolds eps v p q) xs ys hy i eps he
    (logDeltaTrivial_sound eps p q (p.mass_le_one_of_probability hp))
    (fun b hb v hv => b.logDeltaAtSamples_sound (renyiLogSamples b xs) eps v p q
      (g.reportingRenyi_sound p q hg hp hq b hb) hp hq hv)

def validEpsilon (e : Numerics.Binary64) : Bool :=
  match Model.toRat? e with
  | some r => decide (0 ≤ r)
  | none => false

/-- Evaluate scalar bounds and intersect with the available profile in one pass. -/
def directReportingBatch (valid : Numerics.Binary64 → Bool)
    (eval : Rat → Numerics.Binary64) (profile : Curve) : Curve := fun xs =>
  if xs.all valid then
    let ps := profile xs
    some (Vector.ofFn fun i =>
      let v := eval ((Model.toRat? xs[i.val]).getD 0)
      match ps with
      | none => v
      | some ys => tighterBound v ys[i.val])
  else none

private theorem directReportingBatch_sound (valid : Numerics.Binary64 → Bool)
    (eval : Rat → Numerics.Binary64) (profile : Curve) (P : Numerics.Binary64 → Prop)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : directReportingBatch valid eval profile xs = some ys)
    (i : Fin xs.size) (q : Rat) (hq : Model.toRat? xs[i.val] = some q)
    (hd : P (eval q))
    (hp : ∀ v : Vector Numerics.Binary64 xs.size, profile xs = some v → P v[i.val]) :
    P ys[i.val] := by
  unfold directReportingBatch at hy
  split at hy
  next =>
    have h := Option.some.inj hy
    subst ys
    simp only [Vector.getElem_ofFn,hq,Option.getD_some]
    cases hb : profile xs with
    | none => exact hd
    | some v => exact tighterBound_sound P _ _ hd (hp v hb)
  next => simp at hy

/-- Bounds from different representations are intersected, not composed. -/
def DirectionalGuarantee.directLogBatch (g : DirectionalGuarantee) : Curve :=
  directReportingBatch validEpsilon g.logDeltaAt g.profileLogBatch

theorem DirectionalGuarantee.directLogBatch_sound (g : DirectionalGuarantee) (p q : Law A)
    (hg : g.Holds p q) (hp : ∀ event, p.mass event ≤ 1)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : g.directLogBatch xs = some ys) (i : Fin xs.size) (eps : Rat)
    (he : Model.toRat? xs[i.val] = some eps) (he0 : 0 ≤ eps) :
    LogDeltaHolds eps ys[i.val] p q :=
  directReportingBatch_sound _ _ _ (fun v => LogDeltaHolds eps v p q) xs ys hy i eps he
    (g.logDeltaAt_sound eps p q hg hp)
    (fun v hv => g.profileLogBatch_sound p q hg xs v hv i eps he he0)

/-- Intersect a required batch with an optional batch of independently sound bounds. -/
def tighterBatch (f g : Curve) : Curve := fun xs => do
  let ds ← f xs
  match g xs with
  | none => some ds
  | some rs => some (Vector.ofFn fun i => tighterBound ds[i.val] rs[i.val])

private theorem tighterBatch_sound (P : Numerics.Binary64 → Prop) (f g : Curve)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : tighterBatch f g xs = some ys) (i : Fin xs.size)
    (hf : ∀ ds : Vector Numerics.Binary64 xs.size, f xs = some ds → P ds[i.val])
    (hg : ∀ rs : Vector Numerics.Binary64 xs.size, g xs = some rs → P rs[i.val]) :
    P ys[i.val] := by
  unfold tighterBatch at hy
  cases hd : f xs with
  | none => simp [hd] at hy
  | some ds =>
    cases hr : g xs with
    | none =>
      have hys : ds = ys := by simpa [hd,hr] using hy
      subst ys
      exact hf ds hd
    | some rs =>
      have hys : Vector.ofFn (fun j : Fin xs.size => tighterBound ds[j.val] rs[j.val]) = ys := by
        simpa [hd,hr] using hy
      rw [← hys,Vector.getElem_ofFn]
      exact tighterBound_sound P _ _ (hf ds hd) (hg rs hr)

def DirectionalGuarantee.logDeltaBatch (g : DirectionalGuarantee) : Curve :=
  tighterBatch g.directLogBatch g.renyiLogBatch

theorem DirectionalGuarantee.logDeltaBatch_sound (g : DirectionalGuarantee) (p q : Law A)
    (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : g.logDeltaBatch xs = some ys) (i : Fin xs.size) (eps : Rat)
    (he : Model.toRat? xs[i.val] = some eps) (he0 : 0 ≤ eps) :
    LogDeltaHolds eps ys[i.val] p q :=
  tighterBatch_sound (fun v => LogDeltaHolds eps v p q) _ _ xs ys hy i
    (fun ds hd => g.directLogBatch_sound p q hg (p.mass_le_one_of_probability hp) xs ds hd i eps he he0)
    (fun rs hr => g.renyiLogBatch_sound p q hg hp hq xs rs hr i eps he)

/-- Budget validation uses the exact rational residual probability.
    There is no need to exponentiate or invert the reported log bound. -/
def ApproxDP.allowsDirect (b : ApproxDP) (g : DirectionalGuarantee) : Bool :=
  b.allows g ||
    match Model.toRat? b.epsilon, g.zcdp with
    | some e, some z =>
      if 0 ≤ e ∧ b.delta ≤ 1 ∧ z.delta < b.delta then
        match Model.toRat? (Numerics.ofFloat (zCDPOrder z.rho e)) with
        | some a => zCDPAllowsAt z.rho e ((b.delta-z.delta)/(1-z.delta)) a
        | none => false
      else false
    | _, _ => false

theorem ApproxDP.allowsDirect_sound (b : ApproxDP) (g : DirectionalGuarantee)
    (p q : Law A) (hg : g.Holds p q) (hp : ∀ event, p.mass event ≤ 1)
    (h : b.allowsDirect g = true) : b.Holds p q := by
  unfold ApproxDP.allowsDirect at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact b.allows_sound g p q hg h
  · cases he : Model.toRat? b.epsilon with
    | none => simp [he] at h
    | some e =>
      cases hz : g.zcdp with
      | none => simp [he,hz] at h
      | some z =>
        by_cases hv : 0 ≤ e ∧ b.delta ≤ 1 ∧ z.delta < b.delta
        · cases ha : Model.toRat? (Numerics.ofFloat (zCDPOrder z.rho e)) with
          | none => simp [he,hz,hv,ha] at h
          | some a =>
            let r := (b.delta-z.delta)/(1-z.delta)
            have hc : zCDPAllowsAt z.rho e r a = true := by
              simpa [he,hz,hv,ha,r] using h
            obtain ⟨ha1,_,hbound⟩ := zCDPAllowsAt_sound z.rho e r a hc
            have hZ := hg.2.2.2.1 z hz
            have hd := hZ.2.1
            have hd1 : z.delta < 1 := hv.2.2.trans_le hv.2.1
            have hd1' : (z.delta : ℝ) < 1 := by exact_mod_cast hd1
            have hb : 0 ≤ b.delta := hd.trans hv.2.2.le
            have hr : (1-(z.delta : ℝ))*(r : ℝ)+(z.delta : ℝ) = (b.delta : ℝ) := by
              dsimp [r]
              push_cast
              field_simp
              ring
            have hslack : (1-(z.delta : ℝ))*Real.exp
                ((z.rho : ℝ)*(a : ℝ)*((a : ℝ)-1)+renyiLogFactor a e)+(z.delta : ℝ) ≤ (b.delta : ℝ) :=
              (add_le_add_left (mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hd1'.le)) _).trans_eq hr
            have hreal := decode_epsilon _ _ he
            refine ⟨Model.isNaN_eq_false_of_isFinite_eq_true _
              (Model.Algebraic.isFinite_of_toRat?_eq_some he),
              by rw [hreal]; exact_mod_cast hv.1,hb,hv.2.1,?_⟩
            intro eps hE event
            have hle : (e : ℝ) ≤ eps := by rw [hreal] at hE; exact_mod_cast hE
            exact (z.event_bound p q hZ hp a e (by exact_mod_cast ha1) event).trans
              (add_le_add
                (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hle)) le_rfl)
                (mixtureSlack_le z.delta hd hd1.le _ _ hslack))
        · simp [he,hz,hv] at h

/-- A finite log-delta budget and an upward epsilon certificate. As with
    ApproxDP.Holds, positive infinity is the conservative fallback. -/
def EpsilonHolds (logDelta : Rat) (b : Numerics.Binary64) (p q : Law A) : Prop :=
  Model.isNaN b = false ∧ 0 ≤ Model.toEReal b ∧
    ∀ e : ℝ, Model.toEReal b ≤ (e : EReal) → ∀ event,
      p.mass event ≤ ENNReal.ofReal (Real.exp e)*q.mass event +
        ENNReal.ofReal (Real.exp (logDelta : ℝ))

private theorem epsilonInf_sound (l : Rat) (p q : Law A) :
    EpsilonHolds l (Model.posInf FloatFormat.binary64) p q := by
  refine ⟨Model.isNaN_posInf _,?_,?_⟩
  · rw [Model.toEReal_posInf _ (by decide)]
    exact le_top
  · intro e he
    rw [Model.toEReal_posInf _ (by decide)] at he
    simp at he

private theorem epsilonZero_sound (p q : Law A) (hp : ∀ event, p.mass event ≤ 1) :
    EpsilonHolds 0 (Numerics.roundUp 0) p q := by
  refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),?_,?_⟩
  · exact (show (0 : EReal) ≤ (((0 : Rat) : ℝ) : EReal) by simp).trans
      (Numerics.roundUp_sound 0)
  · intro e _ event
    simpa using (hp event).trans
      (show (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp e)*q.mass event+1 from le_add_left le_rfl)

/-- Solve the fixed-order bound for epsilon in the residual log budget.
    The final upward rounding is shared by all Rényi representations. -/
def fixedOrderEpsilon (a g core : Rat) : Option Numerics.Binary64 :=
  if 1 < a then
    let hi := (Numerics.fixedOrder (Numerics.certified 80) a g 0).hi
    some (Numerics.roundUp (max 0 ((hi-core)/(a-1))))
  else none

theorem fixedOrderEpsilon_sound (d a g l core : Rat) (v : Numerics.Binary64)
    (p q : Law A) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hc : Numerics.mixtureCoreLogLower d l = some core)
    (h : 1 < a → ∀ (e : ℝ) event, p.mass event ≤ ENNReal.ofReal (Real.exp e)*q.mass event +
      ((1-slack d)*ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(g : ℝ)+renyiLogFactor a e))+slack d))
    (hv : fixedOrderEpsilon a g core = some v) : EpsilonHolds l v p q := by
  unfold fixedOrderEpsilon at hv
  by_cases hgt : 1 < a
  · let hi := (Numerics.fixedOrder (Numerics.certified 80) a g 0).hi
    let r := max 0 ((hi-core)/(a-1))
    have he : Numerics.roundUp r = v := by simpa [hgt,hi,r] using hv
    subst v
    have hr : 0 ≤ r := le_max_left _ _
    have hreal : (1 : ℝ) < (a : ℝ) := by exact_mod_cast hgt
    have hhi := (Numerics.fixedOrder_sound a g 0 hgt 80).2
    rw [fixedOrder_eq a g 0 hgt] at hhi
    simp only [Rat.cast_zero] at hhi
    change ((a : ℝ)-1)*(g : ℝ)+renyiLogFactor a 0 ≤ (hi : ℝ) at hhi
    have hmul : hi-core ≤ r*(a-1) :=
      (div_le_iff₀ (sub_pos.mpr hgt)).mp (le_max_right _ _)
    have hmul' : (hi : ℝ)-(core : ℝ) ≤ (r : ℝ)*((a : ℝ)-1) := by exact_mod_cast hmul
    refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),
      (show (0 : EReal) ≤ ((r : ℝ) : EReal) by exact_mod_cast hr).trans (Numerics.roundUp_sound r),?_⟩
    intro e hE event
    have hre : (r : ℝ) ≤ e := by exact_mod_cast (Numerics.roundUp_sound r).trans hE
    have hscale := mul_le_mul_of_nonneg_right hre (by linarith : 0 ≤ (a : ℝ)-1)
    have hf : ((a : ℝ)-1)*(g : ℝ)+renyiLogFactor a e ≤ (core : ℝ) := by
      unfold renyiLogFactor at hhi ⊢
      linarith [show ((a : ℝ)-1)*(Real.log (((a : ℝ)-1)/(a : ℝ))-e) =
          ((a : ℝ)-1)*(Real.log (((a : ℝ)-1)/(a : ℝ))-0)-e*((a : ℝ)-1) by ring]
    have hd1' : (d : ℝ) ≤ 1 := by exact_mod_cast hd1
    have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hf) (sub_nonneg.mpr hd1')
    have hslack := (add_le_add_left hm (d : ℝ)).trans
      (Numerics.mixtureCoreLogLower_sound d l core hc)
    exact (h hgt e event).trans (add_le_add le_rfl (mixtureSlack_le d hd hd1 _ _ hslack))
  · simp [hgt] at hv

def ZCDPRepresentation.epsilonAtLog (b : ZCDPRepresentation) (l : Rat) : Option Numerics.Binary64 := do
  let core ← Numerics.mixtureCoreLogLower b.delta l
  let a ← Model.toRat? (Numerics.ofFloat (zCDPInverseOrder b.rho core))
  fixedOrderEpsilon a (b.rho*a) core

theorem ZCDPRepresentation.epsilonAtLog_sound (b : ZCDPRepresentation) (l : Rat)
    (v : Numerics.Binary64) (p q : Law A) (h : b.Holds p q)
    (hp : ∀ event, p.mass event ≤ 1) (hv : b.epsilonAtLog l = some v) :
    EpsilonHolds l v p q := by
  unfold ZCDPRepresentation.epsilonAtLog at hv
  cases hc : Numerics.mixtureCoreLogLower b.delta l with
  | none => simp [hc] at hv
  | some core =>
    cases ha : Model.toRat? (Numerics.ofFloat (zCDPInverseOrder b.rho core)) with
    | none => simp [hc,ha] at hv
    | some a =>
      apply fixedOrderEpsilon_sound b.delta a (b.rho*a) l core v p q h.2.1 h.2.2.1 hc ?_
        (by simpa [hc,ha] using hv)
      intro hgt e event
      have he := b.event_bound p q h hp a e (by exact_mod_cast hgt) event
      push_cast
      rw [show ((a : ℝ)-1)*((b.rho : ℝ)*(a : ℝ)) = (b.rho : ℝ)*(a : ℝ)*((a : ℝ)-1) by ring]
      exact he

theorem tighterEpsilon_sound (l : Rat) (a b : Numerics.Binary64) (p q : Law A)
    (ha : EpsilonHolds l a p q) (hb : EpsilonHolds l b p q) :
    EpsilonHolds l (tighterBound a b) p q :=
  tighterBound_sound (fun v => EpsilonHolds l v p q) a b ha hb

def asoodehEpsilon (a g core : Rat) : Option Numerics.Binary64 :=
  (Numerics.asoodehEpsilonCore a g core).map Numerics.roundUp

theorem asoodehEpsilon_sound (d a g l core : Rat) (v : Numerics.Binary64)
    (p q : Law A) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hc : Numerics.mixtureCoreLogLower d l = some core)
    (h : 1 < a → ∀ (e : ℝ), 0 < e → ∀ event, p.mass event ≤
      ENNReal.ofReal (Real.exp e)*q.mass event +
      ((1-slack d)*ENNReal.ofReal ((Real.exp (((a : ℝ)-1)*(g : ℝ))-1)/
        ((a : ℝ)*(Real.exp (((a : ℝ)-1)*e)-1)))+slack d))
    (hv : asoodehEpsilon a g core = some v) : EpsilonHolds l v p q := by
  unfold asoodehEpsilon at hv
  cases hr : Numerics.asoodehEpsilonCore a g core with
  | none => simp [hr] at hv
  | some r =>
    have he : Numerics.roundUp r = v := by simpa [hr] using hv
    subst v
    obtain ⟨ha,hrpos,hn⟩ := Numerics.asoodehEpsilonCore_sound a g core r hr
    have ha' : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
    refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),
      (show (0 : EReal) ≤ ((r : ℝ) : EReal) by exact_mod_cast hrpos.le).trans (Numerics.roundUp_sound r),?_⟩
    intro e hE event
    have hre : (r : ℝ) ≤ e := by exact_mod_cast (Numerics.roundUp_sound r).trans hE
    have hepos := hr'.trans_le hre
    have hden : 0 < (a : ℝ)*(Real.exp (((a : ℝ)-1)*e)-1) := by
      apply mul_pos (by linarith)
      have hex := Real.exp_lt_exp.mpr (mul_pos (sub_pos.mpr ha') hepos)
      rw [Real.exp_zero] at hex
      linarith
    have hm := mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hre (sub_nonneg.mpr ha'.le))) 1)
      (show (0 : ℝ) ≤ (a : ℝ) by linarith)
    have hcore : (Real.exp (((a : ℝ)-1)*(g : ℝ))-1)/
        ((a : ℝ)*(Real.exp (((a : ℝ)-1)*e)-1)) ≤ Real.exp (core : ℝ) := by
      apply (div_le_iff₀ hden).mpr
      exact (hn.trans (mul_le_mul_of_nonneg_right hm (Real.exp_nonneg _))).trans_eq (mul_comm _ _)
    exact (h ha e hepos event).trans (add_le_add le_rfl
      ((add_le_add (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hcore)) le_rfl).trans
        (mixtureSlack_le d hd hd1 _ _ (Numerics.mixtureCoreLogLower_sound d l core hc))))

/-- Divide the correction separately so scoring does not overflow the
    product (alpha-1)*gamma at large orders. -/
def renyiEpsilonScore (core : Rat) : Float → Float → Float :=
  let l := Numerics.toFloat (Numerics.roundUp core)
  fun a g => g+(Numerics.fixedOrder Numerics.approximate a 0 0-l)/(a-1)

def asoodehEpsilonScore (core : Rat) : Float → Float → Float :=
  let l := Numerics.toFloat (Numerics.roundUp core)
  fun a g =>
    let t := a-1
    let x := t*g
    let la := Float.log a
    if 0.0 < g && 0.0 < x && la+l < 0 then
      let correction := approxLogExpm1Correction x-la-l
      let u := x+correction
      -- Divide before adding gamma if softplus would overflow.
      if 0.0 < u then g+(correction+Numerics.approxLog1p (Float.exp (-u)))/t
      else Numerics.approxLog1p (Float.exp u)/t
    else Float.inf

def bestEpsilonScore (core : Rat) : Float → Float → Float :=
  let bc := renyiEpsilonScore core
  let ac := asoodehEpsilonScore core
  fun a g => min (bc a g) (ac a g)

def RenyiRepresentation.epsilonAtSamples (b : RenyiRepresentation)
    (samples : Array (RenyiSample b)) (l : Rat) : Option Numerics.Binary64 := do
  let core ← Numerics.mixtureCoreLogLower b.delta l
  let c ← bestRenyiCandidate samples (bestEpsilonScore core)
  let a ← Model.toRat? c.sample.orders[c.index.val]
  let g ← Model.toRat? c.sample.values[c.index.val]
  let bc ← fixedOrderEpsilon a g core
  return tighterBound bc ((asoodehEpsilon a g core).getD bc)

theorem RenyiRepresentation.epsilonAtSamples_sound (b : RenyiRepresentation)
    (samples : Array (RenyiSample b)) (l : Rat) (v : Numerics.Binary64)
    (p q : Law A) (h : b.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (hv : b.epsilonAtSamples samples l = some v) : EpsilonHolds l v p q := by
  unfold RenyiRepresentation.epsilonAtSamples at hv
  cases hc : Numerics.mixtureCoreLogLower b.delta l with
  | none => simp [hc] at hv
  | some core =>
    cases hi : bestRenyiCandidate samples (bestEpsilonScore core) with
    | none => simp [hc,hi] at hv
    | some c =>
      cases ha : Model.toRat? c.sample.orders[c.index.val] with
      | none => simp [hc,hi,ha] at hv
      | some a =>
        cases hg : Model.toRat? c.sample.values[c.index.val] with
        | none => simp [hc,hi,ha,hg] at hv
        | some g =>
          cases hb : fixedOrderEpsilon a g core with
          | none => simp [hc,hi,ha,hg,hb] at hv
          | some bc =>
            have hbc : EpsilonHolds l bc p q :=
              fixedOrderEpsilon_sound b.delta a g l core bc p q h.1 h.2.1 hc
                (fun hgt e event => b.event_bound p q h (p.mass_le_one_of_probability hp)
                  c.sample.orders c.sample.values c.sample.evaluated c.index a g ha hgt hg e event) hb
            cases hs : asoodehEpsilon a g core with
            | none =>
              have he : tighterBound bc bc = v := by simpa [hc,hi,ha,hg,hb,hs] using hv
              rw [← he]
              exact tighterEpsilon_sound l _ _ p q hbc hbc
            | some ac =>
              have he : tighterBound bc ac = v := by simpa [hc,hi,ha,hg,hb,hs] using hv
              rw [← he]
              exact tighterEpsilon_sound l _ _ p q hbc
                (asoodehEpsilon_sound b.delta a g l core ac p q h.1 h.2.1 hc
                  (fun hgt e hepos event => b.asoodeh_bound p q h hp hq c.sample.orders c.sample.values
                    c.sample.evaluated c.index a g ha hgt hg e hepos event) hs)

/-- A direct certificate is a valid inverse candidate when its slack
    fits the log budget. No probability is rounded down to zero. -/
def ApproxDP.epsilonAtLog (b : ApproxDP) (l : Rat) : Option Numerics.Binary64 :=
  if b.delta = 0 ∨ (0 < b.delta ∧
      (FloatLib.Numerics.Enclosure.logInterval (RationalInterval.point b.delta) 80).hi ≤ l)
  then some b.epsilon else none

theorem ApproxDP.epsilonAtLog_sound (b : ApproxDP) (l : Rat) (v : Numerics.Binary64)
    (p q : Law A) (h : b.Holds p q) (hv : b.epsilonAtLog l = some v) :
    EpsilonHolds l v p q := by
  unfold ApproxDP.epsilonAtLog at hv
  split at hv
  next hd =>
    have he := Option.some.inj hv
    subst v
    have hδ : slack b.delta ≤ ENNReal.ofReal (Real.exp (l : ℝ)) := by
      rcases hd with hz | ⟨hp,hhi⟩
      · simp [slack,hz]
      · have hu := (FloatLib.Numerics.Enclosure.contains_logInterval hp
          (FloatLib.Numerics.RationalInterval.contains_point b.delta) 80).2
        have hle : Real.log (b.delta : ℝ) ≤ (l : ℝ) :=
          hu.trans (by exact_mod_cast hhi)
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = Real.exp (Real.log (b.delta : ℝ)) := (Real.exp_log (by exact_mod_cast hp)).symm
          _ ≤ _ := Real.exp_le_exp.mpr hle
    exact ⟨h.1,h.2.1,fun e he event => (h.2.2.2.2 e he event).trans (add_le_add le_rfl hδ)⟩
  next => simp at hv

def DirectionalGuarantee.epsilonAtLog (g : DirectionalGuarantee) (l : Rat) : Numerics.Binary64 :=
  if l = 0 then Numerics.roundUp 0 else
    tighterBound
      ((g.approxDP.bind fun b => b.epsilonAtLog l).getD (Model.posInf FloatFormat.binary64))
      ((g.zcdp.bind fun b => b.epsilonAtLog l).getD (Model.posInf FloatFormat.binary64))

theorem DirectionalGuarantee.epsilonAtLog_sound (g : DirectionalGuarantee) (l : Rat) (p q : Law A)
    (hg : g.Holds p q) (hp : ∀ event, p.mass event ≤ 1) :
    EpsilonHolds l (g.epsilonAtLog l) p q := by
  unfold DirectionalGuarantee.epsilonAtLog
  split
  next h => subst l; exact epsilonZero_sound p q hp
  next =>
    have ha : EpsilonHolds l
        ((g.approxDP.bind fun b => b.epsilonAtLog l).getD (Model.posInf FloatFormat.binary64)) p q := by
      cases h : g.approxDP with
      | none => simpa [h] using epsilonInf_sound l p q
      | some b =>
        cases hb : b.epsilonAtLog l with
        | none => simpa [h,hb] using epsilonInf_sound l p q
        | some v => simpa [h,hb] using ApproxDP.epsilonAtLog_sound b l v p q (hg.1 b h) hb
    have hz : EpsilonHolds l
        ((g.zcdp.bind fun b => b.epsilonAtLog l).getD (Model.posInf FloatFormat.binary64)) p q := by
      cases h : g.zcdp with
      | none => simpa [h] using epsilonInf_sound l p q
      | some b =>
        cases hb : b.epsilonAtLog l with
        | none => simpa [h,hb] using epsilonInf_sound l p q
        | some v => simpa [h,hb] using b.epsilonAtLog_sound l v p q (hg.2.2.2.1 b h) hp hb
    unfold tighterBound
    split
    · exact ha
    · exact hz

def validLogDelta (l : Numerics.Binary64) : Bool :=
  match Model.toRat? l with
  | some r => decide (r ≤ 0)
  | none => false

/-- Compare a certified log bound to an exact rational threshold.
    A non-finite result is useful only when it is negative infinity. -/
def logBoundLe (v : Numerics.Binary64) (l : Rat) : Bool :=
  match Model.toRat? v with
  | some r => decide (r ≤ l)
  | none => decide (v = Model.negInf FloatFormat.binary64)

theorem logBoundLe_sound (v : Numerics.Binary64) (l : Rat)
    (h : logBoundLe v l = true) : Model.toEReal v ≤ ((l : ℝ) : EReal) := by
  cases hv : Model.toRat? v with
  | none =>
    have he : v = Model.negInf FloatFormat.binary64 := by
      simpa [logBoundLe,hv] using h
    rw [he,Model.toEReal_negInf _ (by decide)]
    exact bot_le
  | some r =>
    have hr : r ≤ l := by simpa [logBoundLe,hv] using h
    rw [decode_epsilon _ _ hv]
    exact_mod_cast hr

/-- An inverse-profile candidate retains its actual successful batch.
    The search policy has no soundness obligations. -/
structure ProfileInverseCandidate (g : DirectionalGuarantee) (l : Rat) where
  orders : Array Numerics.Binary64
  values : Vector Numerics.Binary64 orders.size
  evaluated : g.profileLogBatch orders = some values
  index : Fin orders.size
  valid : validEpsilon orders[index.val] = true
  fits : logBoundLe values[index.val] l = true

def ProfileInverseCandidate.epsilon {g : DirectionalGuarantee} {l : Rat}
    (c : ProfileInverseCandidate g l) : Numerics.Binary64 :=
  c.orders[c.index.val]

theorem ProfileInverseCandidate.sound {g : DirectionalGuarantee} {l : Rat}
    (c : ProfileInverseCandidate g l) (p q : Law A) (hg : g.Holds p q) :
    EpsilonHolds l c.epsilon p q := by
  have hv := c.valid
  change validEpsilon c.epsilon = true at hv
  cases he : Model.toRat? c.epsilon with
  | none => simp [validEpsilon,he] at hv
  | some eps =>
    have he0 : 0 ≤ eps := by simpa [validEpsilon,he] using hv
    have hreal := decode_epsilon _ _ he
    have hb := g.profileLogBatch_sound p q hg c.orders c.values c.evaluated c.index eps he he0
    refine ⟨Model.isNaN_eq_false_of_isFinite_eq_true _
      (Model.Algebraic.isFinite_of_toRat?_eq_some he),?_,?_⟩
    · rw [hreal]
      exact_mod_cast he0
    · intro e hE event
      have hle : (eps : ℝ) ≤ e := by rw [hreal] at hE; exact_mod_cast hE
      exact (hb.2 (l : ℝ) (logBoundLe_sound _ l c.fits) event).trans
        (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hle)) le_rfl) le_rfl)

/-- A failed search or callback yields no candidate, never an uncertified
    inverse. Ascending grid order is only an efficiency choice. -/
def selectProfileInverse (g : DirectionalGuarantee) (l : Rat)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : g.profileLogBatch xs = some ys) : Option (ProfileInverseCandidate g l) := do
  let i ← (List.finRange xs.size).find? (fun i =>
    validEpsilon xs[i.val] && logBoundLe ys[i.val] l)
  if h : validEpsilon xs[i.val] = true ∧ logBoundLe ys[i.val] l = true then
    some ⟨xs,ys,hy,i,h.1,h.2⟩
  else none

def sampleProfileInverse (g : DirectionalGuarantee) (l : Rat)
    (xs : Array Numerics.Binary64) : Option (ProfileInverseCandidate g l) :=
  match h : g.profileLogBatch xs with
  | none => none
  | some ys => selectProfileInverse g l xs ys h

/-- Bisection is only a heuristic for improving an existing certificate.
    Failure raises the search lower endpoint, not the certified upper one. -/
def refineProfileInverse {g : DirectionalGuarantee} {l : Rat} :
    Nat → Float → ProfileInverseCandidate g l → ProfileInverseCandidate g l
  | 0, _, c => c
  | n+1, lo, c =>
    let hi := Numerics.toFloat c.epsilon
    let mid := lo+(hi-lo)/2
    if lo < mid && mid < hi then
      match sampleProfileInverse g l #[Numerics.ofFloat mid] with
      | some d => refineProfileInverse n lo d
      | none => refineProfileInverse n mid c
    else c

def profileInverseGrid : Array Numerics.Binary64 :=
  #[Numerics.ofFloat 0] ++ (Array.range 61).map
    (fun i => Numerics.ofFloat (Float.exp2 (-24+Nat.toFloat i)))

def DirectionalGuarantee.profileInverse (g : DirectionalGuarantee) (l : Rat)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : g.profileLogBatch xs = some ys) : Numerics.Binary64 :=
  match selectProfileInverse g l xs ys hy with
  | none => Model.posInf FloatFormat.binary64
  | some c => (refineProfileInverse 48 0 c).epsilon

theorem DirectionalGuarantee.profileInverse_sound (g : DirectionalGuarantee) (l : Rat)
    (p q : Law A) (hg : g.Holds p q)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : g.profileLogBatch xs = some ys) :
    EpsilonHolds l (g.profileInverse l xs ys hy) p q := by
  unfold DirectionalGuarantee.profileInverse
  split
  · exact epsilonInf_sound l p q
  · exact ProfileInverseCandidate.sound _ p q hg

def DirectionalGuarantee.profileEpsilonBatch (g : DirectionalGuarantee) : Curve := fun xs =>
  match h : g.profileLogBatch profileInverseGrid with
  | none => none
  | some ys => some (Vector.ofFn fun i =>
      g.profileInverse ((Model.toRat? xs[i.val]).getD 0) profileInverseGrid ys h)

theorem DirectionalGuarantee.profileEpsilonBatch_sound (g : DirectionalGuarantee)
    (p q : Law A) (hg : g.Holds p q)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : g.profileEpsilonBatch xs = some ys) (i : Fin xs.size) (l : Rat)
    (he : Model.toRat? xs[i.val] = some l) : EpsilonHolds l ys[i.val] p q := by
  unfold DirectionalGuarantee.profileEpsilonBatch at hy
  split at hy
  next => contradiction
  next vs hv =>
    have hh := Option.some.inj hy
    subst ys
    simp only [Vector.getElem_ofFn,he,Option.getD_some]
    exact g.profileInverse_sound l p q hg profileInverseGrid vs hv

/-- Finite log budgets only. Retain the strongest available certificate. -/
def DirectionalGuarantee.directEpsilonBatch (g : DirectionalGuarantee) : Curve :=
  directReportingBatch validLogDelta g.epsilonAtLog g.profileEpsilonBatch

theorem DirectionalGuarantee.directEpsilonBatch_sound (g : DirectionalGuarantee) (p q : Law A)
    (hg : g.Holds p q) (hp : ∀ event, p.mass event ≤ 1)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : g.directEpsilonBatch xs = some ys) (i : Fin xs.size) (l : Rat)
    (he : Model.toRat? xs[i.val] = some l) : EpsilonHolds l ys[i.val] p q :=
  directReportingBatch_sound _ _ _ (fun v => EpsilonHolds l v p q) xs ys hy i l he
    (g.epsilonAtLog_sound l p q hg hp)
    (fun v hv => g.profileEpsilonBatch_sound p q hg xs v hv i l he)

def renyiEpsilonSamples (b : RenyiRepresentation) (xs : Array Numerics.Binary64) :
    Array (RenyiSample b) :=
  searchRenyi b ((xs.filterMap fun x => do
    let l ← Model.toRat? x
    Numerics.mixtureCoreLogLower b.delta l).flatMap fun core =>
      #[renyiEpsilonScore core,asoodehEpsilonScore core])

def DirectionalGuarantee.renyiEpsilonBatch (g : DirectionalGuarantee) : Curve :=
  renyiReportingBatch g renyiEpsilonSamples RenyiRepresentation.epsilonAtSamples
    (Model.posInf FloatFormat.binary64)

theorem DirectionalGuarantee.renyiEpsilonBatch_sound (g : DirectionalGuarantee) (p q : Law A)
    (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : g.renyiEpsilonBatch xs = some ys) (i : Fin xs.size) (l : Rat)
    (he : Model.toRat? xs[i.val] = some l) : EpsilonHolds l ys[i.val] p q :=
  renyiReportingBatch_sound g _ _ _ (fun v => EpsilonHolds l v p q) xs ys hy i l he
    (epsilonInf_sound l p q)
    (fun b hb v hv => b.epsilonAtSamples_sound (renyiEpsilonSamples b xs) l v p q
      (g.reportingRenyi_sound p q hg hp hq b hb) hp hq hv)

def DirectionalGuarantee.epsilonBatch (g : DirectionalGuarantee) : Curve :=
  tighterBatch g.directEpsilonBatch g.renyiEpsilonBatch

theorem DirectionalGuarantee.epsilonBatch_sound (g : DirectionalGuarantee) (p q : Law A)
    (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : g.epsilonBatch xs = some ys) (i : Fin xs.size) (l : Rat)
    (he : Model.toRat? xs[i.val] = some l) : EpsilonHolds l ys[i.val] p q :=
  tighterBatch_sound (fun v => EpsilonHolds l v p q) _ _ xs ys hy i
    (fun ds hd => g.directEpsilonBatch_sound p q hg (p.mass_le_one_of_probability hp) xs ds hd i l he)
    (fun rs hr => g.renyiEpsilonBatch_sound p q hg hp hq xs rs hr i l he)

/-- Symmetric reporting takes the maximum after all directional accounting.
    Both callbacks must succeed; a missing direction is not a certificate. -/
def symmetricBatch (f g : Curve) : Curve := fun xs => do
  let u ← f xs
  let v ← g xs
  return Vector.ofFn fun i => Model.maximum u[i.val] v[i.val]

theorem symmetricBatch_values (f g : Curve) (xs : Array Numerics.Binary64)
    (ys : Vector Numerics.Binary64 xs.size) (h : symmetricBatch f g xs = some ys)
    (i : Fin xs.size) :
    ∃ u v : Vector Numerics.Binary64 xs.size, f xs = some u ∧ g xs = some v ∧
      ys[i.val] = Model.maximum u[i.val] v[i.val] := by
  unfold symmetricBatch at h
  cases hf : f xs with
  | none => simp [hf] at h
  | some u =>
    cases hg : g xs with
    | none => simp [hf,hg] at h
    | some v =>
      have hy : (Vector.ofFn fun j : Fin xs.size => Model.maximum u[j.val] v[j.val]) = ys := by
        simpa [hf,hg] using h
      exact ⟨u,v,rfl,rfl,by rw [← hy,Vector.getElem_ofFn]⟩

private theorem reportingMaximum_bounds (a b : Numerics.Binary64)
    (ha : Model.isNaN a = false) (hb : Model.isNaN b = false) :
    Model.isNaN (Model.maximum a b) = false ∧
      Model.toEReal a ≤ Model.toEReal (Model.maximum a b) ∧
      Model.toEReal b ≤ Model.toEReal (Model.maximum a b) := by
  refine ⟨Model.isNaN_maximum_eq_false_of_isNaN_eq_false _ _ ha hb,?_,?_⟩
  · rw [Model.toEReal_maximum_eq_max _ _ ha hb]
    exact le_max_left _ _
  · rw [Model.toEReal_maximum_eq_max _ _ ha hb]
    exact le_max_right _ _

def PrivacyGuarantee.logDeltaBatch (g : PrivacyGuarantee) : Curve :=
  symmetricBatch g.forward.logDeltaBatch g.reverse.logDeltaBatch

theorem PrivacyGuarantee.logDeltaBatch_sound (g : PrivacyGuarantee) (p q : Law A)
    (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : g.logDeltaBatch xs = some ys) (i : Fin xs.size) (eps : Rat)
    (he : Model.toRat? xs[i.val] = some eps) (he0 : 0 ≤ eps) :
    LogDeltaHolds eps ys[i.val] p q ∧ LogDeltaHolds eps ys[i.val] q p := by
  obtain ⟨u,v,hu,hv,hi⟩ := symmetricBatch_values _ _ xs ys hy i
  have hf := g.forward.logDeltaBatch_sound p q hg.1 hp hq xs u hu i eps he he0
  have hr := g.reverse.logDeltaBatch_sound q p hg.2 hq hp xs v hv i eps he he0
  rw [hi]
  obtain ⟨hn,hleft,hright⟩ := reportingMaximum_bounds _ _ hf.1 hr.1
  exact ⟨⟨hn,fun l hl => hf.2 l (hleft.trans hl)⟩,
    ⟨hn,fun l hl => hr.2 l (hright.trans hl)⟩⟩

/-- A direct approximate-DP certificate need not pass through logarithms.
    In particular, retain it when the requested slack is exactly its slack. -/
def DirectionalGuarantee.epsilonAtProbabilityDirect (g : DirectionalGuarantee)
    (delta : Rat) : Option Numerics.Binary64 := do
  let b ← g.approxDP
  if b.delta ≤ delta then some b.epsilon else none

theorem DirectionalGuarantee.epsilonAtProbabilityDirect_sound
    (g : DirectionalGuarantee) (delta : Rat) (p q : Law A) (hg : g.Holds p q)
    (hd : delta ≤ 1) (v : Numerics.Binary64)
    (hv : g.epsilonAtProbabilityDirect delta = some v) :
    (ApproxDP.mk v delta).Holds p q := by
  cases hb : g.approxDP with
  | none => simp [epsilonAtProbabilityDirect,hb] at hv
  | some b =>
    by_cases hle : b.delta ≤ delta
    · have he : b.epsilon = v := by simpa [epsilonAtProbabilityDirect,hb,hle] using hv
      subst v
      have h := hg.1 b hb
      refine ⟨h.1,h.2.1,h.2.2.1.trans hle,hd,?_⟩
      intro e he event
      exact (h.2.2.2.2 e he event).trans
        (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by exact_mod_cast hle)))
    · simp [epsilonAtProbabilityDirect,hb,hle] at hv

def PrivacyGuarantee.epsilonBatch (g : PrivacyGuarantee) : Curve :=
  symmetricBatch g.forward.epsilonBatch g.reverse.epsilonBatch

theorem PrivacyGuarantee.epsilonBatch_sound (g : PrivacyGuarantee) (p q : Law A)
    (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (xs : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 xs.size)
    (hy : g.epsilonBatch xs = some ys) (i : Fin xs.size) (l : Rat)
    (he : Model.toRat? xs[i.val] = some l) :
    EpsilonHolds l ys[i.val] p q ∧ EpsilonHolds l ys[i.val] q p := by
  obtain ⟨u,v,hu,hv,hi⟩ := symmetricBatch_values _ _ xs ys hy i
  have hf := g.forward.epsilonBatch_sound p q hg.1 hp hq xs u hu i l he
  have hr := g.reverse.epsilonBatch_sound q p hg.2 hq hp xs v hv i l he
  rw [hi]
  obtain ⟨hn,hleft,hright⟩ := reportingMaximum_bounds _ _ hf.1 hr.1
  exact ⟨⟨hn,hf.2.1.trans hleft,fun e he => hf.2.2 e (hleft.trans he)⟩,
    ⟨hn,hr.2.1.trans hright,fun e he => hr.2.2 e (hright.trans he)⟩⟩

/-- Reuse certified reporting for positive approximate-DP budgets, without
    rounding the requested probability to binary64. -/
private theorem LogDeltaHolds.zero_bound (eps : Rat) (p q : Law A)
    (h : LogDeltaHolds eps (Model.negInf FloatFormat.binary64) p q) (event : A → Bool) :
    p.mass event ≤ ENNReal.ofReal (Real.exp (eps : ℝ))*q.mass event := by
  have hconst : Filter.Tendsto (fun _ : ℝ => ENNReal.ofReal (Real.exp (eps : ℝ))*q.mass event)
      Filter.atBot (nhds (ENNReal.ofReal (Real.exp (eps : ℝ))*q.mass event)) :=
    tendsto_const_nhds
  have hlim := hconst.add (ENNReal.tendsto_ofReal Real.tendsto_exp_atBot)
  simp only [ENNReal.ofReal_zero,add_zero] at hlim
  apply ge_of_tendsto hlim
  exact Filter.Eventually.of_forall fun l => h.2 l (by
    rw [Model.toEReal_negInf _ (by decide)]
    exact bot_le) event

def ApproxDP.allowsReported (b : ApproxDP) (g : DirectionalGuarantee) : Bool :=
  match Model.toRat? b.epsilon with
  | some e =>
    if 0 ≤ e ∧ 0 ≤ b.delta ∧ b.delta ≤ 1 then
      match g.logDeltaBatch #[b.epsilon] with
      | some ys =>
        if b.delta = 0 then decide (ys[0] = Model.negInf FloatFormat.binary64)
        else logBoundLe ys[0] (Numerics.logLower b.delta)
      | none => false
    else false
  | none => false

theorem ApproxDP.allowsReported_sound (b : ApproxDP) (g : DirectionalGuarantee)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (h : b.allowsReported g = true) : b.Holds p q := by
  cases he : Model.toRat? b.epsilon with
  | none => simp [ApproxDP.allowsReported,he] at h
  | some e =>
    by_cases hv : 0 ≤ e ∧ 0 ≤ b.delta ∧ b.delta ≤ 1
    · cases hy : g.logDeltaBatch #[b.epsilon] with
      | none => simp [ApproxDP.allowsReported,he,hv,hy] at h
      | some ys =>
        have hb := g.logDeltaBatch_sound p q hg hp hq #[b.epsilon] ys hy
          (⟨0,by decide⟩ : Fin 1) e (by exact he) hv.1
        have hreal := decode_epsilon _ _ he
        refine ⟨Model.isNaN_eq_false_of_isFinite_eq_true _
          (Model.Algebraic.isFinite_of_toRat?_eq_some he),
          by rw [hreal]; exact_mod_cast hv.1,hv.2.1,hv.2.2,?_⟩
        intro eps hE event
        have hle : (e : ℝ) ≤ eps := by rw [hreal] at hE; exact_mod_cast hE
        have hm := mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hle)) (le_refl (q.mass event))
        by_cases hz : b.delta = 0
        · have hc : ys[0] = Model.negInf FloatFormat.binary64 := by
            simpa [ApproxDP.allowsReported,he,hv,hy,hz] using h
          rw [hc] at hb
          simpa [hz,slack] using (LogDeltaHolds.zero_bound e p q hb event).trans hm
        · have hc : logBoundLe ys[0] (Numerics.logLower b.delta) = true := by
            simpa [ApproxDP.allowsReported,he,hv,hy,hz] using h
          have hbound := hb.2 (Numerics.logLower b.delta : ℝ)
            (logBoundLe_sound _ _ hc)
          exact (hbound event).trans (add_le_add hm
            (ENNReal.ofReal_le_ofReal (Numerics.logLower_sound _ (lt_of_le_of_ne hv.2.1 (Ne.symm hz)))))
    · simp [ApproxDP.allowsReported,he,hv] at h

def ApproxDP.allowsCertified (b : ApproxDP) (g : DirectionalGuarantee) : Bool :=
  b.allowsDirect g || b.allowsReported g

theorem ApproxDP.allowsCertified_sound (b : ApproxDP) (g : DirectionalGuarantee)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (h : b.allowsCertified g = true) : b.Holds p q := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact b.allowsDirect_sound g p q hg (p.mass_le_one_of_probability hp) h
  · exact b.allowsReported_sound g p q hg hp hq h

def PrivacyGuarantee.allows (g : PrivacyGuarantee) (b : ApproxDP) : Bool :=
  b.allowsCertified g.forward && b.allowsCertified g.reverse

theorem PrivacyGuarantee.allows_sound (g : PrivacyGuarantee) (b : ApproxDP)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (h : g.allows b = true) : b.Holds p q ∧ b.Holds q p := by
  have h' : b.allowsCertified g.forward = true ∧ b.allowsCertified g.reverse = true := by
    simpa [PrivacyGuarantee.allows] using h
  obtain ⟨hf,hr⟩ := h'
  exact ⟨b.allowsCertified_sound _ p q hg.1 hp hq hf,
    b.allowsCertified_sound _ q p hg.2 hq hp hr⟩


def DirectionalGuarantee.allowsApproxZCDP (g : DirectionalGuarantee) (rho delta : Rat) : Bool :=
  match g.zcdp with
  | some b => decide (0 ≤ rho ∧ b.rho ≤ rho ∧ b.delta ≤ delta ∧ delta ≤ 1)
  | none => false

theorem DirectionalGuarantee.allowsApproxZCDP_sound (g : DirectionalGuarantee)
    (rho delta : Rat) (p q : Law A) (hg : g.Holds p q)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (h : g.allowsApproxZCDP rho delta = true) :
    (ZCDPRepresentation.mk rho delta).Holds p q := by
  cases hb : g.zcdp with
  | none => simp [allowsApproxZCDP,hb] at h
  | some b =>
    have hc : 0 ≤ rho ∧ b.rho ≤ rho ∧ b.delta ≤ delta ∧ delta ≤ 1 := by
      simpa [allowsApproxZCDP,hb] using h
    have hz := hg.2.2.2.1 b hb
    exact ⟨hc.1,WithMixture.weakenSlack _ _ p q _
      (WithMixture.imp _ p q _ _ hz.2 (fun pg qg h => ZCDP.weaken _ _ pg qg h hc.2.1))
      hp hq hc.2.2.1 hc.2.2.2⟩

/-- A fixed-order Rényi budget is a mixture bound on one moment. -/
def RenyiAt (a e : Rat) (p q : Law A) : Prop :=
  (∑' x, p x ^ (a : ℝ) * q x ^ (1-(a : ℝ))) ≤
    ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(e : ℝ)))

def RenyiRepresentation.allowsAt (b : RenyiRepresentation)
    (order : Numerics.Binary64) (eps delta : Rat) : Bool := Id.run do
  let xs := b.reportGrid.getD #[order]
  let some ys := b.curve xs | return false
  return decide (b.delta ≤ delta ∧ delta ≤ 1) &&
    (List.finRange xs.size).any (fun i =>
      xs[i.val] == order && logBoundLe ys[i.val] eps &&
      !(ys[i.val] == Model.negInf FloatFormat.binary64))

theorem RenyiRepresentation.allowsAt_sound (b : RenyiRepresentation)
    (order : Numerics.Binary64) (a eps delta : Rat) (p q : Law A) (hb : b.Holds p q)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (ha : Model.toRat? order = some a) (ha1 : 1 < a)
    (h : b.allowsAt order eps delta = true) :
    WithMixture delta p q (RenyiAt a eps) := by
  unfold allowsAt at h
  dsimp at h
  split at h
  next ys hy =>
    have hh : (b.delta ≤ delta ∧ delta ≤ 1) ∧
        ∃ i : Fin (b.reportGrid.getD #[order]).size,
          (b.reportGrid.getD #[order])[i.val] = order ∧
          logBoundLe ys[i.val] eps = true ∧
          ys[i.val] ≠ Model.negInf FloatFormat.binary64 := by
      simpa [Bool.and_eq_true, and_assoc] using h
    obtain ⟨hd, i, hi, he, _⟩ := hh
    apply WithMixture.weakenSlack _ _ p q _ _ hp hq hd.1 hd.2
    apply WithMixture.imp _ p q _ _ hb
    intro pg qg hg
    exact (hg.2 _ ys hy i a (by simpa [hi] using ha) ha1).2.2
      (eps : ℝ) (logBoundLe_sound _ _ he)
  next => simp at h

def DirectionalGuarantee.allowsRenyiAt (g : DirectionalGuarantee)
    (order : Numerics.Binary64) (eps delta : Rat) : Bool :=
  (g.renyi.any fun b => b.allowsAt order eps delta) ||
    (g.compositionRenyi.any fun b => b.allowsAt order eps delta)

theorem DirectionalGuarantee.allowsRenyiAt_sound (g : DirectionalGuarantee)
    (order : Numerics.Binary64) (a eps delta : Rat) (p q : Law A) (hg : g.Holds p q)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (ha : Model.toRat? order = some a) (ha1 : 1 < a)
    (h : g.allowsRenyiAt order eps delta = true) :
    WithMixture delta p q (RenyiAt a eps) := by
  unfold allowsRenyiAt at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · cases hb : g.renyi with
    | none => simp [hb] at h
    | some b =>
      exact b.allowsAt_sound order a eps delta p q (hg.2.2.1 b hb) hp hq ha ha1
        (by simpa [hb] using h)
  · cases hb : g.compositionRenyi with
    | none => simp [hb] at h
    | some b =>
      exact b.allowsAt_sound order a eps delta p q
        (g.compositionRenyi_sound p q hg hp hq b hb) hp hq ha ha1 (by simpa [hb] using h)

/-- Reuse the event-level hockey-stick certificate for randomized tests. -/
noncomputable def Law.testMass (p : Law A) (test : A → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x, p x * test x

theorem Law.testMass_le_one (p : Law A) (hp : p.IsProbability)
    (test : A → ℝ≥0∞) (ht : ∀ x, test x ≤ 1) : p.testMass test ≤ 1 := by
  calc
    _ ≤ ∑' x, p x := tsum_le_tsum (fun x => by simpa using mul_le_mul' (le_refl (p x)) (ht x))
    _ = 1 := hp

theorem Law.testMass_compl (p : Law A) (hp : p.IsProbability)
    (test : A → ℝ≥0∞) (ht : ∀ x, test x ≤ 1) :
    p.testMass test + p.testMass (fun x => 1-test x) = 1 := by
  unfold Law.testMass
  rw [← tsum_add]
  calc
    _ = ∑' x, p x := by
      apply tsum_congr
      intro x
      rw [← mul_add,add_comm (test x),tsub_add_cancel_of_le (ht x),mul_one]
    _ = 1 := hp

theorem Law.testMass_bound (p q : Law A) (hq : q.IsProbability)
    (c d : ℝ≥0∞) (hc : c ≠ ∞)
    (h : ∀ event, p.mass event ≤ c*q.mass event+d)
    (test : A → ℝ≥0∞) (ht : ∀ x, test x ≤ 1) :
    p.testMass test ≤ c*q.testMass test+d := by
  have hpoint (x : A) : p x*test x ≤ c*(q x*test x)+(p x-c*q x) := by
    by_cases hx : p x ≤ c*q x
    · exact (mul_le_mul' hx le_rfl).trans (by rw [mul_assoc]; exact le_self_add)
    · have he : p x = (p x-c*q x)+c*q x :=
        (tsub_add_cancel_of_le (le_of_not_ge hx)).symm
      calc
        _ = ((p x-c*q x)+c*q x)*test x := by rw [← he]
        _ ≤ (p x-c*q x)+c*(q x*test x) := by
          rw [add_mul,mul_assoc]
          exact add_le_add (by simpa using mul_le_mul' (le_refl (p x-c*q x)) (ht x)) le_rfl
        _ = _ := add_comm _ _
  unfold Law.testMass
  calc
    _ ≤ ∑' x, (c*(q x*test x)+(p x-c*q x)) := tsum_le_tsum hpoint
    _ = c*(∑' x, q x*test x)+(∑' x, (p x-c*q x)) := by
      rw [tsum_add,ENNReal.tsum_mul_left]
    _ ≤ _ := add_le_add le_rfl (hockeyStick_le p q hq c d hc h)

/-- Multiplying both laws by the same test weight multiplies the
    Rényi moment integrand by that weight, including at zero weight. -/
private theorem weightedRenyiMoment (p q w : ℝ≥0∞) (a : ℝ) (ha : 1 < a)
    (hp : p ≠ ∞) (hq : q ≠ ∞) (hw : w ≤ 1) :
    (p*w)^a*(q*w)^(1-a) = (p^a*q^(1-a))*w := by
  have hwf : w ≠ ∞ := ne_top_of_le_ne_top (by simp) hw
  have ha0 : 0 < a := by linarith
  by_cases hz : w = 0
  · simp [hz,ENNReal.zero_rpow_of_pos ha0]
  · rw [ENNReal.mul_rpow_of_ne_top hp hwf,ENNReal.mul_rpow_of_ne_top hq hwf]
    calc
      _ = (p^a*q^(1-a))*(w^a*w^(1-a)) := by ac_rfl
      _ = _ := by rw [← ENNReal.rpow_add _ _ hz hwf,show a+(1-a)=1 by ring,ENNReal.rpow_one]

/-- Data processing to a randomized binary test. Unlike a one-event
    Rényi bound, the two outcomes are retained in the same inequality. -/
theorem renyiMoment_test (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (test : A → ℝ≥0∞) (ht : ∀ x, test x ≤ 1) (a : ℝ) (ha : 1 < a) :
    (p.testMass test)^a*(q.testMass test)^(1-a)+
      (p.testMass (fun x => 1-test x))^a*(q.testMass (fun x => 1-test x))^(1-a) ≤
        ∑' x,p x^a*q x^(1-a) := by
  have hf (r : Law A) (hr : r.IsProbability) (x : A) : r x ≠ ∞ :=
    ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ∞)
      ((le_tsum r x).trans hr.le)
  have hterm (w : A → ℝ≥0∞) (hw : ∀ x,w x ≤ 1) :
      (p.testMass w)^a*(q.testMass w)^(1-a) ≤ ∑' x,(p x^a*q x^(1-a))*w x := by
    let u : Law A := fun x => p x*w x
    let v : Law A := fun x => q x*w x
    have hv : (∑' x,v x) ≠ ∞ :=
      ne_top_of_le_ne_top (by simp) (q.testMass_le_one hq w hw)
    have h := renyiMoment_coarsen u v a ha hv
    change (p.testMass w)^a*(q.testMass w)^(1-a) ≤ ∑' x,(u x)^a*(v x)^(1-a) at h
    have he (x : A) : (u x)^a*(v x)^(1-a) = (p x^a*q x^(1-a))*w x :=
      weightedRenyiMoment (p x) (q x) (w x) a ha (hf p hp x) (hf q hq x) (hw x)
    simpa only [he] using h
  calc
    _ ≤ (∑' x,(p x^a*q x^(1-a))*test x)+
        (∑' x,(p x^a*q x^(1-a))*(1-test x)) :=
      add_le_add (hterm test ht) (hterm (fun x => 1-test x) (fun _ => tsub_le_self))
    _ = _ := by
      rw [← tsum_add]
      apply tsum_congr
      intro x
      rw [← mul_add,add_comm (test x),tsub_add_cancel_of_le (ht x),mul_one]

/-- Affine randomized postprocessing of a binary test. -/
theorem Law.testMass_affine (p : Law A) (hp : p.IsProbability)
    (test : A → ℝ≥0∞) (ht : ∀ x, test x ≤ 1)
    (t b : ℝ) (ht0 : 0 ≤ t) (hb0 : 0 ≤ b) :
    (p.testMass (fun x => ENNReal.ofReal t*test x+ENNReal.ofReal b)).toReal =
      t*(p.testMass test).toReal+b := by
  have he : p.testMass (fun x => ENNReal.ofReal t*test x+ENNReal.ofReal b) =
      ENNReal.ofReal t*p.testMass test+ENNReal.ofReal b := by
    unfold Law.testMass
    calc
      _ = ∑' x, (ENNReal.ofReal t*(p x*test x)+p x*ENNReal.ofReal b) := by
        apply tsum_congr
        intro x
        rw [mul_add]
        ac_rfl
      _ = _ := by rw [tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,hp,one_mul]
  have hf : p.testMass test ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (p.testMass_le_one hp test ht)
  rw [he,ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) hf) (by simp),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal ht0,ENNReal.toReal_ofReal hb0]

/-- Any point strictly inside the rectangle between a test's two
    error probabilities and the diagonal is itself a randomized test.
    This avoids a separate calculus proof of Bernoulli monotonicity. -/
theorem Law.testMass_corner (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (test : A → ℝ≥0∞) (ht : ∀ x, test x ≤ 1)
    (u v : ℝ) (huv : u < v)
    (hu : (p.testMass test).toReal ≤ u) (hv : v ≤ (q.testMass test).toReal) :
    ∃ w : A → ℝ≥0∞, (∀ x, w x ≤ 1) ∧
      (p.testMass w).toReal = u ∧ (q.testMass w).toReal = v := by
  let P := (p.testMass test).toReal
  let Q := (q.testMass test).toReal
  have hP : 0 ≤ P := ENNReal.toReal_nonneg
  have hQ : Q ≤ 1 := by
    simpa [Q] using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞)
      (q.testMass_le_one hq test ht)
  have hd : 0 < Q-P := by dsimp [P,Q] at *; linarith
  let t := (v-u)/(Q-P)
  let b := u-t*P
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr huv.le) hd.le
  have htu : t ≤ 1 := by
    apply (div_le_iff₀ hd).2
    dsimp [P,Q] at *
    linarith
  have htp : t*P ≤ P := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right htu hP
  have hb0 : 0 ≤ b := by dsimp [b,P] at *; linarith
  have hdiff : t*(Q-P) = v-u := by
    dsimp [t]
    exact div_mul_cancel₀ _ hd.ne'
  have hp' : t*P+b = u := by dsimp [b]; ring
  have hq' : t*Q+b = v := by dsimp [b]; nlinarith only [hdiff]
  have htotal : t+b ≤ 1 := by
    have hh : t*(1-Q) ≤ 1-Q := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right htu (sub_nonneg.mpr hQ)
    change v ≤ Q at hv
    nlinarith only [hh,hq',hv]
  let w : A → ℝ≥0∞ := fun x => ENNReal.ofReal t*test x+ENNReal.ofReal b
  refine ⟨w,?_,?_,?_⟩
  · intro x
    change ENNReal.ofReal t*test x+ENNReal.ofReal b ≤ 1
    calc
      _ ≤ ENNReal.ofReal t*1+ENNReal.ofReal b :=
        add_le_add (mul_le_mul' le_rfl (ht x)) le_rfl
      _ ≤ 1 := by
        rw [mul_one,← ENNReal.ofReal_add ht0 hb0,← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal htotal
  · exact (p.testMass_affine hp test ht t b ht0 hb0).trans hp'
  · exact (q.testMass_affine hq test ht t b ht0 hb0).trans hq'

/-- A certified excluded interior point bounds an entire testing
    rectangle, in either orientation of the Rényi certificate. -/
theorem renyiTest_excluded (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (a g u v : Rat) (ha : 1 < a) (huv : u < v)
    (forward : Bool)
    (h : (∑' x, (if forward then p else q) x^(a : ℝ)*
        (if forward then q else p) x^(1-(a : ℝ))) ≤
      ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(g : ℝ))))
    (hex : Numerics.bernoulliExceeds a g (if forward then u else v)
      (if forward then v else u) = true)
    (test : A → ℝ≥0∞) (ht : ∀ x, test x ≤ 1)
    (hu : (p.testMass test).toReal ≤ (u : ℝ)) :
    (q.testMass test).toReal < (v : ℝ) := by
  by_contra! hv
  obtain ⟨w,hw,hp',hq'⟩ := Law.testMass_corner p q hp hq test ht
    (u : ℝ) (v : ℝ) (by exact_mod_cast huv) hu hv
  have fin (r : Law A) (hr : r.IsProbability) (f : A → ℝ≥0∞) (hf : ∀ x,f x ≤ 1) :
      r.testMass f ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (r.testMass_le_one hr f hf)
  have hcompl (r : Law A) (hr : r.IsProbability) :
      (r.testMass (fun x => 1-w x)).toReal = 1-(r.testMass w).toReal := by
    have hh := congrArg ENNReal.toReal (r.testMass_compl hr w hw)
    rw [ENNReal.toReal_add (fin r hr w hw) (fin r hr _ (fun _ => tsub_le_self)),
      ENNReal.toReal_one] at hh
    linarith
  have hmoment (r s : Law A) (hr : r.IsProbability) (hs : s.IsProbability)
      (hm : (∑' x,r x^(a : ℝ)*s x^(1-(a : ℝ))) ≤
        ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(g : ℝ)))) :
      ((r.testMass w).toReal)^(a : ℝ)*((s.testMass w).toReal)^(1-(a : ℝ))+
      (1-(r.testMass w).toReal)^(a : ℝ)*(1-(s.testMass w).toReal)^(1-(a : ℝ)) ≤
        Real.exp (((a : ℝ)-1)*(g : ℝ)) := by
    have hh := (renyiMoment_test r s hr hs w hw (a : ℝ) (by exact_mod_cast ha)).trans hm
    -- Every summand is finite because the total is bounded.
    have h1 : (r.testMass w)^(a : ℝ)*(s.testMass w)^(1-(a : ℝ)) ≠ ∞ :=
      ne_top_of_le_ne_top (by simp) (le_self_add.trans hh)
    have h2 : (r.testMass (fun x => 1-w x))^(a : ℝ)*
        (s.testMass (fun x => 1-w x))^(1-(a : ℝ)) ≠ ∞ :=
      ne_top_of_le_ne_top (by simp) ((le_add_left le_rfl).trans hh)
    have hh' := ENNReal.toReal_mono (by simp) hh
    rw [ENNReal.toReal_add h1 h2,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ← ENNReal.toReal_rpow,← ENNReal.toReal_rpow,
      ← ENNReal.toReal_rpow,← ENNReal.toReal_rpow,
      hcompl r hr,hcompl s hs,ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hh'
    exact hh'
  cases forward
  · simp only [Bool.false_eq_true,ite_false] at h hex
    have hh := hmoment q p hq hp h
    rw [hq',hp'] at hh
    exact (not_lt_of_ge hh) (Numerics.bernoulliExceeds_sound a g v u hex)
  · simp only [ite_true] at h hex
    have hh := hmoment p q hp hq h
    rw [hp',hq'] at hh
    exact (not_lt_of_ge hh) (Numerics.bernoulliExceeds_sound a g u v hex)

/-- The good component's weighted test probability is bounded by
    the probability of the same test on the mixture. -/
theorem Law.testMass_mixture_lower (d : Rat) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (test : A → ℝ≥0∞) (ht : ∀ x, test x ≤ 1) :
    (1-(d : ℝ))*(p.testMass test).toReal ≤
      ((Law.mixture d p q).testMass test).toReal := by
  have he : (Law.mixture d p q).testMass test =
      (1-slack d)*p.testMass test+slack d*q.testMass test := by
    unfold Law.testMass Law.mixture
    simp only [add_mul,mul_assoc,tsum_add,ENNReal.tsum_mul_left]
  have hdf : slack d ≠ ∞ := by simp [slack]
  have hd' : 0 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1' : (d : ℝ) ≤ 1 := by exact_mod_cast hd1
  have hcf : 1-slack d ≠ ∞ := ne_top_of_le_ne_top (by simp) tsub_le_self
  have hpf : p.testMass test ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (p.testMass_le_one hp test ht)
  have hqf : q.testMass test ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (q.testMass_le_one hq test ht)
  rw [he,ENNReal.toReal_add (ENNReal.mul_ne_top hcf hpf) (ENNReal.mul_ne_top hdf hqf),
    ENNReal.toReal_mul,ENNReal.toReal_mul]
  have hc : (1-slack d).toReal = 1-(d : ℝ) := by
    have hs : slack d ≤ 1 := by
      rw [slack,← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hd1'
    rw [ENNReal.toReal_sub_of_le hs (by simp),ENNReal.toReal_one]
    simp only [slack,ENNReal.toReal_ofReal hd']
  rw [hc]
  exact le_add_of_nonneg_right (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- A bound for a good pair transfers to the original pair by scaling
    both testing budgets, without requiring a common mixture across orders. -/
theorem WithMixture.tradeoff_lower (d : Rat) (p q : Law A)
    (H : Law A → Law A → Prop) (h : WithMixture d p q H)
    (u v alpha : Rat) (hu : alpha ≤ (1-d)*u) (hd : d < 1)
    (core : ∀ pg qg, pg.IsProbability → qg.IsProbability → H pg qg →
      ∀ test : A → ℝ≥0∞, (∀ x,test x ≤ 1) →
        (pg.testMass test).toReal ≤ (u : ℝ) →
        (v : ℝ) ≤ (qg.testMass (fun x => 1-test x)).toReal)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (test : A → ℝ≥0∞) (ht : ∀ x,test x ≤ 1)
    (ha : (p.testMass test).toReal ≤ (alpha : ℝ)) :
    (((1-d)*v : Rat) : ℝ) ≤ (q.testMass (fun x => 1-test x)).toReal := by
  by_cases hz : d = 0
  · subst d
    have hh : H p q := by simpa using h.2.2
    have hau : alpha ≤ u := by simpa using hu
    simpa using core p q hp hq hh test ht (ha.trans (by exact_mod_cast hau))
  have ho : d ≠ 1 := ne_of_lt hd
  obtain ⟨pg,qg,pb,qb,hpg,hqg,hpb,hqb,hp',hq',hg⟩ :
      ∃ (pg qg pb qb : Law A),
        pg.IsProbability ∧ qg.IsProbability ∧ pb.IsProbability ∧ qb.IsProbability ∧
        p = Law.mixture d pg pb ∧ q = Law.mixture d qg qb ∧ H pg qg := by
    simpa [hz,ho] using h.2.2
  have hdp : 0 < 1-(d : ℝ) := sub_pos.mpr (by exact_mod_cast hd)
  have hpl := Law.testMass_mixture_lower d h.1 h.2.1 pg pb hpg hpb test ht
  rw [← hp'] at hpl
  have huu : (alpha : ℝ) ≤ (1-(d : ℝ))*(u : ℝ) := by
    have hh := (Rat.cast_le (K := ℝ)).2 hu
    push_cast at hh
    exact hh
  have hag : (pg.testMass test).toReal ≤ (u : ℝ) :=
    le_of_mul_le_mul_left ((hpl.trans ha).trans huu) hdp
  have hcore := core pg qg hpg hqg hg test ht hag
  have hql := Law.testMass_mixture_lower d h.1 h.2.1 qg qb hqg hqb
    (fun x => 1-test x) (fun _ => tsub_le_self)
  rw [← hq'] at hql
  push_cast
  exact (mul_le_mul_of_nonneg_left hcore hdp.le).trans hql

/-- Approximate search policy only. The returned point is never trusted
    without a strict rational-enclosure exclusion certificate. -/
def bernoulliSearch (a g u : Float) (forward : Bool) : Float := Id.run do
  if !(0 < u && u < 1 && 1 < a) then return 1
  let mut lo := u
  let mut hi := 1.0
  for _ in [:40] do
    let v := (lo+hi)/2
    let p := if forward then u else v
    let q := if forward then v else u
    let x := a*Float.log p+(1-a)*Float.log q-(a-1)*g
    let y := a*Float.log (1-p)+(1-a)*Float.log (1-q)-(a-1)*g
    if Float.exp x+Float.exp y > 1 then hi := v else lo := v
  -- Leave a small margin to avoid certifying a numerically ambiguous root.
  return min 1 (hi+1e-10)

def renyiTradeoffAt (d a g alpha : Rat) (forward : Bool) : Rat :=
  if 0 ≤ d ∧ d < 1 ∧ 0 ≤ alpha ∧ alpha < 1-d ∧ 1 < a then
    let u := max (1/1099511627776) (alpha/(1-d))
    let v := bernoulliSearch (Numerics.toFloat (Numerics.roundUp a))
      (Numerics.toFloat (Numerics.roundUp g))
      (Numerics.toFloat (Numerics.roundUp u)) forward
    match Model.toRat? (Numerics.ofFloat v) with
    | some w =>
      if u < w ∧ w < 1 ∧ Numerics.bernoulliExceeds a g
        (if forward then u else w) (if forward then w else u) then
        (1-d)*(1-w)
      else 0
    | none => 0
  else 0

/-- Reverse the ordered latent pair, without asserting that the forward
    and reverse certificates share witnesses. -/
theorem WithMixture.flip (d : Rat) (p q : Law A) (H : Law A → Law A → Prop)
    (h : WithMixture d q p H) : WithMixture d p q (fun u v => H v u) := by
  refine ⟨h.1,h.2.1,?_⟩
  by_cases hz : d = 0
  · simpa [hz] using h.2.2
  by_cases ho : d = 1
  · simp [ho]
  · obtain ⟨qg,pg,qb,pb,hqg,hpg,hqb,hpb,hq',hp',hg⟩ :
      ∃ (qg pg qb pb : Law A),
        qg.IsProbability ∧ pg.IsProbability ∧ qb.IsProbability ∧ pb.IsProbability ∧
        q = Law.mixture d qg qb ∧ p = Law.mixture d pg pb ∧ H qg pg := by
          simpa [hz,ho] using h.2.2
    simp only [hz,ho,ite_false]
    exact ⟨pg,qg,pb,qb,hpg,hqg,hpb,hqb,hp',hq',hg⟩

theorem renyiTradeoffAt_sound (d a g alpha : Rat) (forward : Bool)
    (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (h : WithMixture d p q (fun pg qg =>
      (∑' x,(if forward then pg else qg) x^(a : ℝ)*
        (if forward then qg else pg) x^(1-(a : ℝ))) ≤
          ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(g : ℝ)))))
    (test : A → ℝ≥0∞) (ht : ∀ x,test x ≤ 1)
    (hat : (p.testMass test).toReal ≤ (alpha : ℝ)) :
    (renyiTradeoffAt d a g alpha forward : ℝ) ≤
      (q.testMass (fun x => 1-test x)).toReal := by
  unfold renyiTradeoffAt
  split
  next hv =>
    obtain ⟨hd,hd1,ha0,ha1,ha⟩ := hv
    let u := max (1/1099511627776 : Rat) (alpha/(1-d))
    let v := bernoulliSearch (Numerics.toFloat (Numerics.roundUp a))
      (Numerics.toFloat (Numerics.roundUp g))
      (Numerics.toFloat (Numerics.roundUp u)) forward
    change ((show Rat from
      match Model.toRat? (Numerics.ofFloat v) with
      | some w => if u < w ∧ w < 1 ∧ Numerics.bernoulliExceeds a g
          (if forward then u else w) (if forward then w else u) then (1-d)*(1-w) else 0
      | none => 0) : ℝ) ≤ _
    cases hw : Model.toRat? (Numerics.ofFloat v) with
    | none =>
      simp only [Rat.cast_zero]
      exact ENNReal.toReal_nonneg
    | some w =>
      dsimp only
      by_cases hcert : u < w ∧ w < 1 ∧ Numerics.bernoulliExceeds a g
          (if forward then u else w) (if forward then w else u) = true
      · rw [ite_eq_left hcert]
        have hu : alpha ≤ (1-d)*u := by
          have hpos : 0 < 1-d := sub_pos.mpr hd1
          calc
            _ = (1-d)*(alpha/(1-d)) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hpos.le
        apply WithMixture.tradeoff_lower d p q _ h u (1-w) alpha hu hd1 _ hp hq test ht hat
        intro pg qg hpg hqg hmoment f hf huf
        have hqf := renyiTest_excluded pg qg hpg hqg a g u w ha hcert.1 forward
          hmoment hcert.2.2 f hf huf
        have hfin (w : A → ℝ≥0∞) (hw : ∀ x,w x ≤ 1) : qg.testMass w ≠ ∞ :=
          ne_top_of_le_ne_top (by simp) (qg.testMass_le_one hqg w hw)
        have hh := congrArg ENNReal.toReal (qg.testMass_compl hqg f hf)
        rw [ENNReal.toReal_add (hfin f hf) (hfin _ (fun _ => tsub_le_self)),ENNReal.toReal_one] at hh
        push_cast
        linarith
      · rw [ite_eq_right hcert]
        simp only [Rat.cast_zero]
        exact ENNReal.toReal_nonneg
  next =>
    simp only [Rat.cast_zero]
    exact ENNReal.toReal_nonneg

/-- Reuse the existing batched order search. Only the winning order
    needs the more expensive rational certificate. -/
def renyiTradeoffScore (d alpha : Rat) (forward : Bool) : Float → Float → Float :=
  let u := Numerics.toFloat (Numerics.roundUp (max (1/1099511627776) (alpha/(1-d))))
  fun a g => bernoulliSearch a g u forward

def RenyiRepresentation.tradeoffAtSamples (b : RenyiRepresentation)
    (samples : Array (RenyiSample b)) (alpha : Rat) (forward : Bool) : Rat :=
  match bestRenyiCandidate samples (renyiTradeoffScore b.delta alpha forward) with
  | none => 0
  | some c =>
    match Model.toRat? c.sample.orders[c.index.val], Model.toRat? c.sample.values[c.index.val] with
    | some a, some g => renyiTradeoffAt b.delta a g alpha forward
    | _, _ => 0

theorem RenyiRepresentation.tradeoffAtSamples_sound (b : RenyiRepresentation)
    (samples : Array (RenyiSample b)) (alpha : Rat) (forward : Bool)
    (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (h : b.Holds (if forward then p else q) (if forward then q else p))
    (test : A → ℝ≥0∞) (ht : ∀ x,test x ≤ 1)
    (hat : (p.testMass test).toReal ≤ (alpha : ℝ)) :
    (b.tradeoffAtSamples samples alpha forward : ℝ) ≤
      (q.testMass (fun x => 1-test x)).toReal := by
  unfold RenyiRepresentation.tradeoffAtSamples
  cases hc : bestRenyiCandidate samples (renyiTradeoffScore b.delta alpha forward) with
  | none =>
    simp only [Rat.cast_zero]
    exact ENNReal.toReal_nonneg
  | some c =>
    dsimp only
    cases ha : Model.toRat? c.sample.orders[c.index.val] with
    | none =>
      simp only [Rat.cast_zero]
      exact ENNReal.toReal_nonneg
    | some a =>
      cases hg : Model.toRat? c.sample.values[c.index.val] with
      | none =>
        simp only [Rat.cast_zero]
        exact ENNReal.toReal_nonneg
      | some g =>
        dsimp only
        by_cases ha1 : 1 < a
        · have hm : WithMixture b.delta (if forward then p else q) (if forward then q else p)
              (fun pg qg => (∑' x,pg x^(a : ℝ)*qg x^(1-(a : ℝ))) ≤
                ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(g : ℝ)))) := by
            apply WithMixture.imp b.delta _ _ _ _ h
            intro pg qg hgood
            exact (hgood.2 c.sample.orders c.sample.values c.sample.evaluated c.index a ha ha1).2.2
              (g : ℝ) (decode_epsilon _ _ hg).le
          apply renyiTradeoffAt_sound b.delta a g alpha forward p q hp hq _ test ht hat
          cases forward
          · simp only [Bool.false_eq_true,ite_false] at hm ⊢
            exact WithMixture.flip _ _ _ _ hm
          · exact hm
        · unfold renyiTradeoffAt
          rw [ite_eq_right (fun h => ha1 h.2.2.2.2)]
          simp only [Rat.cast_zero]
          exact ENNReal.toReal_nonneg

/-- Bound the type-II error of every randomized test with type-I error
    at most alpha. This is directional: P is the null law. -/
def TradeoffHolds (alpha : Rat) (b : Numerics.Binary64) (p q : Law A) : Prop :=
  Model.isNaN b = false ∧
  ∀ test : A → ℝ≥0∞, (∀ x, test x ≤ 1) →
    (p.testMass test).toReal ≤ (alpha : ℝ) →
    Model.toEReal b ≤ ((q.testMass (fun x => 1-test x)).toReal : EReal)

private theorem tradeoffLine_sound (p q : Law A) (hp : p.IsProbability)
    (hq : q.IsProbability) (a c d : Rat) (hc : 0 < c) (hd : 0 ≤ d)
    (forward : Bool)
    (h : ∀ event, (if forward then p else q).mass event ≤
      ENNReal.ofReal (c : ℝ)*(if forward then q else p).mass event+slack d)
    (test : A → ℝ≥0∞) (ht : ∀ x, test x ≤ 1)
    (ha : (p.testMass test).toReal ≤ (a : ℝ)) :
    ((if forward then (1-a-d)/c else 1-c*a-d : Rat) : ℝ) ≤
      (q.testMass (fun x => 1-test x)).toReal := by
  have ht' (x : A) : 1-test x ≤ 1 := tsub_le_self
  have fin (r : Law A) (hr : r.IsProbability) (t : A → ℝ≥0∞)
      (ht : ∀ x, t x ≤ 1) : r.testMass t ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (r.testMass_le_one hr t ht)
  have pc := p.testMass_compl hp test ht
  have qc := q.testMass_compl hq test ht
  have pfin := fin p hp test ht
  have qfin := fin q hq test ht
  have pcfin := fin p hp _ ht'
  have qcfin := fin q hq _ ht'
  have pc' := congrArg ENNReal.toReal pc
  have qc' := congrArg ENNReal.toReal qc
  rw [ENNReal.toReal_add pfin pcfin,ENNReal.toReal_one] at pc'
  rw [ENNReal.toReal_add qfin qcfin,ENNReal.toReal_one] at qc'
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  have hd' : 0 ≤ (d : ℝ) := by exact_mod_cast hd
  cases forward
  · simp only [Bool.false_eq_true,ite_false] at h ⊢
    have hh := Law.testMass_bound q p hp (ENNReal.ofReal (c : ℝ)) (slack d) (by simp) h test ht
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (by simp) pfin,by simp [slack]⟩) hh
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) pfin) (by simp [slack]),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal hc'.le] at hr
    simp only [slack,ENNReal.toReal_ofReal hd'] at hr
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left ha hc'.le]
  · simp only [ite_true] at h ⊢
    have hh := Law.testMass_bound p q hq (ENNReal.ofReal (c : ℝ)) (slack d) (by simp) h _ ht'
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (by simp) qcfin,by simp [slack]⟩) hh
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) qcfin) (by simp [slack]),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal hc'.le] at hr
    simp only [slack,ENNReal.toReal_ofReal hd'] at hr
    push_cast
    apply (div_le_iff₀ hc').mpr
    nlinarith

/-- One profile sample supplies a supporting line. All arithmetic is
    rational except for certified upper bounds on the two exponentials. -/
def tradeoffLine (forward : Bool) (e l : Numerics.Binary64) : Rat → Rat :=
  match Model.toRat? e,profileCoreUpper 1 l with
  | some eps,some ld =>
    if 0 ≤ eps ∧ eps ≤ 64 ∧ ld ≤ 0 then
      let c := Numerics.shiftedExpUpper eps
      let d := Numerics.shiftedExpUpper ld
      fun alpha => if forward then (1-alpha-d)/c else 1-c*alpha-d
    else fun _ => 0
  | _,_ => fun _ => 0

theorem tradeoffLine_bound (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (a eps : Rat) (forward : Bool) (e l : Numerics.Binary64)
    (he : Model.toRat? e = some eps)
    (h : LogDeltaHolds eps l (if forward then p else q) (if forward then q else p))
    (test : A → ℝ≥0∞) (ht : ∀ x, test x ≤ 1)
    (ha : (p.testMass test).toReal ≤ (a : ℝ)) :
    ((tradeoffLine forward e l a : Rat) : ℝ) ≤ (q.testMass (fun x => 1-test x)).toReal := by
  cases hl : profileCoreUpper 1 l with
  | none => simp [tradeoffLine,he,hl,ENNReal.toReal_nonneg]
  | some ld =>
    by_cases hv : 0 ≤ eps ∧ eps ≤ 64 ∧ ld ≤ 0
    · let c := Numerics.shiftedExpUpper eps
      let d := Numerics.shiftedExpUpper ld
      have hc : 0 < c := by exact_mod_cast (Real.exp_pos (eps : ℝ)).trans_le (Numerics.shiftedExpUpper_sound eps)
      have hd : 0 ≤ d := by exact_mod_cast (Real.exp_pos (ld : ℝ)).le.trans (Numerics.shiftedExpUpper_sound ld)
      have hb := h.2 (ld : ℝ) (profileCoreUpper_sound 1 l ld hl)
      have hh (event : A → Bool) := (hb event).trans (add_le_add
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (Numerics.shiftedExpUpper_sound eps)) le_rfl)
        (ENNReal.ofReal_le_ofReal (Numerics.shiftedExpUpper_sound ld)))
      simpa [tradeoffLine,he,hl,hv,c,d] using
        tradeoffLine_sound p q hp hq a c d hc hd forward hh test ht ha
    · simp [tradeoffLine,he,hl,hv,ENNReal.toReal_nonneg]

/-- This deliberately finite candidate set is an optimization policy, not
    part of the soundness argument. Include the exact pure-DP thresholds. -/
def tradeoffGrid (g : PrivacyGuarantee) : Array Numerics.Binary64 :=
  #[Numerics.ofFloat 0] ++
    (Array.range 25).map (fun i => Numerics.ofFloat (Float.exp2 (-18+Nat.toFloat i))) ++
    ([g.forward,g.reverse].filterMap fun d => do
      let b ← d.approxDP
      let e ← Model.toRat? b.epsilon
      if 0 ≤ e ∧ e ≤ 64 then some b.epsilon else none).toArray

def tradeoffLower (xs : Array Numerics.Binary64)
    (u v : Vector Numerics.Binary64 xs.size) : Rat → Rat :=
  let lines := (List.finRange xs.size).map fun i =>
    let f := tradeoffLine true xs[i.val] u[i.val]
    let r := tradeoffLine false xs[i.val] v[i.val]
    fun alpha => max (f alpha) (r alpha)
  fun alpha => (lines.map (· alpha)).foldr max 0

private theorem foldMax_le (xs : List Rat) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ x ∈ xs, (x : ℝ) ≤ r) : ((xs.foldr max 0 : Rat) : ℝ) ≤ r := by
  induction xs with
  | nil => simpa using hr
  | cons x xs ih =>
    simp only [List.foldr_cons,Rat.cast_max]
    exact max_le (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

def PrivacyGuarantee.profileTradeoffBatch (g : PrivacyGuarantee) : Curve := fun alphas => do
  let xs := tradeoffGrid g
  let u ← g.forward.logDeltaBatch xs
  let v ← g.reverse.logDeltaBatch xs
  if alphas.all (fun x => match Model.toRat? x with
      | some a => decide (0 ≤ a ∧ a ≤ 1)
      | none => false) then
    let lower := tradeoffLower xs u v
    return Vector.ofFn fun i => Model.ofRat FloatFormat.binary64
      (lower ((Model.toRat? alphas[i.val]).getD 0)) (mode := .down)
  else none

set_option maxHeartbeats 1000000 in
theorem PrivacyGuarantee.profileTradeoffBatch_sound (g : PrivacyGuarantee) (p q : Law A)
    (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (alphas : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 alphas.size)
    (hy : g.profileTradeoffBatch alphas = some ys) (i : Fin alphas.size) (alpha : Rat)
    (ha : Model.toRat? alphas[i.val] = some alpha) :
    TradeoffHolds alpha ys[i.val] p q := by
  unfold PrivacyGuarantee.profileTradeoffBatch at hy
  let xs := tradeoffGrid g
  change (do
    let u ← g.forward.logDeltaBatch xs
    let v ← g.reverse.logDeltaBatch xs
    if alphas.all (fun x => match Model.toRat? x with
      | some a => decide (0 ≤ a ∧ a ≤ 1)
      | none => false) then
      some (Vector.ofFn fun j => Model.ofRat FloatFormat.binary64
        (tradeoffLower xs u v ((Model.toRat? alphas[j.val]).getD 0)) (mode := .down))
    else none) = some ys at hy
  cases hu : g.forward.logDeltaBatch xs with
  | none => simp [hu] at hy
  | some u =>
    cases hv : g.reverse.logDeltaBatch xs with
    | none => simp [hu,hv] at hy
    | some v =>
      simp only [hu,hv] at hy
      split at hy
      next =>
        have hh := Option.some.inj hy
        subst ys
        simp only [Vector.getElem_ofFn,ha,Option.getD_some]
        refine ⟨Model.isNaN_ofRat_down_eq_false _ _ (by decide),?_⟩
        intro test ht hat
        apply (Model.toEReal_ofRat_down_le _ _ (by decide)).trans
        apply EReal.coe_le_coe_iff.mpr
        simp only [tradeoffLower,List.map_map,Function.comp_def]
        apply foldMax_le _ _ ENNReal.toReal_nonneg
        intro x hx
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
        have bound (forward : Bool) :
            ((tradeoffLine forward xs[j.val] (if forward then u[j.val] else v[j.val]) alpha : Rat) : ℝ) ≤
              (q.testMass (fun x => 1-test x)).toReal := by
          cases he : Model.toRat? xs[j.val] with
          | none => simp [tradeoffLine,he,ENNReal.toReal_nonneg]
          | some eps =>
            by_cases he0 : 0 ≤ eps
            · cases forward
              · exact tradeoffLine_bound p q hp hq alpha eps false _ _ he
                  (g.reverse.logDeltaBatch_sound q p hg.2 hq hp xs v hv j eps he he0) test ht hat
              · exact tradeoffLine_bound p q hp hq alpha eps true _ _ he
                  (g.forward.logDeltaBatch_sound p q hg.1 hp hq xs u hu j eps he he0) test ht hat
            · have hz (v : Numerics.Binary64) : tradeoffLine forward xs[j.val] v alpha = 0 := by
                cases hl : profileCoreUpper 1 v <;>
                  simp [tradeoffLine,he,hl,he0]
              rw [hz]
              simp
        rw [Rat.cast_max]
        exact max_le (bound true) (bound false)
      next => simp at hy


/-- Evaluate a direction's Rényi curve in batches and retain its sampled
    order certificates. A missing representation contributes zero. -/
def DirectionalGuarantee.renyiTradeoffBatch (g : DirectionalGuarantee)
    (alphas : Array Numerics.Binary64) (forward : Bool) : Vector Rat alphas.size :=
  match g.reportingRenyi with
  | none => Vector.ofFn fun _ => 0
  | some b =>
    let samples := searchRenyi b (alphas.map fun x =>
      renyiTradeoffScore b.delta ((Model.toRat? x).getD 0) forward)
    Vector.ofFn fun i =>
      b.tradeoffAtSamples samples ((Model.toRat? alphas[i.val]).getD 0) forward

theorem DirectionalGuarantee.renyiTradeoffBatch_sound (g : DirectionalGuarantee)
    (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (forward : Bool)
    (h : g.Holds (if forward then p else q) (if forward then q else p))
    (alphas : Array Numerics.Binary64) (i : Fin alphas.size) (alpha : Rat)
    (ha : Model.toRat? alphas[i.val] = some alpha)
    (test : A → ℝ≥0∞) (ht : ∀ x,test x ≤ 1)
    (hat : (p.testMass test).toReal ≤ (alpha : ℝ)) :
    ((g.renyiTradeoffBatch alphas forward)[i.val] : ℝ) ≤
      (q.testMass (fun x => 1-test x)).toReal := by
  unfold DirectionalGuarantee.renyiTradeoffBatch
  cases hb : g.reportingRenyi with
  | none => simp [ENNReal.toReal_nonneg]
  | some b =>
    simp only [Vector.getElem_ofFn,ha,Option.getD_some]
    have hh : b.Holds (if forward then p else q) (if forward then q else p) := by
      cases forward
      · exact g.reportingRenyi_sound q p h hq hp b hb
      · exact g.reportingRenyi_sound p q h hp hq b hb
    exact b.tradeoffAtSamples_sound _ alpha forward p q hp hq hh test ht hat

/-- Direct Rényi inversion and profile-derived testing lines are
    independent certificates: intersect them at the reporting boundary. -/
def PrivacyGuarantee.tradeoffBatch (g : PrivacyGuarantee) : Curve := fun alphas => do
  let ps ← g.profileTradeoffBatch alphas
  let u := g.forward.renyiTradeoffBatch alphas true
  let v := g.reverse.renyiTradeoffBatch alphas false
  return Vector.ofFn fun i =>
    let r := Model.ofRat FloatFormat.binary64 (max u[i.val] v[i.val]) (mode := .down)
    if Numerics.toFloat ps[i.val] < Numerics.toFloat r then r else ps[i.val]

theorem PrivacyGuarantee.tradeoffBatch_sound (g : PrivacyGuarantee) (p q : Law A)
    (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (alphas : Array Numerics.Binary64) (ys : Vector Numerics.Binary64 alphas.size)
    (hy : g.tradeoffBatch alphas = some ys) (i : Fin alphas.size) (alpha : Rat)
    (ha : Model.toRat? alphas[i.val] = some alpha) :
    TradeoffHolds alpha ys[i.val] p q := by
  unfold PrivacyGuarantee.tradeoffBatch at hy
  cases hs : g.profileTradeoffBatch alphas with
  | none => simp [hs] at hy
  | some ps =>
    simp only [hs] at hy
    have he := Option.some.inj hy
    subst ys
    simp only [Vector.getElem_ofFn]
    split
    · refine ⟨Model.isNaN_ofRat_down_eq_false _ _ (by decide),?_⟩
      intro test ht hat
      apply (Model.toEReal_ofRat_down_le _ _ (by decide)).trans
      apply EReal.coe_le_coe_iff.mpr
      rw [Rat.cast_max]
      exact max_le
        (g.forward.renyiTradeoffBatch_sound p q hp hq true hg.1 alphas i alpha ha test ht hat)
        (g.reverse.renyiTradeoffBatch_sound p q hp hq false hg.2 alphas i alpha ha test ht hat)
    · exact g.profileTradeoffBatch_sound p q hg hp hq alphas ps hs i alpha ha

/-- At zero concentrated privacy cost the moment bound is one. The
    existing tangent inequality then bounds the likelihood ratio by
    every constant greater than one, which implies event domination. -/
theorem ZCDP.zero_event_bound (p q : Law A) (hp : p.IsProbability)
    (hq : q.IsProbability) (h : ZCDP.Holds 0 p q) (event : A → Bool) :
    p.mass event ≤ q.mass event := by
  have hpf : p.mass event ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (p.mass_le_one_of_probability hp event)
  have hqf : q.mass event ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (q.mass_le_one_of_probability hq event)
  by_contra hle
  have hlt : (q.mass event).toReal < (p.mass event).toReal :=
    (ENNReal.toReal_lt_toReal hqf hpf).mpr (lt_of_not_ge hle)
  let c := 1+((p.mass event).toReal-(q.mass event).toReal)/2
  have hc : 1 < c := by dsimp [c]; linarith
  have hm : (∑' x, p x^(2 : ℝ)*q x^(1-(2 : ℝ))) ≤
      ENNReal.ofReal (Real.exp 0) := by
    simpa using h.2.2 2 (by norm_num)
  have hb := asoodehMoment_event_bound p q 2 c 0
    (by norm_num) hc hp hq h.2.1 hm event
  simp only [Real.exp_zero,sub_self,zero_div,ENNReal.ofReal_zero,add_zero] at hb
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hqf) hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith : 0 ≤ c)] at hreal
  have hq1 : (q.mass event).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞)
      (q.mass_le_one_of_probability hq event)
  have hdiff : 0 ≤ (p.mass event).toReal-(q.mass event).toReal := by linarith
  dsimp [c] at hreal
  nlinarith [mul_nonneg hdiff (sub_nonneg.mpr hq1)]

/-- Recognize the exact zero certificates of either native scalar measure. -/
def DirectionalGuarantee.zeroBound (g : DirectionalGuarantee) : Bool :=
  g.pureBound == some 0 || g.zCDPBound == some 0

theorem DirectionalGuarantee.zeroBound_sound (g : DirectionalGuarantee)
    (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (hg : g.Holds p q) (h : g.zeroBound = true) :
    ∀ event, p.mass event ≤ q.mass event := by
  have hz : g.pureBound = some 0 ∨ g.zCDPBound = some 0 := by
    simpa [DirectionalGuarantee.zeroBound] using h
  rcases hz with hz | hz
  · intro event
    simpa using (g.pureBound_sound p q hg 0 hz).2 event
  · exact ZCDP.zero_event_bound p q hp hq (g.zCDPBound_sound p q hg 0 hz)

end OpenDP
