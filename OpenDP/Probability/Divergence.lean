module

public import OpenDP.Probability.Mixture
public import Mathlib.Analysis.MeanInequalities
public meta import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public meta import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

open scoped ENNReal

set_option warningAsError true

namespace OpenDP

theorem renyiMoment_product (p q : Law A) (r s : Law B) (a : ℝ)
    (hp : ∀ x, p x ≠ ∞ ∧ q x ≠ ∞) (hr : ∀ x, r x ≠ ∞ ∧ s x ≠ ∞) :
    (∑' ab, (p.product r) ab^a*(q.product s) ab^(1-a)) =
      (∑' x, p x^a*q x^(1-a))*(∑' x, r x^a*s x^(1-a)) := by
  calc
    _ = ∑' ab : A × B, (p ab.1^a*q ab.1^(1-a))*(r ab.2^a*s ab.2^(1-a)) := by
      apply tsum_congr
      intro ab
      change (p ab.1*r ab.2)^a*(q ab.1*s ab.2)^(1-a) = _
      rw [ENNReal.mul_rpow_of_ne_top (hp ab.1).1 (hr ab.2).1,
        ENNReal.mul_rpow_of_ne_top (hp ab.1).2 (hr ab.2).2]
      ac_rfl
    _ = _ := by rw [tsum_prod']; simp only [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]

/-- Hölder on a fiber of a deterministic map. Extended nonnegative reals
    handle singular likelihood ratios without dividing by zero. -/
theorem renyiMoment_coarsen (p q : Law A) (a : ℝ) (ha : 1 < a)
    (hq : (∑' x,q x) ≠ ∞) :
    (∑' x,p x)^a*(∑' x,q x)^(1-a) ≤ ∑' x,p x^a*q x^(1-a) := by
  let Q := ∑' x,q x
  let M := ∑' x,p x^a*q x^(1-a)
  change (∑' x,p x)^a*Q^(1-a) ≤ M
  by_cases hm : M = ∞
  · rw [hm]
    exact le_top
  have ha0 : 0 < a := by linarith
  have ha1 : 1-a < 0 := by linarith
  have habs (x : A) (hx : q x = 0) : p x = 0 := by
    by_contra hp
    have hn : p x^a ≠ 0 := by
      intro hz
      rcases ENNReal.rpow_eq_zero_iff.mp hz with h | h
      · exact hp h.1
      · linarith [h.2]
    have hh : p x^a*q x^(1-a) = ∞ := by
      rw [hx,ENNReal.zero_rpow_of_neg ha1]
      simp [hn]
    exact hm (top_unique (hh ▸ (le_tsum (fun x => p x^a*q x^(1-a)) x)))
  by_cases hz : Q = 0
  · have hzero (x : A) : p x = 0 :=
      habs x (tsum_eq_zero_iff.mp hz x)
    simp [hzero,ENNReal.zero_rpow_of_pos ha0]
  let b : ℝ := a/(a-1)
  have hab : a.HolderConjugate b := .conjExponent ha
  let u (x : A) := (p x^a*q x^(1-a))^(1/a)
  let v (x : A) := q x^(1/b)
  have hpoint (x : A) : p x = u x*v x := by
    by_cases hqz : q x = 0
    · have hpz := habs x hqz
      simp [u,v,hqz,hpz,ha0]
    · have hqf : q x ≠ ∞ := ne_top_of_le_ne_top hq (le_tsum q x)
      have hpf : p x^a ≠ ∞ := by
        intro hp
        have hqpow : q x^(1-a) ≠ 0 := by
          intro he
          rcases ENNReal.rpow_eq_zero_iff.mp he with h | h
          · linarith [h.2]
          · exact hqf h.1
        have hh : p x^a*q x^(1-a) = ∞ := by rw [hp]; simp [hqpow]
        exact hm (top_unique (hh ▸ (le_tsum (fun x => p x^a*q x^(1-a)) x)))
      dsimp [u,v]
      rw [ENNReal.mul_rpow_of_ne_top hpf (ENNReal.rpow_ne_top_of_ne_zero hqz hqf),
        ← ENNReal.rpow_mul,← ENNReal.rpow_mul,
        show a*(1/a) = 1 by field_simp,
        ENNReal.rpow_one,mul_assoc,← ENNReal.rpow_add _ _ hqz hqf,
        show (1-a)*(1/a)+1/b = 0 by dsimp [b]; field_simp; ring,
        ENNReal.rpow_zero,mul_one]
  have hu (x : A) : u x^a = p x^a*q x^(1-a) := by
    dsimp [u]
    rw [← ENNReal.rpow_mul,one_div_mul_cancel (ne_of_gt ha0),ENNReal.rpow_one]
  have hv (x : A) : v x^b = q x := by
    dsimp [v]
    rw [← ENNReal.rpow_mul,one_div_mul_cancel hab.symm.ne_zero,ENNReal.rpow_one]
  have hsum : (∑' x,p x) ≤ M^(1/a)*Q^(1/b) := by
    rw [tsum_eq_iSup_sum]
    apply iSup_le
    intro t
    calc
      _ = ∑ x ∈ t,u x*v x := Finset.sum_congr rfl (fun x _ => hpoint x)
      _ ≤ (∑ x ∈ t,u x^a)^(1/a)*(∑ x ∈ t,v x^b)^(1/b) :=
        ENNReal.inner_le_Lp_mul_Lq t u v hab
      _ ≤ _ := by
        simp only [hu,hv]
        exact mul_le_mul' (ENNReal.rpow_le_rpow (sum_le_tsum t) (by positivity))
          (ENNReal.rpow_le_rpow (sum_le_tsum t) (by positivity : 0 ≤ 1/b))
  have hh := ENNReal.rpow_le_rpow hsum ha0.le
  rw [ENNReal.mul_rpow_of_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hm)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hq),
    ← ENNReal.rpow_mul,← ENNReal.rpow_mul,
    one_div_mul_cancel (ne_of_gt ha0),ENNReal.rpow_one,
    show (1/b)*a = a-1 by dsimp [b]; field_simp] at hh
  calc
    _ ≤ (M*Q^(a-1))*Q^(1-a) := mul_le_mul' hh le_rfl
    _ = M := by
      rw [mul_assoc,← ENNReal.rpow_add _ _ hz hq,show a-1+(1-a)=0 by ring,
        ENNReal.rpow_zero,mul_one]

theorem renyiMoment_push_subprobability (p q : Law A) (hq : (∑' x,q x) ≤ 1)
    (f : A → B) (a : ℝ) (ha : 1 < a) :
    (∑' b, p.push f b^a*q.push f b^(1-a)) ≤ ∑' x,p x^a*q x^(1-a) := by
  classical
  have hfiber (b : B) :
      p.push f b^a*q.push f b^(1-a) ≤
        ∑' x, if f x = b then p x^a*q x^(1-a) else 0 := by
    let u : Law A := fun x => if f x = b then p x else 0
    let v : Law A := fun x => if f x = b then q x else 0
    have hv : (∑' x,v x) ≠ ∞ :=
      ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ∞)
        ((tsum_le_tsum (fun x => by dsimp [v]; split <;> simp)).trans hq)
    have he (x : A) : u x^a*v x^(1-a) =
        if f x = b then p x^a*q x^(1-a) else 0 := by
      by_cases h : f x = b <;> simp [u,v,h,show 0 < a by linarith]
    change (∑' x,u x)^a*(∑' x,v x)^(1-a) ≤ _
    simpa only [he] using renyiMoment_coarsen u v a ha hv
  calc
    _ ≤ ∑' b, ∑' x, if f x = b then p x^a*q x^(1-a) else 0 := tsum_le_tsum hfiber
    _ = _ := by
      rw [tsum_comm]
      apply tsum_congr
      intro x
      rw [tsum_eq_single (f x)]
      · simp
      · intro b hb
        simp [Ne.symm hb]

theorem renyiMoment_push (p q : Law A) (_hp : p.IsProbability) (hq : q.IsProbability)
    (f : A → B) (a : ℝ) (ha : 1 < a) :
    (∑' b, p.push f b^a*q.push f b^(1-a)) ≤ ∑' x,p x^a*q x^(1-a) :=
  renyiMoment_push_subprobability p q hq.le f a ha

/-- The total positive part of the signed likelihood-ratio difference is
    bounded by the approximate-DP slack, by choosing its positive support. -/
theorem hockeyStick_le (p q : Law A) (hq : q.IsProbability)
    (c k : ℝ≥0∞) (hc : c ≠ ∞)
    (h : ∀ event, p.mass event ≤ c*q.mass event+k) :
    (∑' x, (p x-c*q x)) ≤ k := by
  classical
  let event : A → Bool := fun x => decide (c*q x < p x)
  have hmass : p.mass event = (∑' x, (p x-c*q x))+c*q.mass event := by
    unfold Law.mass
    rw [← ENNReal.tsum_mul_left,← tsum_add]
    apply tsum_congr
    intro x
    by_cases hx : c*q x < p x
    · simp only [event,decide_eq_true hx,ite_true]
      exact (tsub_add_cancel_of_le hx.le).symm
    · simp [event,hx,tsub_eq_zero_of_le (le_of_not_gt hx)]
  have hqfin : q.mass event ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (q.mass_le_one_of_probability hq event)
  have hh := h event
  rw [hmass,add_comm (c*q.mass event) k] at hh
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top hc hqfin)).mp hh

theorem Law.HockeyStickLE.scaled (p q : Law A) (u v : Law B)
    (h : Law.HockeyStickLE p q u v) (a b : ℝ≥0∞) (ha : a ≠ ∞) (hb : b ≠ ∞) :
    (∑' x, (a*p x-b*q x)) ≤ ∑' y, (a*u y-b*v y) := by
  by_cases hzero : a = 0
  · simp [hzero]
  have hc : b/a ≠ ∞ := ENNReal.div_ne_top hb hzero
  have hfactor : a*(b/a) = b := by
    rw [div_eq_mul_inv,← mul_assoc,mul_comm a b,mul_assoc,
      ENNReal.mul_inv_cancel hzero ha,mul_one]
  have hpoint (x y : ℝ≥0∞) :
      a*x-b*y = a*(x-(b/a)*y) := by
    rw [ENNReal.mul_sub (fun _ _ => ha),← mul_assoc,hfactor]
  simp only [hpoint,ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl (h _ hc)

/-- Hockey-stick domination is preserved by independent products. The
    proof uses conditional likelihood-ratio thresholds and is independent
    of how the dominating pair was obtained or discretized. -/
theorem Law.HockeyStickLE.product (p q : Law A) (u v : Law B)
    (r s : Law C) (w z : Law D)
    (h₁ : Law.HockeyStickLE p q u v) (h₂ : Law.HockeyStickLE r s w z)
    (hu : u.IsProbability) (hv : v.IsProbability)
    (hr : r.IsProbability) (hs : s.IsProbability) :
    Law.HockeyStickLE (p.product r) (q.product s) (u.product w) (v.product z) := by
  intro c hc
  have finite (a : Law C) (ha : a.IsProbability) (x : C) : a x ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) ((le_tsum a x).trans_eq ha)
  have finite' (a : Law B) (ha : a.IsProbability) (x : B) : a x ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) ((le_tsum a x).trans_eq ha)
  have hstep₁ (y : C) :
      (∑' x : A,(p x*r y-c*(q x*s y))) ≤
        ∑' x : B,(u x*r y-c*(v x*s y)) := by
    have h := Law.HockeyStickLE.scaled p q u v h₁ (r y) (c*s y)
      (finite r hr y) (ENNReal.mul_ne_top hc (finite s hs y))
    simpa only [mul_comm (r y),mul_assoc,mul_comm (s y)] using h
  have hstep₂ (x : B) :
      (∑' y : C,(u x*r y-c*(v x*s y))) ≤
        ∑' y : D,(u x*w y-c*(v x*z y)) := by
    have h := Law.HockeyStickLE.scaled r s w z h₂ (u x) (c*v x)
      (finite' u hu x) (ENNReal.mul_ne_top hc (finite' v hv x))
    simpa only [mul_assoc] using h
  simp only [Law.product]
  calc
    _ = ∑' y : C,∑' x : A,(p x*r y-c*(q x*s y)) := by
      rw [tsum_prod',tsum_comm]
    _ ≤ ∑' y : C,∑' x : B,(u x*r y-c*(v x*s y)) :=
      tsum_le_tsum hstep₁
    _ = ∑' x : B,∑' y : C,(u x*r y-c*(v x*s y)) := by rw [tsum_comm]
    _ ≤ ∑' x : B,∑' y : D,(u x*w y-c*(v x*z y)) :=
      tsum_le_tsum hstep₂
    _ = _ := by rw [tsum_prod']

/-- The clipped sublaw retains at least the complementary slack mass. -/
private theorem clipped_mass (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (c k : ℝ≥0∞) (hc : c ≠ ∞)
    (h : ∀ event, p.mass event ≤ c*q.mass event+k) :
    1-k ≤ ∑' x, min (p x) (c*q x) := by
  let u : Law A := fun x => min (p x) (c*q x)
  have hu : (∑' x,u x) ≤ 1 :=
    (tsum_le_tsum (fun x => min_le_left (p x) (c*q x))).trans hp.le
  have he := sum_dominated_residual p u
    (ne_top_of_le_ne_top (by simp) hu) (fun x => min_le_left _ _)
  have hsub (x : A) : p x-u x = p x-c*q x := by
    dsimp [u]
    rcases le_total (p x) (c*q x) with h | h
    · rw [min_eq_left h,tsub_self,tsub_eq_zero_of_le h]
    · rw [min_eq_right h]
  simp only [hsub] at he
  rw [show (∑' x,p x) = 1 from hp] at he
  have hb := hockeyStick_le p q hq c k hc h
  rw [he] at hb
  apply tsub_le_iff_right.mpr
  exact (tsub_le_iff_right.mp hb).trans_eq (add_comm _ _)

/-- The product of the two clipped sublaws retains the product of their
    complementary slack masses. Only its residual mass is exceptional. -/
theorem hockeyStick_product (p q : Law A) (r s : Law B)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hr : r.IsProbability) (hs : s.IsProbability)
    (c d : ℝ≥0∞) (k l : Rat) (hc : c ≠ ∞) (hd : d ≠ ∞)
    (hk : 0 ≤ k) (hk1 : k ≤ 1) (hl : 0 ≤ l) (hl1 : l ≤ 1)
    (h1 : ∀ event, p.mass event ≤ c*q.mass event+slack k)
    (h2 : ∀ event, r.mass event ≤ d*s.mass event+slack l) (event : A × B → Bool) :
    (p.product r).mass event ≤ (c*d)*(q.product s).mass event+slack (productSlack k l) := by
  let u : Law A := fun x => min (p x) (c*q x)
  let v : Law B := fun y => min (r y) (d*s y)
  let g := u.product v
  let w := p.product r
  have hw := Law.product_probability p r hp hr
  have hdom (z : A × B) : g z ≤ w z :=
    mul_le_mul' (min_le_left _ _) (min_le_left _ _)
  have hbound (z : A × B) : g z ≤ (c*d)*(q.product s) z := by
    change u z.1*v z.2 ≤ _
    calc
      _ ≤ (c*q z.1)*(d*s z.2) := mul_le_mul' (min_le_right _ _) (min_le_right _ _)
      _ = _ := by unfold Law.product; ac_rfl
  have hmass : 1-slack (productSlack k l) ≤ ∑' z,g z := by
    rw [productSlack_weight k l hk hk1 hl hl1]
    unfold g Law.product
    rw [tsum_prod']
    simp only [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
    exact mul_le_mul' (clipped_mass p q hp hq c (slack k) hc h1)
      (clipped_mass r s hr hs d (slack l) hd h2)
  have hfinite : (∑' z,g z) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) ((tsum_le_tsum hdom).trans hw.le)
  have hsl : slack (productSlack k l) ≤ 1 := by
    unfold slack
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast (productSlack_bounds k l hk hk1 hl hl1).2)
  have hres : (∑' z, (w z-g z)) ≤ slack (productSlack k l) := by
    rw [sum_dominated_residual w g hfinite hdom,hw]
    apply tsub_le_iff_right.mpr
    calc
      1 = (1-slack (productSlack k l))+slack (productSlack k l) :=
        (tsub_add_cancel_of_le hsl).symm
      _ = slack (productSlack k l)+(1-slack (productSlack k l)) := add_comm _ _
      _ ≤ _ := add_le_add_right hmass _
  calc
    _ ≤ ∑' z : A × B, ((c*d)*(if event z then (q.product s) z else 0)+(w z-g z)) := by
      unfold Law.mass
      apply tsum_le_tsum
      intro z
      cases hz : event z
      · simp [hz]
      · simp only [hz,ite_true]
        calc
          w z = g z+(w z-g z) := by rw [add_comm,tsub_add_cancel_of_le (hdom z)]
          _ ≤ _ := add_le_add (hbound z) le_rfl
    _ = (c*d)*(q.product s).mass event+(∑' z, (w z-g z)) := by
      rw [tsum_add,ENNReal.tsum_mul_left] ; rfl
    _ ≤ _ := add_le_add le_rfl hres

/-- A uniform conditional hockey-stick bound composes with an initial
    bound. The discarded mass is at most k + (1-k)l, including when
    the second mechanism depends on the first release. -/
theorem hockeyStick_bind (p q : Law A) (f g : A → Law B)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hf : ∀ a, (f a).IsProbability)
    (c d k l : ℝ≥0∞) (hc : c ≠ ∞) (hk : k ≤ 1) (hl : l ≤ 1)
    (h1 : ∀ event, p.mass event ≤ c*q.mass event+k)
    (h2 : ∀ a event, (f a).mass event ≤ d*(g a).mass event+l)
    (event : B → Bool) :
    (p.bind f).mass event ≤ (c*d)*(q.bind g).mass event+(k+(1-k)*l) := by
  let u (a : A) := min (p a) (c*q a)
  let excess (a : A) := p a-c*q a
  have splitMin (a : A) : p a = u a+excess a := by
    unfold u excess
    rcases le_total (p a) (c*q a) with h | h
    · rw [min_eq_left h,tsub_eq_zero_of_le h,add_zero]
    · rw [min_eq_right h,add_comm,tsub_add_cancel_of_le h]
  have hsum : (∑' a, excess a)+(∑' a, u a) = 1 := by
    rw [← tsum_add,← hp]
    apply tsum_congr
    intro a
    rw [add_comm,← splitMin a]
  have hk' : k+(1-k) = 1 := by rw [add_comm,tsub_add_cancel_of_le hk]
  have hl' : (1-l)+l = 1 := tsub_add_cancel_of_le hl
  have hres : (∑' a, excess a)+(∑' a, u a)*l ≤ k+(1-k)*l := by
    calc
      _ = (∑' a, excess a)*(1-l)+((∑' a, excess a)+(∑' a, u a))*l := by
        rw [add_mul,← add_assoc,← mul_add,hl',mul_one]
      _ ≤ k*(1-l)+l := by
        rw [hsum,one_mul]
        exact add_le_add (mul_le_mul' (hockeyStick_le p q hq c k hc h1) le_rfl) le_rfl
      _ = k+(1-k)*l := by
        calc
          _ = k*(1-l)+(k+(1-k))*l := by rw [hk',one_mul]
          _ = _ := by rw [add_mul,← add_assoc,← mul_add,hl',mul_one]
  rw [Law.bind_mass,Law.bind_mass]
  calc
    _ ≤ ∑' a, ((c*d)*(q a*(g a).mass event)+(excess a+u a*l)) := by
      apply tsum_le_tsum
      intro a
      calc
        _ = u a*(f a).mass event+excess a*(f a).mass event := by
          rw [← add_mul,← splitMin a]
        _ ≤ u a*(d*(g a).mass event+l)+excess a*1 :=
          add_le_add (mul_le_mul' le_rfl (h2 a event))
            (mul_le_mul' le_rfl ((f a).mass_le_one_of_probability (hf a) event))
        _ ≤ (c*q a)*(d*(g a).mass event)+u a*l+excess a := by
          rw [mul_add,mul_one]
          exact add_le_add (add_le_add (mul_le_mul' (min_le_right _ _) le_rfl) le_rfl) le_rfl
        _ = _ := by ac_rfl
    _ = _ + ((∑' a, excess a)+(∑' a, u a)*l) := by
      rw [tsum_add,ENNReal.tsum_mul_left,tsum_add,ENNReal.tsum_mul_right]
    _ ≤ _ := add_le_add le_rfl hres

/-- Adaptive continuations may depend on the first answer, but each
    conditional pair must be dominated by the same fixed second pair.
    The resulting law is dominated by the independent product of the
    two bounding pairs, even when the first answer is not released. -/
theorem Law.HockeyStickLE.bind (p q : Law A) (u v : Law C)
    (f g : A → Law B) (w z : Law D)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hw : w.IsProbability) (hz : z.IsProbability)
    (h₁ : Law.HockeyStickLE p q u v)
    (h₂ : ∀ a, Law.HockeyStickLE (f a) (g a) w z) :
    Law.HockeyStickLE (p.bind f) (q.bind g) (u.product w) (v.product z) := by
  intro c hc
  have hpoint (b : B) :
      (p.bind f b-c*q.bind g b) ≤ ∑' a,(p a*f a b-c*(q a*g a b)) := by
    apply tsub_le_iff_right.mpr
    unfold Law.bind
    rw [← ENNReal.tsum_mul_left,← tsum_add]
    apply tsum_le_tsum
    intro a
    dsimp only
    rcases le_total (p a*f a b) (c*(q a*g a b)) with h | h
    · rw [tsub_eq_zero_of_le h,zero_add]
      exact h
    · rw [tsub_add_cancel_of_le h]
  have hstep₁ (a : A) :
      (∑' b : B,(p a*f a b-c*(q a*g a b))) ≤
        ∑' d : D,(p a*w d-c*(q a*z d)) := by
    have h := Law.HockeyStickLE.scaled (f a) (g a) w z (h₂ a)
      (p a) (c*q a) (p.point_ne_top hp a) (ENNReal.mul_ne_top hc (q.point_ne_top hq a))
    simpa only [mul_assoc] using h
  have hstep₂ (d : D) :
      (∑' a : A,(p a*w d-c*(q a*z d))) ≤
        ∑' e : C,(u e*w d-c*(v e*z d)) := by
    have h := Law.HockeyStickLE.scaled p q u v h₁ (w d) (c*z d)
      (w.point_ne_top hw d) (ENNReal.mul_ne_top hc (z.point_ne_top hz d))
    simpa only [mul_comm (w d),mul_assoc,mul_comm (z d)] using h
  calc
    _ ≤ ∑' b : B,∑' a : A,(p a*f a b-c*(q a*g a b)) :=
      tsum_le_tsum hpoint
    _ = ∑' a : A,∑' b : B,(p a*f a b-c*(q a*g a b)) := by rw [tsum_comm]
    _ ≤ ∑' a : A,∑' d : D,(p a*w d-c*(q a*z d)) :=
      tsum_le_tsum hstep₁
    _ = ∑' d : D,∑' a : A,(p a*w d-c*(q a*z d)) := by rw [tsum_comm]
    _ ≤ ∑' d : D,∑' e : C,(u e*w d-c*(v e*z d)) :=
      tsum_le_tsum hstep₂
    _ = _ := by simp only [Law.product]; rw [tsum_prod',tsum_comm]

end OpenDP
