module

public import OpenDP.Measurements.PrivateCandidateWeight
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

theorem candidateMass_le_one (p : Sampler A) (e : A → Bool) :
    Law.mass p.law e ≤ 1 := by
  apply le_trans _ p.subprobability
  unfold Law.mass
  apply tsum_le_tsum
  intro a
  change (if e a then p.law a else 0) ≤ p.law a
  split <;> simp

theorem candidateMass_complement (p : Sampler A) (hp : p.Normalized) (e : A → Bool) :
    (Law.mass p.law (fun a => !e a)).toReal = 1-(Law.mass p.law e).toReal := by
  have h : Law.mass p.law e + Law.mass p.law (fun a => !e a) = 1 := by
    unfold Law.mass
    rw [← tsum_add]
    change (∑' a, p.law a) = 1 at hp
    rw [← hp]
    apply tsum_congr
    intro a
    cases he : e a <;> simp [he]
  have hf (f : A → Bool) : Law.mass p.law f ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (candidateMass_le_one p f)
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (hf e) (hf _),ENNReal.toReal_one] at hr
  linarith

theorem candidateMass_real_dom (p q : Sampler A) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ a, p.law a ≤ ENNReal.ofReal c*q.law a) (e : A → Bool) :
    (Law.mass p.law e).toReal ≤ c*(Law.mass q.law e).toReal := by
  have hm := Law.mass_le_mul p.law q.law _ h e
  have hf : ENNReal.ofReal c*Law.mass q.law e ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top (by simp) (candidateMass_le_one q e))
  have hr := ENNReal.toReal_mono hf hm
  simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] using hr

/-- A normalized discrete law supplies both score CDFs and their
    complements. The reverse privacy direction controls the complements. -/
theorem candidateMass_tail_dom (p q : Sampler A) (hp : p.Normalized) (hq : q.Normalized)
    (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ a, q.law a ≤ ENNReal.ofReal c*p.law a) (e : A → Bool) :
    1-(Law.mass q.law e).toReal ≤ c*(1-(Law.mass p.law e).toReal) := by
  have hm := candidateMass_real_dom q p c hc h (fun a => !e a)
  rw [candidateMass_complement q hq e,candidateMass_complement p hp e] at hm
  exact hm

/-- The negative-binomial PGF derivative ratio is controlled by the
    reverse-direction probability ratio of the complementary event.
    Here r is the geometric continuation probability, and s=1+eta. -/
theorem candidateDerivative_dom (r s m c x y : ℝ)
    (hr : 0 ≤ r ∧ r < 1) (hs : 0 ≤ s) (hm : 0 ≤ m) (hc : 0 ≤ c)
    (hx : x ≤ 1) (hy : y ≤ 1)
    (hden : 1-r*y ≤ c*(1-r*x)) :
    m*((1-r)/(1-r*x))^s ≤ c^s*(m*((1-r)/(1-r*y))^s) := by
  have hxp : 0 < 1-r*x := sub_pos.mpr ((mul_le_of_le_one_right hr.1 hx).trans_lt hr.2)
  have hyp : 0 < 1-r*y := sub_pos.mpr ((mul_le_of_le_one_right hr.1 hy).trans_lt hr.2)
  have hfrac : (1-r)/(1-r*x) ≤ c*((1-r)/(1-r*y)) := by
    rw [show c*((1-r)/(1-r*y)) = c*(1-r)/(1-r*y) by ring]
    apply (div_le_div_iff₀ hxp hyp).2
    nlinarith only [mul_le_mul_of_nonneg_left hden (sub_nonneg.mpr hr.2.le)]
  have hpow := Real.rpow_le_rpow (div_nonneg (sub_nonneg.mpr hr.2.le) hxp.le) hfrac hs
  rw [Real.mul_rpow hc
    (div_nonneg (sub_nonneg.mpr hr.2.le) hyp.le)] at hpow
  calc
    _ ≤ m*(c^s*((1-r)/(1-r*y))^s) := mul_le_mul_of_nonneg_left hpow hm
    _ = _ := by ring

/-- Integrate the pointwise derivative inequality along the two
    interpolated CDFs. The same parameter is used on both sides, so
    the discrete tie intervals need not have equal lengths. -/
theorem candidateWeightIntegral_dom (r s m c lp up lq uq : ℝ)
    (hr : 0 ≤ r ∧ r < 1) (hs : 0 ≤ s) (hm : 0 ≤ m) (hc : 0 ≤ c)
    (hp : 0 ≤ lp ∧ lp ≤ up ∧ up ≤ 1) (hq : 0 ≤ lq ∧ lq ≤ uq ∧ uq ≤ 1)
    (hl : 1-r*lq ≤ c*(1-r*lp)) (hu : 1-r*uq ≤ c*(1-r*up)) :
    (∫ t : ℝ in (0 : ℝ)..1, m*((1-r)/(1-r*(lp+(up-lp)*t)))^s) ≤
      c^s*(∫ t : ℝ in (0 : ℝ)..1, m*((1-r)/(1-r*(lq+(uq-lq)*t)))^s) := by
  let f (l u t : ℝ) := m*((1-r)/(1-r*(l+(u-l)*t)))^s
  have hinterval (l u : ℝ) (h : 0 ≤ l ∧ l ≤ u ∧ u ≤ 1)
      (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      0 ≤ l+(u-l)*t ∧ l+(u-l)*t ≤ 1 := by
    refine ⟨add_nonneg h.1 (mul_nonneg (sub_nonneg.mpr h.2.1) ht.1),?_⟩
    calc
      l+(u-l)*t ≤ l+(u-l)*1 :=
        add_le_add_right (mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr h.2.1)) l
      _ = u := by ring
      _ ≤ 1 := h.2.2
  have hcont (l u : ℝ) (h : 0 ≤ l ∧ l ≤ u ∧ u ≤ 1) :
      ContinuousOn (f l u) (Set.Icc (0 : ℝ) 1) := by
    have hd : Continuous (fun t : ℝ => 1-r*(l+(u-l)*t)) := by fun_prop
    have hne (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        1-r*(l+(u-l)*t) ≠ 0 :=
      ne_of_gt (sub_pos.mpr ((mul_le_of_le_one_right hr.1 (hinterval l u h t ht).2).trans_lt hr.2))
    exact continuousOn_const.mul ((continuousOn_const.div hd.continuousOn hne).rpow_const
      (fun _ _ => Or.inr hs))
  have hfi : IntervalIntegrable (f lp up) MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (hcont lp up hp)
  have hgi : IntervalIntegrable (f lq uq) MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (hcont lq uq hq)
  change (∫ t in (0 : ℝ)..1, f lp up t) ≤ c^s*(∫ t in (0 : ℝ)..1, f lq uq t)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num) hfi (hgi.const_mul _)
  intro t ht
  have ht0 := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr ht.2)
  have ht1 := mul_le_mul_of_nonneg_right hu ht.1
  apply candidateDerivative_dom r s m c _ _ hr hs hm hc
    (hinterval lp up hp t ht).2 (hinterval lq uq hq t ht).2
  nlinarith only [ht0,ht1]


/-- The analytic derivative comparison lifts directly to the discrete
    maximum weights. Both pure and Rényi accounting use this lemma. -/
theorem candidateWeight_dom (count : Sampler Nat) (r s m c : ℝ)
    (lp up lq uq : ℝ≥0∞)
    (hr : 0 ≤ r ∧ r < 1) (hs : 0 ≤ s) (hm : 0 ≤ m) (hc : 0 ≤ c)
    (hp : lp ≤ up ∧ up ≤ 1) (hq : lq ≤ uq ∧ uq ≤ 1)
    (hl : 1-r*lq.toReal ≤ c*(1-r*lp.toReal))
    (hu : 1-r*uq.toReal ≤ c*(1-r*up.toReal))
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasSum (fun n : Nat => (n+1 : ℝ)*(count.law (n+1)).toReal*t^n)
        (m*((1-r)/(1-r*t))^s)) :
    randomMaximumWeight count lp up ≤
      ENNReal.ofReal (c^s)*randomMaximumWeight count lq uq := by
  have realBounds (l u : ℝ≥0∞) (h : l ≤ u ∧ u ≤ 1) :
      0 ≤ l.toReal ∧ l.toReal ≤ u.toReal ∧ u.toReal ≤ 1 :=
    ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono
      (ne_top_of_le_ne_top (by simp) h.2) h.1,
      by simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) h.2⟩
  obtain ⟨hpf,hpi⟩ := randomMaximumWeight_integral count lp up hp.1 hp.2
    (fun t => m*((1-r)/(1-r*t))^s) hderiv
  obtain ⟨hqf,hqi⟩ := randomMaximumWeight_integral count lq uq hq.1 hq.2
    (fun t => m*((1-r)/(1-r*t))^s) hderiv
  have hw := candidateWeightIntegral_dom r s m c lp.toReal up.toReal lq.toReal uq.toReal
    hr hs hm hc (realBounds lp up hp) (realBounds lq uq hq) hl hu
  rw [← hpi,← hqi] at hw
  have hw' := ENNReal.ofReal_le_ofReal hw
  rw [ENNReal.ofReal_toReal hpf,ENNReal.ofReal_mul (Real.rpow_nonneg hc _),
    ENNReal.ofReal_toReal hqf] at hw'
  exact hw'

/-- The expected count bounds every maximum weight. This follows by
    comparing the derivative to its value at one. -/
theorem candidateWeight_cap (count : Sampler Nat) (r s m : ℝ) (l u : ℝ≥0∞)
    (hr : 0 ≤ r ∧ r < 1) (hs : 0 ≤ s) (hm : 0 ≤ m)
    (hl : l ≤ u) (hu : u ≤ 1)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasSum (fun n : Nat => (n+1 : ℝ)*(count.law (n+1)).toReal*t^n)
        (m*((1-r)/(1-r*t))^s)) :
    randomMaximumWeight count l u ≤ ENNReal.ofReal m := by
  have hle (x : ℝ≥0∞) (hx : x ≤ 1) : 1-r*(1 : ℝ≥0∞).toReal ≤
      1*(1-r*x.toReal) := by
    have hx' : x.toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hx
    simp only [ENNReal.toReal_one,mul_one,one_mul]
    linarith [mul_le_mul_of_nonneg_left hx' hr.1]
  have h := candidateWeight_dom count r s m 1 l u 1 1 hr hs hm (by norm_num)
    ⟨hl,hu⟩ ⟨le_rfl,le_rfl⟩ (hle l (hl.trans hu)) (hle u hu) hderiv
  obtain ⟨hf,hi⟩ := randomMaximumWeight_integral count 1 1 le_rfl le_rfl
    (fun t => m*((1-r)/(1-r*t))^s) hderiv
  have hval : (randomMaximumWeight count 1 1).toReal = m := by
    rw [hi]
    simp [ne_of_gt (sub_pos.mpr hr.2)]
  have hval' : randomMaximumWeight count 1 1 = ENNReal.ofReal m := by
    rw [← hval,ENNReal.ofReal_toReal hf]
  simpa [hval'] using h

/-- Directional privacy of a random maximum with negative-binomial
    derivative shape. Forward and reverse bounds need not coincide.
    The count-zero output has the same mass on both datasets. -/
theorem randomMaximum_pure [LinearOrder S] (count : Sampler Nat) (p q : Sampler A)
    (score : A → S) (hp : p.Normalized) (hq : q.Normalized)
    (r s m cf cr : ℝ)
    (hr : 0 ≤ r ∧ r < 1) (hs : 0 ≤ s) (hm : 0 ≤ m)
    (hf : 1 ≤ cf) (hb : 1 ≤ cr)
    (hforward : ∀ a, p.law a ≤ ENNReal.ofReal cf*q.law a)
    (hreverse : ∀ a, q.law a ≤ ENNReal.ofReal cr*p.law a)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasSum (fun n : Nat => (n+1 : ℝ)*(count.law (n+1)).toReal*t^n)
        (m*((1-r)/(1-r*t))^s)) :
    ∀ z, (randomMaximum count p score).law z ≤
      ENNReal.ofReal (cf*cr^s)*(randomMaximum count q score).law z := by
  have hc : 0 ≤ cf := by linarith
  have hd : 0 ≤ cr := by linarith
  have hk : 1 ≤ cr^s := by
    simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hb hs
  intro z
  cases z with
  | none =>
    rw [randomMaximum_none,randomMaximum_none]
    have h1 : 1 ≤ cf*cr^s := by nlinarith [mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hk)]
    have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (cf*cr^s) := by
      exact_mod_cast (ENNReal.ofReal_le_ofReal h1)
    simpa using mul_le_mul' h2 (le_refl (count.law 0))
  | some z =>
    let el : A → Bool := fun a => decide (score a < score z)
    let eu : A → Bool := fun a => decide (score a ≤ score z)
    let l (v : Sampler A) := Law.mass v.law el
    let u (v : Sampler A) := Law.mass v.law eu
    have hlu (v : Sampler A) : l v ≤ u v := by
      unfold l u Law.mass
      apply tsum_le_tsum
      intro a
      by_cases ha : score a < score z
      · simp [el,eu,ha,ha.le]
      · simp [el,ha]
    have hu (v : Sampler A) : u v ≤ 1 := candidateMass_le_one v eu
    have hw' := candidateWeight_dom count r s m cr (l p) (u p) (l q) (u q)
      hr hs hm hd ⟨hlu p,hu p⟩ ⟨hlu q,hu q⟩
      (by
        have h := mul_le_mul_of_nonneg_left
          (candidateMass_tail_dom p q hp hq cr hd hreverse el) hr.1
        have h' := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hr.2.le)
        change 1-r*(l q).toReal ≤ cr*(1-r*(l p).toReal)
        change r*(1-(l q).toReal) ≤ r*(cr*(1-(l p).toReal)) at h
        nlinarith only [h,h'])
      (by
        have h := mul_le_mul_of_nonneg_left
          (candidateMass_tail_dom p q hp hq cr hd hreverse eu) hr.1
        have h' := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hr.2.le)
        change 1-r*(u q).toReal ≤ cr*(1-r*(u p).toReal)
        change r*(1-(u q).toReal) ≤ r*(cr*(1-(u p).toReal)) at h
        nlinarith only [h,h']) hderiv
    rw [randomMaximum_some,randomMaximum_some]
    change p.law z * randomMaximumWeight count (l p) (u p) ≤
      ENNReal.ofReal (cf*cr^s)*(q.law z*randomMaximumWeight count (l q) (u q))
    rw [ENNReal.ofReal_mul hc]
    calc
      _ ≤ (ENNReal.ofReal cf*q.law z) *
          (ENNReal.ofReal (cr^s)*randomMaximumWeight count (l q) (u q)) :=
        mul_le_mul' (hforward z) hw'
      _ = _ := by ac_rfl

end OpenDP
