module

public import OpenDP.Measures

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

/-- A fractional event is a public randomized acceptance rule. Its
    accepted mass obeys the same directional moment bound as an event.
    No additional sampling is needed when used only for accounting. -/
theorem renyiMoment_weighted (p q : Law A) (w : A → ℝ≥0∞)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hw : ∀ x, w x ≤ 1) (b : ℝ) (hb : 1 < b) :
    (∑' x,w x*p x)^b*(∑' x,w x*q x)^(1-b) ≤
      ∑' x,p x^b*q x^(1-b) := by
  have hf (x : A) : w x ≠ ∞ := ne_top_of_le_ne_top (by simp) (hw x)
  have hpf (x : A) : p x ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) ((le_tsum p x).trans hp.le)
  have hqf (x : A) : q x ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) ((le_tsum q x).trans hq.le)
  have hsum : (∑' x,w x*q x) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ∞)
      ((tsum_le_tsum (fun x => by simpa using mul_le_mul' (hw x) (le_refl (q x)))).trans hq.le)
  apply (renyiMoment_coarsen (fun x => w x*p x) (fun x => w x*q x) b hb hsum).trans
  apply tsum_le_tsum
  intro x
  change (w x*p x)^b*(w x*q x)^(1-b) ≤ p x^b*q x^(1-b)
  by_cases hz : w x = 0
  · simp [hz,ENNReal.zero_rpow_of_pos (show 0 < b by linarith)]
  · rw [ENNReal.mul_rpow_of_ne_top (hf x) (hpf x),
      ENNReal.mul_rpow_of_ne_top (hf x) (hqf x),
      show w x^b*p x^b*(w x^(1-b)*q x^(1-b)) =
        (w x^b*w x^(1-b))*(p x^b*q x^(1-b)) by ac_rfl,
      ← ENNReal.rpow_add _ _ hz (hf x),show b+(1-b) = 1 by ring,
      ENNReal.rpow_one]
    simpa using mul_le_mul' (hw x) (le_refl (p x^b*q x^(1-b)))

/-- Positive accepted masses with a common public lower bound admit a
    ratio bound from a reverse Rényi moment. This is the term shared
    by conditional and negative-binomial selection accounting. -/
theorem acceptanceRatio_le (P Q gamma R : ℝ≥0∞)
    (hp : P ≠ 0) (hpf : P ≠ ∞) (hq : Q ≠ 0) (hqf : Q ≠ ∞)
    (hg : gamma ≤ P) (b : ℝ) (hb : 1 < b)
    (h : Q^b*P^(1-b) ≤ R) :
    Q/P ≤ gamma⁻¹^(1/b)*R^(1/b) := by
  have hb0 : 0 < b := by linarith
  have ht : 0 ≤ 1/b := by positivity
  calc
    Q/P = P⁻¹^(1/b)*(Q^b*P^(1-b))^(1/b) := by
      rw [ENNReal.mul_rpow_of_ne_top
        (ENNReal.rpow_ne_top_of_ne_zero hq hqf)
        (ENNReal.rpow_ne_top_of_ne_zero hp hpf),
        ← ENNReal.rpow_mul,← ENNReal.rpow_mul,
        show b*(1/b) = 1 by field_simp,ENNReal.rpow_one,
        ENNReal.inv_rpow,← ENNReal.rpow_neg]
      rw [mul_left_comm (P^(-(1/b))) Q,
        ← ENNReal.rpow_add _ _ hp hpf,
        show -(1/b)+(1-b)*(1/b) = -1 by
          field_simp
          ring]
      rw [ENNReal.rpow_neg,ENNReal.rpow_one,div_eq_mul_inv]
    _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.mpr hg) ht)
      (ENNReal.rpow_le_rpow h ht)


/-- Public acceptance with three disjoint branches: unconditional
    acceptance, a strict-score event, and an inclusive-score event.
    The coefficients are subprobabilities of the public branches. -/
theorem renyiMoment_mixedEvents (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (e f : A → Bool) (c0 c1 c2 : ℝ≥0∞) (hc : c0+c1+c2 ≤ 1)
    (b : ℝ) (hb : 1 < b) :
    (c0+c1*p.mass e+c2*p.mass f)^b*
      (c0+c1*q.mass e+c2*q.mass f)^(1-b) ≤
      ∑' a,p a^b*q a^(1-b) := by
  let w (a : A) := c0+(if e a then c1 else 0)+(if f a then c2 else 0)
  have hw (a : A) : w a ≤ 1 := by
    dsimp [w]
    have he : (if e a then c1 else 0) ≤ c1 := by split <;> simp
    have hf : (if f a then c2 else 0) ≤ c2 := by split <;> simp
    exact (add_le_add (add_le_add le_rfl he) hf).trans hc
  have hmass (v : Law A) (hv : v.IsProbability) :
      (∑' a,w a*v a) = c0+c1*v.mass e+c2*v.mass f := by
    have he (a : A) :
        (if e a then c1 else 0)*v a = c1*(if e a then v a else 0) := by
      split <;> simp
    have hf (a : A) :
        (if f a then c2 else 0)*v a = c2*(if f a then v a else 0) := by
      split <;> simp
    simp only [w,add_mul,he,hf,tsum_add,ENNReal.tsum_mul_left]
    change (∑' a,v a) = 1 at hv
    rw [hv,mul_one,Law.mass,Law.mass]
  simpa only [hmass p hp,hmass q hq] using renyiMoment_weighted p q w hp hq hw b hb

end OpenDP
