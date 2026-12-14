module

public import OpenDP.Measurements.PrivateCandidateRatio

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

/-- A public coin accepts unconditionally with probability gamma and
    otherwise accepts on the event e. The reverse moment bounds the
    ratio of these strictly positive acceptance probabilities. -/
theorem shiftedEventRatio_le (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (e : A → Bool) (gamma r R : ℝ≥0∞)
    (hg : gamma ≠ 0) (hs : gamma+r = 1) (b : ℝ) (hb : 1 < b)
    (hR : (∑' a,q a^b*p a^(1-b)) ≤ R) :
    (gamma+r*q.mass e)/(gamma+r*p.mass e) ≤ gamma⁻¹^(1/b)*R^(1/b) := by
  have hmass (v : Law A) (hv : v.IsProbability) : v.mass e ≤ 1 := by
    change (∑' a,v a) = 1 at hv
    rw [← hv]
    unfold Law.mass
    apply tsum_le_tsum
    intro a
    change (if e a then v a else 0) ≤ v a
    split <;> simp
  have hl (v : Law A) : gamma ≤ gamma+r*v.mass e := le_self_add
  have hu (v : Law A) (hv : v.IsProbability) : gamma+r*v.mass e ≤ 1 := by
    calc
      _ ≤ gamma+r*1 := add_le_add_right (mul_le_mul' le_rfl (hmass v hv)) gamma
      _ = 1 := by rw [mul_one,hs]
  have hn (v : Law A) : gamma+r*v.mass e ≠ 0 :=
    ne_of_gt ((bot_lt_iff_ne_bot.mpr hg).trans_le (hl v))
  have hf (v : Law A) (hv : v.IsProbability) : gamma+r*v.mass e ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (hu v hv)
  apply acceptanceRatio_le _ _ gamma R (hn p) (hf p hp) (hn q) (hf q hq) (hl p) b hb
  apply le_trans _ hR
  simpa only [mul_zero,zero_mul,add_zero] using
    renyiMoment_mixedEvents q p hq hp e e gamma r 0 (by simp [hs]) b hb

/-- Real-valued form for the denominator of the negative-binomial
    derivative. Only the public finite Rényi witness is converted. -/
theorem shiftedEventRatio_real (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (e : A → Bool) (r : ℝ) (hr : 0 ≤ r ∧ r < 1) (R : ℝ≥0∞) (hRf : R ≠ ∞)
    (b : ℝ) (hb : 1 < b) (hR : (∑' a,q a^b*p a^(1-b)) ≤ R) :
    1-r+r*(q.mass e).toReal ≤
      ((ENNReal.ofReal (1-r))⁻¹^(1/b)*R^(1/b)).toReal *
        (1-r+r*(p.mass e).toReal) := by
  let gamma := ENNReal.ofReal (1-r)
  let k := gamma⁻¹^(1/b)*R^(1/b)
  have hgp : 0 < 1-r := sub_pos.mpr hr.2
  have hg : gamma ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hgp)
  have hs : gamma+ENNReal.ofReal r = 1 := by
    dsimp [gamma]
    rw [← ENNReal.ofReal_add hgp.le hr.1,sub_add_cancel,ENNReal.ofReal_one]
  have hk : k ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.inv_ne_top.mpr hg))
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hRf)
  have hm (v : Law A) (hv : v.IsProbability) : v.mass e ≠ ∞ := by
    apply ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ∞)
    change (∑' a,v a) = 1 at hv
    rw [← hv]
    unfold Law.mass
    apply tsum_le_tsum
    intro a
    change (if e a then v a else 0) ≤ v a
    split <;> simp
  have hreal (v : Law A) (hv : v.IsProbability) :
      (gamma+ENNReal.ofReal r*v.mass e).toReal = 1-r+r*(v.mass e).toReal := by
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hm v hv)),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal hgp.le,ENNReal.toReal_ofReal hr.1]
  have h := ENNReal.toReal_mono hk
    (shiftedEventRatio_le p q hp hq e gamma (ENNReal.ofReal r) R hg hs b hb hR)
  rw [ENNReal.toReal_div,hreal q hq,hreal p hp] at h
  exact (div_le_iff₀ (add_pos_of_pos_of_nonneg hgp (mul_nonneg hr.1 ENNReal.toReal_nonneg))).mp h

end OpenDP
