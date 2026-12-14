module

public import OpenDP.Measurements.PrivateCandidatePure
public import OpenDP.Measurements.PrivateCandidateMoment
public import OpenDP.Measurements.PrivateCandidateShiftedRatio
public import OpenDP.Measurements.PrivateCandidateNegativeBinomial

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

/-- Rényi accounting for a positive random count with negative-binomial
    derivative. The reverse moment controls both endpoints of the tie
    interval, while the forward moment controls the original candidate. -/
theorem randomMaximum_renyi [LinearOrder S] (count : Sampler Nat) (p q : Sampler A)
    (score : A → S) (hp : p.Normalized) (hq : q.Normalized)
    (r s m : ℝ) (hr : 0 ≤ r ∧ r < 1) (hs : 0 ≤ s) (hm : 0 ≤ m)
    (a b : ℝ) (ha : 1 < a) (hb : 1 < b) (F R : ℝ≥0∞) (hRf : R ≠ ∞)
    (hz : count.law 0 = 0)
    (hF : (∑' z,p.law z^a*q.law z^(1-a)) ≤ F)
    (hR : (∑' z,q.law z^b*p.law z^(1-b)) ≤ R)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasSum (fun n : Nat => (n+1 : ℝ)*(count.law (n+1)).toReal*t^n)
        (m*((1-r)/(1-r*t))^s)) :
    (∑' z,(randomMaximum count p score).law z^a*
      (randomMaximum count q score).law z^(1-a)) ≤
      ENNReal.ofReal m *
        (ENNReal.ofReal (1-r))⁻¹^(s*(a-1)/b)*R^(s*(a-1)/b)*F := by
  let gamma := ENNReal.ofReal (1-r)
  let k := gamma⁻¹^(1/b)*R^(1/b)
  let c := ENNReal.ofReal (k.toReal^s)
  have hg : gamma ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hr.2))
  have hk1 : gamma⁻¹^(1/b) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.inv_ne_top.mpr hg)
  have hk2 : R^(1/b) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hRf
  have hk : k ≠ ∞ := ENNReal.mul_ne_top hk1 hk2
  let l (v : Sampler A) (z : A) := Law.mass v.law (fun x => decide (score x < score z))
  let u (v : Sampler A) (z : A) := Law.mass v.law (fun x => decide (score x ≤ score z))
  have hlu (v : Sampler A) (z : A) : l v z ≤ u v z ∧ u v z ≤ 1 := by
    constructor
    · unfold l u Law.mass
      apply tsum_le_tsum
      intro x
      by_cases hx : score x < score z
      · simp [hx,hx.le]
      · simp [hx]
    · exact candidateMass_le_one v _
  have hcap (v : Sampler A) (z : A) :
      randomMaximumWeight count (l v z) (u v z) ≤ ENNReal.ofReal m :=
    candidateWeight_cap count r s m _ _ hr hs hm (hlu v z).1 (hlu v z).2 hderiv
  have hfinite (z : A) : randomMaximumWeight count (l q z) (u q z) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hcap q z)
  have htail (e : A → Bool) :
      1-r*(Law.mass q.law e).toReal ≤ k.toReal*(1-r*(Law.mass p.law e).toReal) := by
    have h := shiftedEventRatio_real p.law q.law hp hq (fun x => !e x) r hr R hRf b hb hR
    rw [candidateMass_complement q hq e,candidateMass_complement p hp e] at h
    change 1-r+r*(1-(Law.mass q.law e).toReal) ≤
      k.toReal*(1-r+r*(1-(Law.mass p.law e).toReal)) at h
    nlinarith only [h]
  have hratio (z : A) :
      randomMaximumWeight count (l p z) (u p z) ≤
        c*randomMaximumWeight count (l q z) (u q z) :=
    candidateWeight_dom count r s m k.toReal _ _ _ _ hr hs hm ENNReal.toReal_nonneg
      (hlu p z) (hlu q z) (htail _) (htail _) hderiv
  have h := randomMaximum_moment_le count p q score a ha (ENNReal.ofReal m) c
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hz (hcap p) hfinite hratio
  have hc : c = k^s := by
    dsimp [c]
    rw [ENNReal.toReal_rpow,ENNReal.ofReal_toReal
      (ENNReal.rpow_ne_top_of_nonneg hs hk)]
  calc
    _ ≤ ENNReal.ofReal m*c^(a-1)*F := h.trans (mul_le_mul' le_rfl hF)
    _ = _ := by
      rw [hc,← ENNReal.rpow_mul]
      change ENNReal.ofReal m*(gamma⁻¹^(1/b)*R^(1/b))^(s*(a-1))*F = _
      rw [ENNReal.mul_rpow_of_ne_top hk1 hk2,← ENNReal.rpow_mul,← ENNReal.rpow_mul,
        show (1/b)*(s*(a-1)) = s*(a-1)/b by ring]
      ac_rfl

end OpenDP
