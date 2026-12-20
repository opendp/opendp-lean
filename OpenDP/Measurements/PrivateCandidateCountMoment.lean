module

public import OpenDP.Measurements.PrivateCandidateMaximum
public import OpenDP.Measures

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

private theorem independentMaximum_push [LinearOrder S] (p q : Law A)
    (score : A → S) :
    (independentMaximumLaw p q score) =
      (Law.product p q).push (fun ab => latestMaximum score ab.1 ab.2) := by
  classical
  funext z
  unfold independentMaximumLaw Law.bind Law.push Law.product
  rw [tsum_prod']
  apply tsum_congr
  intro a
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro b
  split <;> simp

theorem independentMaximum_renyiMoment [LinearOrder S]
    (p q r s : Law A) (score : A → S)
    (hp : p.IsProbability) (hq : q.IsProbability) (hr : r.IsProbability) (hs : s.IsProbability)
    (a : ℝ) (ha : 1 < a) :
    (∑' z, (independentMaximumLaw p r score) z^a *
      (independentMaximumLaw q s score) z^(1-a)) ≤
      (∑' z, p z^a*q z^(1-a))*(∑' z,r z^a*s z^(1-a)) := by
  rw [independentMaximum_push,independentMaximum_push]
  apply (renyiMoment_push _ _ (Law.product_probability _ _ hp hr)
    (Law.product_probability _ _ hq hs) _ a ha).trans
  rw [renyiMoment_product _ _ _ _ a
    (fun z => ⟨Law.point_ne_top p hp z,
      Law.point_ne_top q hq z⟩)
    (fun z => ⟨Law.point_ne_top r hr z,
      Law.point_ne_top s hs z⟩)]

theorem maximumAtCount_renyiMoment [LinearOrder S] (p q : Law A) (score : A → S)
    (hp : p.IsProbability) (hq : q.IsProbability) (a : ℝ) (ha : 1 < a)
    (F : ℝ≥0∞) (hF : (∑' z,p z^a*q z^(1-a)) ≤ F) (n : Nat) :
    (∑' z, (maximumAtCountLaw p score n) z^a *
      (maximumAtCountLaw q score n) z^(1-a)) ≤ F^n := by
  classical
  cases n with
  | zero =>
    simp only [maximumAtCountLaw]
    rw [tsum_eq_single none]
    · simp [Law.dirac]
    · intro z hz
      simp [Law.dirac,hz,ENNReal.zero_rpow_of_pos (show 0 < a by linarith)]
  | succ n =>
    have hpos (k : Nat) :
        (∑' z, (positiveMaximumLaw p score k) z^a *
          (positiveMaximumLaw q score k) z^(1-a)) ≤ F^(k+1) := by
      induction k with
      | zero => simpa [positiveMaximumLaw] using hF
      | succ k ih =>
        rw [positiveMaximumLaw,positiveMaximumLaw,pow_succ _ (k+1)]
        apply (independentMaximum_renyiMoment _ _ _ _ _
          (positiveMaximumLaw_probability p score hp k)
          (positiveMaximumLaw_probability q score hq k) hp hq a ha).trans
        exact mul_le_mul' ih hF
    simp only [maximumAtCountLaw]
    exact (renyiMoment_push _ _
      (positiveMaximumLaw_probability p score hp n)
      (positiveMaximumLaw_probability q score hq n) some a ha).trans (hpos n)

private noncomputable def countJoint [LinearOrder S] (count : Sampler Nat) (p : Law A)
    (score : A → S) : Law (Nat × Option A) :=
  fun z => count.law z.1*(maximumAtCountLaw p score z.1) z.2

private theorem countJoint_probability [LinearOrder S] (count : Sampler Nat)
    (p : Law A) (score : A → S) (hc : count.Normalized) (hp : p.IsProbability) :
    (countJoint count p score).IsProbability := by
  unfold Law.IsProbability countJoint
  rw [tsum_prod']
  simp only [ENNReal.tsum_mul_left]
  have h (n : Nat) : (∑' z, maximumAtCountLaw p score n z) = 1 :=
    maximumAtCountLaw_probability p score hp n
  simp only [h,mul_one]
  exact hc

private theorem randomMaximum_push [LinearOrder S] (count : Sampler Nat)
    (p : Law A) (score : A → S) :
    (randomMaximumLaw count.law p score) = (countJoint count p score).push Prod.snd := by
  classical
  funext z
  rw [randomMaximumLaw,Law.bind]
  unfold Law.push countJoint
  rw [tsum_prod']
  apply tsum_congr
  intro n
  rw [tsum_eq_single z]
  · simp
  · intro b hb
    simp [hb]

/-- Revealing the independent count and then postprocessing the fixed-count
    releases bounds the Rényi moment by the probability generating function.
    This also handles the zero-count outcome without special assumptions. -/
theorem randomMaximum_renyiCountMoment [LinearOrder S] (count : Sampler Nat)
    (p q : Law A) (score : A → S) (hc : count.Normalized)
    (hp : p.IsProbability) (hq : q.IsProbability) (a : ℝ) (ha : 1 < a)
    (F : ℝ≥0∞) (hF : (∑' z,p z^a*q z^(1-a)) ≤ F) :
    (∑' z,(randomMaximumLaw count.law p score) z^a *
      (randomMaximumLaw count.law q score) z^(1-a)) ≤ ∑' n,count.law n*F^n := by
  rw [randomMaximum_push,randomMaximum_push]
  apply (renyiMoment_push _ _ (countJoint_probability count p score hc hp)
    (countJoint_probability count q score hc hq) Prod.snd a ha).trans
  unfold countJoint
  rw [tsum_prod']
  apply tsum_le_tsum
  intro n
  by_cases hn : count.law n = 0
  · simp [hn,ENNReal.zero_rpow_of_pos (show 0 < a by linarith)]
  · have hf : count.law n ≠ ∞ := ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ _)
    calc
      _ = ∑' z,count.law n*((maximumAtCountLaw p score n) z^a *
          (maximumAtCountLaw q score n) z^(1-a)) := by
        apply tsum_congr
        intro z
        rw [ENNReal.mul_rpow_of_ne_top hf (Law.point_ne_top _ (maximumAtCountLaw_probability p score hp n) z),
          ENNReal.mul_rpow_of_ne_top hf (Law.point_ne_top _ (maximumAtCountLaw_probability q score hq n) z)]
        calc
          _ = (count.law n^a*count.law n^(1-a)) *
              ((maximumAtCountLaw p score n) z^a *
                (maximumAtCountLaw q score n) z^(1-a)) := by ac_rfl
          _ = _ := by
            rw [← ENNReal.rpow_add _ _ hn hf,show a+(1-a) = 1 by ring,ENNReal.rpow_one]
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl (maximumAtCount_renyiMoment p q score hp hq a ha F hF n)

end OpenDP
