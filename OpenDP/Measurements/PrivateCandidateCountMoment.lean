module

public import OpenDP.Measurements.PrivateCandidateMaximum
public import OpenDP.Measures

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

private theorem independentMaximum_push [LinearOrder S] (p q : Sampler A)
    (score : A → S) :
    (independentMaximum p q score).law =
      (Law.product p.law q.law).push (fun ab => latestMaximum score ab.1 ab.2) := by
  classical
  funext z
  rw [independentMaximum,Sampler.law_bind]
  unfold Law.push Law.product
  rw [tsum_prod']
  apply tsum_congr
  intro a
  rw [Sampler.map,Sampler.law_bind,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro b
  by_cases h : latestMaximum score a b = z
  · simp [Sampler.law_pure,h]
  · simp [Sampler.law_pure,h,Ne.symm h]

theorem independentMaximum_renyiMoment [LinearOrder S]
    (p q r s : Sampler A) (score : A → S)
    (hp : p.Normalized) (hq : q.Normalized) (hr : r.Normalized) (hs : s.Normalized)
    (a : ℝ) (ha : 1 < a) :
    (∑' z, (independentMaximum p r score).law z^a *
      (independentMaximum q s score).law z^(1-a)) ≤
      (∑' z, p.law z^a*q.law z^(1-a))*(∑' z,r.law z^a*s.law z^(1-a)) := by
  rw [independentMaximum_push,independentMaximum_push]
  apply (renyiMoment_push _ _ (Law.product_probability _ _ hp hr)
    (Law.product_probability _ _ hq hs) _ a ha).trans
  rw [renyiMoment_product _ _ _ _ a
    (fun z => ⟨ne_top_of_le_ne_top (by simp) (Sampler.law_le_one p z),
      ne_top_of_le_ne_top (by simp) (Sampler.law_le_one q z)⟩)
    (fun z => ⟨ne_top_of_le_ne_top (by simp) (Sampler.law_le_one r z),
      ne_top_of_le_ne_top (by simp) (Sampler.law_le_one s z)⟩)]

theorem maximumAtCount_renyiMoment [LinearOrder S] (p q : Sampler A) (score : A → S)
    (hp : p.Normalized) (hq : q.Normalized) (a : ℝ) (ha : 1 < a)
    (F : ℝ≥0∞) (hF : (∑' z,p.law z^a*q.law z^(1-a)) ≤ F) (n : Nat) :
    (∑' z, (maximumAtCount p score n).law z^a *
      (maximumAtCount q score n).law z^(1-a)) ≤ F^n := by
  classical
  cases n with
  | zero =>
    unfold maximumAtCount
    rw [tsum_eq_single none]
    · simp [Sampler.law_pure]
    · intro z hz
      simp [Sampler.law_pure,hz,ENNReal.zero_rpow_of_pos (show 0 < a by linarith)]
  | succ n =>
    have hpos (k : Nat) :
        (∑' z, (positiveMaximum p score k).law z^a *
          (positiveMaximum q score k).law z^(1-a)) ≤ F^(k+1) := by
      induction k with
      | zero => simpa [positiveMaximum] using hF
      | succ k ih =>
        rw [positiveMaximum,positiveMaximum,pow_succ _ (k+1)]
        apply (independentMaximum_renyiMoment _ _ _ _ _
          (positiveMaximum_normalized p score hp k)
          (positiveMaximum_normalized q score hq k) hp hq a ha).trans
        exact mul_le_mul' ih hF
    unfold maximumAtCount
    rw [Sampler.map_law_push,Sampler.map_law_push]
    exact (renyiMoment_push _ _
      (positiveMaximum_normalized p score hp n)
      (positiveMaximum_normalized q score hq n) some a ha).trans (hpos n)

private noncomputable def countJoint [LinearOrder S] (count : Sampler Nat) (p : Sampler A)
    (score : A → S) : Law (Nat × Option A) :=
  fun z => count.law z.1*(maximumAtCount p score z.1).law z.2

private theorem countJoint_probability [LinearOrder S] (count : Sampler Nat)
    (p : Sampler A) (score : A → S) (hc : count.Normalized) (hp : p.Normalized) :
    (countJoint count p score).IsProbability := by
  unfold Law.IsProbability countJoint
  rw [tsum_prod']
  simp only [ENNReal.tsum_mul_left]
  have h (n : Nat) : (∑' z,(maximumAtCount p score n).law z) = 1 := by
    cases n with
    | zero => exact Sampler.pure_normalized _
    | succ n => exact Sampler.map_normalized _ _ (positiveMaximum_normalized p score hp n)
  simp only [h,mul_one]
  exact hc

private theorem randomMaximum_push [LinearOrder S] (count : Sampler Nat)
    (p : Sampler A) (score : A → S) :
    (randomMaximum count p score).law = (countJoint count p score).push Prod.snd := by
  classical
  funext z
  rw [randomMaximum,Sampler.law_bind]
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
    (p q : Sampler A) (score : A → S) (hc : count.Normalized)
    (hp : p.Normalized) (hq : q.Normalized) (a : ℝ) (ha : 1 < a)
    (F : ℝ≥0∞) (hF : (∑' z,p.law z^a*q.law z^(1-a)) ≤ F) :
    (∑' z,(randomMaximum count p score).law z^a *
      (randomMaximum count q score).law z^(1-a)) ≤ ∑' n,count.law n*F^n := by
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
      _ = ∑' z,count.law n*((maximumAtCount p score n).law z^a *
          (maximumAtCount q score n).law z^(1-a)) := by
        apply tsum_congr
        intro z
        rw [ENNReal.mul_rpow_of_ne_top hf (ne_top_of_le_ne_top (by simp)
          (Sampler.law_le_one _ _)),
          ENNReal.mul_rpow_of_ne_top hf (ne_top_of_le_ne_top (by simp)
          (Sampler.law_le_one _ _))]
        calc
          _ = (count.law n^a*count.law n^(1-a)) *
              ((maximumAtCount p score n).law z^a *
                (maximumAtCount q score n).law z^(1-a)) := by ac_rfl
          _ = _ := by
            rw [← ENNReal.rpow_add _ _ hn hf,show a+(1-a) = 1 by ring,ENNReal.rpow_one]
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl (maximumAtCount_renyiMoment p q score hp hq a ha F hF n)

end OpenDP
