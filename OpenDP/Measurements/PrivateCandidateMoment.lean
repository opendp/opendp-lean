module

public import OpenDP.Measurements.PrivateCandidateMaximum
public import OpenDP.Measurements.PrivateCandidateRatio
public import Mathlib.Logic.Equiv.Option

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

/-- The same algebra as pure-to-Rényi conversion applies to the
    multiplicative maximum weights, but their total mass need not be one. -/
theorem maximumWeight_moment_le (u v m c : ℝ≥0∞)
    (hm : m ≠ ∞) (hv : v ≠ ∞) (hc : c ≠ ∞)
    (hu : u ≤ m) (h : u ≤ c*v) (a : ℝ) (ha : 1 < a) :
    u^a*v^(1-a) ≤ m*c^(a-1) := by
  have ha0 : 0 < a := by linarith
  have ht : 0 ≤ a-1 := by linarith
  by_cases hz : u = 0
  · simp [hz,ENNReal.zero_rpow_of_pos ha0]
  have huf := ne_top_of_le_ne_top hm hu
  have hvz : v ≠ 0 := by
    intro hzv
    rw [hzv,mul_zero] at h
    exact hz (le_antisymm h bot_le)
  have hsplit : u^a = u^(a-1)*u := by
    calc
      _ = u^(a-1+1) := by congr 1; ring
      _ = _ := by rw [ENNReal.rpow_add _ _ hz huf,ENNReal.rpow_one]
  have hcancel : v^(a-1)*v^(1-a) = 1 := by
    rw [← ENNReal.rpow_add _ _ hvz hv,show a-1+(1-a)=0 by ring,ENNReal.rpow_zero]
  calc
    _ = u^(a-1)*(u*v^(1-a)) := by rw [hsplit]; ac_rfl
    _ ≤ (c*v)^(a-1)*(m*v^(1-a)) :=
      mul_le_mul' (ENNReal.rpow_le_rpow h ht) (mul_le_mul' hu le_rfl)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_ne_top hc hv]
      calc
        _ = m*c^(a-1)*(v^(a-1)*v^(1-a)) := by ac_rfl
        _ = _ := by rw [hcancel,mul_one]

/-- A positive random count and uniform bounds on its maximum weights
    imply a Rényi moment bound. All support-zero cases are handled in
    ENNReal, without division by output probabilities. -/
theorem randomMaximum_moment_le [LinearOrder S] (count : Sampler Nat)
    (p q : Sampler A) (score : A → S) (a : ℝ) (ha : 1 < a)
    (m c : ℝ≥0∞) (hm : m ≠ ∞) (hc : c ≠ ∞) (hz : count.law 0 = 0)
    (hcap : ∀ z, randomMaximumWeight count
        (Law.mass p.law (fun x => decide (score x < score z)))
        (Law.mass p.law (fun x => decide (score x ≤ score z))) ≤ m)
    (hfinite : ∀ z, randomMaximumWeight count
        (Law.mass q.law (fun x => decide (score x < score z)))
        (Law.mass q.law (fun x => decide (score x ≤ score z))) ≠ ∞)
    (hratio : ∀ z, randomMaximumWeight count
        (Law.mass p.law (fun x => decide (score x < score z)))
        (Law.mass p.law (fun x => decide (score x ≤ score z))) ≤ c *
      randomMaximumWeight count
        (Law.mass q.law (fun x => decide (score x < score z)))
        (Law.mass q.law (fun x => decide (score x ≤ score z)))) :
    (∑' z, (randomMaximum count p score).law z^a*
      (randomMaximum count q score).law z^(1-a)) ≤
      m*c^(a-1)*(∑' z,p.law z^a*q.law z^(1-a)) := by
  let w (v : Sampler A) (z : A) := randomMaximumWeight count
        (Law.mass v.law (fun x => decide (score x < score z)))
        (Law.mass v.law (fun x => decide (score x ≤ score z)))
  rw [← (Equiv.optionEquivSumPUnit.{0,0} A).symm.tsum_eq
    (fun z => (randomMaximum count p score).law z^a*(randomMaximum count q score).law z^(1-a))]
  rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  simp only [Equiv.optionEquivSumPUnit_symm_inl,Equiv.optionEquivSumPUnit_symm_inr,
    randomMaximum_none,hz,ENNReal.zero_rpow_of_pos (show 0 < a by linarith),
    zero_mul,tsum_zero,add_zero]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro z
  change (randomMaximum count p score).law (some z)^a*
    (randomMaximum count q score).law (some z)^(1-a) ≤ _
  rw [randomMaximum_some,randomMaximum_some]
  change (p.law z*w p z)^a*(q.law z*w q z)^(1-a) ≤
    m*c^(a-1)*(p.law z^a*q.law z^(1-a))
  rw [ENNReal.mul_rpow_of_ne_top (ne_top_of_le_ne_top (by simp) (Sampler.law_le_one p z))
    (ne_top_of_le_ne_top hm (hcap z)),
    ENNReal.mul_rpow_of_ne_top (ne_top_of_le_ne_top (by simp) (Sampler.law_le_one q z))
      (hfinite z)]
  calc
    _ = (w p z^a*w q z^(1-a))*(p.law z^a*q.law z^(1-a)) := by dsimp only [w]; ac_rfl
    _ ≤ _ := mul_le_mul' (maximumWeight_moment_le _ _ m c hm (hfinite z) hc
      (hcap z) (hratio z) a ha) le_rfl

end OpenDP
