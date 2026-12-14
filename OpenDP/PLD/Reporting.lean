module

public import OpenDP.PLD.Certification

@[expose] public section

open scoped ENNReal

namespace OpenDP.PLD

/-- Downward enclosure of the positive likelihood-ratio threshold.
    The reciprocal of an upper bound on exp(-epsilon) is sufficient. -/
def thresholdLower (e : Rat) : Rat := (Numerics.shiftedExpUpper (-e))⁻¹

theorem thresholdLower_sound (e : Rat) :
    0 ≤ thresholdLower e ∧ (thresholdLower e : ℝ) ≤ Real.exp (e : ℝ) := by
  have h := Numerics.shiftedExpUpper_sound (-e)
  rw [Rat.cast_neg,Real.exp_neg] at h
  have hpos : 0 < (Numerics.shiftedExpUpper (-e) : ℝ) :=
    (inv_pos.mpr (Real.exp_pos _)).trans_le h
  unfold thresholdLower
  rw [Rat.cast_inv]
  constructor
  · exact_mod_cast (inv_nonneg.mpr hpos.le)
  · calc
      _ ≤ (Real.exp (e : ℝ))⁻¹⁻¹ :=
        inv_anti₀ (inv_pos.mpr (Real.exp_pos _)) h
      _ = _ := inv_inv _

private theorem overlap_reverse (a b : Law X) (c : ℝ≥0∞) (hz : c ≠ 0) (hc : c ≠ ∞) :
    overlap b a c = c*overlap a b c⁻¹ := by
  unfold overlap
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro x
  rw [← min_mul_mul_left,← mul_assoc,ENNReal.mul_inv_cancel hz hc,one_mul,min_comm]

/-- All likelihood-ratio thresholds are certified; swapping the two
    normalized laws does not require a second PLD. -/
theorem reverse_domination (p q : Law A) (u v : Law B)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hu : u.IsProbability) (hv : v.IsProbability)
    (h : Law.HockeyStickLE p q u v) : Law.HockeyStickLE q p v u := by
  intro c hc
  by_cases hz : c = 0
  · subst c
    simp only [zero_mul,tsub_zero]
    exact hq.le.trans_eq hv.symm
  have hi : c⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hz
  have hbound := h c⁻¹ hi
  rw [hockeyStick_eq_overlap _ _ hp,hockeyStick_eq_overlap _ _ hu] at hbound
  change 1-overlap p q c⁻¹ ≤ 1-overlap u v c⁻¹ at hbound
  have hle := (ENNReal.sub_le_sub_iff_left (overlap_le_one _ _ hu _) (by simp)).mp hbound
  rw [hockeyStick_eq_overlap _ _ hq,hockeyStick_eq_overlap _ _ hv]
  change 1-overlap q p c ≤ 1-overlap v u c
  rw [overlap_reverse p q c hz hc,overlap_reverse u v c hz hc]
  exact tsub_le_tsub_left (mul_le_mul' le_rfl hle) _

theorem hockeyStick_event_le (p q : Law A) (c : ℝ≥0∞) (event : A → Bool) :
    p.mass event ≤ c*q.mass event+(∑' x,(p x-c*q x)) := by
  unfold Law.mass
  rw [← ENNReal.tsum_mul_left,← tsum_add]
  apply tsum_le_tsum
  intro x
  cases he : event x
  · simp [he]
  · simp only [he,ite_true]
    rcases le_total (p x) (c*q x) with h | h
    · exact h.trans (le_self_add)
    · rw [add_comm,tsub_add_cancel_of_le h]

def State.profile {g : Grid} (a : State g) (reverse : Bool) : Profile :=
  Profile.ofDelta fun e => a.deltaAt reverse (thresholdLower e)

theorem State.profile_sound {g : Grid} (a : State g) (ha : a.Valid)
    (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (h : Law.HockeyStickLE p q (a.law false) (a.law true)) :
    (a.profile false).Holds p q ∧ (a.profile true).Holds q p := by
  have report (reverse : Bool) (p q : Law A) (hp : p.IsProbability)
      (h : Law.HockeyStickLE p q (a.law reverse) (a.law (!reverse))) :
      (a.profile reverse).Holds p q := by
    apply Profile.ofDelta_sound _ _ _ hp
    intro e _ event
    let t := thresholdLower e
    have ht := thresholdLower_sound e
    have hd := h (slack t) (by simp [slack])
    rw [a.deltaAt_sound ha reverse t ht.1] at hd
    exact (hockeyStick_event_le p q (slack t) event).trans
      (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal ht.2) le_rfl) hd)
  refine ⟨report false p q hp ?_,report true q p hq ?_⟩
  · exact h
  · exact reverse_domination p q _ _ hp hq (a.law_probability ha false)
      (a.law_probability ha true) h

end OpenDP.PLD
