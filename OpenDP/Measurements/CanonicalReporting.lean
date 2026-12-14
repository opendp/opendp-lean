module

public import OpenDP.Measurements.CanonicalProfile
public import OpenDP.Reporting

@[expose] public section

open scoped ENNReal
open FloatLib.Floats.Formats.BinaryInterchange

namespace OpenDP.Canonical

set_option warningAsError true

/-- Lower bound on exp(e)-1. The cap avoids constructing enormous
    exponentials; the exact epsilon itself is also a lower bound. -/
def slopeLower (e : Rat) : Rat :=
  max 0 (max e ((FloatLib.Numerics.Enclosure.expGrid (min e 1024) 80).lo-1))

theorem slopeLower_nonneg (e : Rat) : 0 ≤ slopeLower e := le_max_left _ _

theorem slopeLower_sound (e : Rat) (he : 0 ≤ e) :
    (slopeLower e : ℝ) ≤ Real.exp (e : ℝ)-1 := by
  have he' : (0 : ℝ) ≤ e := by exact_mod_cast he
  have hexp := Real.add_one_le_exp (e : ℝ)
  have hcap : ((min e 1024 : Rat) : ℝ) ≤ (e : ℝ) := by
    exact_mod_cast min_le_left e (1024 : Rat)
  have hb := ((FloatLib.Numerics.Enclosure.converges_expGrid (min e 1024)).contains 80).1
  unfold slopeLower
  push_cast
  exact max_le (by linarith) (max_le (by linarith)
    (sub_le_sub_right (hb.trans (Real.exp_le_exp.mpr hcap)) _))

theorem drift_zero_nonneg (s : Constraints Rat) (hs : s.Valid) : 0 ≤ s.drift 0 := by
  apply s.le_drift
  intro l hl
  simpa [Line.eval] using (hs l hl).2.1

theorem profile_le_one (s : Constraints Rat) (hs : s.Valid)
    (hc : 0 ≤ s.fixed) (a : Rat) (ha : 0 ≤ a) : profile s a ≤ 1 := by
  apply profile_le s hc
  intro u hu huc
  have h := s.drift_mono hs huc
  rw [s.drift_fixed hs] at h
  have hp := mul_nonneg ha hu
  unfold objective Constraints.width at *
  linarith

theorem drift_zero_le_one (s : Constraints Rat) (hs : s.Valid)
    (hc : 0 ≤ s.fixed) : s.drift 0 ≤ 1 :=
  (slack_le_profile s 0).trans (profile_le_one s hs hc 0 le_rfl)

/-- Cache the certified segment list across epsilon queries. The common
    slack is exactly the intercept at zero. -/
def compiledProfile (s : Constraints Rat) : Profile :=
  let d := s.drift 0
  let segments := compile s
  Profile.ofDeltaWithSlack d (fun e => maxObjective (slopeLower e) d segments-d)

/-- The numerical reporting step needs only the underlying event bound
    for the compiled objective. The distribution theorem supplies it. -/
theorem compiledProfile_sound (s : Constraints Rat) (hs : s.Valid)
    (hc : 0 ≤ s.fixed) (p q : Law A) (hp : p.IsProbability)
    (hbound : ∀ e : Rat, 0 ≤ e → ∀ event,
      p.mass event ≤ ENNReal.ofReal (Real.exp (e : ℝ))*q.mass event+
        slack (profile s (slopeLower e))) :
    (compiledProfile s).Holds p q := by
  unfold compiledProfile
  apply Profile.ofDeltaWithSlack_sound (s.drift 0) (drift_zero_nonneg s hs)
    (drift_zero_le_one s hs hc) _ p q hp
  intro e he event
  have h := hbound e he event
  have hd : 0 ≤ s.drift 0 := drift_zero_nonneg s hs
  have hcore : 0 ≤ profile s (slopeLower e)-s.drift 0 :=
    sub_nonneg.mpr (slack_le_profile s _)
  have hsum : slack (profile s (slopeLower e)) =
      slack (s.drift 0)+slack (profile s (slopeLower e)-s.drift 0) := by
    unfold slack
    rw [← ENNReal.ofReal_add (by exact_mod_cast hd) (by exact_mod_cast hcore),← Rat.cast_add]
    congr 1
    ring
  rw [hsum] at h
  exact h

end OpenDP.Canonical
