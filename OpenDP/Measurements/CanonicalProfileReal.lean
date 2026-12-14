module

public import OpenDP.Measurements.CanonicalReporting
public import OpenDP.Measurements.CanonicalReal

@[expose] public section

namespace OpenDP.Canonical

set_option warningAsError true

theorem lower_continuous (l : Line ℝ) (ls : List (Line ℝ)) :
    Continuous (fun u => lower u l ls) := by
  have h (m : Line ℝ) : Continuous m.eval := by
    unfold Line.eval
    fun_prop
  induction ls generalizing l with
  | nil => exact h l
  | cons k ks ih =>
    change Continuous (fun u => min (l.eval u) (lower u k ks))
    exact (h l).min (ih k)

theorem Constraints.drift_continuous (s : Constraints ℝ) : Continuous s.drift :=
  lower_continuous s.head s.tail

/-- The certified rational envelope maximum also bounds every real
    probability in the closed lower half. No grid discretization enters
    the probability argument. -/
theorem profile_bound_real (s : Constraints Rat) (hc : 0 < s.fixed)
    (a : Rat) (u : ℝ) (hu : 0 ≤ u) (huc : u ≤ s.toReal.fixed) :
    s.toReal.drift u-(a : ℝ)*u ≤ (profile s a : ℝ) := by
  have hrat (v : Rat) (hv : 0 ≤ v) (hvc : v ≤ s.fixed) :
      s.toReal.drift (v : ℝ)-(a : ℝ)*(v : ℝ) ≤ (profile s a : ℝ) := by
    rw [Constraints.drift_toReal]
    have hh := Rat.cast_le (K := ℝ).mpr (profile_bound s hc a v hv hvc)
    unfold objective at hh
    push_cast at hh
    exact hh
  by_cases h : u = s.toReal.fixed
  · rw [h,Constraints.fixed_toReal]
    exact hrat s.fixed hc.le le_rfl
  · have hlt : u < s.toReal.fixed := lt_of_le_of_ne huc h
    let f : ℝ → ℝ := fun v => s.toReal.drift v-(a : ℝ)*v
    have hf : Continuous f := s.toReal.drift_continuous.sub (continuous_const.mul continuous_id)
    change f u ≤ (profile s a : ℝ)
    by_contra! he
    let e := f u-(profile s a : ℝ)
    have he0 : 0 < e := by dsimp [e]; linarith
    obtain ⟨d,hd,hcont⟩ := Metric.continuousAt_iff.mp hf.continuousAt e he0
    obtain ⟨v,hv,hv'⟩ := exists_rat_btwn (show u < min s.toReal.fixed (u+d) from
      lt_min hlt (by linarith))
    have hv0 : (0 : Rat) ≤ v := by
      exact_mod_cast hu.trans hv.le
    have hvc : v ≤ s.fixed := by
      have hh := hv'.le.trans (min_le_left s.toReal.fixed (u+d))
      rw [Constraints.fixed_toReal] at hh
      exact Rat.cast_le.mp hh
    have hvd : dist (v : ℝ) u < d := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hv.le)]
      have hh := hv'.trans_le (min_le_right s.toReal.fixed (u+d))
      linarith
    have hfv := hcont hvd
    rw [Real.dist_eq] at hfv
    have hh := (abs_lt.mp hfv).1
    dsimp [e] at hh
    have hcert : f (v : ℝ) ≤ (profile s a : ℝ) := hrat v hv0 hvc
    linarith

theorem profile_tradeoff_real (s : Constraints Rat) (hs : s.Valid) (hc : 0 < s.fixed)
    (a : Rat) (ha : 0 ≤ a) (u : ℝ) (hu : 0 ≤ u) :
    1-s.toReal.tradeoff u-(1+(a : ℝ))*u ≤ (profile s a : ℝ) := by
  have hc' : 0 < s.toReal.fixed := by rw [Constraints.fixed_toReal]; exact_mod_cast hc
  have ha' : 0 ≤ (a : ℝ) := by exact_mod_cast ha
  by_cases h : u ≤ s.toReal.fixed
  · rw [s.toReal.tradeoff_lowerHalf (s.valid_toReal hs) u hu h]
    linarith [profile_bound_real s hc a u hu h]
  · apply (s.toReal.objective_upperHalf (s.valid_toReal hs) u (a : ℝ)
      (le_of_not_ge h) ha').trans
    rw [s.toReal.tradeoff_lowerHalf (s.valid_toReal hs) s.toReal.fixed hc'.le le_rfl]
    linarith [profile_bound_real s hc a s.toReal.fixed hc'.le le_rfl]

end OpenDP.Canonical
