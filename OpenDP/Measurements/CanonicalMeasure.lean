module

public import OpenDP.Measurements.CanonicalCDF

@[expose] public section

namespace OpenDP.Canonical

open Set MeasureTheory Filter
open scoped ENNReal Topology

set_option warningAsError true

theorem quantile_monotoneOn (s : Constraints ℝ) (hs : s.Valid) (hc : s.fixed < 1/2) :
    MonotoneOn (quantile s) (Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  rcases lt_or_eq_of_le huv with h | h
  · exact (quantile_strict s hs hc u v hu.1 h hv.2).le
  · rw [h]

noncomputable def noiseMeasure (s : Constraints ℝ) : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).map (quantile s)

theorem quantile_aemeasurable (s : Constraints ℝ) (hs : s.Valid) (hc : s.fixed < 1/2) :
    AEMeasurable (quantile s) (volume.restrict (Ioo (0 : ℝ) 1)) :=
  aemeasurable_restrict_of_monotoneOn measurableSet_Ioo (quantile_monotoneOn s hs hc)

theorem noiseMeasure_Iic (s : Constraints ℝ) (hs : s.Valid) (hc : s.fixed < 1/2)
    (x : ℝ) : noiseMeasure s (Iic x) = ENNReal.ofReal (cdf s x) := by
  rw [noiseMeasure, Measure.map_apply_of_aemeasurable (quantile_aemeasurable s hs hc)
    measurableSet_Iic, Measure.restrict_apply' measurableSet_Ioo]
  have hL : Ioo (0 : ℝ) (cdf s x) ⊆ quantile s ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 := by
    intro u hu
    have hui : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1,hu.2.trans_le (cdf_le_one s x)⟩
    exact ⟨(quantile_lt_of_lt_cdf s hs hc u x hui hu.2).le,hui⟩
  have hR : quantile s ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 ⊆ Ioc (0 : ℝ) (cdf s x) := by
    intro u hu
    exact ⟨hu.2.1,le_cdf s u x hu.2 hu.1⟩
  apply le_antisymm
  · calc
      _ ≤ volume (Ioc (0 : ℝ) (cdf s x)) := measure_mono hR
      _ = _ := by rw [Real.volume_Ioc,sub_zero]
  · calc
      _ = volume (Ioo (0 : ℝ) (cdf s x)) := by rw [Real.volume_Ioo,sub_zero]
      _ ≤ _ := measure_mono hL

theorem noiseMeasure_univ (s : Constraints ℝ) (hs : s.Valid) (hc : s.fixed < 1/2) :
    noiseMeasure s univ = 1 := by
  rw [noiseMeasure,Measure.map_apply_of_aemeasurable (quantile_aemeasurable s hs hc)
    MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ,Real.volume_Ioo]
  norm_num

theorem cdf_atBot (s : Constraints ℝ) (hs : s.Valid) (hc : s.fixed < 1/2) :
    Tendsto (cdf s) atBot (𝓝 0) := by
  apply tendsto_atBot_isGLB (cdf_mono s)
  constructor
  · rintro _ ⟨x,rfl⟩
    exact cdf_nonneg s x
  · intro b hb
    by_contra! h
    let u : ℝ := min (b/2) (1/2)
    have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (by linarith) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num)⟩
    have he := hb (show cdf s (quantile s u) ∈ range (cdf s) from ⟨_,rfl⟩)
    rw [cdf_quantile s hs hc u hu] at he
    have hmin : u ≤ b/2 := min_le_left _ _
    linarith

theorem cdf_atTop (s : Constraints ℝ) (hs : s.Valid) (hc : s.fixed < 1/2) :
    Tendsto (cdf s) atTop (𝓝 1) := by
  apply tendsto_atTop_isLUB (cdf_mono s)
  constructor
  · rintro _ ⟨x,rfl⟩
    exact cdf_le_one s x
  · intro b hb
    by_contra! h
    let u : ℝ := max ((b+1)/2) (1/2)
    have hu : u ∈ Ioo (0 : ℝ) 1 :=
      ⟨(by norm_num : (0 : ℝ) < 1/2).trans_le (le_max_right _ _),
        max_lt (by linarith) (by norm_num)⟩
    have he := hb (show cdf s (quantile s u) ∈ range (cdf s) from ⟨_,rfl⟩)
    rw [cdf_quantile s hs hc u hu] at he
    have hmax : (b+1)/2 ≤ u := le_max_left _ _
    linarith

noncomputable def noiseStieltjes (s : Constraints ℝ) (hs : s.Valid) (hc : s.fixed < 1/2) :
    StieltjesFunction ℝ :=
  ⟨cdf s,cdf_mono s,fun _ => (cdf_continuous s hs hc).continuousAt.continuousWithinAt⟩

theorem noiseMeasure_eq_stieltjes (s : Constraints ℝ) (hs : s.Valid) (hc : s.fixed < 1/2) :
    noiseMeasure s = (noiseStieltjes s hs hc).measure := by
  let : IsFiniteMeasure (noiseMeasure s) := ⟨by rw [noiseMeasure_univ s hs hc]; exact ENNReal.one_lt_top⟩
  apply Measure.ext_of_Iic
  intro x
  rw [noiseMeasure_Iic s hs hc,StieltjesFunction.measure_Iic _ (cdf_atBot s hs hc)]
  change ENNReal.ofReal (cdf s x) = ENNReal.ofReal (cdf s x-0)
  rw [sub_zero]

end OpenDP.Canonical
