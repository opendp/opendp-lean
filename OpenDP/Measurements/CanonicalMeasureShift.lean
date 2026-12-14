module

public import OpenDP.Measurements.CanonicalMeasure
public import OpenDP.Measurements.CanonicalCDFShift

@[expose] public section

namespace OpenDP.Canonical

open Set Filter MeasureTheory
open scoped ENNReal Topology

set_option warningAsError true

theorem shiftStieltjes_eq_map (s : Constraints ℝ) (hs : s.Valid)
    (hc : s.fixed < 1/2) (d : ℝ) :
    (shiftStieltjes s hs hc d).measure = (noiseMeasure s).map (fun z => z-d) := by
  let f := shiftStieltjes s hs hc d
  have ht : Tendsto (fun x : ℝ => x+d) atBot atBot :=
    tendsto_atBot.2 (fun b => eventually_atBot.2 ⟨b-d,fun x hx => by linarith⟩)
  have hl : Tendsto f atBot (𝓝 0) := by
    change Tendsto (fun x => cdf s (x+d)) atBot (𝓝 0)
    exact (cdf_atBot s hs hc).comp ht
  let : IsFiniteMeasure f.measure := f.isFiniteMeasure_of_forall_abs_le
    (fun x => by change |cdf s (x+d)| ≤ 1
                 rw [abs_of_nonneg (cdf_nonneg s _)]
                 exact cdf_le_one s _)
  change f.measure = _
  apply Measure.ext_of_Iic
  intro x
  rw [StieltjesFunction.measure_Iic f hl,Measure.map_apply (by fun_prop) measurableSet_Iic]
  have he : (fun z : ℝ => z-d) ⁻¹' Iic x = Iic (x+d) := by
    ext z
    change z-d ≤ x ↔ z ≤ x+d
    constructor <;> intro h <;> linarith
  rw [he,noiseMeasure_Iic s hs hc]
  change ENNReal.ofReal (cdf s (x+d)-0) = ENNReal.ofReal (cdf s (x+d))
  rw [sub_zero]

theorem noiseMeasure_reflection (s : Constraints ℝ) (hs : s.Valid)
    (hc : s.fixed < 1/2) :
    (noiseMeasure s).map (fun z : ℝ => -z) = noiseMeasure s := by
  let m := noiseMeasure s
  let : IsFiniteMeasure (m.map (fun z : ℝ => -z)) := ⟨by
    rw [Measure.map_apply measurable_neg MeasurableSet.univ,preimage_univ]
    change noiseMeasure s univ < ∞
    rw [noiseMeasure_univ s hs hc]
    exact ENNReal.one_lt_top⟩
  change m.map (fun z : ℝ => -z) = m
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply measurable_neg measurableSet_Iic]
  have he : (fun z : ℝ => -z) ⁻¹' Iic x = Ici (-x) := by
    ext z
    change -z ≤ x ↔ -x ≤ z
    constructor <;> intro h <;> linarith
  rw [he]
  change noiseMeasure s (Ici (-x)) = noiseMeasure s (Iic x)
  rw [noiseMeasure_Iic s hs hc,noiseMeasure_eq_stieltjes s hs hc,
    StieltjesFunction.measure_Ici _ (cdf_atTop s hs hc)]
  have hcont : Continuous (noiseStieltjes s hs hc : ℝ → ℝ) := cdf_continuous s hs hc
  rw [hcont.continuousAt.continuousWithinAt.leftLim_eq]
  change ENNReal.ofReal (1-cdf s (-x)) = ENNReal.ofReal (cdf s x)
  rw [cdf_reflect s hs hc]
  congr 1
  ring

theorem noiseMeasure_reflect_event (s : Constraints ℝ) (hs : s.Valid)
    (hc : s.fixed < 1/2) (E : Set ℝ) (hE : MeasurableSet E) :
    noiseMeasure s ((fun z : ℝ => -z) ⁻¹' E) = noiseMeasure s E := by
  rw [← Measure.map_apply measurable_neg hE,noiseMeasure_reflection s hs hc]

end OpenDP.Canonical
