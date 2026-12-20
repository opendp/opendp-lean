module

public import OpenDP.Measures.Definitions
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Kernel.Composition.CompProd

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option warningAsError true

namespace OpenDP

/-- A directional bound on all measurable events. The measures may be
    subprobabilities. Total releases use probability measures or Markov kernels. -/
def MeasureEventBound [MeasurableSpace A] (c δ : ℝ≥0∞) (p q : Measure A) : Prop :=
  ∀ s, MeasurableSet s → p s ≤ c * q s + δ

theorem pmf_toMeasure_mass [MeasurableSpace A] (p : PMF A)
    {s : Set A} (hs : MeasurableSet s) :
    p.toMeasure s = Law.mass p (fun a => @decide (a ∈ s) (Classical.propDecidable _)) := by
  classical
  rw [PMF.toMeasure_apply p hs]
  simp only [Law.mass, Set.indicator_apply]
  exact tsum_congr fun a => by by_cases ha : a ∈ s <;> simp [ha]

theorem pmf_toMeasure_test [MeasurableSpace A] (p : PMF A)
    {s : Set A} (hs : MeasurableSet s) :
    (p.map (fun a => @decide (a ∈ s) (Classical.propDecidable _))) true = p.toMeasure s := by
  classical
  rw [PMF.map_apply, pmf_toMeasure_mass p hs]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ s <;> simp [ha]

/-- Boolean events and measurable events give the same bounds on a discrete
    space. The PMF keeps normalization even when the carrier is uncountable. -/
theorem measureEventBound_pmf_iff [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (p q : PMF A) (c δ : ℝ≥0∞) :
    MeasureEventBound c δ p.toMeasure q.toMeasure ↔
      ∀ event : A → Bool, Law.mass p event ≤ c * Law.mass q event + δ := by
  classical
  constructor
  · intro h event
    let s : Set A := {a | event a = true}
    have hs : MeasurableSet s := .of_discrete
    have ht : (fun a => @decide (a ∈ s) (Classical.propDecidable _)) = event := by
      funext a
      simp [s]
    have bound := h s hs
    rw [pmf_toMeasure_mass p hs, pmf_toMeasure_mass q hs, ht] at bound
    exact bound
  · intro h s hs
    rw [pmf_toMeasure_mass p hs, pmf_toMeasure_mass q hs]
    exact h _

theorem measureEventBound_pure_iff [MeasurableSpace A] [MeasurableSingletonClass A]
    (p q : PMF A) (c : ℝ≥0∞) :
    MeasureEventBound c 0 p.toMeasure q.toMeasure ↔ PureRatioBound c p q := by
  constructor
  · intro h a
    have hs := measurableSet_singleton a
    simpa only [PMF.toMeasure_apply_singleton _ _ hs, add_zero] using h {a} hs
  · intro h s hs
    rw [pmf_toMeasure_mass p hs, pmf_toMeasure_mass q hs, add_zero]
    unfold Law.mass
    rw [← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro a
    by_cases ha : a ∈ s
    · simpa [ha] using h a
    · simp [ha]

/-- A checked numerical approximate-DP bound on an atomic law also bounds
    its measure, for any choice of measurable events. -/
theorem ApproxDP.Holds.measureEventBound [MeasurableSpace A] {b : ApproxDP}
    {p q : PMF A} (h : b.Holds p q) (e : ℝ)
    (he : FloatLib.Floats.Formats.BinaryInterchange.Model.toEReal b.epsilon ≤ (e : EReal)) :
    MeasureEventBound (ENNReal.ofReal (Real.exp e)) (slack b.delta) p.toMeasure q.toMeasure := by
  intro s hs
  rw [pmf_toMeasure_mass p hs, pmf_toMeasure_mass q hs]
  exact h.2.2.2.2 e he _

theorem MeasureEventBound.measure_le_smul [MeasurableSpace A]
    {c : ℝ≥0∞} {p q : Measure A} (h : MeasureEventBound c 0 p q) : p ≤ c • q := by
  rw [Measure.le_iff]
  intro s hs
  simpa using h s hs

/-- Integrate a measurable function against a PMF by summing its values at
    the atoms. The continuation's output space can be continuous. -/
theorem pmf_toMeasure_lintegral [MeasurableSpace A] (p : PMF A)
    {f : A → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ a, f a ∂p.toMeasure) = ∑' a, p a * f a := by
  classical
  have measure_eq : p.toMeasure = Measure.sum (fun a => p a • Measure.dirac a) := by
    ext s hs
    rw [Measure.sum_apply _ hs, PMF.toMeasure_apply p hs]
    apply tsum_congr
    intro a
    rw [smul_apply, Measure.dirac_apply' _ hs]
    by_cases ha : a ∈ s <;> simp [ha]
  rw [measure_eq, lintegral_sum_measure]
  exact tsum_congr fun a => by rw [lintegral_smul_measure, lintegral_dirac' _ hf, smul_eq_mul]

/-- A discrete release followed by a measurable kernel has the usual mixture
    law on any measurable output space. -/
theorem pmf_bind_kernel_apply [MeasurableSpace A] [MeasurableSpace B] (p : PMF A)
    (κ : Kernel A B) {s : Set B} (hs : MeasurableSet s) :
    (p.toMeasure.bind κ) s = ∑' a, p a * κ a s := by
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
  exact pmf_toMeasure_lintegral p (Kernel.measurable_coe κ hs)

/-- When the continuation is discrete as well, the two sequencing operations
    agree as measures. -/
theorem pmf_bind_kernel_eq [MeasurableSpace A] [MeasurableSpace B] (p : PMF A)
    (κ : Kernel A B) (q : A → PMF B) (hq : ∀ a, κ a = (q a).toMeasure) :
    p.toMeasure.bind κ = (p.bind q).toMeasure := by
  ext s hs
  rw [pmf_bind_kernel_apply p κ hs, PMF.toMeasure_bind_apply p q s hs]
  simp only [hq]

/-- The conditional mechanism may depend on both the input and the previous
    answer. The product kernel retains that answer as part of the observation. -/
theorem measureEventBound_compProd [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
    (κ : Kernel X A) (η : Kernel (X × A) B) [IsMarkovKernel κ] [IsMarkovKernel η]
    {x y : X} {c₁ c₂ : ℝ≥0∞} (h₁ : MeasureEventBound c₁ 0 (κ x) (κ y))
    (h₂ : ∀ a, MeasureEventBound c₂ 0 (η (x,a)) (η (y,a))) :
    MeasureEventBound (c₁ * c₂) 0 ((κ ⊗ₖ η) x) ((κ ⊗ₖ η) y) := by
  intro s hs
  rw [Kernel.compProd_apply hs, Kernel.compProd_apply hs, add_zero]
  calc
    (∫⁻ a, η (x,a) (Prod.mk a ⁻¹' s) ∂κ x) ≤
        ∫⁻ a, c₂ * η (y,a) (Prod.mk a ⁻¹' s) ∂κ x := by
      apply lintegral_mono
      intro a
      simpa only [add_zero] using h₂ a _ (measurable_prodMk_left hs)
    _ ≤ ∫⁻ a, c₂ * η (y,a) (Prod.mk a ⁻¹' s) ∂(c₁ • κ y) :=
      lintegral_mono' h₁.measure_le_smul le_rfl
    _ = (c₁ * c₂) * ∫⁻ a, η (y,a) (Prod.mk a ⁻¹' s) ∂κ y := by
      rw [lintegral_smul_measure, lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left' hs y)]
      simp only [smul_eq_mul, mul_assoc]

end OpenDP
