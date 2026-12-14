module

public import OpenDP.Samplers.ContinuousRounding
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public meta import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

open scoped ENNReal BigOperators
open MeasureTheory

namespace OpenDP.Compact.Sampler

set_option warningAsError true

theorem measurable_fin_product {n : Nat} (f : Fin n → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x : Fin n → ℝ => ∏ i, f i (x i)) :=
  Finset.measurable_fun_prod _ (fun i _ => (hf i).comp (measurable_pi_apply i))

/-- Tonelli's theorem for a finite product of nonnegative measurable
    coordinate densities. In particular, it applies without a separate
    integrability assumption. -/
theorem lintegral_fin_product {n : Nat} (f : Fin n → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Fin n → ℝ, ∏ i, f i (x i)) = ∏ i, ∫⁻ v : ℝ, f i v := by
  induction n with
  | zero =>
    rw [Measure.volume_pi_eq_dirac (fun i : Fin 0 => Fin.elim0 i)]
    simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have hp := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have hm := measurable_fin_product f hf
    calc
      _ = ∫⁻ x : ℝ × (Fin n → ℝ), f 0 x.1 * ∏ i : Fin n, f i.succ (x.2 i) := by
        rw [← hp.symm.lintegral_comp hm]
        congr 1
        funext x
        rw [Fin.prod_univ_succ]
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk, Fin.cons_succ,
          Fin.zero_succAbove, Fin.cons_zero]
      _ = (∫⁻ v : ℝ, f 0 v) * ∏ i : Fin n, ∫⁻ v : ℝ, f i.succ v := by
        rw [← ih (fun i => f i.succ) (fun i => hf i.succ)]
        exact lintegral_prod_mul (hf 0).aemeasurable
          (measurable_fin_product _ (fun i => hf i.succ)).aemeasurable
      _ = _ := by rw [Fin.prod_univ_succ]

/-- In a positive dimension, any fixed value of the sum of absolute
    coordinates is a Lebesgue-null set: fixing all but one coordinate
    leaves at most two values for that coordinate. -/
theorem absSum_volume_zero (n : Nat) (c : ℝ) :
    volume {u : Fin (n+1) → ℝ | ∑ i, |u i| = c} = 0 := by
  let S : Set (Fin (n+1) → ℝ) := {u | ∑ i, |u i| = c}
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have hs : MeasurableSet S := by
    dsimp [S]
    exact measurableSet_eq_fun (Finset.measurable_fun_sum _ (fun i _ =>
      (continuous_abs.measurable.comp (measurable_pi_apply i)))) measurable_const
  have hp := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have hpre := hp.symm.measure_preimage hs.nullMeasurableSet
  change volume S = 0
  rw [← hpre]
  change ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) (e.symm ⁻¹' S) = 0
  rw [Measure.prod_apply_symm (hs.preimage e.symm.measurable)]
  have hzero (w : Fin n → ℝ) : volume ((fun v : ℝ => (v,w)) ⁻¹' (e.symm ⁻¹' S)) = 0 := by
    let a := c - ∑ i, |w i|
    have hsub : ((fun v : ℝ => (v,w)) ⁻¹' (e.symm ⁻¹' S)) ⊆ {a,-a} := by
      intro v hv
      have hv' : |v| + ∑ i, |w i| = c := by
        change (∑ i, |e.symm (v,w) i|) = c at hv
        simpa only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
          Fin.sum_univ_succ,Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.cons_succ,
          Fin.zero_succAbove,cast_eq,Fin.cons_zero] using hv
      have he : |v| = a := by dsimp [a]; linarith
      by_cases h : 0 ≤ v
      · rw [abs_of_nonneg h] at he
        simp [he]
      · rw [abs_of_neg (lt_of_not_ge h)] at he
        have hv'' : v = -a := by linarith
        simp [hv'']
    apply measure_mono_null hsub
    change volume ({a} ∪ {-a} : Set ℝ) = 0
    exact measure_union_null (measure_singleton _) (measure_singleton _)
  simp_rw [hzero]
  simp

theorem absSum_ae_noninteger (n delta r : Nat) (hn : 0 < n) :
    ∀ᵐ u : Fin n → ℝ ∂volume,
      (∑ i, |u i|) / n + ((delta-r : Nat) : ℝ) / delta ∉ Set.range (Int.cast : Int → ℝ) := by
  cases n with
  | zero => omega
  | succ n =>
    have h (k : Int) : ∀ᵐ u : Fin (n+1) → ℝ ∂volume,
        (∑ i, |u i|) ≠ ((k : ℝ)-((delta-r : Nat) : ℝ)/delta)*(n+1) := by
      rw [ae_iff]
      simpa using absSum_volume_zero n (((k : ℝ)-((delta-r : Nat) : ℝ)/delta)*(n+1))
    have ha := ae_all_iff.mpr h
    filter_upwards [ha] with u hu
    rintro ⟨k,hk⟩
    apply hu k
    have hn' : (0 : ℝ) < (n+1 : Nat) := by positivity
    have he : (∑ i, |u i|)/(n+1) = (k : ℝ)-((delta-r : Nat) : ℝ)/delta := by
      push_cast at hk ⊢
      linarith
    have hd : (n : ℝ) + 1 ≠ 0 := by positivity
    simpa only [Nat.cast_succ] using (div_eq_iff hd).mp he

end OpenDP.Compact.Sampler
