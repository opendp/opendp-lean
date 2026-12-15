import JointPrefix
import OpenDP.Measurements.StaircaseContinuous
import OpenDP.Samplers.StaircaseContinuousL1
import OpenDP.Samplers.JointDensity
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.FinRange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open OpenDP
open OpenDP.Compact
open OpenDP.Compact.Sampler
open OpenDP.Numerics
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

namespace OpenDP.Compact.Sampler

/-- Subtract the adjacent order-statistic enclosures, then apply a signed
    scale. No rounded intermediate spacing enters the computation. -/
def simplexRoundSpacing (fmt : ReleaseFormat) (location scale : Rat)
    (bounds : Rat × Rat) : Option (Model fmt.val) :=
  let a := location+scale*bounds.1
  let b := location+scale*bounds.2
  roundReleaseInterval fmt (min a b) (max a b)

theorem simplexRoundSpacing_sound (fmt : ReleaseFormat) (location scale : Rat)
    (lo hi : Rat) (u v : ℝ) (a b : Rat)
    (hu : (a : ℝ) ≤ u ∧ u ≤ (b : ℝ))
    (hv : (lo : ℝ) ≤ v ∧ v ≤ (hi : ℝ))
    (z : Model fmt.val)
    (h : simplexRoundSpacing fmt location scale (lo-b,hi-a) = some z) :
    Model.toReal z = releaseReal fmt ((location : ℝ)+(scale : ℝ)*(v-u)) := by
  have hl : (lo : ℝ)-(b : ℝ) ≤ v-u := by linarith [hu.2,hv.1]
  have hh : v-u ≤ (hi : ℝ)-(a : ℝ) := by linarith [hu.1,hv.2]
  unfold simplexRoundSpacing at h
  apply roundReleaseInterval_sound fmt _ _ _ z _ _ h
  · push_cast
    by_cases hs : 0 ≤ (scale : ℝ)
    · exact (min_le_left _ _).trans (add_le_add_right (mul_le_mul_of_nonneg_left
        hl hs) _)
    · exact (min_le_right _ _).trans (add_le_add_right (mul_le_mul_of_nonpos_left
        hh (le_of_not_ge hs)) _)
  · push_cast
    by_cases hs : 0 ≤ (scale : ℝ)
    · exact (add_le_add_right (mul_le_mul_of_nonneg_left
        hh hs) _).trans (le_max_right _ _)
    · exact (add_le_add_right (mul_le_mul_of_nonpos_left
        hl (le_of_not_ge hs)) _).trans (le_max_left _ _)

open MeasureTheory

/-- Distinct coordinates have a unique ordering permutation.  Work with
    the finite set of values instead of defining a real-valued sort. -/
theorem simplex_order_exists_unique {n : Nat} (u : Fin n → ℝ)
    (hu : Function.Injective u) :
    ∃! σ : Equiv.Perm (Fin n), StrictMono (u ∘ σ) := by
  classical
  let S := Finset.univ.image u
  have hs : S.card = n := by
    rw [show S = Finset.univ.image u from rfl, Finset.card_image_of_injective _ hu]
    simp
  let f := S.orderEmbOfFin hs
  have hex (i : Fin n) : ∃ j : Fin n, u j = f i := by
    have hm := S.orderEmbOfFin_mem hs i
    change f i ∈ Finset.univ.image u at hm
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
    exact ⟨j,hj⟩
  let g : Fin n → Fin n := fun i => Classical.choose (hex i)
  have hg (i : Fin n) : u (g i) = f i := Classical.choose_spec (hex i)
  have hinj : Function.Injective g := by
    intro a b h
    apply f.injective
    rw [← hg a, ← hg b, h]
  let σ := Equiv.ofBijective g ⟨hinj,Finite.surjective_of_injective hinj⟩
  have hσ : StrictMono (u ∘ σ) := by
    intro a b hab
    change u (g a) < u (g b)
    rw [hg,hg]
    exact f.strictMono hab
  refine ⟨σ,hσ,?_⟩
  intro τ hτ
  have hp := (Equiv.Perm.ofFn_comp_perm τ u).trans (Equiv.Perm.ofFn_comp_perm σ u).symm
  have he := hp.eq_of_sortedLE (List.sortedLE_ofFn_iff.mpr hτ.monotone)
    (List.sortedLE_ofFn_iff.mpr hσ.monotone)
  have hf := List.ofFn_injective he
  apply Equiv.ext
  intro i
  exact hu (congrFun hf i)

/-- Ties have zero Lebesgue measure.  Fixing all coordinates except i
    leaves only one possible value for that coordinate. -/
theorem simplex_coordinate_tie_null {n : Nat} (i j : Fin n) (hij : i ≠ j) :
    volume {u : Fin n → ℝ | u i = u j} = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hij.symm
    subst j
    let S : Set (Fin (n+1) → ℝ) := {u | u i = u (i.succAbove k)}
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
    have hs : MeasurableSet S :=
      measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply (i.succAbove k))
    have hp := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
    change volume S = 0
    rw [← hp.symm.measure_preimage hs.nullMeasurableSet]
    change ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) (e.symm ⁻¹' S) = 0
    rw [Measure.prod_apply_symm (hs.preimage e.symm.measurable)]
    have hz (w : Fin n → ℝ) :
        volume ((fun v : ℝ => (v,w)) ⁻¹' (e.symm ⁻¹' S)) = 0 := by
      have he : ((fun v : ℝ => (v,w)) ⁻¹' (e.symm ⁻¹' S)) = {w k} := by
        ext v
        change e.symm (v,w) i = e.symm (v,w) (i.succAbove k) ↔ v = w k
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk]
      rw [he,measure_singleton]
    simp_rw [hz]
    simp

theorem simplex_ae_order_exists_unique (n : Nat) :
    ∀ᵐ u : Fin n → ℝ ∂volume, ∃! σ : Equiv.Perm (Fin n), StrictMono (u ∘ σ) := by
  have h (i j : Fin n) : ∀ᵐ u : Fin n → ℝ ∂volume, u i = u j → i = j := by
    by_cases he : i = j
    · simp [he]
    · rw [ae_iff]
      simpa [he] using simplex_coordinate_tie_null i j he
  have ha := ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))
  filter_upwards [ha] with u hu
  exact simplex_order_exists_unique u hu

open scoped ENNReal BigOperators

/-- The chamber of strictly increasing tuples is measurable. -/
theorem simplex_order_chamber_measurable (n : Nat) :
    MeasurableSet {u : Fin n → ℝ | StrictMono u} := by
  have he : {u : Fin n → ℝ | StrictMono u} =
      ⋂ i : Fin n, ⋂ j : Fin n, {u | i < j → u i < u j} := by
    ext u
    simp [StrictMono]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  by_cases h : i < j
  · simpa [h] using measurableSet_lt (measurable_pi_apply i : Measurable (fun u : Fin n → ℝ => u i))
      (measurable_pi_apply j)
  · simp [h]

/-- Permuting coordinates preserves integrals against product Lebesgue measure. -/
theorem simplex_permutation_integral {n : Nat} (σ : Equiv.Perm (Fin n))
    (f : (Fin n → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u : Fin n → ℝ, f (u ∘ σ)) = ∫⁻ u : Fin n → ℝ, f u := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ
  have hp := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ
  have he (u : Fin n → ℝ) : e.symm u = u ∘ σ := by
    funext i
    have h := congrFun (e.apply_symm_apply u) (σ i)
    rw [show e (e.symm u) (σ i) = e.symm u i from
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) σ (e.symm u) i] at h
    exact h
  have h := hp.symm.lintegral_comp hf
  change (∫⁻ u, f (e.symm u)) = ∫⁻ u, f u at h
  simpa only [he] using h

/-- Integrating a function of the sorted tuple amounts to integrating
    over one ordering chamber and multiplying by the number of permutations.
    The function f can include the unit-cube indicator or any other weight
    expressed in the sorted coordinates. -/
theorem simplex_ordered_integral {n : Nat} (f F : (Fin n → ℝ) → ℝ≥0∞)
    (hf : Measurable f)
    (hF : ∀ (u : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
      StrictMono (u ∘ σ) → F u = f (u ∘ σ)) :
    (∫⁻ u, F u) = (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) *
      (∫⁻ u, ({u : Fin n → ℝ | StrictMono u} : Set (Fin n → ℝ)).indicator f u) := by
  classical
  let g := ({u : Fin n → ℝ | StrictMono u} : Set (Fin n → ℝ)).indicator f
  have hg : Measurable g := hf.indicator (simplex_order_chamber_measurable n)
  have he : F =ᵐ[volume] fun u => ∑ σ : Equiv.Perm (Fin n), g (u ∘ σ) := by
    filter_upwards [simplex_ae_order_exists_unique n] with u hu
    obtain ⟨σ,hσ,huniq⟩ := hu
    rw [Finset.sum_eq_single σ]
    · simpa [g,hσ] using hF u σ hσ
    · intro τ _ hne
      have hn : ¬StrictMono (u ∘ τ) := fun ht => hne (huniq τ ht)
      simp [g,hn]
    · simp
  rw [lintegral_congr_ae he,lintegral_finsetSum Finset.univ]
  · simp_rw [simplex_permutation_integral _ g hg]
    simp [nsmul_eq_mul,g]
  · intro σ _
    exact hg.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply (σ i))

/-- Lower unit triangular matrix taking spacings to cumulative sums. -/
def simplexCumulativeMatrix (n : Nat) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if j ≤ i then 1 else 0

theorem simplexCumulativeMatrix_det (n : Nat) :
    (simplexCumulativeMatrix n).det = 1 := by
  have h : (simplexCumulativeMatrix n).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [simplexCumulativeMatrix,not_le.mpr hij]
  rw [Matrix.det_of_isLowerTriangular _ h]
  simp [simplexCumulativeMatrix]

theorem simplexCumulative_apply {n : Nat} (v : Fin n → ℝ) (i : Fin n) :
    Matrix.toLin' (simplexCumulativeMatrix n) v i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ i), v j := by
  rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j ≤ i <;> simp [simplexCumulativeMatrix,h]

/-- Passing between the simplex and the ordered chamber has unit Jacobian.
    Use the general matrix change-of-variables theorem, not a custom
    multivariate integration argument. -/
theorem simplexCumulative_measurePreserving (n : Nat) :
    MeasurePreserving (Matrix.toLin' (simplexCumulativeMatrix n)) volume volume := by
  refine ⟨(LinearMap.continuous_on_pi _).measurable,?_⟩
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi
    (show (simplexCumulativeMatrix n).det ≠ 0 by rw [simplexCumulativeMatrix_det]; exact one_ne_zero),
    simplexCumulativeMatrix_det]
  simp

theorem simplexCumulative_integral {n : Nat} (f : (Fin n → ℝ) → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ v, f (Matrix.toLin' (simplexCumulativeMatrix n) v)) = ∫⁻ u, f u :=
  (simplexCumulative_measurePreserving n).lintegral_comp hf

/-- Strictly positive spacings give a strictly increasing cumulative
    vector, with its final value equal to the sum of all spacings. -/
theorem simplexCumulative_strictMono {n : Nat} (v : Fin n → ℝ)
    (hv : ∀ i, 0 < v i) :
    StrictMono (Matrix.toLin' (simplexCumulativeMatrix n) v) := by
  intro i j hij
  rw [simplexCumulative_apply, simplexCumulative_apply]
  apply Finset.sum_lt_sum_of_subset (i := j)
  · intro k hk
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hk ⊢
    exact hk.trans hij.le
  · simp
  · simp [not_le.mpr hij]
  · exact hv j
  · intro k _ _
    exact (hv k).le

theorem simplexCumulative_last {n : Nat} (v : Fin (n+1) → ℝ) :
    Matrix.toLin' (simplexCumulativeMatrix (n+1)) v (Fin.last n) = ∑ i, v i := by
  rw [simplexCumulative_apply]
  simp [Fin.le_last]

/-- Adjacent differences, including the distance from zero. -/
def simplexDifference {n : Nat} (u : Fin (n+1) → ℝ) : Fin (n+1) → ℝ :=
  Fin.cases (u 0) (fun i : Fin n => u i.succ - u i.castSucc)

theorem simplexDifference_measurable (n : Nat) :
    Measurable (simplexDifference : (Fin (n+1) → ℝ) → Fin (n+1) → ℝ) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_pi_apply 0
  · exact (measurable_pi_apply j.succ).sub (measurable_pi_apply j.castSucc)

theorem simplexCumulative_zero {n : Nat} (v : Fin (n+1) → ℝ) :
    Matrix.toLin' (simplexCumulativeMatrix (n+1)) v 0 = v 0 := by
  rw [simplexCumulative_apply]
  have h : Finset.univ.filter (fun j : Fin (n+1) => j ≤ 0) = {0} := by
    ext j
    simp
  rw [h,Finset.sum_singleton]

theorem simplexCumulative_succ {n : Nat} (v : Fin (n+1) → ℝ) (i : Fin n) :
    Matrix.toLin' (simplexCumulativeMatrix (n+1)) v i.succ =
      Matrix.toLin' (simplexCumulativeMatrix (n+1)) v i.castSucc + v i.succ := by
  rw [simplexCumulative_apply,simplexCumulative_apply]
  have h : Finset.univ.filter (fun j : Fin (n+1) => j ≤ i.succ) =
      insert i.succ (Finset.univ.filter (fun j : Fin (n+1) => j ≤ i.castSucc)) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    change j.val ≤ i.val+1 ↔ j = i.succ ∨ j.val ≤ i.val
    constructor
    · intro hj
      by_cases hji : j.val ≤ i.val
      · exact Or.inr hji
      · exact Or.inl (Fin.ext (by simp; omega))
    · rintro (rfl | hj)
      · change i.val+1 ≤ i.val+1
        exact le_rfl
      · omega
  rw [h,Finset.sum_insert]
  · ring
  · simp [not_le.mpr (Fin.castSucc_lt_succ_iff.mpr le_rfl)]

theorem simplexDifference_cumulative {n : Nat} (v : Fin (n+1) → ℝ) :
    simplexDifference (Matrix.toLin' (simplexCumulativeMatrix (n+1)) v) = v := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact simplexCumulative_zero v
  · change Matrix.toLin' (simplexCumulativeMatrix (n+1)) v j.succ -
      Matrix.toLin' (simplexCumulativeMatrix (n+1)) v j.castSucc = v j.succ
    rw [simplexCumulative_succ]
    ring

def simplexOpen (n : Nat) : Set (Fin (n+1) → ℝ) :=
  {v | (∀ i, 0 < v i) ∧ (∑ i, v i) < 1}

def simplexChamber (n : Nat) : Set (Fin (n+1) → ℝ) :=
  {u | StrictMono u ∧ ∀ i, 0 < u i ∧ u i < 1}

theorem simplexCumulative_mem_chamber {n : Nat} (v : Fin (n+1) → ℝ) :
    Matrix.toLin' (simplexCumulativeMatrix (n+1)) v ∈ simplexChamber n ↔
      v ∈ simplexOpen n := by
  let u := Matrix.toLin' (simplexCumulativeMatrix (n+1)) v
  change (StrictMono u ∧ ∀ i, 0 < u i ∧ u i < 1) ↔
    (∀ i, 0 < v i) ∧ (∑ i, v i) < 1
  constructor
  · rintro ⟨hm,hb⟩
    refine ⟨?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · have h := (hb 0).1
        change 0 < Matrix.toLin' (simplexCumulativeMatrix (n+1)) v 0 at h
        rwa [simplexCumulative_zero] at h
      · have h := hm (Fin.castSucc_lt_succ_iff.mpr (le_rfl : j ≤ j))
        change Matrix.toLin' (simplexCumulativeMatrix (n+1)) v j.castSucc <
          Matrix.toLin' (simplexCumulativeMatrix (n+1)) v j.succ at h
        rw [simplexCumulative_succ] at h
        linarith
    · have h := (hb (Fin.last n)).2
      change Matrix.toLin' (simplexCumulativeMatrix (n+1)) v (Fin.last n) < 1 at h
      rwa [simplexCumulative_last] at h
  · rintro ⟨hp,hs⟩
    have hm : StrictMono u := simplexCumulative_strictMono v hp
    refine ⟨hm,fun i => ⟨?_,?_⟩⟩
    · have h : u 0 = v 0 := simplexCumulative_zero v
      exact (by rw [h]; exact hp 0 : 0 < u 0).trans_le (hm.monotone (Fin.zero_le i))
    · have h : u (Fin.last n) = ∑ i, v i := simplexCumulative_last v
      exact (hm.monotone (Fin.le_last i)).trans_lt (by rw [h]; exact hs)

/-- The density of ordered uniforms becomes constant on the open
    simplex after the unit-Jacobian adjacent-difference transformation. -/
theorem simplex_chamber_integral {n : Nat} (f : (Fin (n+1) → ℝ) → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ u, (simplexChamber n).indicator (fun u => f (simplexDifference u)) u) =
      ∫⁻ v, (simplexOpen n).indicator f v := by
  have hch : MeasurableSet (simplexChamber n) := by
    have he : simplexChamber n = {u | StrictMono u} ∩
        ⋂ i : Fin (n+1), {u | 0 < u i ∧ u i < 1} := by
      ext u
      simp [simplexChamber]
    rw [he]
    apply (simplex_order_chamber_measurable _).inter
    apply MeasurableSet.iInter
    intro i
    have hi : Measurable (fun u : Fin (n+1) → ℝ => u i) := measurable_pi_apply i
    exact (measurableSet_lt (measurable_const (a := (0 : ℝ))) hi).inter
      (measurableSet_lt hi (measurable_const (a := (1 : ℝ))))
  have h := simplexCumulative_integral
    ((simplexChamber n).indicator (fun u => f (simplexDifference u)))
    ((hf.comp (simplexDifference_measurable n)).indicator hch)
  rw [← h]
  apply lintegral_congr
  intro v
  by_cases hv : v ∈ simplexOpen n
  · rw [Set.indicator_of_mem ((simplexCumulative_mem_chamber v).2 hv),
      Set.indicator_of_mem hv,simplexDifference_cumulative]
  · rw [Set.indicator_of_notMem (fun hc => hv ((simplexCumulative_mem_chamber v).1 hc)),
      Set.indicator_of_notMem hv]

private theorem simplex_sort_of_mono {A : Type} [LinearOrder A] {n : Nat}
    (f : Fin n → A) (σ : Equiv.Perm (Fin n)) (h : Monotone (f ∘ σ)) :
    (List.ofFn f).mergeSort (fun a b => decide (a ≤ b)) = List.ofFn (f ∘ σ) := by
  apply List.Perm.eq_of_sortedLE
  · exact List.sortedLE_mergeSort
  · exact List.sortedLE_ofFn_iff.mpr h
  · exact (List.mergeSort_perm _ _).trans (Equiv.Perm.ofFn_comp_perm σ f).symm

/-- Any sufficiently narrow rational enclosure determines the rounding of
    a point outside the rounding boundaries.  The source of the enclosure
    is irrelevant. -/
theorem simplex_interval_eventual (fmt : ReleaseFormat) (y : ℝ)
    (hy : y ∉ releaseBoundary fmt) :
    ∃ e : ℝ, 0 < e ∧ ∀ lo hi : Rat,
      (lo : ℝ) ≤ y → y ≤ (hi : ℝ) → (hi : ℝ)-(lo : ℝ) < e →
      roundReleaseInterval fmt lo hi ≠ none := by
  obtain ⟨l,u,hl,hu,he⟩ := releaseReal_local fmt y hy
  let e := min (y-l) (u-y)
  refine ⟨e,lt_min (sub_pos.mpr hl) (sub_pos.mpr hu),?_⟩
  intro lo hi hlo hhi hw
  have hleft : l ≤ (lo : ℝ) := by
    have h := min_le_left (y-l) (u-y)
    change (hi : ℝ)-(lo : ℝ) < min (y-l) (u-y) at hw
    linarith
  have hright : (hi : ℝ) ≤ u := by
    have h := min_le_right (y-l) (u-y)
    change (hi : ℝ)-(lo : ℝ) < min (y-l) (u-y) at hw
    linarith
  have heq : releaseReal fmt (lo : ℝ) = releaseReal fmt (hi : ℝ) :=
    le_antisymm (releaseReal_mono fmt (hlo.trans hhi))
      ((releaseReal_mono fmt hright).trans (he.symm.le.trans (releaseReal_mono fmt hleft)))
  have hword := roundRelease_eq_of_real_eq fmt lo hi heq
  simp [roundReleaseInterval,hword]

theorem simplex_spacing_eventual (fmt : ReleaseFormat) (location scale : Rat)
    (u v : ℝ)
    (hy : (location : ℝ)+(scale : ℝ)*(v-u) ∉ releaseBoundary fmt) :
    ∃ d : Nat, ∀ p q : UniformPrefix, p.contains u → q.contains v →
      d ≤ p.length → d ≤ q.length →
      simplexRoundSpacing fmt location scale (q.lower-p.upper,q.upper-p.lower) ≠ none := by
  obtain ⟨e,he,hdecide⟩ := simplex_interval_eventual fmt _ hy
  let tol := e/(2*(|(scale : ℝ)|+1))
  have ht : 0 < tol := div_pos he (by positivity)
  obtain ⟨d,hd⟩ := prefix_width_eventually tol ht
  refine ⟨d,fun p q hp hq hdp hdq => ?_⟩
  obtain ⟨hpl,hpu⟩ := (p.contains_bounds u).mp hp
  obtain ⟨hql,hqu⟩ := (q.contains_bounds v).mp hq
  have hl : (q.lower : ℝ)-(p.upper : ℝ) ≤ v-u := by linarith
  have hh : v-u ≤ (q.upper : ℝ)-(p.lower : ℝ) := by linarith
  have hwidth : (q.upper : ℝ)-(p.lower : ℝ) -
      ((q.lower : ℝ)-(p.upper : ℝ)) < 2*tol := by
    have hp' := hd p hdp
    have hq' := hd q hdq
    linarith
  have hprod : |(scale : ℝ)| * (2*tol) < e := by
    have heq : tol*(2*(|(scale : ℝ)|+1)) = e := div_mul_cancel₀ _ (by positivity)
    nlinarith
  unfold simplexRoundSpacing
  apply hdecide
  · push_cast
    by_cases hs : 0 ≤ (scale : ℝ)
    · exact (min_le_left _ _).trans (add_le_add_right (mul_le_mul_of_nonneg_left hl hs) _)
    · exact (min_le_right _ _).trans (add_le_add_right (mul_le_mul_of_nonpos_left hh (le_of_not_ge hs)) _)
  · push_cast
    by_cases hs : 0 ≤ (scale : ℝ)
    · exact (add_le_add_right (mul_le_mul_of_nonneg_left hh hs) _).trans (le_max_right _ _)
    · exact (add_le_add_right (mul_le_mul_of_nonpos_left hl (le_of_not_ge hs)) _).trans (le_max_left _ _)
  · push_cast
    by_cases hs : 0 ≤ (scale : ℝ)
    · have hle := add_le_add_right (mul_le_mul_of_nonneg_left (hl.trans hh) hs) (location : ℝ)
      rw [max_eq_right hle,min_eq_left hle]
      have hm := mul_le_mul_of_nonneg_left hwidth.le hs
      rw [abs_of_nonneg hs] at hprod
      linarith
    · have hle := add_le_add_right (mul_le_mul_of_nonpos_left (hl.trans hh) (le_of_not_ge hs)) (location : ℝ)
      rw [max_eq_left hle,min_eq_right hle]
      have hm := mul_le_mul_of_nonneg_left hwidth.le (show 0 ≤ -(scale : ℝ) by linarith)
      rw [abs_of_neg (lt_of_not_ge hs)] at hprod
      linarith


/-- Spacing bounds for integer digits with a common positive denominator.
    The first spacing has an exact zero left endpoint. -/
def simplexDigitSpacings (den : Rat) (digits : List Nat) : List (Rat × Rat) :=
  match digits with
  | [] => []
  | d::rest =>
    ((d : Rat)/den,((d : Rat)+1)/den) ::
      List.zipWith (fun a b : Nat =>
        let gap : Rat := (b : Rat)-(a : Rat)
        ((gap-1)/den,(gap+1)/den)) digits rest

def simplexSpacingsFast (ps : List UniformPrefix) : List (Rat × Rat) :=
  match ps with
  | [] => []
  | p::_ =>
    simplexDigitSpacings (blockSize p.length)
      ((ps.map (fun q => q.digits.val)).mergeSort (fun a b => decide (a ≤ b)))

/-- The integer ordering agrees with the latent ordering even if two
    distinct reals have identical revealed prefixes. -/
theorem simplex_digits_order (p q : UniformPrefix) (u v : ℝ)
    (hd : p.length = q.length) (hu : p.contains u) (hv : q.contains v)
    (huv : u ≤ v) : p.digits.val ≤ q.digits.val := by
  have hD : blockSize p.length = blockSize q.length := congrArg blockSize hd
  have hDr : (blockSize p.length : ℝ) = (blockSize q.length : ℝ) := by exact_mod_cast hD
  change (p.digits.val : ℝ) ≤ u * (blockSize p.length : ℝ) ∧
    u * (blockSize p.length : ℝ) < (p.digits.val : ℝ)+1 at hu
  change (q.digits.val : ℝ) ≤ v * (blockSize q.length : ℝ) ∧
    v * (blockSize q.length : ℝ) < (q.digits.val : ℝ)+1 at hv
  rw [← hDr] at hv
  have hmul := mul_le_mul_of_nonneg_right huv (show (0 : ℝ) ≤ blockSize p.length by positivity)
  by_contra h
  have hn : q.digits.val+1 ≤ p.digits.val := by omega
  have hr : (q.digits.val : ℝ)+1 ≤ (p.digits.val : ℝ) := by exact_mod_cast hn
  linarith [hu.1,hv.2]

theorem simplex_sorted_digits {n : Nat} (p : Fin n → UniformPrefix)
    (u : Fin n → ℝ) (d : Nat) (σ : Equiv.Perm (Fin n))
    (hd : ∀ i, (p i).length = d) (hu : ∀ i, (p i).contains (u i))
    (hσ : Monotone (u ∘ σ)) :
    ((List.ofFn p).map (fun q => q.digits.val)).mergeSort (fun a b => decide (a ≤ b)) =
      List.ofFn (fun i => (p (σ i)).digits.val) := by
  rw [List.map_ofFn]
  exact simplex_sort_of_mono (fun i => (p i).digits.val) σ
    (fun i j hij => simplex_digits_order (p (σ i)) (p (σ j)) (u (σ i)) (u (σ j))
      ((hd _).trans (hd _).symm) (hu _) (hu _) (hσ hij))

theorem simplexSpacingsFast_at (ps : List UniformPrefix) (d : Nat)
    (hd : ∀ p ∈ ps, p.length = d) :
    simplexSpacingsFast ps = simplexDigitSpacings (blockSize d)
      ((ps.map (fun q => q.digits.val)).mergeSort (fun a b => decide (a ≤ b))) := by
  cases ps with
  | nil => simp [simplexSpacingsFast,simplexDigitSpacings]
  | cons p ps =>
    have hp := hd p (by simp)
    simp only [simplexSpacingsFast,hp]

theorem simplexSpacingsFast_sorted {n : Nat} (p : Fin n → UniformPrefix)
    (u : Fin n → ℝ) (d : Nat) (σ : Equiv.Perm (Fin n))
    (hd : ∀ i, (p i).length = d) (hu : ∀ i, (p i).contains (u i))
    (hσ : Monotone (u ∘ σ)) :
    simplexSpacingsFast (List.ofFn p) =
      simplexDigitSpacings (blockSize d) (List.ofFn (fun i => (p (σ i)).digits.val)) := by
  rw [simplexSpacingsFast_at _ d (fun q hq => by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact hd i),simplex_sorted_digits p u d σ hd hu hσ]

/-- The optimized decision is executed by the same stopped-refinement
    combinator as scalar rounding. Keep the final cell for its law. -/
def simplexRoundDecisionFast (fmt : ReleaseFormat) (radius : Rat)
    (locations : List (Rat × Bool)) (ps : List UniformPrefix) :
    Option (List (Model fmt.val)) :=
  (locations.zip (simplexSpacingsFast ps)).mapM fun (x,bounds) =>
    simplexRoundSpacing fmt x.1 (if x.2 then -radius else radius) bounds

theorem simplexRoundDecisionFast_empty (fmt : ReleaseFormat) (radius : Rat)
    (locations : List (Rat × Bool)) :
    simplexRoundDecisionFast fmt radius locations [] ≠ none := by
  simp [simplexRoundDecisionFast,simplexSpacingsFast]

def simplexRoundRetained (fmt : ReleaseFormat) (radius : Rat)
    (locations : List (Rat × Bool)) (ps : List UniformPrefix) :
    Sampler (List (Model fmt.val) × List UniformPrefix) :=
  refineUntil (simplexRoundDecisionFast fmt radius locations) (traverse UniformPrefix.refine)
    (jointPrefix_consumes _ (simplexRoundDecisionFast_empty fmt radius locations)) ps

def simplexBallReleaseFast (fmt : ReleaseFormat) (radius : Rat) (locations : List Rat) :
    Sampler (List (Model fmt.val)) :=
  (traverse (fun x => map (fun b => (x,b)) (expTrial 1 2 (by decide) 0)) locations).bind
    fun xs => map Prod.fst (simplexRoundRetained fmt radius xs
      (List.replicate xs.length UniformPrefix.empty))

#guard simplexSpacingsFast [⟨1,⟨192,by decide⟩⟩,⟨1,⟨64,by decide⟩⟩] =
  [(1/4,65/256),(127/256,129/256)]

/-- Coordinate view of the one-sort spacing computation. -/
def simplexDigitBounds {n : Nat} (den : Rat) (a : Fin (n+1) → Nat) :
    Fin (n+1) → Rat × Rat :=
  Fin.cases ((a 0 : Rat)/den,((a 0 : Rat)+1)/den) (fun i : Fin n =>
    let gap : Rat := (a i.succ : Rat)-(a i.castSucc : Rat)
    ((gap-1)/den,(gap+1)/den))

private theorem simplex_zipWith_ofFn_append {X Y Z : Type} {n : Nat}
    (f : X → Y → Z) (a : Fin n → X) (b : Fin n → Y) (x : X) :
    List.zipWith f (List.ofFn a ++ [x]) (List.ofFn b) =
      List.ofFn (fun i => f (a i) (b i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ,List.cons_append,List.zipWith_cons_cons]
    rw [ih]

theorem simplexDigitSpacings_ofFn {n : Nat} (den : Rat) (a : Fin (n+1) → Nat) :
    simplexDigitSpacings den (List.ofFn a) = List.ofFn (simplexDigitBounds den a) := by
  have h' : List.ofFn a = a 0 :: List.ofFn (fun i : Fin n => a i.succ) := List.ofFn_succ
  have ha : List.ofFn a = (List.ofFn (fun i : Fin n => a i.castSucc)) ++ [a (Fin.last n)] := by
    simpa only [List.concat_eq_append] using List.ofFn_succ' a
  conv_lhs => rw [h']
  conv_rhs => rw [List.ofFn_succ]
  simp only [simplexDigitSpacings]
  rw [← h',ha,simplex_zipWith_ofFn_append]
  rfl

/-- The integer formula is exactly the difference of the two rational
    enclosures. This identity handles tied prefix digits without any
    strict comparison of their latent coordinates. -/
theorem simplexDigitBounds_adjacent {n : Nat} (p : Fin (n+1) → UniformPrefix)
    (d : Nat) (hd : ∀ i, (p i).length = d) (i : Fin n) :
    simplexDigitBounds (blockSize d) (fun j => (p j).digits.val) i.succ =
      ((p i.succ).lower-(p i.castSucc).upper,
        (p i.succ).upper-(p i.castSucc).lower) := by
  change ((((p i.succ).digits.val : Rat)-((p i.castSucc).digits.val : Rat)-1)/blockSize d,
      (((p i.succ).digits.val : Rat)-((p i.castSucc).digits.val : Rat)+1)/blockSize d) = _
  simp only [UniformPrefix.lower,UniformPrefix.upper,hd]
  congr 1 <;> ring

theorem simplexDigitBounds_zero {n : Nat} (p : Fin (n+1) → UniformPrefix)
    (d : Nat) (hd : ∀ i, (p i).length = d) :
    simplexDigitBounds (blockSize d) (fun j => (p j).digits.val) 0 =
      ((p 0).lower,(p 0).upper) := by
  change (((p 0).digits.val : Rat)/blockSize d,(((p 0).digits.val : Rat)+1)/blockSize d) = _
  simp [UniformPrefix.lower,UniformPrefix.upper,hd]

theorem simplexDigitBounds_sound {n : Nat} (fmt : ReleaseFormat) (loc scale : Rat)
    (p : Fin (n+1) → UniformPrefix) (u : Fin (n+1) → ℝ) (d : Nat)
    (hd : ∀ i, (p i).length = d) (hu : ∀ i, (p i).contains (u i))
    (i : Fin (n+1)) (z : Model fmt.val)
    (hz : simplexRoundSpacing fmt loc scale
      (simplexDigitBounds (blockSize d) (fun j => (p j).digits.val) i) = some z) :
    Model.toReal z = releaseReal fmt ((loc : ℝ)+(scale : ℝ)*simplexDifference u i) := by
  revert hz
  refine Fin.cases ?_ (fun j => ?_) i
  · intro hz
    rw [simplexDigitBounds_zero p d hd] at hz
    obtain ⟨hl,hh⟩ := ((p 0).contains_bounds _).mp (hu 0)
    have h := simplexRoundSpacing_sound fmt loc scale (p 0).lower (p 0).upper
      0 (u 0) 0 0 (by simp) ⟨hl,hh.le⟩ z (by simpa using hz)
    simpa [simplexDifference] using h
  · intro hz
    rw [simplexDigitBounds_adjacent p d hd j] at hz
    obtain ⟨hl,hh⟩ := ((p j.castSucc).contains_bounds _).mp (hu j.castSucc)
    obtain ⟨hl',hh'⟩ := ((p j.succ).contains_bounds _).mp (hu j.succ)
    exact simplexRoundSpacing_sound fmt loc scale (p j.succ).lower (p j.succ).upper
      (u j.castSucc) (u j.succ) (p j.castSucc).lower (p j.castSucc).upper
      ⟨hl,hh.le⟩ ⟨hl',hh'.le⟩ z hz

private theorem simplex_zip_ofFn {X Y : Type} {n : Nat}
    (x : Fin n → X) (y : Fin n → Y) :
    (List.ofFn x).zip (List.ofFn y) = List.ofFn (fun i => (x i,y i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ,List.zip_cons_cons]
    rw [ih]

private theorem simplex_mapM_ofFn {X Y : Type} {n : Nat}
    (f : X → Option Y) (x : Fin n → X) (z : List Y)
    (h : (List.ofFn x).mapM f = some z) :
    ∃ y : Fin n → Y, z = List.ofFn y ∧ ∀ i, f (x i) = some (y i) := by
  induction n generalizing z with
  | zero =>
    simp [List.ofFn_zero] at h
    exact ⟨Fin.elim0,by simpa using h.symm,fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [List.ofFn_succ,List.mapM_cons] at h
    cases h0 : f (x 0) with
    | none => simp [h0] at h
    | some y0 =>
      cases ht : (List.ofFn (fun i : Fin n => x i.succ)).mapM f with
      | none => simp [h0,ht] at h
      | some ys =>
        have he : y0::ys = z := by simpa [h0,ht] using h
        obtain ⟨y,hy,hy'⟩ := ih (fun i => x i.succ) ys ht
        refine ⟨Fin.cons y0 y,?_,?_⟩
        · rw [← he,hy,List.ofFn_cons]
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa using h0
          · simpa using hy' j

private theorem simplex_mapM_ofFn_eventual {X Y : Type} {n : Nat}
    (f : X → Option Y) (x : Fin n → X) (h : ∀ i, f (x i) ≠ none) :
    (List.ofFn x).mapM f ≠ none := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.mapM_cons]
    cases h0 : f (x 0) with
    | none => exact (h 0 h0).elim
    | some y =>
      have ht := ih (fun i => x i.succ) (fun i => h i.succ)
      cases he : (List.ofFn (fun i : Fin n => x i.succ)).mapM f with
      | none => exact (ht he).elim
      | some ys => simp

def simplexSignedScale (radius : Rat) (x : Rat × Bool) : Rat :=
  if x.2 then -radius else radius

/-- Reference vector observation after sorting and taking adjacent spacings. -/
noncomputable def simplexReference {n : Nat} (fmt : ReleaseFormat) (radius : Rat)
    (x : Fin (n+1) → Rat × Bool) (u : Fin (n+1) → ℝ) : List ℝ :=
  List.ofFn (fun i => releaseReal fmt
    (((x i).1 : ℝ)+(simplexSignedScale radius (x i) : ℝ)*simplexDifference u i))

theorem simplexRoundDecisionFast_sound {n : Nat} (fmt : ReleaseFormat) (radius : Rat)
    (x : Fin (n+1) → Rat × Bool) (p : Fin (n+1) → UniformPrefix)
    (u : Fin (n+1) → ℝ) (d : Nat) (σ : Equiv.Perm (Fin (n+1)))
    (hd : ∀ i, (p i).length = d) (hu : ∀ i, (p i).contains (u i))
    (hσ : Monotone (u ∘ σ)) (z : List (Model fmt.val))
    (hz : simplexRoundDecisionFast fmt radius (List.ofFn x) (List.ofFn p) = some z) :
    z.map Model.toReal = simplexReference fmt radius x (u ∘ σ) := by
  unfold simplexRoundDecisionFast at hz
  rw [simplexSpacingsFast_sorted p u d σ hd hu hσ,simplexDigitSpacings_ofFn,
    simplex_zip_ofFn] at hz
  obtain ⟨y,hy,hy'⟩ := simplex_mapM_ofFn _ _ _ hz
  rw [hy,List.map_ofFn]
  unfold simplexReference
  congr 1
  funext i
  exact simplexDigitBounds_sound fmt (x i).1 (simplexSignedScale radius (x i))
    (p ∘ σ) (u ∘ σ) d (fun j => hd (σ j)) (fun j => hu (σ j)) i (y i) (hy' i)

/-- Once all rounded spacings are away from rounding boundaries, a
    common finite depth suffices for the whole vector. -/
theorem simplexRoundDecisionFast_eventual {n : Nat} (fmt : ReleaseFormat) (radius : Rat)
    (x : Fin (n+1) → Rat × Bool) (u : Fin (n+1) → ℝ) (σ : Equiv.Perm (Fin (n+1)))
    (hσ : Monotone (u ∘ σ))
    (hboundary : ∀ i, ((x i).1 : ℝ)+(simplexSignedScale radius (x i) : ℝ)*
      simplexDifference (u ∘ σ) i ∉ releaseBoundary fmt) :
    ∃ D : Nat, ∀ (p : Fin (n+1) → UniformPrefix) (d : Nat),
      D ≤ d → (∀ i, (p i).length = d) → (∀ i, (p i).contains (u i)) →
      simplexRoundDecisionFast fmt radius (List.ofFn x) (List.ofFn p) ≠ none := by
  have hc (i : Fin (n+1)) : ∃ D : Nat, ∀ (p : Fin (n+1) → UniformPrefix) (d : Nat),
      D ≤ d → (∀ j, (p j).length = d) → (∀ j, (p j).contains (u j)) →
      simplexRoundSpacing fmt (x i).1 (simplexSignedScale radius (x i))
        (simplexDigitBounds (blockSize d) (fun j => (p (σ j)).digits.val) i) ≠ none := by
    refine Fin.cases ?_ (fun j => ?_) i
    · obtain ⟨D,hD⟩ := affineDecision_eventual fmt (x 0).1
        (simplexSignedScale radius (x 0)) (u (σ 0)) (hboundary 0)
      refine ⟨D,fun p d hdd hd hu => ?_⟩
      have he := simplexDigitBounds_zero (p ∘ σ) d (fun j => hd (σ j))
      simp only [Function.comp_apply] at he
      rw [he]
      exact hD (p (σ 0)) (hu (σ 0)) (by rw [hd]; exact hdd)
    · obtain ⟨D,hD⟩ := simplex_spacing_eventual fmt (x j.succ).1
        (simplexSignedScale radius (x j.succ)) (u (σ j.castSucc)) (u (σ j.succ))
        (hboundary j.succ)
      refine ⟨D,fun p d hdd hd hu => ?_⟩
      have he := simplexDigitBounds_adjacent (p ∘ σ) d (fun i => hd (σ i)) j
      simp only [Function.comp_apply] at he
      rw [he]
      exact hD _ _ (hu _) (hu _) (by rw [hd]; exact hdd) (by rw [hd]; exact hdd)
  choose D hD using hc
  refine ⟨Finset.univ.sup D,fun p d hdd hd hu => ?_⟩
  unfold simplexRoundDecisionFast
  rw [simplexSpacingsFast_sorted p u d σ hd hu hσ,simplexDigitSpacings_ofFn,
    simplex_zip_ofFn]
  apply simplex_mapM_ofFn_eventual
  intro i
  exact hD i p d ((Finset.le_sup (f := D) (Finset.mem_univ i)).trans hdd) hd hu

private theorem simplex_shape_indexed {n : Nat} (ps : List UniformPrefix)
    (u : Fin n → ℝ) (hs : jointPrefixShape n ps)
    (hc : jointPrefixContains ps (List.ofFn u)) :
    ∃ (p : Fin n → UniformPrefix) (d : Nat),
      ps = List.ofFn p ∧ (∀ i, (p i).length = d) ∧ (∀ i, (p i).contains (u i)) := by
  obtain ⟨hlen,d,hd⟩ := hs
  let p : Fin n → UniformPrefix := fun i => ps.get (Fin.cast hlen.symm i)
  have he : ps = List.ofFn p := by
    simpa only [List.ofFn_get] using
      (List.ofFn_congr hlen (fun i => ps.get i))
  refine ⟨p,d,he,?_,?_⟩
  · intro i
    apply hd
    rw [he]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  · rw [he] at hc
    intro i
    have h := hc.get (i := i.val) (by simp) (by simp)
    simp only [List.get_ofFn] at h
    exact h

private theorem simplex_depth_eq {n : Nat} (ps : List UniformPrefix)
    (p : Fin n → UniformPrefix) (d : Nat) (he : ps = List.ofFn p)
    (hd : ∀ i, (p i).length = d) : jointPrefixDepth ps = n*d := by
  rw [he]
  unfold jointPrefixDepth
  rw [List.map_ofFn]
  have h : UniformPrefix.length ∘ p = fun _ => d := funext hd
  rw [h,List.ofFn_const,List.sum_replicate,Nat.nsmul_eq_mul]

/-- Pointwise law of the optimized sampler, for a latent vector whose
    signed spacings do not hit rounding boundaries. -/
theorem simplexRoundRetained_density {n : Nat} (fmt : ReleaseFormat) (radius : Rat)
    (x : Fin (n+1) → Rat × Bool) (u : Fin (n+1) → ℝ) (σ : Equiv.Perm (Fin (n+1)))
    (hσ : Monotone (u ∘ σ))
    (hboundary : ∀ i, ((x i).1 : ℝ)+(simplexSignedScale radius (x i) : ℝ)*
      simplexDifference (u ∘ σ) i ∉ releaseBoundary fmt)
    (ps : List UniformPrefix) (hs : jointPrefixShape (n+1) ps)
    (observe : List ℝ → ℝ≥0∞) :
    (∑' z : List (Model fmt.val) × List UniformPrefix,
      (simplexRoundRetained fmt radius (List.ofFn x) ps).law z *
        jointPrefixDensity z.2 (List.ofFn u) * observe (z.1.map Model.toReal)) =
      jointPrefixDensity ps (List.ofFn u) * observe (simplexReference fmt radius x (u ∘ σ)) := by
  obtain ⟨D,hD⟩ := simplexRoundDecisionFast_eventual fmt radius x u σ hσ hboundary
  unfold simplexRoundRetained
  apply jointPrefix_density_shape _ (simplexRoundDecisionFast_empty fmt radius (List.ofFn x))
    (n+1) (List.ofFn u) (fun qs => (n+1)*D-jointPrefixDepth qs) ?_
    (fun z => observe (z.map Model.toReal)) (observe (simplexReference fmt radius x (u ∘ σ))) ?_ ps hs
  · intro qs hshape hcontains hnone
    obtain ⟨p,d,he,hd,hu⟩ := simplex_shape_indexed qs u hshape hcontains
    have hlt : d < D := by
      by_contra hn
      apply hD p d (by omega) hd hu
      rwa [← he]
    obtain ⟨xs,rs,hr,hc⟩ := jointPrefixTape_exists qs (List.ofFn u) hcontains
    obtain ⟨_,hdepth,_,_⟩ := jointPrefixTape_spec _ _ _ _ hr
    have hdep := simplex_depth_eq qs p d he hd
    have hlen := hshape.1
    have hmul := Nat.mul_lt_mul_of_pos_left hlt (show 0 < n+1 by omega)
    refine ⟨xs,rs,hr,hc,?_⟩
    omega
  · intro qs z hshape hcontains hz
    obtain ⟨p,d,he,hd,hu⟩ := simplex_shape_indexed qs u hshape hcontains
    rw [he] at hz
    rw [simplexRoundDecisionFast_sound fmt radius x p u d σ hd hu hσ z hz]

/-- An affine image of a coordinate avoids any countable set when its
    scale is nonzero. Product Lebesgue measure is atomless in each coordinate. -/
theorem simplex_ae_affine_coord {n : Nat} (i : Fin n) (a b : ℝ)
    (hb : b ≠ 0) (S : Set ℝ) (hS : S.Countable) :
    ∀ᵐ v : Fin n → ℝ ∂volume, a+b*v i ∉ S := by
  have hinj : Function.Injective (fun t : ℝ => a+b*t) := by
    intro x y h
    exact (mul_left_cancel₀ hb (add_left_cancel h))
  have hc := hS.preimage hinj
  have h (x : (fun t : ℝ => a+b*t) ⁻¹' S) :
      ∀ᵐ v : Fin n → ℝ ∂volume, v i ≠ x.val :=
    Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℝ)) i x.val
  let _ : Countable ((fun t : ℝ => a+b*t) ⁻¹' S) := hc.to_subtype
  filter_upwards [ae_all_iff.mpr h] with v hv
  intro hs
  exact hv ⟨v i,hs⟩ rfl

/-- The cumulative transform has unit Jacobian and its left inverse is
    adjacent differences. Thus every spacing has an atomless marginal,
    including after a fixed permutation of the uniforms. -/
theorem simplex_ae_boundary {n : Nat} (fmt : ReleaseFormat) (radius : Rat)
    (hr : radius ≠ 0) (x : Fin (n+1) → Rat × Bool) :
    ∀ᵐ u : Fin (n+1) → ℝ ∂volume,
      ∀ (σ : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)),
        ((x i).1 : ℝ)+(simplexSignedScale radius (x i) : ℝ)*
          simplexDifference (u ∘ σ) i ∉ releaseBoundary fmt := by
  have h (σ : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) :
      ∀ᵐ u : Fin (n+1) → ℝ ∂volume,
        ((x i).1 : ℝ)+(simplexSignedScale radius (x i) : ℝ)*
          simplexDifference (u ∘ σ) i ∉ releaseBoundary fmt := by
    have hb : (simplexSignedScale radius (x i) : ℝ) ≠ 0 := by
      have hq : simplexSignedScale radius (x i) ≠ 0 := by
        unfold simplexSignedScale
        split <;> simp_all
      exact_mod_cast hq
    have hcoord := simplex_ae_affine_coord i ((x i).1 : ℝ)
      (simplexSignedScale radius (x i) : ℝ) hb (releaseBoundary fmt)
      (releaseBoundary_countable fmt)
    let P : (Fin (n+1) → ℝ) → Prop := fun u =>
      ((x i).1 : ℝ)+(simplexSignedScale radius (x i) : ℝ)*
        simplexDifference u i ∉ releaseBoundary fmt
    let C := Matrix.toLin' (simplexCumulativeMatrix (n+1))
    have hC := simplexCumulative_measurePreserving (n+1)
    have hpre : ∀ᵐ v : Fin (n+1) → ℝ ∂volume, P (C v) := by
      filter_upwards [hcoord] with v hv
      simpa only [P,C,simplexDifference_cumulative] using hv
    have hm : MeasurableSet {u | P u} := by
      have hm' : Measurable (fun u : Fin (n+1) → ℝ =>
          ((x i).1 : ℝ)+(simplexSignedScale radius (x i) : ℝ)*simplexDifference u i) :=
        measurable_const.add (measurable_const.mul
          ((measurable_pi_apply i).comp (simplexDifference_measurable n)))
      exact ((releaseBoundary_countable fmt).measurableSet.preimage hm').compl
    have hu : ∀ᵐ u : Fin (n+1) → ℝ ∂volume, P u := by
      rw [← hC.map_eq]
      exact (ae_map_iff hC.measurable.aemeasurable hm).2 hpre
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => ℝ) σ
    have hp := (volume_measurePreserving_piCongrLeft (fun _ : Fin (n+1) => ℝ) σ).symm
    have he (u : Fin (n+1) → ℝ) : e.symm u = u ∘ σ := by
      funext j
      have hj := congrFun (e.apply_symm_apply u) (σ j)
      rw [show e (e.symm u) (σ j) = e.symm u j from
        MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (n+1) => ℝ) σ (e.symm u) j] at hj
      exact hj
    have hh : ∀ᵐ u : Fin (n+1) → ℝ ∂volume, P (e.symm u) := by
      apply ae_of_ae_map hp.measurable.aemeasurable
      rwa [hp.map_eq]
    simpa only [P,he] using hh
  exact ae_all_iff.mpr (fun σ => ae_all_iff.mpr (h σ))

theorem simplex_initialShape (n : Nat) :
    jointPrefixShape n (List.replicate n UniformPrefix.empty) := by
  refine ⟨by simp,0,?_⟩
  intro p hp
  have he : p = UniformPrefix.empty := List.eq_of_mem_replicate hp
  rw [he]
  rfl

theorem simplex_initialDensity {n : Nat} (u : Fin n → ℝ) :
    jointPrefixDensity (List.replicate n UniformPrefix.empty) (List.ofFn u) =
      if ∀ i, 0 ≤ u i ∧ u i < 1 then 1 else 0 := by
  classical
  have hc : jointPrefixContains (List.replicate n UniformPrefix.empty) (List.ofFn u) ↔
      ∀ i, 0 ≤ u i ∧ u i < 1 := by
    rw [← List.ofFn_const]
    constructor
    · intro h i
      have he := h.get (i := i.val) (by simp) (by simp)
      simp only [List.get_ofFn] at he
      change UniformPrefix.empty.contains (u i) at he
      simpa [UniformPrefix.contains,UniformPrefix.empty,blockSize] using he
    · intro h
      apply List.forall₂_of_length_eq_of_get (by simp)
      intro i h₁ h₂
      simp only [List.get_ofFn]
      change UniformPrefix.empty.contains (u ⟨i,by simpa using h₂⟩)
      simpa [UniformPrefix.contains,UniformPrefix.empty,blockSize] using h ⟨i,by simpa using h₂⟩
  have hd : jointPrefixDepth (List.replicate n UniformPrefix.empty) = 0 := by
    simp [jointPrefixDepth,UniformPrefix.empty]
  simp [jointPrefixDensity,hc,hd,blockSize]

/-- A fixed-sign release is the pushforward of the constant density on
    the positive simplex. The observation is required to be measurable
    only after the affine, rounded reference map. -/
theorem simplexRoundRetained_integral {n : Nat} (fmt : ReleaseFormat) (radius : Rat)
    (hr : radius ≠ 0) (x : Fin (n+1) → Rat × Bool)
    (observe : List ℝ → ℝ≥0∞)
    (hf : Measurable (fun v : Fin (n+1) → ℝ =>
      observe (List.ofFn (fun i => releaseReal fmt
        (((x i).1 : ℝ)+(simplexSignedScale radius (x i) : ℝ)*v i))))) :
    (∑' z : List (Model fmt.val) × List UniformPrefix,
      (simplexRoundRetained fmt radius (List.ofFn x)
        (List.replicate (n+1) UniformPrefix.empty)).law z *
        observe (z.1.map Model.toReal)) =
      (Fintype.card (Equiv.Perm (Fin (n+1))) : ℝ≥0∞) *
        ∫⁻ v, (simplexOpen n).indicator (fun v =>
          observe (List.ofFn (fun i => releaseReal fmt
            (((x i).1 : ℝ)+(simplexSignedScale radius (x i) : ℝ)*v i)))) v := by
  classical
  let _ : Countable (Model fmt.val) := Function.Injective.countable Model.toNatBits_injective
  let ps := List.replicate (n+1) UniformPrefix.empty
  let f (v : Fin (n+1) → ℝ) := observe (List.ofFn (fun i => releaseReal fmt
    (((x i).1 : ℝ)+(simplexSignedScale radius (x i) : ℝ)*v i)))
  let F (u : Fin (n+1) → ℝ) := ∑ σ : Equiv.Perm (Fin (n+1)),
    if StrictMono (u ∘ σ) then f (simplexDifference (u ∘ σ)) else 0
  let a := simplexRoundRetained fmt radius (List.ofFn x) ps
  have hlen (z : List (Model fmt.val) × List UniformPrefix) (hz : z.2.length ≠ n+1) :
      a.law z = 0 :=
    jointPrefixShape_law_zero _ (simplexRoundDecisionFast_empty fmt radius (List.ofFn x))
      _ ps (simplex_initialShape _) z (fun h => hz h.1)
  have hF (u : Fin (n+1) → ℝ) (σ : Equiv.Perm (Fin (n+1))) (hσ : StrictMono (u ∘ σ))
      (huniq : ∀ τ : Equiv.Perm (Fin (n+1)), StrictMono (u ∘ τ) → τ = σ) :
      F u = f (simplexDifference (u ∘ σ)) := by
    unfold F
    rw [Finset.sum_eq_single σ]
    · simp [hσ]
    · intro τ _ hne
      simp [show ¬StrictMono (u ∘ τ) from fun h => hne (huniq τ h)]
    · simp
  have hp : ∀ᵐ u : Fin (n+1) → ℝ ∂volume,
      (∑' z : List (Model fmt.val) × List UniformPrefix,
        a.law z * jointPrefixDensity z.2 (List.ofFn u) * observe (z.1.map Model.toReal)) =
          jointPrefixDensity ps (List.ofFn u) * F u := by
    filter_upwards [simplex_ae_order_exists_unique (n+1),
      simplex_ae_boundary fmt radius hr x] with u hu hb
    obtain ⟨σ,hσ,huniq⟩ := hu
    rw [hF u σ hσ huniq]
    exact simplexRoundRetained_density fmt radius x u σ hσ.monotone (hb σ)
      ps (simplex_initialShape _) observe
  have hordered (u : Fin (n+1) → ℝ) (σ : Equiv.Perm (Fin (n+1)))
      (hσ : StrictMono (u ∘ σ)) :
      jointPrefixDensity ps (List.ofFn u) * F u =
        jointPrefixDensity ps (List.ofFn (u ∘ σ)) * f (simplexDifference (u ∘ σ)) := by
    have hinj : Function.Injective u := by
      intro i j h
      have he : (u ∘ σ) (σ.symm i) = (u ∘ σ) (σ.symm j) := by simpa using h
      exact σ.symm.injective (hσ.injective he)
    obtain ⟨τ,ht,huniq⟩ := simplex_order_exists_unique u (fun i j h => hinj h)
    have he : F u = f (simplexDifference (u ∘ σ)) := by
      apply hF u σ hσ
      intro ρ hρ
      exact (huniq ρ hρ).trans (huniq σ hσ).symm
    rw [he]
    congr 1
    dsimp [ps]
    rw [simplex_initialDensity,simplex_initialDensity]
    congr 1
    apply propext
    constructor
    · intro h i
      exact h (σ i)
    · intro h i
      simpa using h (σ.symm i)
  have hm : Measurable (fun u : Fin (n+1) → ℝ =>
      jointPrefixDensity ps (List.ofFn u) * f (simplexDifference u)) :=
    (jointPrefixDensity_measurable _ ps).mul (hf.comp (simplexDifference_measurable n))
  calc
    _ = ∫⁻ u : Fin (n+1) → ℝ, jointPrefixDensity ps (List.ofFn u) * F u :=
      jointPrefix_integral a _ ps (fun z => observe (z.map Model.toReal)) F hlen hp
    _ = (Fintype.card (Equiv.Perm (Fin (n+1))) : ℝ≥0∞) *
        ∫⁻ u, ({u : Fin (n+1) → ℝ | StrictMono u} : Set _).indicator
          (fun u => jointPrefixDensity ps (List.ofFn u) * f (simplexDifference u)) u :=
      simplex_ordered_integral _ _ hm hordered
    _ = (Fintype.card (Equiv.Perm (Fin (n+1))) : ℝ≥0∞) *
        ∫⁻ u, (simplexChamber n).indicator (fun u => f (simplexDifference u)) u := by
      congr 1
      have hz : ∀ᵐ u : Fin (n+1) → ℝ ∂volume, ∀ i, u i ≠ 0 :=
        ae_all_iff.mpr (fun i => Measure.ae_eval_ne (fun _ : Fin (n+1) => (volume : Measure ℝ)) i 0)
      apply lintegral_congr_ae
      filter_upwards [hz] with u hu
      by_cases hσ : StrictMono u <;> by_cases hb : ∀ i, 0 ≤ u i ∧ u i < 1
      · have hpos : ∀ i, 0 < u i ∧ u i < 1 :=
          fun i => ⟨lt_of_le_of_ne (hb i).1 (Ne.symm (hu i)),(hb i).2⟩
        have hden : jointPrefixDensity ps (List.ofFn u) = 1 := by
          dsimp only [ps]
          rw [simplex_initialDensity,ite_eq_left hb]
        rw [Set.indicator_of_mem hσ,hden,one_mul,
          Set.indicator_of_mem (show u ∈ simplexChamber n from ⟨hσ,hpos⟩)]
      · have hn : ¬ ∀ i, 0 < u i ∧ u i < 1 := fun h =>
          hb (fun i => ⟨(h i).1.le,(h i).2⟩)
        have hden : jointPrefixDensity ps (List.ofFn u) = 0 := by
          dsimp only [ps]
          rw [simplex_initialDensity,ite_eq_right hb]
        rw [Set.indicator_of_mem hσ,hden,zero_mul,
          Set.indicator_of_notMem (fun h : u ∈ simplexChamber n => hn h.2)]
      · simp [hσ,simplexChamber]
      · simp [hσ,simplexChamber]
    _ = _ := by rw [simplex_chamber_integral f hf]

/-- Each sign choice is a volume-preserving reflection of the simplex. -/
def simplexSign {n : Nat} (b : Fin n → Bool) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if b i then -v i else v i

theorem simplexSign_measurePreserving {n : Nat} (b : Fin n → Bool) :
    MeasurePreserving (simplexSign b) volume volume := by
  let d : Fin n → ℝ := fun i => if b i then -1 else 1
  let M := Matrix.diagonal d
  have he : (Matrix.toLin' M : (Fin n → ℝ) → (Fin n → ℝ)) = simplexSign b := by
    funext v i
    rw [Matrix.toLin'_apply',Matrix.mulVecLin_apply,Matrix.mulVec, dotProduct]
    simp only [M,Matrix.diagonal_apply]
    rw [Finset.sum_eq_single i]
    · cases h : b i <;> simp [d,simplexSign,h]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hdet : |M.det| = 1 := by
    rw [Matrix.det_diagonal,Finset.abs_prod]
    apply Finset.prod_eq_one
    intro i _
    cases h : b i <;> simp [d,h]
  have hn : M.det ≠ 0 := by
    intro h
    rw [h,abs_zero] at hdet
    norm_num at hdet
  rw [← he]
  refine ⟨(LinearMap.continuous_on_pi _).measurable,?_⟩
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hn,abs_inv,hdet]
  simp

def simplexBallOpen (n : Nat) : Set (Fin (n+1) → ℝ) :=
  {v | (∑ i, |v i|) < 1}

def simplexOrthant (n : Nat) (b : Fin (n+1) → Bool) : Set (Fin (n+1) → ℝ) :=
  {v | v ∈ simplexBallOpen n ∧ ∀ i, if b i then v i < 0 else 0 < v i}

theorem simplexSign_mem_orthant {n : Nat} (b : Fin (n+1) → Bool) (v : Fin (n+1) → ℝ) :
    simplexSign b v ∈ simplexOrthant n b ↔ v ∈ simplexOpen n := by
  have hpos : (∀ i, if b i then simplexSign b v i < 0 else 0 < simplexSign b v i) ↔
      ∀ i, 0 < v i := by
    constructor <;> intro h i <;> specialize h i <;> cases hb : b i <;>
      simpa [simplexSign,hb] using h
  have habs (i : Fin (n+1)) : |simplexSign b v i| = |v i| := by
    cases h : b i <;> simp [simplexSign,h]
  change ((∑ i, |simplexSign b v i|) < 1 ∧ _) ↔
    (∀ i, 0 < v i) ∧ (∑ i, v i) < 1
  simp_rw [habs]
  rw [hpos]
  constructor
  · rintro ⟨hs,hp⟩
    refine ⟨hp,?_⟩
    simpa only [abs_of_pos (hp _)] using hs
  · rintro ⟨hp,hs⟩
    exact ⟨by simpa only [abs_of_pos (hp _)] using hs,hp⟩

theorem simplexOrthant_measurable (n : Nat) (b : Fin (n+1) → Bool) :
    MeasurableSet (simplexOrthant n b) := by
  have he : simplexOrthant n b = simplexBallOpen n ∩
      ⋂ i : Fin (n+1), {v | if b i then v i < 0 else 0 < v i} := by
    ext v
    simp [simplexOrthant]
  rw [he]
  apply MeasurableSet.inter
  · exact measurableSet_lt
      (Finset.measurable_fun_sum _ (fun i _ =>
        continuous_abs.measurable.comp (measurable_pi_apply i))) measurable_const
  · apply MeasurableSet.iInter
    intro i
    cases h : b i
    · simpa only [h,Bool.false_eq_true,ite_false] using
        measurableSet_lt (measurable_const (a := (0 : ℝ))) (measurable_pi_apply i)
    · simpa only [h,ite_true] using
        measurableSet_lt (measurable_pi_apply i) (measurable_const (a := (0 : ℝ)))

theorem simplexSign_integral {n : Nat} (b : Fin (n+1) → Bool)
    (f : (Fin (n+1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ v, (simplexOpen n).indicator (fun v => f (simplexSign b v)) v) =
      ∫⁻ u, (simplexOrthant n b).indicator f u := by
  rw [← (simplexSign_measurePreserving b).lintegral_comp
    (hf.indicator (simplexOrthant_measurable n b))]
  apply lintegral_congr
  intro v
  by_cases h : v ∈ simplexOpen n
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem ((simplexSign_mem_orthant b v).2 h)]
  · rw [Set.indicator_of_notMem h,
      Set.indicator_of_notMem (fun h' => h ((simplexSign_mem_orthant b v).1 h'))]

/-- Summing the reflected simplex integrals covers the entire open L1
    ball, except for coordinate hyperplanes of volume zero. -/
theorem simplex_signed_integral {n : Nat} (f : (Fin (n+1) → ℝ) → ℝ≥0∞)
    (hf : Measurable f) :
    (∑ b : Fin (n+1) → Bool,
      ∫⁻ v, (simplexOpen n).indicator (fun v => f (simplexSign b v)) v) =
      ∫⁻ v, (simplexBallOpen n).indicator f v := by
  classical
  simp_rw [simplexSign_integral _ f hf]
  rw [← lintegral_finsetSum Finset.univ (fun b _ => hf.indicator (simplexOrthant_measurable n b))]
  apply lintegral_congr_ae
  have hz : ∀ᵐ v : Fin (n+1) → ℝ ∂volume, ∀ i, v i ≠ 0 :=
    ae_all_iff.mpr (fun i => Measure.ae_eval_ne (fun _ : Fin (n+1) => (volume : Measure ℝ)) i 0)
  filter_upwards [hz] with v hv
  by_cases h : v ∈ simplexBallOpen n
  · let b : Fin (n+1) → Bool := fun i => decide (v i < 0)
    have hb : v ∈ simplexOrthant n b := by
      refine ⟨h,?_⟩
      intro i
      by_cases hi : v i < 0
      · simp [b,hi]
      · simp [b,hi,lt_of_le_of_ne (le_of_not_gt hi) (Ne.symm (hv i))]
    rw [Finset.sum_eq_single b,Set.indicator_of_mem hb,Set.indicator_of_mem h]
    · intro c _ hne
      apply Set.indicator_of_notMem
      intro hc
      apply hne
      funext i
      have hi := hc.2 i
      cases he : c i
      · have hp : 0 < v i := by simpa [he] using hi
        simp [b,not_lt.mpr hp.le]
      · have hn : v i < 0 := by simpa [he] using hi
        simp [b,hn]
    · simp
  · rw [Set.indicator_of_notMem h]
    apply Finset.sum_eq_zero
    intro b _
    exact Set.indicator_of_notMem (fun hb : v ∈ simplexOrthant n b => h hb.1) _

/-- The existing independent-coordinate law gives a uniform sign vector. -/
theorem simplexCoin_law (b : Bool) :
    (expTrial 1 2 (by decide) 0).law b = (1/2 : ℝ≥0∞) := by
  cases b
  · rw [expTrial_false 1 2 (by decide) (by decide) 0]
    norm_num
  · rw [expTrial_true 1 2 (by decide) (by decide) 0]
    norm_num

theorem simplexSignPair_law (a c : Rat) (b : Bool) :
    (map (fun t => (a,t)) (expTrial 1 2 (by decide) 0)).law (c,b) =
      if c = a then (1/2 : ℝ≥0∞) else 0 := by
  classical
  unfold map
  rw [law_bind,tsum_eq_single b]
  · simp [law_pure,simplexCoin_law,Prod.mk.injEq]
  · intro t ht
    have he : (c,b) ≠ (a,t) := fun h => ht (congrArg Prod.snd h).symm
    simp [law_pure,he]

theorem simplexSignPairs_law {n : Nat} (x y : Fin n → Rat)
    (b : Fin n → Bool) :
    (traverse (fun a => map (fun t => (a,t)) (expTrial 1 2 (by decide) 0))
      (List.ofFn x)).law (List.ofFn (fun i => (y i,b i))) =
      if y = x then (1/2 : ℝ≥0∞)^n else 0 := by
  classical
  rw [show (traverse (fun a => map (fun t => (a,t)) (expTrial 1 2 (by decide) 0))
      (List.ofFn x)).law (List.ofFn (fun i => (y i,b i))) =
      ∏ i, (map (fun t => (x i,t)) (expTrial 1 2 (by decide) 0)).law (y i,b i)
    from vectorNoise_fin _ x _]
  simp_rw [simplexSignPair_law]
  by_cases h : y = x
  · subst y
    simp
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem simplexSignPairs_length_zero (xs : List Rat) (ys : List (Rat × Bool))
    (h : xs.length ≠ ys.length) :
    (traverse (fun a => map (fun t => (a,t)) (expTrial 1 2 (by decide) 0)) xs).law ys = 0 :=
  vectorNoise_length_zero _ xs ys h

/-- A law weighted by an observation is unchanged by dropping the retained
    prefix cell. This is just the bind law for deterministic projection. -/
theorem simplex_project_observation {A S : Type} (p : Sampler (A × S))
    (g : A → ℝ≥0∞) :
    (∑' a, (map Prod.fst p).law a * g a) =
      ∑' z : A × S, p.law z * g z.1 := by
  classical
  unfold map
  simp only [law_bind,← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  apply tsum_congr
  intro z
  simp only [law_pure,mul_assoc]
  rw [tsum_eq_single z.1]
  · simp
  · intro a ha
    simp [ha]

/-- The sign sampler is supported exactly on the signed versions of the
    original locations. Express its law as a finite sum without indexing
    by arbitrary lists or by arbitrary rational locations. -/
theorem simplex_sign_expectation {n : Nat} (x : Fin n → Rat)
    (g : List (Rat × Bool) → ℝ≥0∞) :
    (∑' ys, (traverse (fun a => map (fun t => (a,t)) (expTrial 1 2 (by decide) 0))
      (List.ofFn x)).law ys * g ys) =
      (1/2 : ℝ≥0∞)^n * ∑ b : Fin n → Bool, g (List.ofFn (fun i => (x i,b i))) := by
  classical
  let P := traverse (fun a => map (fun t => (a,t)) (expTrial 1 2 (by decide) 0)) (List.ofFn x)
  let e (b : Fin n → Bool) := List.ofFn (fun i => (x i,b i))
  have hi : Function.Injective e := by
    intro b c h
    funext i
    have h' := congrArg (fun l : List (Rat × Bool) => l[ i.val ]?) h
    simpa [e] using h'
  have hout (ys : List (Rat × Bool)) (hy : ys ∉ Set.range e) : P.law ys = 0 := by
    by_cases hl : ys.length = n
    · let y : Fin n → Rat × Bool := fun i => ys.get (Fin.cast hl.symm i)
      have he : ys = List.ofFn y := by
        simpa only [List.ofFn_get] using (List.ofFn_congr hl (fun i => ys.get i))
      rw [he]
      change P.law (List.ofFn (fun i => ((y i).1,(y i).2))) = 0
      have hn : (fun i => (y i).1) ≠ x := by
        intro h
        apply hy
        refine ⟨fun i => (y i).2,?_⟩
        rw [he]
        unfold e
        congr 1
        funext i
        exact Prod.ext (congrFun h i).symm rfl
      exact (simplexSignPairs_law x (fun i => (y i).1) (fun i => (y i).2)).trans
        (ite_eq_right hn)
    · exact simplexSignPairs_length_zero _ _ (by simpa [eq_comm] using hl)
  have heq : (∑' ys, P.law ys * g ys) = ∑' b : Fin n → Bool, P.law (e b) * g (e b) := by
    symm
    refine hi.tsum_eq (f := fun ys => P.law ys * g ys) ?_
    intro ys hy
    by_contra hn
    exact hy (show P.law ys * g ys = 0 by rw [hout ys hn,zero_mul])
  rw [heq,tsum_fintype,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [show P.law (e b) = (1/2 : ℝ≥0∞)^n by
    simpa [P,e] using simplexSignPairs_law x x b]

/-- Complete executable uniform-ball observation law. The radius is kept
    in the observation so the remaining geometric scaling is independent
    of the rounding implementation. -/
theorem simplexBallReleaseFast_integral {n : Nat} (fmt : ReleaseFormat) (radius : Rat)
    (hr : radius ≠ 0) (x : Fin (n+1) → Rat)
    (observe : List ℝ → ℝ≥0∞)
    (hf : Measurable (fun v : Fin (n+1) → ℝ =>
      observe (List.ofFn (fun i => releaseReal fmt ((x i : ℝ)+(radius : ℝ)*v i))))) :
    (∑' z : List (Model fmt.val),
      (simplexBallReleaseFast fmt radius (List.ofFn x)).law z * observe (z.map Model.toReal)) =
      ((1/2 : ℝ≥0∞)^(n+1) * (Fintype.card (Equiv.Perm (Fin (n+1))) : ℝ≥0∞)) *
        ∫⁻ v, (simplexBallOpen n).indicator (fun v =>
          observe (List.ofFn (fun i => releaseReal fmt ((x i : ℝ)+(radius : ℝ)*v i)))) v := by
  classical
  let f (v : Fin (n+1) → ℝ) :=
    observe (List.ofFn (fun i => releaseReal fmt ((x i : ℝ)+(radius : ℝ)*v i)))
  let g (ys : List (Rat × Bool)) :=
    ∑' z : List (Model fmt.val) × List UniformPrefix,
      (simplexRoundRetained fmt radius ys (List.replicate ys.length UniformPrefix.empty)).law z *
        observe (z.1.map Model.toReal)
  have hsign (b : Fin (n+1) → Bool) :
      g (List.ofFn (fun i => (x i,b i))) =
        (Fintype.card (Equiv.Perm (Fin (n+1))) : ℝ≥0∞) *
          ∫⁻ v, (simplexOpen n).indicator (fun v => f (simplexSign b v)) v := by
    have he (v : Fin (n+1) → ℝ) :
        observe (List.ofFn (fun i => releaseReal fmt
          ((x i : ℝ)+(simplexSignedScale radius (x i,b i) : ℝ)*v i))) =
          f (simplexSign b v) := by
      unfold f
      congr 1
      congr 1
      funext i
      cases h : b i <;> simp [simplexSignedScale,simplexSign,h]
    have hm : Measurable (fun v : Fin (n+1) → ℝ =>
        observe (List.ofFn (fun i => releaseReal fmt
          ((x i : ℝ)+(simplexSignedScale radius (x i,b i) : ℝ)*v i)))) := by
      simp_rw [he]
      exact hf.comp (simplexSign_measurePreserving b).measurable
    have h := simplexRoundRetained_integral fmt radius hr (fun i => (x i,b i)) observe hm
    simp only [g,List.length_ofFn] at ⊢
    simpa only [he] using h
  unfold simplexBallReleaseFast
  simp only [law_bind,← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  simp_rw [mul_assoc,ENNReal.tsum_mul_left]
  have hg (ys : List (Rat × Bool)) :
      (∑' z : List (Model fmt.val),
        (map Prod.fst (simplexRoundRetained fmt radius ys
          (List.replicate ys.length UniformPrefix.empty))).law z * observe (z.map Model.toReal)) =
        g ys :=
    simplex_project_observation _ _
  simp_rw [hg]
  rw [simplex_sign_expectation x g]
  simp_rw [hsign]
  rw [← Finset.mul_sum,simplex_signed_integral f hf]

/-- Scaling the unit ball by a positive radius multiplies volume by
    radius to the dimension. No explicit formula for the ball's volume
    is needed by the privacy comparison. -/
theorem simplexScale_integral {n : Nat} (R : ℝ) (hR : 0 < R)
    (f : (Fin n → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ v : Fin n → ℝ, f (fun i => R*v i)) =
      ENNReal.ofReal (R^n)⁻¹ * ∫⁻ u, f u := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun _ => R)
  have he : (Matrix.toLin' M : (Fin n → ℝ) → (Fin n → ℝ)) = fun v i => R*v i := by
    funext v i
    rw [Matrix.toLin'_apply',Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
    simp only [M,Matrix.diagonal_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hd : M.det = R^n := by simp [M,Matrix.det_diagonal]
  have hn : M.det ≠ 0 := by rw [hd]; positivity
  have heq : (fun v : Fin n → ℝ => f (fun i => R*v i)) = fun v => f (Matrix.toLin' M v) := by
    funext v
    rw [congrFun he v]
  rw [heq,← lintegral_map hf (LinearMap.continuous_on_pi _).measurable,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hn,hd,abs_of_pos (inv_pos.mpr (pow_pos hR _)),
    lintegral_smul_measure]
  rfl

def simplexBallRadius (n : Nat) (R : ℝ) : Set (Fin (n+1) → ℝ) :=
  {u | (∑ i, |u i|) < R}

theorem simplexBallRadius_measurable (n : Nat) (R : ℝ) :
    MeasurableSet (simplexBallRadius n R) :=
  measurableSet_lt (Finset.measurable_fun_sum _ (fun i _ =>
    continuous_abs.measurable.comp (measurable_pi_apply i))) measurable_const

theorem simplexBall_scale {n : Nat} (R : ℝ) (hR : 0 < R)
    (f : (Fin (n+1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ v, (simplexBallOpen n).indicator (fun v => f (fun i => R*v i)) v) =
      ENNReal.ofReal (R^(n+1))⁻¹ * ∫⁻ u, (simplexBallRadius n R).indicator f u := by
  rw [← simplexScale_integral R hR _ (hf.indicator (simplexBallRadius_measurable n R))]
  apply lintegral_congr
  intro v
  have he : (fun i => R*v i) ∈ simplexBallRadius n R ↔ v ∈ simplexBallOpen n := by
    change (∑ i, |R*v i|) < R ↔ (∑ i, |v i|) < 1
    simp_rw [abs_mul,abs_of_pos hR,← Finset.mul_sum]
    constructor
    · intro h
      by_contra hn
      have hh := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hR.le
      linarith
    · intro h
      have hh := mul_lt_mul_of_pos_left h hR
      linarith
  by_cases hv : v ∈ simplexBallOpen n
  · rw [Set.indicator_of_mem hv,Set.indicator_of_mem (he.mpr hv)]
  · rw [Set.indicator_of_notMem hv,Set.indicator_of_notMem (fun h => hv (he.mp h))]

/-- The geometric inclusion underlying the conditional L1 privacy bound.
    The same lemma is valid for any nonnegative measurable observation,
    including arbitrary rounding or deterministic coordinates. -/
theorem simplexBall_translate {n : Nat} (R S : ℝ) (v : Fin (n+1) → ℝ)
    (hv : ∑ i, |v i| ≤ S-R)
    (f : (Fin (n+1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u, (simplexBallRadius n R).indicator (fun u => f (u+v)) u) ≤
      ∫⁻ u, (simplexBallRadius n S).indicator f u := by
  have hp : MeasurePreserving (fun u : Fin (n+1) → ℝ => u+v) volume volume :=
    volume_preserving_pi (fun i => measurePreserving_add_right volume (v i))
  rw [← hp.lintegral_comp (hf.indicator (simplexBallRadius_measurable n S))]
  apply lintegral_mono
  intro u
  change (simplexBallRadius n R).indicator (fun u => f (u+v)) u ≤
    (simplexBallRadius n S).indicator f (u+v)
  by_cases hu : u ∈ simplexBallRadius n R
  · have hsum : ∑ i, |(u+v) i| ≤ (∑ i, |u i|)+(∑ i, |v i|) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ => abs_add_le _ _)
    have hu' : ∑ i, |u i| < R := hu
    have hs : u+v ∈ simplexBallRadius n S := by
      change (∑ i, |(u+v) i|) < S
      linarith
    rw [Set.indicator_of_mem hu,Set.indicator_of_mem hs]
  · rw [Set.indicator_of_notMem hu]
    exact zero_le

/-- The observation comparison is independent of the representation of
    the released coordinates. The radial mixture cancels this ratio. -/
theorem simplexBallReleaseFast_observation_le {n : Nat} (fmt : ReleaseFormat)
    (R S : Rat) (hR : 0 < R) (hS : 0 < S) (x y : Fin (n+1) → Rat)
    (hxy : ∑ i, |(x i : ℝ)-(y i : ℝ)| ≤ (S : ℝ)-(R : ℝ))
    (observe : List ℝ → ℝ≥0∞)
    (hf : Measurable (fun u : Fin (n+1) → ℝ =>
      observe (List.ofFn (fun i => releaseReal fmt ((y i : ℝ)+u i))))) :
    (∑' z : List (Model fmt.val),
      (simplexBallReleaseFast fmt R (List.ofFn x)).law z * observe (z.map Model.toReal)) ≤
      (ENNReal.ofReal ((S : ℝ)/(R : ℝ)))^(n+1) *
        (∑' z : List (Model fmt.val),
          (simplexBallReleaseFast fmt S (List.ofFn y)).law z * observe (z.map Model.toReal)) := by
  let f (u : Fin (n+1) → ℝ) := observe (List.ofFn (fun i => releaseReal fmt ((y i : ℝ)+u i)))
  let v : Fin (n+1) → ℝ := fun i => (x i : ℝ)-(y i : ℝ)
  let C : ℝ≥0∞ := (1/2 : ℝ≥0∞)^(n+1) * (Fintype.card (Equiv.Perm (Fin (n+1))) : ℝ≥0∞)
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hS' : 0 < (S : ℝ) := by exact_mod_cast hS
  have hshift (u : Fin (n+1) → ℝ) :
      observe (List.ofFn (fun i => releaseReal fmt ((x i : ℝ)+u i))) = f (u+v) := by
    unfold f
    congr 1
    congr 1
    funext i
    congr 1
    change (x i : ℝ)+u i = (y i : ℝ)+(u i+((x i : ℝ)-(y i : ℝ)))
    ring
  have hmf : Measurable (fun u : Fin (n+1) → ℝ => f (u+v)) :=
    hf.comp (measurable_id.add measurable_const)
  have hscale (a : ℝ) : Measurable (fun u : Fin (n+1) → ℝ => fun i => a*u i) :=
    measurable_pi_iff.mpr (fun i => measurable_const.mul (measurable_pi_apply i))
  have hx : Measurable (fun u : Fin (n+1) → ℝ =>
      observe (List.ofFn (fun i => releaseReal fmt ((x i : ℝ)+(R : ℝ)*u i)))) := by
    have he : (fun u : Fin (n+1) → ℝ =>
        observe (List.ofFn (fun i => releaseReal fmt ((x i : ℝ)+(R : ℝ)*u i)))) =
          fun u => f ((fun i => (R : ℝ)*u i)+v) := by
      funext u
      exact hshift _
    rw [he]
    exact hmf.comp (hscale _)
  have hy : Measurable (fun u : Fin (n+1) → ℝ =>
      observe (List.ofFn (fun i => releaseReal fmt ((y i : ℝ)+(S : ℝ)*u i)))) :=
    hf.comp (hscale _)
  rw [simplexBallReleaseFast_integral fmt R hR.ne' x observe hx,
    simplexBallReleaseFast_integral fmt S hS.ne' y observe hy]
  change C * (∫⁻ u, (simplexBallOpen n).indicator
      (fun u => observe (List.ofFn (fun i => releaseReal fmt ((x i : ℝ)+(R : ℝ)*u i)))) u) ≤
    (ENNReal.ofReal ((S : ℝ)/(R : ℝ)))^(n+1) *
      (C * ∫⁻ u, (simplexBallOpen n).indicator (fun u => f (fun i => (S : ℝ)*u i)) u)
  have hx' : (fun u : Fin (n+1) → ℝ =>
      observe (List.ofFn (fun i => releaseReal fmt ((x i : ℝ)+(R : ℝ)*u i)))) =
        fun u => f ((fun i => (R : ℝ)*u i)+v) := by
    funext u
    exact hshift _
  rw [hx',simplexBall_scale (R : ℝ) hR' (fun u => f (u+v)) hmf,
    simplexBall_scale (S : ℝ) hS' f hf]
  have hc : ENNReal.ofReal ((R : ℝ)^(n+1))⁻¹ =
      (ENNReal.ofReal ((S : ℝ)/(R : ℝ)))^(n+1) *
        ENNReal.ofReal ((S : ℝ)^(n+1))⁻¹ := by
    rw [← ENNReal.ofReal_pow (div_nonneg hS'.le hR'.le),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_pow]
    field_simp
  calc
    _ ≤ C * (ENNReal.ofReal ((R : ℝ)^(n+1))⁻¹ *
        ∫⁻ u, (simplexBallRadius n (S : ℝ)).indicator f u) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (simplexBall_translate (R : ℝ) (S : ℝ) v hxy f hf))
    _ = _ := by rw [hc]; ac_rfl

/-- Every successful rounding decision produces canonical release words. -/
theorem simplexRoundDecision_range (fmt : ReleaseFormat) (radius : Rat)
    (xs : List (Rat × Bool)) (ps : List UniformPrefix) (zs : List (Model fmt.val))
    (h : simplexRoundDecisionFast fmt radius xs ps = some zs) :
    ∀ z ∈ zs, z ∈ Set.range (roundRelease fmt) := by
  let f (p : (Rat × Bool) × (Rat × Rat)) :=
    simplexRoundSpacing fmt p.1.1 (if p.1.2 then -radius else radius) p.2
  have hf (p : (Rat × Bool) × (Rat × Rat)) (z : Model fmt.val)
      (hz : f p = some z) : z ∈ Set.range (roundRelease fmt) := by
    have hinterval (lo hi : Rat) (h : roundReleaseInterval fmt lo hi = some z) :
        z ∈ Set.range (roundRelease fmt) := by
      change (if roundRelease fmt lo = roundRelease fmt hi then some (roundRelease fmt lo) else none) = some z at h
      split at h
      · exact ⟨lo,Option.some.inj h⟩
      · contradiction
    exact hinterval _ _ hz
  have hm (ws : List ((Rat × Bool) × (Rat × Rat))) (ys : List (Model fmt.val))
      (hy : ws.mapM f = some ys) : ∀ z ∈ ys, z ∈ Set.range (roundRelease fmt) := by
    induction ws generalizing ys with
    | nil =>
      simp at hy
      subst ys
      simp
    | cons w ws ih =>
      rw [List.mapM_cons] at hy
      cases hw : f w with
      | none => simp [hw] at hy
      | some a =>
        cases ht : ws.mapM f with
        | none => simp [hw,ht] at hy
        | some as =>
          have he : a::as = ys := by simpa [hw,ht] using hy
          subst ys
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hf w z hw
          · exact ih as ht z hz
  exact hm _ _ h

theorem simplexRoundRetained_range (fmt : ReleaseFormat) (radius : Rat)
    (locations : List (Rat × Bool)) (ps qs : List UniformPrefix)
    (zs : List (Model fmt.val)) (xs : List Sampling.Byte)
    (h : (simplexRoundRetained fmt radius locations ps).logical xs = some ((zs,qs),[])) :
    ∀ z ∈ zs, z ∈ Set.range (roundRelease fmt) := by
  unfold simplexRoundRetained at h
  rw [refineUntil_step] at h
  cases hd : simplexRoundDecisionFast fmt radius locations ps with
  | some ys =>
    rw [hd] at h
    have he : ys = zs := congrArg (fun t => t.1.1) (Option.some.inj h)
    exact he ▸ simplexRoundDecision_range fmt radius locations ps ys hd
  | none =>
    rw [hd,jointPrefixTape_eq] at h
    cases ht : jointPrefixTape ps xs with
    | none => simp [ht] at h
    | some t =>
      obtain ⟨p,tail⟩ := t
      have hr : (simplexRoundRetained fmt radius locations p).logical tail = some ((zs,qs),[]) := by
        simpa [ht,simplexRoundRetained] using h
      obtain ⟨_,_,hbytes,_⟩ := jointPrefixTape_spec _ _ _ _ ht
      have hpos : 0 < ps.length := by
        cases ps with
        | nil => exact (simplexRoundDecisionFast_empty fmt radius locations hd).elim
        | cons p ps => simp
      have hlt : tail.length < xs.length := by omega
      exact simplexRoundRetained_range fmt radius locations p qs zs tail hr
termination_by xs.length

theorem simplexBallReleaseFast_outside (fmt : ReleaseFormat) (R : Rat)
    (xs : List Rat) (zs : List (Model fmt.val))
    (hz : ¬ ∀ z ∈ zs, z ∈ Set.range (roundRelease fmt)) :
    (simplexBallReleaseFast fmt R xs).law zs = 0 := by
  classical
  unfold simplexBallReleaseFast map
  simp only [law_bind]
  apply tsum_eq_zero_iff.mpr
  intro ys
  rw [show (∑' q : List (Model fmt.val) × List UniformPrefix,
      (simplexRoundRetained fmt R ys (List.replicate ys.length UniformPrefix.empty)).law q *
        (pure q.1).law zs) = 0 by
    apply tsum_eq_zero_iff.mpr
    intro q
    by_cases he : zs = q.1
    · have hout : (simplexRoundRetained fmt R ys
          (List.replicate ys.length UniformPrefix.empty)).law q = 0 := by
        unfold law Sampling.denote
        apply tsum_eq_zero_iff.mpr
        intro t
        exact (hz (he.symm ▸ simplexRoundRetained_range fmt R ys _ q.2 q.1 t.val t.property)).elim
      rw [hout,zero_mul]
    · simp [law_pure,he],mul_zero]

/-- Canonical word lists can be recovered from their real observations. -/
theorem simplexBallReleaseFast_word_observation (fmt : ReleaseFormat) (R : Rat)
    (xs : List Rat) (zs : List (Model fmt.val))
    (hz : ∀ z ∈ zs, z ∈ Set.range (roundRelease fmt)) :
    (∑' q : List (Model fmt.val), (simplexBallReleaseFast fmt R xs).law q *
      (if q.map Model.toReal = zs.map Model.toReal then 1 else 0)) =
      (simplexBallReleaseFast fmt R xs).law zs := by
  classical
  rw [tsum_eq_single zs]
  · simp
  · intro q hq
    by_cases hs : ∀ z ∈ q, z ∈ Set.range (roundRelease fmt)
    · have hinj (u v : List (Model fmt.val))
          (hu : ∀ z ∈ u, z ∈ Set.range (roundRelease fmt))
          (hv : ∀ z ∈ v, z ∈ Set.range (roundRelease fmt))
          (he : u.map Model.toReal = v.map Model.toReal) : u = v := by
        induction u generalizing v with
        | nil => cases v <;> simp_all
        | cons a as ih =>
          cases v with
          | nil => simp at he
          | cons b bs =>
            simp only [List.map_cons,List.cons.injEq] at he
            have hab := release_range_injOn fmt (hu a (by simp)) (hv b (by simp)) he.1
            exact congrArg₂ List.cons hab (ih bs (fun z hz' => hu z (by simp [hz']))
              (fun z hz' => hv z (by simp [hz'])) he.2)
      have hn : q.map Model.toReal ≠ zs.map Model.toReal := fun he => hq (hinj q zs hs hz he)
      simp [hn]
    · rw [simplexBallReleaseFast_outside fmt R xs q hs,zero_mul]

theorem simplexRoundRetained_normalized {n : Nat} (fmt : ReleaseFormat) (R : Rat)
    (hR : R ≠ 0) (x : Fin (n+1) → Rat × Bool) :
    (simplexRoundRetained fmt R (List.ofFn x)
      (List.replicate (n+1) UniformPrefix.empty)).Normalized := by
  let _ : Countable (Model fmt.val) := Function.Injective.countable Model.toNatBits_injective
  let ps := List.replicate (n+1) UniformPrefix.empty
  let a := simplexRoundRetained fmt R (List.ofFn x) ps
  have hlen (z : List (Model fmt.val) × List UniformPrefix) (hz : z.2.length ≠ n+1) :
      a.law z = 0 :=
    jointPrefixShape_law_zero _ (simplexRoundDecisionFast_empty fmt R (List.ofFn x))
      _ ps (simplex_initialShape _) z (fun h => hz h.1)
  have hp : ∀ᵐ u : Fin (n+1) → ℝ ∂volume,
      (∑' z : List (Model fmt.val) × List UniformPrefix,
        a.law z * jointPrefixDensity z.2 (List.ofFn u) * 1) =
          jointPrefixDensity ps (List.ofFn u) * 1 := by
    filter_upwards [simplex_ae_order_exists_unique (n+1),simplex_ae_boundary fmt R hR x] with u hu hb
    obtain ⟨σ,hσ,_⟩ := hu
    exact simplexRoundRetained_density fmt R x u σ hσ.monotone (hb σ)
      ps (simplex_initialShape _) (fun _ => 1)
  have h := jointPrefix_integral a (n+1) ps (fun _ => 1) (fun _ => 1) hlen hp
  simp only [mul_one] at h
  rw [jointPrefixDensity_integral (n+1) ps (by simp [ps])] at h
  exact h

/-- The singleton observation of an ordered vector is measurable without
    introducing a measurable-space instance on arbitrary lists of reals. -/
theorem simplex_list_observation_measurable {n : Nat} (f : Fin n → (Fin n → ℝ) → ℝ)
    (hf : ∀ i, Measurable (f i)) (zs : List ℝ) :
    Measurable (fun u : Fin n → ℝ =>
      if List.ofFn (fun i => f i u) = zs then (1 : ℝ≥0∞) else 0) := by
  classical
  by_cases hz : zs.length = n
  · let z : Fin n → ℝ := fun i => zs.get (Fin.cast hz.symm i)
    have he : List.ofFn z = zs := by
      subst n
      exact List.ofFn_get zs
    have hset : MeasurableSet {u : Fin n → ℝ | List.ofFn (fun i => f i u) = zs} := by
      rw [← he]
      have heq : {u : Fin n → ℝ | List.ofFn (fun i => f i u) = List.ofFn z} =
          ⋂ i : Fin n, {u | f i u = z i} := by
        ext u
        simp only [Set.mem_ofPred_eq,Set.mem_iInter]
        constructor
        · intro h i
          exact congrFun (List.ofFn_injective h) i
        · intro h
          exact congrArg List.ofFn (funext h)
      rw [heq]
      exact MeasurableSet.iInter (fun i => (hf i) (measurableSet_singleton (z i)))
    have heq : (fun u : Fin n → ℝ =>
        if List.ofFn (fun i => f i u) = zs then (1 : ℝ≥0∞) else 0) =
          {u : Fin n → ℝ | List.ofFn (fun i => f i u) = zs}.indicator (fun _ => 1) := by
      funext u
      by_cases hu : List.ofFn (fun i => f i u) = zs
      · rw [ite_eq_left hu,Set.indicator_of_mem hu]
      · rw [ite_eq_right hu,Set.indicator_of_notMem hu]
    rw [heq]
    exact measurable_const.indicator hset
  · have he : (fun u : Fin n → ℝ =>
        if List.ofFn (fun i => f i u) = zs then (1 : ℝ≥0∞) else 0) = fun _ => 0 := by
      funext u
      apply ite_eq_right
      intro h
      exact hz (by rw [← h,List.length_ofFn])
    rw [he]
    exact measurable_const

/-- Conditional privacy for the actual canonical words, not just their
    real interpretations. Exceptional input encodings are handled later
    by deterministic postprocessing common to compatible inputs. -/
theorem simplexBallReleaseFast_point {n : Nat} (fmt : ReleaseFormat)
    (R S : Rat) (hR : 0 < R) (hS : 0 < S) (x y : Fin (n+1) → Rat)
    (hxy : ∑ i, |(x i : ℝ)-(y i : ℝ)| ≤ (S : ℝ)-(R : ℝ))
    (zs : List (Model fmt.val)) :
    (simplexBallReleaseFast fmt R (List.ofFn x)).law zs ≤
      (ENNReal.ofReal ((S : ℝ)/(R : ℝ)))^(n+1) *
        (simplexBallReleaseFast fmt S (List.ofFn y)).law zs := by
  classical
  by_cases hz : ∀ z ∈ zs, z ∈ Set.range (roundRelease fmt)
  · let observe (u : List ℝ) : ℝ≥0∞ := if u = zs.map Model.toReal then 1 else 0
    have hm : Measurable (fun u : Fin (n+1) → ℝ =>
        observe (List.ofFn (fun i => releaseReal fmt ((y i : ℝ)+u i)))) :=
      simplex_list_observation_measurable _ (fun i =>
        (releaseReal_mono fmt).measurable.comp (measurable_const.add (measurable_pi_apply i))) _
    have h := simplexBallReleaseFast_observation_le fmt R S hR hS x y hxy observe hm
    simpa only [observe,simplexBallReleaseFast_word_observation fmt R (List.ofFn x) zs hz,
      simplexBallReleaseFast_word_observation fmt S (List.ofFn y) zs hz] using h
  · rw [simplexBallReleaseFast_outside fmt R _ zs hz]
    exact zero_le

theorem simplexBallReleaseFast_normalized {n : Nat} (fmt : ReleaseFormat) (R : Rat)
    (hR : R ≠ 0) (x : Fin (n+1) → Rat) :
    (simplexBallReleaseFast fmt R (List.ofFn x)).Normalized := by
  let g (ys : List (Rat × Bool)) : ℝ≥0∞ :=
    ∑' z, (map Prod.fst (simplexRoundRetained fmt R ys
      (List.replicate ys.length UniformPrefix.empty))).law z
  change (∑' z, (simplexBallReleaseFast fmt R (List.ofFn x)).law z) = 1
  unfold simplexBallReleaseFast
  simp only [law_bind]
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  change (∑' ys, (traverse (fun a => map (fun b => (a,b)) (expTrial 1 2 (by decide) 0))
    (List.ofFn x)).law ys * g ys) = 1
  rw [simplex_sign_expectation x g]
  have hg (b : Fin (n+1) → Bool) : g (List.ofFn (fun i => (x i,b i))) = 1 := by
    exact map_normalized _ _ (by
      simpa only [List.length_ofFn] using
        simplexRoundRetained_normalized fmt R hR (fun i => (x i,b i)))
  simp_rw [hg]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  have h : (1/2 : ℝ≥0∞)*2 = 1 := ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  rw [h,one_pow]

/-- Identical deterministic postprocessing preserves a pointwise bound.
    In particular compatible exceptional coordinates can be overwritten
    after sampling without any new privacy argument. -/
theorem simplex_postprocess_point {A B : Type} (p q : Sampler A) (f : A → B)
    (c : ℝ≥0∞) (h : ∀ a, p.law a ≤ c*q.law a) (z : B) :
    (map f p).law z ≤ c*(map f q).law z := by
  unfold map
  rw [law_bind,law_bind,← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro a
  change p.law a * (pure (f a)).law z ≤ c*(q.law a * (pure (f a)).law z)
  rw [← mul_assoc]
  exact mul_le_mul' (h a) le_rfl

end OpenDP.Compact.Sampler

namespace OpenDP

open Compact.Sampler
open MeasureTheory

/-- Retain the full dimension even when some locations are exceptional.
    The corresponding latent coordinates are discarded after sampling. -/
def simplexLocation [FloatCarrier A] (a : A) : Rat :=
  (decodeLocation a).getD 0

def simplexOverride [FloatCarrier A] (a : A) :
    Option (Model (FloatCarrier.format (A := A)).val) :=
  match decodeLocation a with
  | some _ => none
  | none => some (FloatCarrier.encode a)

def simplexRestore {fmt : ReleaseFormat} (mask : List (Option (Model fmt.val)))
    (zs : List (Model fmt.val)) : List (Model fmt.val) :=
  mask.zipWith (fun m z => m.getD z) zs

def floatSimplexBall [FloatCarrier A] (R : Rat) (xs : List A) :
    Sampler (List (Model (FloatCarrier.format (A := A)).val)) :=
  if xs.isEmpty then Sampler.pure [] else
    Sampler.map (simplexRestore (xs.map simplexOverride))
      (simplexBallReleaseFast (FloatCarrier.format (A := A)) R (xs.map simplexLocation))

theorem simplex_compatible_coordinate [FloatCarrier A] (a b : A)
    (hc : (floatCoordinateRadius a b).isSome = true) :
    simplexOverride a = simplexOverride b ∧
      |simplexLocation a-simplexLocation b| = floatCoordinateCost a b := by
  rw [floatCoordinateRadius_eq] at hc
  unfold simplexOverride simplexLocation floatCoordinateCost
  rw [floatCoordinateRadius_eq]
  cases ha : decodeLocation a <;> cases hb : decodeLocation b
  · simp only [ha,hb] at hc
    split at hc
    next he => simp [he]
    next => contradiction
  · simp [ha,hb] at hc
  · simp [ha,hb] at hc
  · simp

theorem floatSimplexBall_normalized [FloatCarrier A] (R : Rat) (hR : 0 < R)
    (xs : List A) : (floatSimplexBall R xs).Normalized := by
  cases xs with
  | nil => simpa [floatSimplexBall] using Sampler.pure_normalized ([] : List (Model (FloatCarrier.format (A := A)).val))
  | cons a as =>
    let x : Fin (as.length+1) → A := fun i => (a::as).get (Fin.cast (by simp) i)
    have hx : List.ofFn x = a::as := by
      apply List.ext_get
      · simp
      · intro i hi hi'
        simp [x]
    have h := simplexBallReleaseFast_normalized (FloatCarrier.format (A := A)) R hR.ne'
      (fun i => simplexLocation (x i))
    have hm : List.ofFn (fun i => simplexLocation (x i)) = (a::as).map simplexLocation := by
      rw [← hx,List.map_ofFn]
      rfl
    rw [hm] at h
    simp only [floatSimplexBall,List.isEmpty_cons,Bool.false_eq_true,ite_false]
    exact Sampler.map_normalized _ _ h

theorem floatSimplexBall_point_fin [FloatCarrier A] {n : Nat} (R S : Rat)
    (hR : 0 < R) (hS : 0 < S) (x y : Fin (n+1) → A)
    (hc : ∀ i, (floatCoordinateRadius (x i) (y i)).isSome = true)
    (hb : ∑ i, floatCoordinateCost (x i) (y i) ≤ S-R)
    (zs : List (Model (FloatCarrier.format (A := A)).val)) :
    (floatSimplexBall R (List.ofFn x)).law zs ≤
      (ENNReal.ofReal ((S : ℝ)/(R : ℝ)))^(n+1) *
        (floatSimplexBall S (List.ofFn y)).law zs := by
  have hm : (List.ofFn x).map simplexOverride = (List.ofFn y).map simplexOverride := by
    rw [List.map_ofFn,List.map_ofFn]
    congr 1
    funext i
    exact (simplex_compatible_coordinate _ _ (hc i)).1
  have hcost : ∑ i, |((simplexLocation (x i)) : ℝ)-((simplexLocation (y i)) : ℝ)| ≤
      (S : ℝ)-(R : ℝ) := by
    have h (i : Fin (n+1)) : |((simplexLocation (x i)) : ℝ)-((simplexLocation (y i)) : ℝ)| =
        (floatCoordinateCost (x i) (y i) : ℝ) := by
      exact_mod_cast (simplex_compatible_coordinate _ _ (hc i)).2
    simp_rw [h]
    exact_mod_cast hb
  have hx : (List.ofFn x).isEmpty = false := by rw [List.ofFn_succ]; rfl
  have hy : (List.ofFn y).isEmpty = false := by rw [List.ofFn_succ]; rfl
  simp only [floatSimplexBall,hx,hy,Bool.false_eq_true,ite_false,hm,List.map_ofFn]
  apply simplex_postprocess_point
  intro z
  exact simplexBallReleaseFast_point _ R S hR hS _ _ hcost z

/-- Candidate production kernel. All radius weights and privacy accounting
    are shared with the L-infinity mechanism. -/
def continuousL1StaircaseRadial [FloatCarrier A] (delta r rd en ed : Nat)
    (hd : 0 < delta) (he : 0 < en) (hed : 0 < ed) (xs : List A) :
    Sampler (List (Model (FloatCarrier.format (A := A)).val)) :=
  if xs.isEmpty then Sampler.pure [] else
    (Sampler.radiusIndex xs.length ((xs.length+1)*r) ((xs.length+1)*delta)
      en ed (by positivity) he hed).bind fun k =>
        floatSimplexBall (continuousStaircaseRadius delta r rd k) xs

theorem continuousL1StaircaseRadial_normalized [FloatCarrier A] (delta r rd en ed : Nat)
    (hd : 0 < delta) (hr : 0 < r) (hrd : 0 < rd) (he : 0 < en) (hed : 0 < ed)
    (xs : List A) : (continuousL1StaircaseRadial delta r rd en ed hd he hed xs).Normalized := by
  unfold continuousL1StaircaseRadial
  split
  · exact Sampler.pure_normalized _
  · apply Sampler.normalized_bind
    · exact Sampler.radiusIndex_normalized _ _ _ _ _ (by positivity) (by positivity) he hed
    · intro k
      exact floatSimplexBall_normalized _ (continuousStaircaseRadius_pos delta r rd k hr hrd) xs

theorem continuousL1StaircaseRadial_point_fin [FloatCarrier A] {n : Nat}
    (delta r rd en ed g : Nat) (hd : 0 < delta) (hr : 0 < r)
    (hrd : 0 < rd) (he : 0 < en) (hed : 0 < ed)
    (x y : Fin (n+1) → A)
    (hc : ∀ i, (floatCoordinateRadius (x i) (y i)).isSome = true)
    (hb : ∑ i, floatCoordinateCost (x i) (y i) ≤ (delta : Rat)*g/rd)
    (zs : List (Model (FloatCarrier.format (A := A)).val)) :
    (continuousL1StaircaseRadial delta r rd en ed hd he hed (List.ofFn x)).law zs ≤
      ENNReal.ofReal (Real.exp ((en : ℝ)*g/ed)) *
        (continuousL1StaircaseRadial delta r rd en ed hd he hed (List.ofFn y)).law zs := by
  have hx : (List.ofFn x).isEmpty = false := by rw [List.ofFn_succ]; rfl
  have hy : (List.ofFn y).isEmpty = false := by rw [List.ofFn_succ]; rfl
  simp only [continuousL1StaircaseRadial,hx,hy,Bool.false_eq_true,ite_false,List.length_ofFn]
  apply continuousStaircaseMixture_point delta r rd en ed (n+1) g hd hr hrd he hed
    (fun R => floatSimplexBall R (List.ofFn x))
    (fun R => floatSimplexBall R (List.ofFn y)) zs
  intro k
  apply floatSimplexBall_point_fin _ _
    (continuousStaircaseRadius_pos delta r rd k hr hrd)
    (continuousStaircaseRadius_pos delta r rd (k+g) hr hrd) x y hc _ zs
  rw [continuousStaircaseRadius_shift,add_sub_cancel_left]
  exact hb

private theorem vectorCost_fin [FloatCarrier A] {n : Nat} (x y : Fin n → A) :
    floatVectorCost 1 (List.ofFn x) (List.ofFn y) =
      ∑ i, floatCoordinateCost (x i) (y i) := by
  induction n with
  | zero => simp [floatVectorCost]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,Fin.sum_univ_succ]
    change floatCoordinateCost (x 0) (y 0)^1 + floatVectorCost 1
      (List.ofFn fun i => x i.succ) (List.ofFn fun i => y i.succ) = _
    rw [pow_one,ih]


theorem continuousL1StaircaseRadial_point [FloatCarrier A] (delta r rd en ed g : Nat)
    (hd : 0 < delta) (hr : 0 < r) (hrd : 0 < rd) (he : 0 < en) (hed : 0 < ed)
    (x y : List A) (hlen : x.length = y.length)
    (hc : floatVectorCompatible x y) (hb : floatVectorCost 1 x y ≤ (delta : Rat)*g/rd)
    (z : List (Model (FloatCarrier.format (A := A)).val)) :
    (continuousL1StaircaseRadial delta r rd en ed hd he hed x).law z ≤
      ENNReal.ofReal (Real.exp ((en : ℝ)*g/ed)) *
        (continuousL1StaircaseRadial delta r rd en ed hd he hed y).law z := by
  classical
  cases x with
  | nil =>
    have hy : y = [] := List.length_eq_zero_iff.mp hlen.symm
    subst y
    simp only [continuousL1StaircaseRadial,List.isEmpty_nil,ite_true]
    by_cases hz : z = []
    · subst z
      simp [Sampler.law_pure]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    · simp [Sampler.law_pure,hz]
  | cons a xs =>
    let x := a::xs
    let xf : Fin (xs.length+1) → A := fun i => x.get i
    let yf : Fin (xs.length+1) → A := fun i => y.get (Fin.cast hlen i)
    have hx : List.ofFn xf = a::xs := List.ofFn_get x
    have ofFn_cast_get {B : Type} (w : List B) (m : Nat) (h : m = w.length) :
        List.ofFn (fun i : Fin m => w.get (Fin.cast h i)) = w := by
      subst m
      exact List.ofFn_get w
    have hy : List.ofFn yf = y := ofFn_cast_get y (xs.length+1) hlen
    have hcf (i : Fin (xs.length+1)) : (floatCoordinateRadius (xf i) (yf i)).isSome = true := by
      apply hc
      rw [← hx,← hy,simplex_zip_ofFn]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    have hbf : ∑ i, floatCoordinateCost (xf i) (yf i) ≤ (delta : Rat)*g/rd := by
      rw [← vectorCost_fin,hx,hy]
      exact hb
    have h := continuousL1StaircaseRadial_point_fin delta r rd en ed g hd hr hrd he hed xf yf hcf hbf z
    rwa [hx,hy] at h

theorem continuousL1StaircaseRadial_sound [FloatCarrier A] [ExactRatCast Q]
    (delta r rd en ed : Nat) (hd : 0 < delta) (hr : 0 < r) (hrd : 0 < rd)
    (he : 0 < en) (hed : 0 < ed) (x y : List A) (d : Q)
    (h : floatVectorClose 1 x y d) :
    (continuousStaircaseMap delta rd en ed d).Holds
      (continuousL1StaircaseRadial delta r rd en ed hd he hed x).law
      (continuousL1StaircaseRadial delta r rd en ed hd he hed y).law := by
  cases hq : ExactRatCast.toRat? d with
  | none =>
    simp only [continuousStaircaseMap,hq]
    constructor <;> repeat' first | constructor | intro b hb; contradiction
  | some q =>
    rw [floatVectorClose,hq] at h
    obtain ⟨hn,hlen,hc,hb⟩ := h
    simp only [continuousStaircaseMap,hq]
    let g := continuousStaircaseGroups delta rd q
    have hcover := continuousStaircaseGroups_covers delta rd q hd hrd hn
    have hb' : floatVectorCost 1 x y ≤ (delta : Rat)*g/rd := (by simpa only [pow_one] using hb : floatVectorCost 1 x y ≤ q).trans hcover
    have bound (u v : List A) (hl : u.length = v.length)
        (hc' : floatVectorCompatible u v)
        (hb'' : floatVectorCost 1 u v ≤ (delta : Rat)*g/rd) :
        MaxDivergence.Holds (Numerics.roundUp ((en : Rat)*(g : Rat)/ed))
          (continuousL1StaircaseRadial delta r rd en ed hd he hed u).law
          (continuousL1StaircaseRadial delta r rd en ed hd he hed v).law := by
      apply MaxDivergence.of_point_bound
      · positivity
      · intro z
        have hp := continuousL1StaircaseRadial_point delta r rd en ed g hd hr hrd he hed u v hl hc' hb'' z
        push_cast
        exact hp
    exact PrivacyGuarantee.pureDP_sound _ _ _
      (bound x y hlen hc hb')
      (bound y x hlen.symm (floatVectorCompatible_comm hc) (by rwa [floatVectorCost_comm]))

def makeFloatListL1StaircaseRadial [LE A] [FloatCarrier A] [ExactRatCast Q]
    (domain : VectorDomain (FloatDomain A)) (metric : L1Distance Q)
    (hc : domain.elementDomain.nan = false)
    (delta r rd en ed : Nat) (hd : 0 < delta) (_hr : 0 < r ∧ r ≤ delta)
    (hrd : 0 < rd) (he : 0 < en) (hed : 0 < ed) :
    VerifiedMeasurement (VectorDomain (FloatDomain A)) (L1Distance Q) (List A) :=
  makeCoordinateRelease domain metric hc id (List.map FloatCarrier.decode)
    id (floatVectorClose 1) (fun _ _ _ h => h)
    (continuousL1StaircaseRadial delta r rd en ed hd he hed) (continuousStaircaseMap delta rd en ed)
    (continuousL1StaircaseRadial_normalized delta r rd en ed hd _hr.1 hrd he hed)
    (continuousL1StaircaseRadial_sound delta r rd en ed hd _hr.1 hrd he hed)

def makeFloatVectorL1StaircaseRadial [ExactRatCast Q]
    (domain : FloatArrayDomain) (metric : L1Distance Q)
    (hc : domain.elementDomain.nan = false)
    (delta r rd en ed : Nat) (hd : 0 < delta) (_hr : 0 < r ∧ r ≤ delta)
    (hrd : 0 < rd) (he : 0 < en) (hed : 0 < ed) :
    VerifiedMeasurement FloatArrayDomain (L1Distance Q) FloatArray :=
  makeCoordinateRelease domain metric hc (fun x => x.data.toList)
    (fun zs => (zs.map Numerics.toFloat).toFloatArray)
    id (floatVectorClose 1) (fun _ _ _ h => h)
    (continuousL1StaircaseRadial delta r rd en ed hd he hed) (continuousStaircaseMap delta rd en ed)
    (continuousL1StaircaseRadial_normalized delta r rd en ed hd _hr.1 hrd he hed)
    (continuousL1StaircaseRadial_sound delta r rd en ed hd _hr.1 hrd he hed)


#print axioms makeFloatListL1StaircaseRadial
#print axioms makeFloatVectorL1StaircaseRadial

end OpenDP
