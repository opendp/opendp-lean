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

/-- The first n spacings of n ordered uniforms, leaving the final slack
    unreported. Sorting endpoints separately avoids comparisons of latent reals. -/
def simplexSpacings (ps : List UniformPrefix) : List (Rat × Rat) :=
  let lower := 0 :: (ps.map UniformPrefix.lower).mergeSort (fun a b => decide (a ≤ b))
  let upper := 0 :: (ps.map UniformPrefix.upper).mergeSort (fun a b => decide (a ≤ b))
  List.zipWith (fun a b => (a.1-b.2,a.2-b.1))
    (lower.tail.zip upper.tail) (lower.zip upper)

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

def simplexRoundDecision (fmt : ReleaseFormat) (radius : Rat)
    (locations : List (Rat × Bool)) (ps : List UniformPrefix) :
    Option (List (Model fmt.val)) :=
  (locations.zip (simplexSpacings ps)).mapM fun (x,bounds) =>
    simplexRoundSpacing fmt x.1 (if x.2 then -radius else radius) bounds

def simplexRoundBody (fmt : ReleaseFormat) (radius : Rat) (locations : List (Rat × Bool))
    (ps : List UniformPrefix) :
    Sampler (Sum (List (Model fmt.val)) (List UniformPrefix)) :=
  match simplexRoundDecision fmt radius locations ps with
  | some zs => pure (.inl zs)
  | none =>
    match ps with
    | [] => pure (.inl [])
    | p::rest => map Sum.inr (traverse UniformPrefix.refine (p::rest))

theorem simplexRoundProgress (fmt : ReleaseFormat) (radius : Rat) (locations : List (Rat × Bool)) :
    Progress (simplexRoundBody fmt radius locations) := by
  intro ps c qs d h
  change (simplexRoundBody fmt radius locations ps).run c = some (.inr qs,d) at h
  cases hd : simplexRoundDecision fmt radius locations ps with
  | some zs => simp [simplexRoundBody,hd] at h
  | none =>
    cases ps with
    | nil => simp [simplexRoundBody,hd] at h
    | cons p rest =>
      have hconsume (a : Cursor) (q : List UniformPrefix) (b : Cursor)
          (ht : (traverse UniformPrefix.refine (p::rest)).run a = some (q,b)) :
          b.view.length < a.view.length := by
        rw [traverse_run_cons] at ht
        apply bind_left_consumes _ _ ?_ a q b ht
        intro a v b hv
        unfold pair at hv
        exact bind_left_consumes _ _ p.refine_consumes a v b hv
      exact bind_left_consumes (traverse UniformPrefix.refine (p::rest))
        (fun q => pure (Sum.inr q : Sum (List (Model fmt.val)) (List UniformPrefix)))
        hconsume c (.inr qs) d (by simpa [simplexRoundBody,hd,map] using h)

/-- Experimental sampler. The next proof obligations are the joint law
    of ordered uniforms and normalization of this refinement loop. -/
def simplexBallRelease (fmt : ReleaseFormat) (radius : Rat) (locations : List Rat) :
    Sampler (List (Model fmt.val)) :=
  (traverse (fun x => map (fun b => (x,b)) (expTrial 1 2 (by decide) 0)) locations).bind
    fun xs => loop (simplexRoundBody fmt radius xs) (simplexRoundProgress fmt radius xs)
      (List.replicate xs.length UniformPrefix.empty)

-- Two unordered one-byte prefixes. The enclosure includes both gaps,
-- in sorted order, and does not include the unreported final slack.
#guard simplexSpacings [⟨1,⟨192,by decide⟩⟩,⟨1,⟨64,by decide⟩⟩] =
  [(1/4,65/256),(127/256,129/256)]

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

end OpenDP.Compact.Sampler
