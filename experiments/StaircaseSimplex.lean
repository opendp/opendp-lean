import OpenDP.Samplers.StaircaseContinuousL1
import OpenDP.Samplers.JointDensity
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.FinRange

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

/-- Equal-depth dyadic cells respect the order of the latent uniforms.
    Even when two uniforms occupy the same cell, both endpoint orders
    agree with the latent order. -/
theorem simplex_prefix_order (p q : UniformPrefix) (u v : ℝ)
    (hd : p.length = q.length) (hu : p.contains u) (hv : q.contains v)
    (huv : u ≤ v) : p.lower ≤ q.lower ∧ p.upper ≤ q.upper := by
  have hD : blockSize p.length = blockSize q.length := congrArg blockSize hd
  have hDr : (blockSize p.length : ℝ) = (blockSize q.length : ℝ) := by exact_mod_cast hD
  change (p.digits.val : ℝ) ≤ u * (blockSize p.length : ℝ) ∧
    u * (blockSize p.length : ℝ) < (p.digits.val : ℝ)+1 at hu
  change (q.digits.val : ℝ) ≤ v * (blockSize q.length : ℝ) ∧
    v * (blockSize q.length : ℝ) < (q.digits.val : ℝ)+1 at hv
  rw [← hDr] at hv
  have hmul := mul_le_mul_of_nonneg_right huv (show (0 : ℝ) ≤ blockSize p.length by positivity)
  have hdigits : p.digits.val ≤ q.digits.val := by
    by_contra h
    have hn : q.digits.val+1 ≤ p.digits.val := by omega
    have hr : (q.digits.val : ℝ)+1 ≤ (p.digits.val : ℝ) := by exact_mod_cast hn
    linarith [hu.1,hv.2]
  have hDq : (blockSize p.length : Rat) = (blockSize q.length : Rat) := by exact_mod_cast hD
  have hc : (p.digits.val : Rat) ≤ (q.digits.val : Rat) := by exact_mod_cast hdigits
  constructor
  · unfold UniformPrefix.lower
    rw [hDq]
    exact div_le_div_of_nonneg_right hc (by positivity)
  · unfold UniformPrefix.upper
    rw [hDq]
    exact div_le_div_of_nonneg_right (add_le_add_left hc 1) (by positivity)

private theorem simplex_sort_of_mono {A : Type} [LinearOrder A] {n : Nat}
    (f : Fin n → A) (σ : Equiv.Perm (Fin n)) (h : Monotone (f ∘ σ)) :
    (List.ofFn f).mergeSort (fun a b => decide (a ≤ b)) = List.ofFn (f ∘ σ) := by
  apply List.Perm.eq_of_sortedLE
  · exact List.sortedLE_mergeSort
  · exact List.sortedLE_ofFn_iff.mpr h
  · exact (List.mergeSort_perm _ _).trans (Equiv.Perm.ofFn_comp_perm σ f).symm

/-- Sorting rational endpoints yields the endpoints of the same ordered
    latent coordinates. The proof needs no real-valued sorting algorithm. -/
theorem simplex_sorted_endpoints {n : Nat} (p : Fin n → UniformPrefix)
    (u : Fin n → ℝ) (d : Nat) (σ : Equiv.Perm (Fin n))
    (hd : ∀ i, (p i).length = d) (hu : ∀ i, (p i).contains (u i))
    (hσ : Monotone (u ∘ σ)) :
    ((List.ofFn p).map UniformPrefix.lower).mergeSort (fun a b => decide (a ≤ b)) =
      List.ofFn (fun i => (p (σ i)).lower) ∧
    ((List.ofFn p).map UniformPrefix.upper).mergeSort (fun a b => decide (a ≤ b)) =
      List.ofFn (fun i => (p (σ i)).upper) := by
  have h (i j : Fin n) (hij : i ≤ j) :=
    simplex_prefix_order (p (σ i)) (p (σ j)) (u (σ i)) (u (σ j))
      ((hd _).trans (hd _).symm) (hu _) (hu _) (hσ hij)
  rw [List.map_ofFn,List.map_ofFn]
  exact ⟨simplex_sort_of_mono (fun i => (p i).lower) σ (fun _ _ hij => (h _ _ hij).1),
    simplex_sort_of_mono (fun i => (p i).upper) σ (fun _ _ hij => (h _ _ hij).2)⟩

end OpenDP.Compact.Sampler
