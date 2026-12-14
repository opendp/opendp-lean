module

public import OpenDP.Samplers.StaircaseContinuousL1Law

@[expose] public section

open scoped ENNReal BigOperators
open MeasureTheory

namespace OpenDP.Compact.Sampler

set_option warningAsError true

private theorem cellSignLaw (b : Bool) :
    (expTrial 1 2 (by decide) 0).law b = 1/2 := by
  cases b
  · rw [expTrial_false 1 2 (by decide) (by decide)]
    norm_num
  · rw [expTrial_true 1 2 (by decide) (by decide)]
    norm_num

noncomputable def staircaseCellConstant (n en ed : Nat) (hn : 0 < n)
    (he : 0 < en) (hed : 0 < ed) : ℝ≥0∞ :=
  (laplaceMagnitude (ed*n) en (Nat.mul_pos hed hn) he).law 0 / 2

theorem staircaseCell_law (n en ed : Nat) (hn : 0 < n) (he : 0 < en)
    (hed : 0 < ed) (z : LazyDeviate) :
    (staircaseCell n en ed hn he hed).law z =
      if z.magnitude.2 = UniformPrefix.empty then
        staircaseCellConstant n en ed hn he hed *
          ENNReal.ofReal (Real.exp (-(en : ℝ)*(z.magnitude.1 : ℝ)/(ed*n)))
      else 0 := by
  classical
  obtain ⟨b,⟨k,p⟩⟩ := z
  unfold staircaseCell
  rw [law_bind,tsum_eq_single k]
  · unfold map
    rw [law_bind,tsum_eq_single b]
    · rw [cellSignLaw,laplaceMagnitude_law]
      by_cases h : p = UniformPrefix.empty
      · subst p
        simp only [law_pure,ite_true,mul_one]
        unfold staircaseCellConstant
        push_cast
        simp only [div_eq_mul_inv,one_mul]
        ac_rfl
      · simp [law_pure,h]
    · intro c hc
      have hn : (⟨b,(k,p)⟩ : LazyDeviate) ≠ ⟨c,(k,UniformPrefix.empty)⟩ :=
        fun e => hc (congrArg LazyDeviate.negative e).symm
      simp [law_pure,hn]
  · intro j hj
    unfold map
    rw [law_bind]
    have hz (c : Bool) :
        (pure (⟨c,(j,UniformPrefix.empty)⟩ : LazyDeviate)).law ⟨b,(k,p)⟩ = 0 := by
      have hn : (⟨b,(k,p)⟩ : LazyDeviate) ≠ ⟨c,(j,UniformPrefix.empty)⟩ :=
        fun e => hj (congrArg (fun z : LazyDeviate => z.magnitude.1) e).symm
      simp [law_pure,hn]
    simp [hz]

def staircaseCells (n en ed m : Nat) (hn : 0 < n) (he : 0 < en)
    (hed : 0 < ed) : Sampler (List LazyDeviate) :=
  traverse (fun _ : Unit => staircaseCell n en ed hn he hed) (List.replicate m ())

theorem staircaseCells_normalized (n en ed m : Nat) (hn : 0 < n)
    (he : 0 < en) (hed : 0 < ed) :
    (staircaseCells n en ed m hn he hed).Normalized :=
  OpenDP.composition_normalized _ _ (fun _ _ => staircaseCell_normalized _ _ _ _ _ _)

theorem staircaseCells_law (n en ed m : Nat) (hn : 0 < n) (he : 0 < en)
    (hed : 0 < ed) (zs : List LazyDeviate) :
    (staircaseCells n en ed m hn he hed).law zs =
      if zs.length = m ∧ (∀ z ∈ zs, z.magnitude.2 = UniformPrefix.empty) then
        staircaseCellConstant n en ed hn he hed ^ m *
          ENNReal.ofReal (Real.exp (-(en : ℝ)*(staircaseMagnitudeSum zs : ℝ)/(ed*n)))
      else 0 := by
  classical
  induction m generalizing zs with
  | zero =>
    cases zs <;> simp [staircaseCells,traverse_nil,law_pure,staircaseMagnitudeSum]
  | succ m ih =>
    unfold staircaseCells
    rw [List.replicate_succ,traverse_cons]
    cases zs with
    | nil => simp [map,law_bind,law_pure]
    | cons z zs =>
      unfold map
      rw [law_bind,tsum_eq_single (z,zs)]
      · rw [law_pure,ite_eq_left rfl,mul_one,pair_law]
        change (staircaseCell n en ed hn he hed).law z *
          (staircaseCells n en ed m hn he hed).law zs = _
        rw [staircaseCell_law,ih]
        by_cases hp : z.magnitude.2 = UniformPrefix.empty <;>
          by_cases hs : zs.length = m ∧ (∀ a ∈ zs, a.magnitude.2 = UniformPrefix.empty)
        · have hh : (z::zs).length = m+1 ∧ (∀ a ∈ z::zs, a.magnitude.2 = UniformPrefix.empty) :=
            ⟨by simp [hs.1],fun t ht => by
              rcases List.mem_cons.mp ht with rfl | ht
              · exact hp
              · exact hs.2 t ht⟩
          rw [ite_eq_left hp,ite_eq_left hs,ite_eq_left hh]
          have hm : staircaseMagnitudeSum (z::zs) = z.magnitude.1 + staircaseMagnitudeSum zs := rfl
          rw [hm,pow_succ,Nat.cast_add]
          have hx : -(en : ℝ)*(z.magnitude.1 : ℝ)/(ed*n) +
              -(en : ℝ)*(staircaseMagnitudeSum zs : ℝ)/(ed*n) =
              -(en : ℝ)*((z.magnitude.1 : ℝ)+(staircaseMagnitudeSum zs : ℝ))/(ed*n) := by ring
          change _ = _ * ENNReal.ofReal (Real.exp
            (-(en : ℝ)*((z.magnitude.1 : ℝ)+(staircaseMagnitudeSum zs : ℝ))/(ed*n)))
          rw [← hx,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
          ac_rfl
        · simp [hp,hs]
        · simp [hp]
        · simp [hp]
      · rintro ⟨a,as⟩ h
        have hn : z::zs ≠ a::as := by
          intro e
          simp only [List.cons.injEq] at e
          exact h (Prod.ext e.1.symm e.2.symm)
        simp [law_pure,hn]

noncomputable def initialCell (u : ℝ) : LazyDeviate :=
  ⟨(realCell u).1,((realCell u).2,UniformPrefix.empty)⟩

theorem initialCell_density (u : ℝ) (hu : u ≠ 0) : (initialCell u).density u = 1 := by
  rw [LazyDeviate.density_cell _ _ hu]
  have hc : ((initialCell u).negative,(initialCell u).magnitude.1) = realCell u := by
    simp [initialCell]
  rw [ite_eq_left hc]
  change UniformPrefix.empty.density (realFraction u) = 1
  have hf := realFraction_bounds u
  simp [UniformPrefix.density,UniformPrefix.contains_bounds,UniformPrefix.empty,UniformPrefix.lower,
    UniformPrefix.upper,blockSize,hf.1,hf.2]

theorem initialCells_density (us : List ℝ) (hu : ∀ u ∈ us, u ≠ 0) :
    signedListDensity (us.map initialCell) us = 1 := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [List.map_cons,signedListDensity,initialCell_density u (hu u (by simp))]
    rw [ih (fun v hv => hu v (List.mem_cons_of_mem _ hv)),one_mul]

theorem initialCells_unique (zs : List LazyDeviate) (us : List ℝ)
    (hc : shellCells zs = us.map realCell)
    (hp : ∀ z ∈ zs, z.magnitude.2 = UniformPrefix.empty) :
    zs = us.map initialCell := by
  induction zs generalizing us with
  | nil => cases us <;> simp_all [shellCells]
  | cons z zs ih =>
    cases us with
    | nil => simp [shellCells] at hc
    | cons u us =>
      have hh : (z.negative,z.magnitude.1) = realCell u ∧ shellCells zs = us.map realCell := by
        exact List.cons.inj hc
      have hz : z = initialCell u := by
        obtain ⟨b,⟨k,p⟩⟩ := z
        have he := hp ⟨b,(k,p)⟩ (by simp)
        have hb := congrArg Prod.fst hh.1
        have hk := congrArg Prod.snd hh.1
        simp only at hb hk he
        simp [initialCell,he,hb,hk]
      simp only [List.map_cons,hz, List.cons.injEq,true_and]
      exact ih us hh.2 (fun a ha => hp a (List.mem_cons_of_mem _ ha))

noncomputable def realFloorSum (us : List ℝ) : Nat := ((us.map realCell).map Prod.snd).sum

theorem staircaseCells_density (n en ed : Nat) (hn : 0 < n)
    (he : 0 < en) (hed : 0 < ed) (us : List ℝ) (hl : us.length = n)
    (hu : ∀ u ∈ us, u ≠ 0) :
    (∑' zs : List LazyDeviate, (staircaseCells n en ed n hn he hed).law zs *
        signedListDensity zs us) =
      staircaseCellConstant n en ed hn he hed ^ n *
        ENNReal.ofReal (Real.exp (-(en : ℝ)*(realFloorSum us : ℝ)/(ed*n))) := by
  classical
  rw [tsum_eq_single (us.map initialCell)]
  · rw [initialCells_density us hu,mul_one,staircaseCells_law]
    have hc : (us.map initialCell).length = n := by simpa using hl
    have hp : ∀ z ∈ us.map initialCell, z.magnitude.2 = UniformPrefix.empty := by
      intro z hz
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
      rfl
    rw [ite_eq_left ⟨hc,hp⟩]
    simp [staircaseMagnitudeSum,realFloorSum,initialCell,List.map_map,Function.comp_def]
  · intro zs hz
    by_cases hp : ∀ z ∈ zs, z.magnitude.2 = UniformPrefix.empty
    · have hc : shellCells zs ≠ us.map realCell := fun hc =>
        hz (initialCells_unique zs us hc hp)
      rw [signedListDensity_shell _ _ hu,ite_eq_right hc,mul_zero]
    · simp [staircaseCells_law,hp]

theorem continuousL1Proposal_normalized (n delta r en ed : Nat)
    (hn : 0 < n) (he : 0 < en) (hed : 0 < ed) :
    (continuousL1Proposal n delta r en ed hn he hed).Normalized := by
  classical
  let p := staircaseCells n en ed n hn he hed
  let f := continuousShell n delta r
  change (∑' a, (p.bind f).law a) = 1
  simp_rw [law_bind]
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  have hp (zs : List LazyDeviate) :
      p.law zs * (∑' a, (f zs).law a) = p.law zs := by
    by_cases h : zs.length = n
    · rw [show (∑' a, (f zs).law a) = 1 from continuousShell_normalized n delta r hn zs h,mul_one]
    · have hz : p.law zs = 0 := by simp [p,staircaseCells_law,h]
      rw [hz,zero_mul]
  simp_rw [hp]
  exact staircaseCells_normalized _ _ _ _ _ _ _

theorem continuousL1Deviates_normalized (n delta r en ed : Nat)
    (hn : 0 < n) (he : 0 < en) (hed : 0 < ed) :
    (continuousL1Deviates n delta r en ed hn he hed).Normalized :=
  map_normalized _ _ (expTilt_normalized _ _ _ _ (continuousL1Proposal_normalized _ _ _ _ _ _ _ _))

noncomputable def realShell (n delta r : Nat) (us : List ℝ) : Nat :=
  (⌊((us.map abs).sum)/n+((delta-r : Nat) : ℝ)/delta⌋ : Int).toNat

theorem continuousL1Proposal_density (n delta r en ed : Nat)
    (hn : 0 < n) (he : 0 < en) (hed : 0 < ed) (us : List ℝ) (hl : us.length = n)
    (hu : ∀ u ∈ us, u ≠ 0) (k : Nat)
    (hne : ((us.map abs).sum)/n+((delta-r : Nat) : ℝ)/delta ∉ Set.range (Int.cast : Int → ℝ)) :
    (∑' qs : List LazyDeviate,
      (continuousL1Proposal n delta r en ed hn he hed).law (k,qs) * signedListDensity qs us) =
      if realShell n delta r us = k then
        staircaseCellConstant n en ed hn he hed ^ n *
          ENNReal.ofReal (Real.exp (-(en : ℝ)*(realFloorSum us : ℝ)/(ed*n))) else 0 := by
  classical
  let p := staircaseCells n en ed n hn he hed
  let f := continuousShell n delta r
  change (∑' qs : List LazyDeviate, (p.bind f).law (k,qs)*signedListDensity qs us) = _
  simp_rw [law_bind,← ENNReal.tsum_mul_right,mul_assoc]
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  have hp (zs : List LazyDeviate) :
      p.law zs * (∑' qs : List LazyDeviate, (f zs).law (k,qs)*signedListDensity qs us) =
        p.law zs * (if realShell n delta r us = k then signedListDensity zs us else 0) := by
    by_cases h : zs.length = n
    · rw [continuousShell_signed_density n delta r hn zs us h k hu hne]
      rfl
    · have hz : p.law zs = 0 := by simp [p,staircaseCells_law,h]
      simp [hz]
  simp_rw [hp]
  by_cases h : realShell n delta r us = k
  · simp only [h,ite_true]
    exact staircaseCells_density _ _ _ _ _ _ _ hl hu
  · simp [h]

#print axioms continuousL1Deviates_normalized
#print axioms continuousL1Proposal_density

end OpenDP.Compact.Sampler
