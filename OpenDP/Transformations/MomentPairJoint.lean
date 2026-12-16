module

public import OpenDP.Transformations.MomentPairStability

@[expose] public section

namespace OpenDP

open scoped BigOperators
set_option warningAsError true

def momentPairBasisValue (basis : Fin p → List Nat) (row : MomentPairObservation)
    (j : Fin p) : Rat :=
  ((basis j).map row.value).prod

def momentPairBasisGram (basis : Fin p → List Nat) (g h : MomentPairGroup)
    (us : List (List MomentPairObservation)) (i : Fin (p*p)) : Rat :=
  let ab := finProdFinEquiv.symm i
  momentPairValue (momentPairProtectedData us) g h (basis ab.1) (basis ab.2)

theorem momentPairBasisGram_eq (basis : Fin p → List Nat) (g h : MomentPairGroup)
    (us : List (List MomentPairObservation)) (i : Fin (p*p)) :
    momentPairBasisGram basis g h us i =
      momentSharedGram (momentPairGramRows (momentPairProtectedData us) g h basis) i := by
  unfold momentPairBasisGram
  rw [← momentPairGram_eq,Equiv.apply_symm_apply]

theorem momentPairGramRows_ordinary (g h : Option Nat) (basis : Fin p → List Nat)
    (us : List (List MomentPairObservation)) :
    momentPairGramRows (momentPairProtectedData us) (momentPairSharedGroup g) (momentPairSharedGroup h) basis =
      us.flatten.map (fun row => (g.elim 0 row.key,h.elim 0 row.key,momentPairBasisValue basis row)) := by
  let rs := momentTagUnits 0 us
  let f (row : MomentPairObservation) := (g.elim 0 row.key,h.elim 0 row.key,momentPairBasisValue basis row)
  have he : (List.ofFn fun i : Fin rs.length => f (rs.get i).2) = (rs.map Prod.snd).map f := by
    rw [List.map_map,← List.ofFn_getElem_eq_map]
    rfl
  rw [show us.flatten.map f = (rs.map Prod.snd).map f by rw [momentTagUnits_flatten],← he]
  unfold momentPairGramRows momentPairProtectedData
  simp only [List.finRange,List.map_ofFn,Function.comp_def,MomentPairGroup.at,List.getElem_toArray]
  cases g <;> cases h <;> apply congrArg List.ofFn <;> funext i <;> congr 2

def momentPairBasisUnits (key : Option Nat) (basis : Fin p → List Nat)
    (us : List (List MomentPairObservation)) : List (List (Nat × (Fin p → Rat))) :=
  us.map fun u => u.map fun row => (key.elim 0 row.key,momentPairBasisValue basis row)

theorem momentPairGramRows_protectedInner (key : Option Nat) (basis : Fin p → List Nat)
    (us : List (List MomentPairObservation)) :
    momentPairGramRows (momentPairProtectedData us) (momentPairSharedGroup key) .privacyUnit basis =
      momentTagSharedRows 0 (momentPairBasisUnits key basis us) := by
  unfold momentPairGramRows momentPairProtectedData
  simp only [List.finRange,List.map_ofFn,Function.comp_def,MomentPairGroup.at,List.getElem_toArray]
  let f (row : MomentPairObservation) := (key.elim 0 row.key,momentPairBasisValue basis row)
  let rs := momentTagUnits 0 us
  have he : (List.ofFn fun i : Fin rs.length =>
      (key.elim 0 (rs.get i).2.key,(rs.get i).1,momentPairBasisValue basis (rs.get i).2)) =
      rs.map (fun (h,row) => (key.elim 0 row.key,h,momentPairBasisValue basis row)) := by
    rw [← List.ofFn_getElem_eq_map]
    rfl
  have hm : (momentTagUnits 0 us).map (fun (h,row) => (key.elim 0 row.key,h,momentPairBasisValue basis row)) =
      momentTagSharedRows 0 (momentPairBasisUnits key basis us) := by
    unfold momentTagSharedRows momentPairBasisUnits
    change _ = (momentTagUnits 0 (us.map (List.map f))).map _
    rw [← momentTagUnits_map 0 us f,List.map_map]
    rfl
  rw [← hm,← he]
  cases key <;> apply congrArg List.ofFn <;> funext i <;> congr 2

/-- A public common feature basis can use the full Gram's insertion energy,
    rather than charging each coordinate independently. -/
theorem momentPairBasisGram_insert (mode : MomentGroupingMode) (outer inner : Option Nat)
    (basis : Fin p → List Nat) (us : List (List MomentPairObservation))
    (unit : List MomentPairObservation) (b : Nat) (hb : unit.length ≤ b)
    (R : Rat) (hR : 0 ≤ R)
    (ho : ∀ u ∈ us, ∀ row ∈ u,
      (List.ofFn (fun i => (momentPairBasisValue basis row i)^2)).sum ≤ R^2)
    (hn : ∀ row ∈ unit,
      (List.ofFn (fun i => (momentPairBasisValue basis row i)^2)).sum ≤ R^2) :
    let g := momentPairSharedGroup outer
    let h := match mode with | .privacyUnit => .privacyUnit | .shared => momentPairSharedGroup inner
    (List.ofFn (fun i => (momentPairBasisGram basis g h (unit::us) i -
      momentPairBasisGram basis g h us i)^2)).sum ≤ (mode.factor*(b : Rat)*R^2)^2 := by
  cases mode
  · let old := momentPairBasisUnits outer basis us
    let new := unit.map (fun row => (outer.elim 0 row.key,momentPairBasisValue basis row))
    have he := momentGroupedOccupied_insert_energy old new b
      (by simpa [new] using hb) R hR
      (fun rows hr r hm => by
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
        obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hm
        exact ho u hu row hrow)
      (fun r hr => by obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hr; exact hn row hrow)
    simp only [momentPairBasisGram_eq,momentPairGramRows_protectedInner,momentTagSharedRows_gram,
      MomentGroupingMode.factor,one_mul]
    exact he
  · let f (row : MomentPairObservation) :=
      (outer.elim 0 row.key,inner.elim 0 row.key,momentPairBasisValue basis row)
    have he := momentSharedGram_append_energy (unit.map f) (us.flatten.map f) R hR
      (fun r hr => by obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hr; exact hn row hrow)
      (fun r hr => by
        obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hr
        obtain ⟨u,hu,hm⟩ := List.mem_flatten.mp hrow
        exact ho u hu row hm)
    simp only [momentPairBasisGram_eq,momentPairGramRows_ordinary,List.flatten_cons,List.map_append,
      MomentGroupingMode.factor]
    simp only [List.length_map] at he
    exact he.trans ((sq_le_sq₀ (by positivity) (by positivity)).mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hb)
        (by decide : (0:Rat) ≤ 3)) (sq_nonneg R)))

/-- Structural outer groups have complete-record contributions, so the
    full product Gram retains the whole-unit energy bound. -/
theorem momentPairBasisGram_protectedOuter_eq (key : Option Nat) (basis : Fin p → List Nat)
    (us : List (List MomentPairObservation)) (i : Fin (p*p)) :
    momentPairBasisGram basis .privacyUnit (momentPairSharedGroup key) us i =
      ((momentPairBasisUnits key basis us).map (fun u => momentSharedInner u i)).sum := by
  rw [momentPairBasisGram_eq]
  have hswap :
      momentPairGramRows (momentPairProtectedData us) .privacyUnit (momentPairSharedGroup key) basis =
        (momentPairGramRows (momentPairProtectedData us) (momentPairSharedGroup key) .privacyUnit basis).map
          (fun (g,h,x) => (h,g,x)) := by
    simp [momentPairGramRows,List.map_map,Function.comp_def]
  rw [hswap,momentPairGramRows_protectedInner,momentTagSharedRows,List.map_map]
  have he : ((fun (g,h,x) => (h,g,x)) ∘ (fun (h,g,x) => (g,h,x))) =
      (id : Nat × (Nat × (Fin p → Rat)) → _) := by
    funext x
    rcases x with ⟨h,g,x⟩
    rfl
  rw [he,List.map_id]
  exact momentTagUnits_gram _ _ _

theorem momentPairBasisGram_insert_protectedOuter (key : Option Nat)
    (basis : Fin p → List Nat) (us : List (List MomentPairObservation))
    (unit : List MomentPairObservation) (b : Nat) (hb : unit.length ≤ b)
    (R : Rat) (hR : 0 ≤ R)
    (hn : ∀ row ∈ unit, (List.ofFn (fun i => (momentPairBasisValue basis row i)^2)).sum ≤ R^2) :
    (List.ofFn (fun i => (momentPairBasisGram basis .privacyUnit (momentPairSharedGroup key) (unit::us) i -
      momentPairBasisGram basis .privacyUnit (momentPairSharedGroup key) us i)^2)).sum ≤ ((b : Rat)*R^2)^2 := by
  let rows := unit.map (fun row => (key.elim 0 row.key,momentPairBasisValue basis row))
  have he := momentSharedInner_energy rows R hR (by
    intro r hr
    obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hr
    exact hn row hrow)
  simp only [momentPairBasisGram_protectedOuter_eq,momentPairBasisUnits,List.map_cons,List.sum_cons,
    add_sub_cancel_right]
  exact he.trans ((sq_le_sq₀ (by positivity) (by positivity)).mpr
    (mul_le_mul_of_nonneg_right (by simpa only [rows,List.length_map] using
      (show (unit.length : Rat) ≤ b by exact_mod_cast hb)) (sq_nonneg R)))

/-- Structural singleton outer groups reduce to the ordinary sum of
    observation outer products. -/
theorem momentPairBasisGram_insert_singletonOuter (h : MomentPairGroup)
    (basis : Fin p → List Nat) (us : List (List MomentPairObservation))
    (unit : List MomentPairObservation) (b : Nat) (hb : unit.length ≤ b)
    (R : Rat) (hn : ∀ row ∈ unit,
      (List.ofFn (fun i => (momentPairBasisValue basis row i)^2)).sum ≤ R^2) :
    (List.ofFn (fun i => (momentPairBasisGram basis .singleton h (unit::us) i -
      momentPairBasisGram basis .singleton h us i)^2)).sum ≤ ((b : Rat)*R^2)^2 := by
  let f (row : MomentPairObservation) := momentOuterProduct (momentPairBasisValue basis row) (momentPairBasisValue basis row)
  have he := momentSumEnergy_le unit f (fun _ => R^2) (fun _ _ => sq_nonneg R)
    (fun row hr => by simpa only [f,pow_two] using
      momentOuterProduct_energy (momentPairBasisValue basis row) (momentPairBasisValue basis row) R R (hn row hr) (hn row hr))
  have hv (vs : List (List MomentPairObservation)) (i : Fin (p*p)) :
      momentPairBasisGram basis .singleton h vs i = (vs.flatten.map (fun row => f row i)).sum := by
    unfold momentPairBasisGram
    rw [momentPairSingletonOuter_eq]
    simp [f,momentOuterProduct,momentPairBasisValue,List.map_append,List.prod_append]
  simp only [hv,List.flatten_cons,List.map_append,List.sum_append,add_sub_cancel_right]
  apply he.trans
  simp only [List.map_const',List.sum_replicate,nsmul_eq_mul]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mpr
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (sq_nonneg R))

theorem momentPairBasisSingleton_keys (g : MomentPairGroup) (basis : Fin p → List Nat)
    (us : List (List MomentPairObservation)) :
    ((momentPairGramRows (momentPairProtectedData us) g .singleton basis).map
      (fun x => x.2.1)).Nodup := by
  simp only [momentPairGramRows,List.map_map,Function.comp_def,MomentPairGroup.at]
  exact (List.nodup_finRange _).map Fin.val_injective

theorem momentPairBasisGram_ordinarySingleton_eq (key : Option Nat) (basis : Fin p → List Nat)
    (us : List (List MomentPairObservation)) (i : Fin (p*p)) :
    momentPairBasisGram basis (momentPairSharedGroup key) .singleton us i =
      momentGroupedOccupied ((us.flatten.map (fun row =>
        (key.elim 0 row.key,momentPairBasisValue basis row))).map (fun x => [x])) i := by
  rw [momentPairBasisGram_eq,momentSharedGram_unique _ (momentPairBasisSingleton_keys _ _ _)]
  have hp :
      (momentPairGramRows (momentPairProtectedData us) (momentPairSharedGroup key) .singleton basis).map
        (fun x => (x.1,x.2.2)) =
      (momentPairGramRows (momentPairProtectedData us) (momentPairSharedGroup key) (momentPairSharedGroup none) basis).map
        (fun x => (x.1,x.2.2)) := by simp [momentPairGramRows,List.map_map,Function.comp_def]
  rw [momentPairGramRows_ordinary] at hp
  simp only [List.map_map,Function.comp_def] at hp
  have he := congrArg (List.map (fun x => [x])) hp
  simp only [List.map_map,Function.comp_def] at he ⊢
  rw [he]

theorem momentPairBasisGram_protectedSingleton_eq (basis : Fin p → List Nat)
    (us : List (List MomentPairObservation)) (i : Fin (p*p)) :
    momentPairBasisGram basis .privacyUnit .singleton us i =
      ((us.map (fun u => momentGroupedGram (u.map (fun row => [momentPairBasisValue basis row])) i))).sum := by
  rw [momentPairBasisGram_eq,momentSharedGram_unique _ (momentPairBasisSingleton_keys _ _ _)]
  let rs := momentTagUnits 0 us
  let f (row : MomentPairObservation) := momentPairBasisValue basis row
  have hp :
      (momentPairGramRows (momentPairProtectedData us) .privacyUnit .singleton basis).map
        (fun x => (x.1,x.2.2)) = momentTagUnits 0 (us.map (List.map f)) := by
    rw [← momentTagUnits_map 0 us f]
    have he : (List.ofFn fun i : Fin rs.length => ((rs.get i).1,f (rs.get i).2)) =
        rs.map (fun (k,x) => (k,f x)) := by rw [← List.ofFn_getElem_eq_map]; rfl
    rw [← he]
    unfold momentPairGramRows momentPairProtectedData
    simp only [List.finRange,List.map_ofFn,Function.comp_def,MomentPairGroup.at,List.getElem_toArray]
    rfl
  have he := congrArg (List.map (fun x => [x])) hp
  simp only [List.map_map,Function.comp_def] at he
  rw [he,momentGroupedOccupied_tagSingles]
  simp only [List.map_map,Function.comp_def,f]

theorem momentPairBasisGram_insert_ordinarySingleton (key : Option Nat)
    (basis : Fin p → List Nat) (us : List (List MomentPairObservation))
    (unit : List MomentPairObservation) (b : Nat) (hb : unit.length ≤ b)
    (R : Rat) (hR : 0 ≤ R)
    (ho : ∀ u ∈ us, ∀ row ∈ u,
      (List.ofFn (fun i => (momentPairBasisValue basis row i)^2)).sum ≤ R^2)
    (hn : ∀ row ∈ unit, (List.ofFn (fun i => (momentPairBasisValue basis row i)^2)).sum ≤ R^2) :
    (List.ofFn (fun i => (momentPairBasisGram basis (momentPairSharedGroup key) .singleton (unit::us) i -
      momentPairBasisGram basis (momentPairSharedGroup key) .singleton us i)^2)).sum ≤ ((b : Rat)*R^2)^2 := by
  let f (row : MomentPairObservation) := (key.elim 0 row.key,momentPairBasisValue basis row)
  have he := momentGroupedOccupied_singletons_insert_energy (unit.map f) (us.flatten.map f) R hR
    (fun x hx => by obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hx; exact hn row hr)
    (fun x hx => by
      obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hx
      obtain ⟨u,hu,hm⟩ := List.mem_flatten.mp hr
      exact ho u hu row hm)
  simp only [momentPairBasisGram_ordinarySingleton_eq,List.flatten_cons,List.map_append]
  simp only [List.length_map] at he
  have hb' : (unit.length : Rat) ≤ b := by exact_mod_cast hb
  simpa only [f,List.map_append] using he.trans ((sq_le_sq₀ (by positivity) (by positivity)).mpr
    (mul_le_mul_of_nonneg_right hb' (sq_nonneg R)))

theorem momentPairBasisGram_insert_protectedSingleton
    (basis : Fin p → List Nat) (us : List (List MomentPairObservation))
    (unit : List MomentPairObservation) (b : Nat) (hb : unit.length ≤ b)
    (R : Rat) (hR : 0 ≤ R)
    (hn : ∀ row ∈ unit, (List.ofFn (fun i => (momentPairBasisValue basis row i)^2)).sum ≤ R^2) :
    (List.ofFn (fun i => (momentPairBasisGram basis .privacyUnit .singleton (unit::us) i -
      momentPairBasisGram basis .privacyUnit .singleton us i)^2)).sum ≤ ((b : Rat)*R^2)^2 := by
  let bs := unit.map (fun row => [momentPairBasisValue basis row])
  have he := momentGroupedGram_energy bs R hR (by
    intro x hx
    obtain ⟨bucket,hbucket,hx⟩ := List.mem_flatten.mp hx
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hbucket
    simp only [List.mem_singleton] at hx
    subst x
    exact hn row hr)
  have hm : bs.flatten.length = unit.length := by
    simp [bs,List.length_flatten,List.map_map,Function.comp_def]
  rw [hm] at he
  simp only [momentPairBasisGram_protectedSingleton_eq,List.map_cons,List.sum_cons,add_sub_cancel_right]
  exact he.trans ((sq_le_sq₀ (by positivity) (by positivity)).mpr
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (sq_nonneg R)))

/-- The same joint insertion theorem specializes to either structural
    grouping relationship or to general occupied inner buckets. -/
theorem momentPairBasisGram_insert_grouping (g h : MomentPairGroup)
    (basis : Fin p → List Nat) (us : List (List MomentPairObservation))
    (unit : List MomentPairObservation) (b : Nat) (hb : unit.length ≤ b)
    (R : Rat) (hR : 0 ≤ R)
    (ho : ∀ u ∈ us, ∀ row ∈ u,
      (List.ofFn (fun i => (momentPairBasisValue basis row i)^2)).sum ≤ R^2)
    (hn : ∀ row ∈ unit, (List.ofFn (fun i => (momentPairBasisValue basis row i)^2)).sum ≤ R^2) :
    (List.ofFn (fun i => (momentPairBasisGram basis g h (unit::us) i -
      momentPairBasisGram basis g h us i)^2)).sum ≤ (momentPairInsertionFactor g h*(b : Rat)*R^2)^2 := by
  cases g <;> cases h <;> simp [momentPairInsertionFactor,MomentPairGroup.structural]
  case all.all => exact momentPairBasisGram_insert .shared none none basis us unit b hb R hR ho hn
  case all.key k => exact momentPairBasisGram_insert .shared none (some k) basis us unit b hb R hR ho hn
  case all.privacyUnit =>
    simpa only [MomentGroupingMode.factor,momentPairSharedGroup,one_mul] using
      momentPairBasisGram_insert .privacyUnit none none basis us unit b hb R hR ho hn
  case key.all k => exact momentPairBasisGram_insert .shared (some k) none basis us unit b hb R hR ho hn
  case key.key g h => exact momentPairBasisGram_insert .shared (some g) (some h) basis us unit b hb R hR ho hn
  case key.privacyUnit k =>
    simpa only [MomentGroupingMode.factor,momentPairSharedGroup,one_mul] using
      momentPairBasisGram_insert .privacyUnit (some k) none basis us unit b hb R hR ho hn
  case privacyUnit.all => exact momentPairBasisGram_insert_protectedOuter none basis us unit b hb R hR hn
  case privacyUnit.key k => exact momentPairBasisGram_insert_protectedOuter (some k) basis us unit b hb R hR hn
  case privacyUnit.privacyUnit =>
    simpa only [momentPairBasisGram,momentPairValue_same,momentPairSharedGroup] using
      momentPairBasisGram_insert_protectedOuter none basis us unit b hb R hR hn
  case all.singleton => exact momentPairBasisGram_insert_ordinarySingleton none basis us unit b hb R hR ho hn
  case key.singleton k => exact momentPairBasisGram_insert_ordinarySingleton (some k) basis us unit b hb R hR ho hn
  case privacyUnit.singleton => exact momentPairBasisGram_insert_protectedSingleton basis us unit b hb R hR hn
  case singleton.all => exact momentPairBasisGram_insert_singletonOuter .all basis us unit b hb R hn
  case singleton.key k => exact momentPairBasisGram_insert_singletonOuter (.key k) basis us unit b hb R hn
  case singleton.privacyUnit => exact momentPairBasisGram_insert_singletonOuter .privacyUnit basis us unit b hb R hn
  case singleton.singleton => exact momentPairBasisGram_insert_singletonOuter .singleton basis us unit b hb R hn

end OpenDP
