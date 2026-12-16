module

public import OpenDP.Transformations.MomentPairPrivacy

@[expose] public section

namespace OpenDP

open scoped BigOperators
set_option warningAsError true

theorem momentTagUnits_flatten {A : Type} (start : Nat) (us : List (List A)) :
    (momentTagUnits start us).map Prod.snd = us.flatten := by
  induction us generalizing start with
  | nil => rfl
  | cons u us ih => simp [momentTagUnits,List.map_map,Function.comp_def,ih]

/-- The ordinary-key part of a pair request is evaluated on flattened
    observations. Neither ordinary grouping key encodes unit identity. -/
def momentPairOrdinaryRows (g h : Option Nat) (l r : List Nat)
    (us : List (List MomentPairObservation)) : List (Nat × (Nat × (Fin 2 → Rat))) :=
  us.flatten.map (fun row => (g.elim 0 row.key,h.elim 0 row.key,momentPairObservationFeature l r row))

theorem momentPairOrdinaryRows_eq (g h : Option Nat) (l r : List Nat)
    (us : List (List MomentPairObservation)) :
    momentPairNativeRows (momentPairProtectedData us) (momentPairSharedGroup g) (momentPairSharedGroup h) l r =
      momentPairOrdinaryRows g h l r us := by
  let rs := momentTagUnits 0 us
  let f (row : MomentPairObservation) := (g.elim 0 row.key,h.elim 0 row.key,momentPairObservationFeature l r row)
  have he : (List.ofFn fun i : Fin rs.length => f (rs.get i).2) = (rs.map Prod.snd).map f := by
    rw [List.map_map,← List.ofFn_getElem_eq_map]
    rfl
  rw [show momentPairOrdinaryRows g h l r us = us.flatten.map f from rfl,← momentTagUnits_flatten 0 us,← he]
  unfold momentPairNativeRows momentPairProtectedData
  simp only [List.finRange,List.map_ofFn,Function.comp_def,MomentPairGroup.at,List.getElem_toArray]
  cases g <;> cases h <;> apply congrArg List.ofFn <;> funext i <;> congr 2 <;>
    funext j <;> by_cases hj : j.val = 0 <;>
    simp [momentPairFeature,momentPairObservationFeature,momentPairProduct,hj,rs]

theorem momentPairOrdinary_eq (g h : Option Nat) (l r : List Nat)
    (us : List (List MomentPairObservation)) :
    momentPairValue (momentPairProtectedData us) (momentPairSharedGroup g) (momentPairSharedGroup h) l r =
      momentSharedGram (momentPairOrdinaryRows g h l r us) (finProdFinEquiv (0,1)) := by
  rw [← momentPairNativeValue_eq]
  unfold momentPairNativeValue
  rw [momentPairOrdinaryRows_eq,momentSharedContractExact_eq]

/-- A singleton inner grouping is intrinsically fresh for every added
    observation, even within a shared statistical group. -/
theorem momentKeyBucket_unique {A : Type} (rows : List (Nat × A)) (hn : (rows.map Prod.fst).Nodup)
    (r : Nat × A) (hr : r ∈ rows) : momentKeyBucket r.1 rows = [r.2] := by
  induction rows with
  | nil => simp at hr
  | cons x xs ih =>
    simp only [List.map_cons,List.nodup_cons] at hn
    rcases List.mem_cons.mp hr with he | he
    · subst r
      rw [show x::xs = [x]++xs from rfl,momentKeyBucket_append,momentKeyBucket_absent _ _ hn.1]
      simp [momentKeyBucket]
    · have hne : x.1 ≠ r.1 := fun h => hn.1 (List.mem_map.mpr ⟨r,he,h.symm⟩)
      rw [show x::xs = [x]++xs from rfl,momentKeyBucket_append,ih hn.2 he]
      simp [momentKeyBucket,hne]

theorem momentSharedInner_unique {p : Nat} (rows : List (Nat × (Fin p → Rat)))
    (hn : (rows.map Prod.fst).Nodup) (i : Fin (p*p)) :
    momentSharedInner rows i = momentGroupedGram (rows.map (fun r => [r.2])) i := by
  rw [momentSharedInner_roster _ _ hn (by rfl)]
  simp only [List.map_map,Function.comp_def]
  congr 1
  exact List.map_congr_left (fun r hr => momentKeyBucket_unique rows hn r hr)

theorem momentPairSingleton_keys (us : List (List MomentPairObservation))
    (g : MomentPairGroup) (l r : List Nat) :
    ((momentPairNativeRows (momentPairProtectedData us) g .singleton l r).map
      (fun x => x.2.1)).Nodup := by
  simp only [momentPairNativeRows,List.map_map,Function.comp_def,MomentPairGroup.at]
  exact (List.nodup_finRange _).map Fin.val_injective

theorem momentSingletonBuckets {p : Nat} (rows : List (Nat × (Fin p → Rat))) (g : Nat) :
    (((rows.map (fun x => [x])).map (momentPrivacyBucket g)).filter (fun b => !b.isEmpty)) =
      (momentKeyBucket g rows).map (fun x => [x]) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,momentPrivacyBucket,List.filter_cons,momentKeyBucket] at ih ⊢
    by_cases h : r.1 = g <;> simp [h] <;> simpa only [List.map_map] using ih

theorem momentSharedGram_unique {p : Nat} (rows : List (Nat × (Nat × (Fin p → Rat))))
    (hn : (rows.map (fun x => x.2.1)).Nodup) (i : Fin (p*p)) :
    momentSharedGram rows i =
      momentGroupedOccupied (rows.map (fun x => [(x.1,x.2.2)])) i := by
  let keys := (rows.map Prod.fst).dedup
  let units := rows.map (fun x => [(x.1,x.2.2)])
  have hcover : momentGroupedKeys units ⊆ keys := by
    intro k hk
    obtain ⟨r,hr,he⟩ := List.mem_map.mp (List.mem_dedup.mp hk)
    obtain ⟨bucket,hb,hr⟩ := List.mem_flatten.mp hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    simp only [List.mem_singleton] at hr
    subst r
    exact List.mem_dedup.mpr (List.mem_map.mpr ⟨x,hx,he⟩)
  rw [momentSharedGram_roster _ keys (List.nodup_dedup _) (fun _ h => List.mem_dedup.mpr h),
    momentGroupedOccupied,← momentGroupedRoster_eq keys (List.nodup_dedup _) units hcover]
  unfold momentGroupedByPrivacyUnit momentGroupedPooled
  simp only [List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro g _
  have hnd : ((momentKeyBucket g rows).map Prod.fst).Nodup := by
    unfold momentKeyBucket
    simp only [List.map_map,Function.comp_def]
    exact (List.Sublist.map _ List.filter_sublist).nodup hn
  rw [momentSharedInner_unique _ hnd,
    ← momentGroupedGram_filter_empty (units.map (momentPrivacyBucket g)) i]
  congr 1
  have he := momentSingletonBuckets (rows.map (fun x => (x.1,x.2.2))) g
  simpa [units,momentKeyBucket,List.filter_map,List.map_map,Function.comp_def] using he.symm

/-- Project the structural outer grouping, retaining one list per record.
    The arbitrary numeric inner labels do not affect this projection. -/
theorem momentPairOuterProjection (us : List (List MomentPairObservation)) (h : MomentPairGroup)
    (l r : List Nat) :
    (momentPairNativeRows (momentPairProtectedData us) .privacyUnit h l r).map
      (fun x => (x.1,x.2.2)) =
        momentTagUnits 0 (us.map (List.map (momentPairObservationFeature l r))) := by
  let rs := momentTagUnits 0 us
  let f := momentPairObservationFeature l r
  rw [← momentTagUnits_map 0 us f]
  have he : (List.ofFn fun i : Fin rs.length => ((rs.get i).1,f (rs.get i).2)) =
      rs.map (fun (k,x) => (k,f x)) := by rw [← List.ofFn_getElem_eq_map]; rfl
  rw [← he]
  unfold momentPairNativeRows momentPairProtectedData
  simp only [List.finRange,List.map_ofFn,Function.comp_def,MomentPairGroup.at,List.getElem_toArray]
  apply congrArg List.ofFn
  funext i
  congr 1
  funext j
  by_cases hj : j.val = 0 <;>
    simp [f,momentPairFeature,momentPairObservationFeature,momentPairProduct,hj,rs]

theorem momentPairOrdinaryProjection (us : List (List MomentPairObservation)) (g : Option Nat)
    (h : MomentPairGroup) (l r : List Nat) :
    (momentPairNativeRows (momentPairProtectedData us) (momentPairSharedGroup g) h l r).map
      (fun x => (x.1,x.2.2)) =
        (momentPairProtectedFeatures g l r us).flatten := by
  let rs := momentTagUnits 0 us
  let f (row : MomentPairObservation) := (g.elim 0 row.key,momentPairObservationFeature l r row)
  have he : (List.ofFn fun i : Fin rs.length => f (rs.get i).2) = (rs.map Prod.snd).map f := by
    rw [List.map_map,← List.ofFn_getElem_eq_map]
    rfl
  rw [show (momentPairProtectedFeatures g l r us).flatten = us.flatten.map f by
    simp [momentPairProtectedFeatures,f,List.map_flatten]]
  rw [← momentTagUnits_flatten 0 us,← he]
  unfold momentPairNativeRows momentPairProtectedData
  simp only [List.finRange,List.map_ofFn,Function.comp_def,MomentPairGroup.at,List.getElem_toArray]
  cases g <;> apply congrArg List.ofFn <;> funext i <;> congr 1 <;>
    funext j <;> by_cases hj : j.val = 0 <;>
    simp [momentPairFeature,momentPairObservationFeature,momentPairProduct,hj,rs]

theorem momentPairOrdinarySingleton_eq (g : Option Nat) (l r : List Nat)
    (us : List (List MomentPairObservation)) :
    momentPairValue (momentPairProtectedData us) (momentPairSharedGroup g) .singleton l r =
      momentGroupedOccupied ((momentPairProtectedFeatures g l r us).flatten.map (fun x => [x]))
        (finProdFinEquiv (0,1)) := by
  rw [← momentPairNativeValue_eq]
  unfold momentPairNativeValue
  rw [momentSharedContractExact_eq,momentSharedGram_unique _ (momentPairSingleton_keys _ _ _ _)]
  rw [← momentPairOrdinaryProjection us g .singleton l r,List.map_map]
  rfl

theorem momentGroupedOccupied_tagSingles {p : Nat} (us : List (List (Fin p → Rat)))
    (i : Fin (p*p)) :
    momentGroupedOccupied ((momentTagUnits 0 us).map (fun x => [x])) i =
      (us.map (fun u => momentGroupedGram (u.map (fun x => [x])) i)).sum := by
  let rows := momentTagUnits 0 us
  let units := rows.map (fun x => [x])
  let keys := List.range' 0 us.length
  have hc : momentGroupedKeys units ⊆ keys := by
    intro k hk
    obtain ⟨r,hr,he⟩ := List.mem_map.mp (List.mem_dedup.mp hk)
    obtain ⟨bucket,hb,hr⟩ := List.mem_flatten.mp hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    simp only [List.mem_singleton] at hr
    subst r
    exact momentTagUnits_keys 0 us (List.mem_map.mpr ⟨x,hx,he⟩)
  rw [momentGroupedOccupied,← momentGroupedRoster_eq keys List.nodup_range' units hc]
  unfold momentGroupedByPrivacyUnit momentGroupedPooled
  simp only [List.map_map,Function.comp_def]
  let eval (u : List (Fin p → Rat)) := momentGroupedGram (u.map (fun x => [x])) i
  have he := congrArg (List.map eval) (momentTagUnits_buckets 0 us)
  simp only [List.map_map,Function.comp_def] at he
  rw [← he]
  congr 1
  apply List.map_congr_left
  intro g _
  rw [← momentGroupedGram_filter_empty (units.map (momentPrivacyBucket g)) i,momentSingletonBuckets]

theorem momentPairProtectedSingleton_eq (l r : List Nat) (us : List (List MomentPairObservation)) :
    momentPairValue (momentPairProtectedData us) .privacyUnit .singleton l r =
      ((us.map (fun u => momentGroupedGram (u.map (fun row => [momentPairObservationFeature l r row]))
        (finProdFinEquiv (0,1))))).sum := by
  rw [← momentPairNativeValue_eq]
  unfold momentPairNativeValue
  rw [momentSharedContractExact_eq,momentSharedGram_unique _ (momentPairSingleton_keys _ _ _ _)]
  have he := congrArg (List.map (fun x => [x])) (momentPairOuterProjection us .singleton l r)
  simp only [List.map_map,Function.comp_def] at he
  rw [he,momentGroupedOccupied_tagSingles]
  simp only [List.map_map,Function.comp_def]

theorem momentPairSingletonOuter_eq (h : MomentPairGroup) (l r : List Nat)
    (us : List (List MomentPairObservation)) :
    momentPairValue (momentPairProtectedData us) .singleton h l r =
      (us.flatten.map (fun row => ((l++r).map row.value).prod)).sum := by
  rw [momentPairValue_outerSingleton]
  unfold momentPairRow momentPairProduct momentPairProtectedData
  rw [← List.sum_ofFn]
  simp only [List.getElem_toArray]
  let f (row : MomentPairObservation) := ((l++r).map row.value).prod
  change (List.ofFn (fun i : Fin (momentTagUnits 0 us).length =>
      f (momentTagUnits 0 us)[i.val].2)).sum = _
  have he := List.ofFn_getElem_eq_map (momentTagUnits 0 us) (fun x => f x.2)
  have hm := congrArg (List.map f) (momentTagUnits_flatten 0 us)
  simp only [List.map_map,Function.comp_def] at hm
  rw [he,hm]

end OpenDP
