module

public import OpenDP.Transformations.MomentPairGrouped

@[expose] public section

namespace OpenDP

open scoped BigOperators

set_option warningAsError true

/-- Assign identity by protected record position, not by a private key
    supplied by the caller. Distinct records always create distinct tags. -/
def momentTagUnits {A : Type} (start : Nat) : List (List A) → List (Nat × A)
  | [] => []
  | u::us => u.map (fun x => (start,x)) ++ momentTagUnits (start+1) us

theorem momentTagUnits_keys {A : Type} (start : Nat) (us : List (List A)) :
    (momentTagUnits start us).map Prod.fst ⊆ List.range' start us.length := by
  induction us generalizing start with
  | nil => simp [momentTagUnits]
  | cons u us ih =>
    intro k hk
    simp only [momentTagUnits,List.map_append,List.mem_append,List.map_map,
      Function.comp_def,List.length_cons,List.range'_succ,List.mem_cons] at hk ⊢
    rcases hk with hk | hk
    · obtain ⟨x,_,he⟩ := List.mem_map.mp hk
      exact Or.inl he.symm
    · exact Or.inr (ih (start+1) hk)

theorem momentKeyBucket_absent {A : Type} (rows : List (Nat × A)) (k : Nat)
    (h : k ∉ rows.map Prod.fst) : momentKeyBucket k rows = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
  exact h (List.mem_map.mpr ⟨r,(List.mem_filter.mp hr).1,
    of_decide_eq_true (List.mem_filter.mp hr).2⟩)

theorem momentKeyBucket_append {A : Type} (k : Nat) (xs ys : List (Nat × A)) :
    momentKeyBucket k (xs++ys) = momentKeyBucket k xs ++ momentKeyBucket k ys := by
  simp [momentKeyBucket,List.filter_append]

theorem momentTagUnits_head {A : Type} (start : Nat) (u : List A) (us : List (List A)) :
    momentKeyBucket start (momentTagUnits start (u::us)) = u := by
  rw [momentTagUnits,momentKeyBucket_append,momentKeyBucket_absent (momentTagUnits (start+1) us) start (by
    intro hm
    have h := List.mem_range'_1.mp (momentTagUnits_keys (start+1) us hm)
    omega)]
  simp [momentKeyBucket,List.filter_map,List.map_map,Function.comp_def]

theorem momentTagUnits_tail {A : Type} (start k : Nat) (u : List A) (us : List (List A))
    (hk : start < k) :
    momentKeyBucket k (momentTagUnits start (u::us)) =
      momentKeyBucket k (momentTagUnits (start+1) us) := by
  rw [momentTagUnits,momentKeyBucket_append,momentKeyBucket_absent _ k (by
    intro hm
    obtain ⟨x,_,he⟩ := List.mem_map.mp (by simpa only [List.map_map,Function.comp_def] using hm)
    exact (Nat.ne_of_lt hk) he)]
  simp

theorem momentTagUnits_buckets {A : Type} (start : Nat) (us : List (List A)) :
    (List.range' start us.length).map (fun k => momentKeyBucket k (momentTagUnits start us)) = us := by
  induction us generalizing start with
  | nil => rfl
  | cons u us ih =>
    simp only [List.length_cons,List.range'_succ,List.map_cons,momentTagUnits_head]
    congr 1
    refine (List.map_congr_left (g := fun k => momentKeyBucket k (momentTagUnits (start+1) us)) ?_).trans
      (ih (start+1))
    intro k hk
    exact momentTagUnits_tail start k u us (by have h := List.mem_range'_1.mp hk; omega)

/-- Tag the inner grouping by the complete protected record; the outer
    statistical key remains an ordinary row field. -/
def momentTagSharedRows {A : Type} (start : Nat) (us : List (List (Nat × A))) :
    List (Nat × (Nat × A)) :=
  (momentTagUnits start us).map (fun (h,g,x) => (g,h,x))

theorem momentTagSharedRows_outer {A : Type} (start g : Nat) (us : List (List (Nat × A))) :
    momentKeyBucket g (momentTagSharedRows start us) =
      momentTagUnits start (us.map (fun u => momentKeyBucket g u)) := by
  induction us generalizing start with
  | nil => rfl
  | cons u us ih =>
    simp only [momentTagSharedRows,momentTagUnits,List.map_append,List.map_cons,
      momentKeyBucket_append,List.map_map,Function.comp_def]
    rw [← momentTagSharedRows,ih]
    congr 1
    simp [momentKeyBucket,List.filter_map,List.map_map,Function.comp_def]

theorem momentTagSharedRows_keys {A : Type} (start : Nat) (us : List (List (Nat × A))) :
    (momentTagSharedRows start us).map Prod.fst = us.flatten.map Prod.fst := by
  induction us generalizing start with
  | nil => rfl
  | cons u us ih =>
    simp only [momentTagSharedRows,momentTagUnits,List.map_append,List.map_map,Function.comp_def,
      List.flatten_cons]
    congr 1
    simpa only [momentTagSharedRows,List.map_map,Function.comp_def] using ih (start+1)

/-- The ordinary shared-key Gram with structural privacy tags is the
    already certified new-inner-bucket statistic, for any record order
    and any private outer keys. -/
theorem momentTagSharedRows_gram {p : Nat} (start : Nat) (us : List (List (Nat × (Fin p → Rat))))
    (i : Fin (p*p)) :
    momentSharedGram (momentTagSharedRows start us) i = momentGroupedOccupied us i := by
  let keys := momentGroupedKeys us
  have hk : keys.Nodup := List.nodup_dedup _
  have hc : (momentTagSharedRows start us).map Prod.fst ⊆ keys := by
    rw [momentTagSharedRows_keys]
    exact fun k h => List.mem_dedup.mpr h
  rw [momentSharedGram_roster _ keys hk hc,momentGroupedOccupied]
  unfold momentGroupedByPrivacyUnit momentGroupedPooled
  simp only [List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro g _
  rw [momentTagSharedRows_outer]
  let buckets := us.map (fun u => momentKeyBucket g u)
  change momentSharedInner (momentTagUnits start buckets) i = _
  rw [momentSharedInner_roster _ (List.range' start buckets.length) (List.nodup_range') (momentTagUnits_keys _ _),
    momentTagUnits_buckets]
  rfl

theorem momentTagUnits_map {A B : Type} (start : Nat) (us : List (List A)) (f : A → B) :
    (momentTagUnits start us).map (fun (k,x) => (k,f x)) =
      momentTagUnits start (us.map (List.map f)) := by
  induction us generalizing start with
  | nil => rfl
  | cons u us ih =>
    simp [momentTagUnits,List.map_map,Function.comp_def,ih]

/-- Logical row fields before a protected-unit identity is assigned. -/
structure MomentPairObservation where
  key : Nat → Nat
  value : Nat → Rat

def momentPairProtectedData (us : List (List MomentPairObservation)) :
    MomentPairData (momentTagUnits 0 us).length :=
  let rs := (momentTagUnits 0 us).toArray
  let atRow (i : Fin (momentTagUnits 0 us).length) := rs[i.val]'(by simp [rs])
  ⟨fun k i => (atRow i).2.key k,fun i => (atRow i).1,fun i j => (atRow i).2.value j⟩

def momentPairSharedGroup : Option Nat → MomentPairGroup
  | none => .all
  | some k => .key k

def momentPairObservationFeature (l r : List Nat) (row : MomentPairObservation) (j : Fin 2) : Rat :=
  ((if j.val = 0 then l else r).map row.value).prod

def momentPairProtectedFeatures (key : Option Nat) (l r : List Nat)
    (us : List (List MomentPairObservation)) : List (List (Nat × (Fin 2 → Rat))) :=
  us.map fun u => u.map fun row =>
    (key.elim 0 row.key,momentPairObservationFeature l r row)

theorem momentPairProtectedRows_eq (key : Option Nat) (l r : List Nat)
    (us : List (List MomentPairObservation)) :
    momentPairNativeRows (momentPairProtectedData us) (momentPairSharedGroup key) .privacyUnit l r =
      momentTagSharedRows 0 (momentPairProtectedFeatures key l r us) := by
  unfold momentPairNativeRows momentPairProtectedData
  simp only [List.finRange,List.map_ofFn,Function.comp_def,MomentPairGroup.at,List.getElem_toArray]
  let f (row : MomentPairObservation) :=
    (key.elim 0 row.key,momentPairObservationFeature l r row)
  let rs := momentTagUnits 0 us
  have he : (List.ofFn fun i : Fin rs.length =>
      (key.elim 0 (rs.get i).2.key,(rs.get i).1,momentPairObservationFeature l r (rs.get i).2)) =
      rs.map (fun (h,row) => (key.elim 0 row.key,h,momentPairObservationFeature l r row)) := by
    rw [← List.ofFn_getElem_eq_map]
    rfl
  have hm : (momentTagUnits 0 us).map (fun (h,row) => (key.elim 0 row.key,h,momentPairObservationFeature l r row)) =
      momentTagSharedRows 0 (momentPairProtectedFeatures key l r us) := by
    unfold momentTagSharedRows momentPairProtectedFeatures
    change _ = (momentTagUnits 0 (us.map (List.map f))).map _
    rw [← momentTagUnits_map 0 us f,List.map_map]
    rfl
  rw [← hm,← he]
  cases key <;> apply congrArg List.ofFn <;> funext i <;> congr 2 <;>
    funext j <;> by_cases hj : j.val = 0 <;>
    simp [momentPairFeature,momentPairObservationFeature,momentPairProduct,hj,rs]

/-- The shared-outer, protected-inner pair request uses the actual
    b R² certificate for structurally distinct protected records. -/
theorem momentPairProtectedInner_eq (key : Option Nat) (l r : List Nat)
    (us : List (List MomentPairObservation)) :
    momentPairValue (momentPairProtectedData us) (momentPairSharedGroup key) .privacyUnit l r =
      momentGroupedOccupied (momentPairProtectedFeatures key l r us) (finProdFinEquiv (0,1)) := by
  rw [← momentPairNativeValue_eq]
  unfold momentPairNativeValue
  rw [momentPairProtectedRows_eq,momentSharedContractExact_eq,momentTagSharedRows_gram]

theorem momentPairProtectedInner_insert (key : Option Nat) (l r : List Nat)
    (us : List (List MomentPairObservation)) (unit : List MomentPairObservation)
    (b : Nat) (hb : unit.length ≤ b) (R : Rat) (hR : 0 ≤ R)
    (ho : ∀ u ∈ us, ∀ row ∈ u, (List.ofFn (fun j =>
      (momentPairObservationFeature l r row j)^2)).sum ≤ R^2)
    (hn : ∀ row ∈ unit, (List.ofFn (fun j =>
      (momentPairObservationFeature l r row j)^2)).sum ≤ R^2) :
    |momentPairValue (momentPairProtectedData (unit::us)) (momentPairSharedGroup key) .privacyUnit l r -
      momentPairValue (momentPairProtectedData us) (momentPairSharedGroup key) .privacyUnit l r|
      ≤ (b : Rat)*R^2 := by
  rw [momentPairProtectedInner_eq,momentPairProtectedInner_eq]
  let f (row : MomentPairObservation) := (key.elim 0 row.key,momentPairObservationFeature l r row)
  let old := us.map (List.map f)
  let new := unit.map f
  have hold : ∀ rows ∈ old, ∀ r ∈ rows,
      (List.ofFn (fun j => (r.2 j)^2)).sum ≤ R^2 := by
    intro rows hr r hm
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hm
    exact ho u hu row hrow
  have hnew : ∀ r ∈ new, (List.ofFn (fun j => (r.2 j)^2)).sum ≤ R^2 := by
    intro r hr
    obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hr
    exact hn row hrow
  have hmass : new.length ≤ b := by simpa only [new,List.length_map] using hb
  have he := momentGroupedOccupied_insert_energy old new b hmass R hR hold hnew
  rw [List.sum_ofFn] at he
  let i : Fin (2*2) := finProdFinEquiv (0,1)
  change |momentGroupedOccupied (new::old) i-momentGroupedOccupied old i| ≤ _
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  exact (Finset.single_le_sum (fun j _ => sq_nonneg
    (momentGroupedOccupied (new::old) j-momentGroupedOccupied old j)) (Finset.mem_univ i)).trans he

/-- Structural outer groups make the statistic a sum of complete-record
    contributions, regardless of the ordinary inner key. -/
theorem momentTagUnits_gram {p : Nat} (start : Nat)
    (us : List (List (Nat × (Fin p → Rat)))) (i : Fin (p*p)) :
    momentSharedGram (momentTagUnits start us) i = (us.map (fun u => momentSharedInner u i)).sum := by
  rw [momentSharedGram_roster _ (List.range' start us.length) List.nodup_range' (momentTagUnits_keys _ _)]
  have he := congrArg (List.map (fun u => momentSharedInner u i)) (momentTagUnits_buckets start us)
  simp only [List.map_map,Function.comp_def] at he
  rw [he]

theorem momentPairProtectedOuter_eq (key : Option Nat) (l r : List Nat)
    (us : List (List MomentPairObservation)) :
    momentPairValue (momentPairProtectedData us) .privacyUnit (momentPairSharedGroup key) l r =
      ((momentPairProtectedFeatures key l r us).map
        (fun u => momentSharedInner u (finProdFinEquiv (0,1)))).sum := by
  rw [← momentPairNativeValue_eq]
  unfold momentPairNativeValue
  rw [momentSharedContractExact_eq]
  have hswap :
      momentPairNativeRows (momentPairProtectedData us) .privacyUnit (momentPairSharedGroup key) l r =
        (momentPairNativeRows (momentPairProtectedData us) (momentPairSharedGroup key) .privacyUnit l r).map
          (fun (g,h,x) => (h,g,x)) := by
    simp [momentPairNativeRows,List.map_map,Function.comp_def]
  rw [hswap,momentPairProtectedRows_eq,momentTagSharedRows,List.map_map]
  have he : ((fun (g,h,x) => (h,g,x)) ∘ (fun (h,g,x) => (g,h,x))) =
      (id : Nat × (Nat × (Fin 2 → Rat)) → _) := by
    funext x
    rcases x with ⟨h,g,x⟩
    rfl
  rw [he,List.map_id]
  exact momentTagUnits_gram _ _ _

theorem momentSharedInner_energy {p : Nat} (rows : List (Nat × (Fin p → Rat)))
    (R : Rat) (hR : 0 ≤ R) (hx : ∀ row ∈ rows,
      (List.ofFn (fun j => (row.2 j)^2)).sum ≤ R^2) :
    (List.ofFn (fun i => (momentSharedInner rows i)^2)).sum ≤ ((rows.length : Rat)*R^2)^2 := by
  let keys := (rows.map Prod.fst).dedup
  have hk : keys.Nodup := List.nodup_dedup _
  have hc : rows.map Prod.fst ⊆ keys := fun _ h => List.mem_dedup.mpr h
  simp only [momentSharedInner_roster rows keys hk hc]
  have he := momentGroupedGram_energy (keys.map (fun k => momentKeyBucket k rows)) R hR (by
    intro x hm
    obtain ⟨bucket,hb,hmem⟩ := List.mem_flatten.mp hm
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hmem
    exact hx row (List.mem_filter.mp hr).1)
  rwa [momentKeyRoster_mass rows keys hk hc] at he

theorem momentPairProtectedOuter_insert (key : Option Nat) (l r : List Nat)
    (us : List (List MomentPairObservation)) (unit : List MomentPairObservation)
    (b : Nat) (hb : unit.length ≤ b) (R : Rat) (hR : 0 ≤ R)
    (hn : ∀ row ∈ unit, (List.ofFn (fun j =>
      (momentPairObservationFeature l r row j)^2)).sum ≤ R^2) :
    |momentPairValue (momentPairProtectedData (unit::us)) .privacyUnit (momentPairSharedGroup key) l r -
      momentPairValue (momentPairProtectedData us) .privacyUnit (momentPairSharedGroup key) l r|
      ≤ (b : Rat)*R^2 := by
  rw [momentPairProtectedOuter_eq,momentPairProtectedOuter_eq]
  let f (row : MomentPairObservation) := (key.elim 0 row.key,momentPairObservationFeature l r row)
  let rows := unit.map f
  let i : Fin (2*2) := finProdFinEquiv (0,1)
  simp only [momentPairProtectedFeatures,List.map_cons,List.sum_cons,add_sub_cancel_right]
  change |momentSharedInner rows i| ≤ _
  have he := momentSharedInner_energy rows R hR (by
    intro r hr
    obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hr
    exact hn row hrow)
  rw [List.sum_ofFn] at he
  have hi := (Finset.single_le_sum (fun j _ => sq_nonneg (momentSharedInner rows j))
    (Finset.mem_univ i)).trans he
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  apply hi.trans
  apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg R)
  simpa only [rows,List.length_map] using (show (unit.length : Rat) ≤ b by exact_mod_cast hb)

def MomentPairRequest.protectedValue (request : MomentPairRequest)
    (us : List (List MomentPairObservation)) : Rat :=
  request.groupedValue (momentPairProtectedData us)

theorem MomentPairRequest.protectedValue_eq (request : MomentPairRequest)
    (us : List (List MomentPairObservation)) :
    request.protectedValue us = request.value (momentPairProtectedData us) :=
  request.groupedValue_eq _

/-- Evaluate the fixed-size physical vector using shared sparse summaries.
    Protected-unit and singleton identities are supplied by the same
    protected input tagging used in the mathematical semantics. -/
def CertifiedMomentPairLayout.protectedEncoding {logical : Array MomentPairRequest}
    (layout : CertifiedMomentPairLayout logical) (us : List (List MomentPairObservation)) :
    Vector Rat layout.physical.size :=
  let d := momentPairProtectedData us
  let ss := momentPairSummaries d layout.physical.toList.flatten
  Vector.ofFn fun i => layout.physical[i.val].groupedValueWith d ss

theorem CertifiedMomentPairLayout.protected_sound {logical : Array MomentPairRequest}
    (layout : CertifiedMomentPairLayout logical) (i : Fin logical.size)
    (us : List (List MomentPairObservation)) :
    logical[i.val].value (momentPairProtectedData us) =
      ((layout.views i).weights.map (fun w => w.2*(layout.protectedEncoding us)[w.1.val])).sum := by
  simpa only [CertifiedMomentPairLayout.protectedEncoding,Vector.getElem_ofFn,
    MomentPairRequest.groupedValueWith_eq] using
    (layout.views i).sound (momentPairProtectedData us)

end OpenDP
