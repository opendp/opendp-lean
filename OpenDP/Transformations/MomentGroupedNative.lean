module

public import OpenDP.Transformations.MomentGrouped
public import OpenDP.Transformations.MomentDecoder
public import Std.Data.TreeMap.Lemmas

@[expose] public section

namespace OpenDP

open scoped BigOperators

set_option warningAsError true

/-- A single-pass grouping of occupied keys. Within each bucket the
    original order is retained; no dense array indexed by private keys. -/
def momentKeyBuckets {A : Type} (rows : List (Nat × A)) : Std.TreeMap Nat (List A) :=
  rows.foldr (fun (g,x) m => m.insert g (x :: (m[g]?).getD [])) ∅

def momentKeyBucket {A : Type} (g : Nat) (rows : List (Nat × A)) : List A :=
  (rows.filter (fun r => decide (r.1 = g))).map Prod.snd

theorem momentKeyBuckets_lookup {A : Type} (rows : List (Nat × A)) (g : Nat) :
    (momentKeyBuckets rows)[g]? =
      if (momentKeyBucket g rows).isEmpty then none else some (momentKeyBucket g rows) := by
  induction rows with
  | nil => simp [momentKeyBuckets,momentKeyBucket]
  | cons r rs ih =>
    rcases r with ⟨k,x⟩
    simp only [momentKeyBuckets,List.foldr_cons] at ih ⊢
    rw [Std.TreeMap.getElem?_insert]
    by_cases h : k = g
    · subst k
      rw [ih]
      have hd (xs : List A) : (if xs.isEmpty then (none : Option (List A))
          else some xs).getD [] = xs := by cases xs <;> rfl
      simp [momentKeyBucket]
      exact hd _
    · have hc : compare k g ≠ .eq := by
        simpa [compare_eq_iff_eq] using h
      have hb : momentKeyBucket g ((k,x)::rs) = momentKeyBucket g rs := by
        unfold momentKeyBucket
        rw [List.filter_cons_of_neg (by simpa only [decide_eq_true_eq] using h)]
      rw [ih,hb]
      simp [hc]

/-- A tree map's occupied entries enumerate each key once. Filtering its
    entries for a key is exactly the corresponding optional lookup. -/
theorem momentKeyBucket_toList {A : Type} (m : Std.TreeMap Nat A) (g : Nat) :
    momentKeyBucket g m.toList = (m[g]?).toList := by
  have hnd : (m.toList.map Prod.fst).Nodup := by
    rw [Std.TreeMap.map_fst_toList_eq_keys]
    exact m.nodup_keys
  cases hm : m[g]? with
  | none =>
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
    have hkey : r.1 = g := of_decide_eq_true (List.mem_filter.mp hr).2
    have hmem := (List.mem_filter.mp hr).1
    have hget := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hmem
    rw [hkey,hm] at hget
    contradiction
  | some v =>
    have hn : (g,v) ∈ m.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hm
    have hfilter : m.toList.filter (fun r => decide (r.1 = g)) = [(g,v)] := by
      -- There is one entry with key g, and no other entry with the same key.
      let rs := m.toList
      have h (xs : List (Nat × A)) (hxs : (xs.map Prod.fst).Nodup)
          (hv : (g,v) ∈ xs) :
          xs.filter (fun r => decide (r.1 = g)) = [(g,v)] := by
        induction xs with
        | nil => simp at hv
        | cons x xs ih =>
          obtain ⟨hd,ht⟩ := List.nodup_cons.mp hxs
          rcases List.mem_cons.mp hv with h | h
          · subst x
            have he : xs.filter (fun r => decide (r.1 = g)) = [] := by
              apply List.eq_nil_iff_forall_not_mem.mpr
              intro r hr
              apply hd
              exact List.mem_map.mpr ⟨r,(List.mem_filter.mp hr).1,
                of_decide_eq_true (List.mem_filter.mp hr).2⟩
            simp [he]
          · have he : x.1 ≠ g := fun e => hd
              (List.mem_map.mpr ⟨(g,v),h,e.symm⟩)
            simp [he,ih ht h]
      exact h rs hnd hn
    simp [momentKeyBucket,hfilter]

/-- The private roster yielded by grouping is exactly the occupied keys;
    its ordering is immaterial for the rational statistic. -/
theorem momentKeyBuckets_keys {A : Type} (rows : List (Nat × A)) :
    (momentKeyBuckets rows).keys.Perm (rows.map Prod.fst).dedup := by
  apply List.perm_iff_count.mpr
  intro g
  have hl : (momentKeyBuckets rows).keys.Nodup := (momentKeyBuckets rows).nodup_keys
  have hr := List.nodup_dedup (rows.map Prod.fst)
  have hmem : g ∈ (momentKeyBuckets rows).keys ↔ g ∈ rows.map Prod.fst := by
    rw [Std.TreeMap.mem_keys,Std.TreeMap.mem_iff_isSome_getElem?,momentKeyBuckets_lookup]
    have he : (momentKeyBucket g rows).isEmpty = false ↔ g ∈ rows.map Prod.fst := by
      rw [List.isEmpty_eq_false_iff_exists_mem]
      constructor
      · rintro ⟨x,hx⟩
        obtain ⟨r,hr,_⟩ := List.mem_map.mp hx
        exact List.mem_map.mpr ⟨r,(List.mem_filter.mp hr).1,
          of_decide_eq_true (List.mem_filter.mp hr).2⟩
      · intro h
        obtain ⟨r,hr,he⟩ := List.mem_map.mp h
        exact ⟨r.2,List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true he⟩,rfl⟩⟩
    split <;> simp_all
  by_cases h : g ∈ rows.map Prod.fst
  · rw [List.count_eq_one_of_mem hl (hmem.mpr h),
      List.count_eq_one_of_mem hr (List.mem_dedup.mpr h)]
  · rw [List.count_eq_zero_of_not_mem (fun hg => h (hmem.mp hg)),
      List.count_eq_zero_of_not_mem (fun hg => h (List.mem_dedup.mp hg))]

/-- The map lookup and reference filter agree after treating absence as
    an empty bucket. -/
theorem momentKeyBuckets_getD {A : Type} (rows : List (Nat × A)) (g : Nat) :
    ((momentKeyBuckets rows)[g]?).getD [] = momentKeyBucket g rows := by
  rw [momentKeyBuckets_lookup]
  cases momentKeyBucket g rows <;> rfl

/-- Group one bucket per protected unit first, then pool those buckets by
    outer key. This never merges separate protected records into one bucket. -/
def momentNestedKeyBuckets {A : Type} (units : List (List (Nat × A))) :
    Std.TreeMap Nat (List (List A)) :=
  momentKeyBuckets (units.flatMap (fun rows => (momentKeyBuckets rows).toList))

theorem momentNestedKeyBuckets_getD {A : Type} (units : List (List (Nat × A))) (g : Nat) :
    ((momentNestedKeyBuckets units)[g]?).getD [] =
      (units.map (momentKeyBucket g)).filter (fun b => !b.isEmpty) := by
  unfold momentNestedKeyBuckets
  rw [momentKeyBuckets_getD]
  induction units with
  | nil => rfl
  | cons u us ih =>
    simp only [List.flatMap_cons,List.map_cons,List.filter_cons]
    rw [show momentKeyBucket g ((momentKeyBuckets u).toList ++
        us.flatMap (fun rows => (momentKeyBuckets rows).toList)) =
        momentKeyBucket g (momentKeyBuckets u).toList ++
          momentKeyBucket g (us.flatMap (fun rows => (momentKeyBuckets rows).toList)) by
        simp [momentKeyBucket,List.filter_append],ih,momentKeyBucket_toList,
      momentKeyBuckets_lookup]
    cases momentKeyBucket g u <;> rfl

theorem momentNestedKeyBuckets_cover {A : Type} (units : List (List (Nat × A))) :
    momentGroupedKeys units ⊆ (momentNestedKeyBuckets units).keys := by
  intro g hg
  obtain ⟨r,hr,he⟩ := List.mem_map.mp (List.mem_dedup.mp hg)
  obtain ⟨u,hu,hru⟩ := List.mem_flatten.mp hr
  have hgu : g ∈ (momentKeyBuckets u).keys := (momentKeyBuckets_keys u).mem_iff.mpr
    (List.mem_dedup.mpr (List.mem_map.mpr ⟨r,hru,he⟩))
  rw [← Std.TreeMap.map_fst_toList_eq_keys] at hgu
  obtain ⟨entry,he',hkey⟩ := List.mem_map.mp hgu
  apply (momentKeyBuckets_keys _).mem_iff.mpr
  apply List.mem_dedup.mpr
  exact List.mem_map.mpr ⟨entry,List.mem_flatMap.mpr ⟨u,hu,he'⟩,hkey⟩

/-- Empty inner buckets affect neither the numerator nor outer mass. -/
theorem momentGroupedGram_filter_empty {p : Nat} (bs : List (List (Fin p → Rat)))
    (i : Fin (p*p)) :
    momentGroupedGram (bs.filter (fun b => !b.isEmpty)) i = momentGroupedGram bs i := by
  have hmass : (bs.filter (fun b => !b.isEmpty)).flatten = bs.flatten := by
    induction bs with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [ih]
  have hnum : momentGroupedNumerator (bs.filter (fun b => !b.isEmpty)) i =
      momentGroupedNumerator bs i := by
    clear hmass
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      cases b <;> simp [momentGroupedNumerator,momentGroupedBucketLift,momentOuterProduct,
        momentGroupedBucketSum] at ih ⊢ <;> rw [ih]
  simp only [momentGroupedGram,hmass,hnum]

/-- Each occupied bucket is reduced to its mass and its exact feature sum
    once. The reduction never materializes the lifted Gram matrix. -/
def momentGroupedSummaries {p : Nat} (units : List (List (Nat × (Fin p → Rat)))) :
    List (Nat × List (Vector Rat p)) :=
  (momentNestedKeyBuckets units).toList.map fun (_,bs) =>
    (bs.flatten.length,bs.map fun b => Vector.ofFn (momentGroupedBucketSum b))

def momentGroupedContractExact {p : Nat} (gs : List (Nat × List (Vector Rat p)))
    (i : Fin (p*p)) : Rat :=
  let ab := finProdFinEquiv.symm i
  gs.foldl (fun total (mass,bs) =>
    total + bs.foldl (fun inner b => inner + b[ab.1.val] * b[ab.2.val]) 0 / (mass : Rat)) 0

theorem momentGroupedContractExact_eq_sum {p : Nat} (gs : List (Nat × List (Vector Rat p)))
    (i : Fin (p*p)) :
    momentGroupedContractExact gs i =
  let ab := finProdFinEquiv.symm i
  (gs.map fun (mass,bs) =>
    (bs.map fun b => b[ab.1.val] * b[ab.2.val]).sum / (mass : Rat)).sum := by
  simp only [momentGroupedContractExact, List.sum_eq_foldl, List.foldl_map]

theorem momentGroupedContractExact_eq {p : Nat} (units : List (List (Nat × (Fin p → Rat))))
    (i : Fin (p*p)) :
    momentGroupedContractExact (momentGroupedSummaries units) i = momentGroupedOccupied units i := by
  let m := momentNestedKeyBuckets units
  rw [momentGroupedOccupied,← momentGroupedRoster_eq m.keys m.nodup_keys units
    (momentNestedKeyBuckets_cover units)]
  rw [momentGroupedContractExact_eq_sum]
  unfold momentGroupedSummaries momentGroupedByPrivacyUnit momentGroupedPooled
  simp only [List.map_map,Function.comp_def]
  rw [← Std.TreeMap.map_fst_toList_eq_keys]
  simp only [List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro entry hent
  rcases entry with ⟨g,bs⟩
  have hget := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hent
  have he := momentNestedKeyBuckets_getD units g
  change (m[g]?).getD [] = _ at he
  rw [hget,Option.getD_some] at he
  subst bs
  rw [← momentGroupedGram_filter_empty (units.map (momentPrivacyBucket g)) i]
  simp only [momentGroupedGram,momentGroupedNumerator,
    momentGroupedBucketLift,momentOuterProduct,Vector.getElem_ofFn]
  rfl


end OpenDP
