module

public import OpenDP.Transformations.MomentGroupedNative

@[expose] public section

namespace OpenDP

open scoped BigOperators

set_option warningAsError true

/-- A distinct roster containing all occupied keys gives the same occupied
    buckets as the executable tree map, up to ordering. -/
theorem momentKeyBuckets_roster {A : Type} (rows : List (Nat × A)) (keys : List Nat)
    (hk : keys.Nodup) (hc : rows.map Prod.fst ⊆ keys) :
    ((keys.map (fun k => momentKeyBucket k rows)).filter (fun b => !b.isEmpty)).Perm
      ((momentKeyBuckets rows).toList.map Prod.snd) := by
  let m := momentKeyBuckets rows
  let bucket (k : Nat) := momentKeyBucket k rows
  have hm (k : Nat) : (!(bucket k).isEmpty) = true ↔ k ∈ m.keys := by
    rw [Std.TreeMap.mem_keys,Std.TreeMap.mem_iff_isSome_getElem?]
    change _ ↔ ((momentKeyBuckets rows)[k]?).isSome = true
    rw [momentKeyBuckets_lookup]
    change _ ↔ (if (bucket k).isEmpty then none else some (bucket k)).isSome = true
    cases (bucket k).isEmpty <;> simp
  let ks := keys.filter (fun k => !(bucket k).isEmpty)
  have hp : ks.Perm m.keys := by
    apply List.perm_iff_count.mpr
    intro k
    have hs : ks.Nodup := hk.filter _
    have he : k ∈ ks ↔ k ∈ m.keys := by
      rw [List.mem_filter,hm]
      exact ⟨fun h => h.2,fun h => ⟨hc (List.mem_dedup.mp
        ((momentKeyBuckets_keys rows).mem_iff.mp h)),h⟩⟩
    by_cases h : k ∈ m.keys
    · rw [List.count_eq_one_of_mem hs (he.mpr h),List.count_eq_one_of_mem m.nodup_keys h]
    · rw [List.count_eq_zero_of_not_mem (fun h' => h (he.mp h')),
        List.count_eq_zero_of_not_mem h]
  have hfilter (ls : List Nat) : (ls.map bucket).filter (fun b => !b.isEmpty) =
      (ls.filter (fun k => !(bucket k).isEmpty)).map bucket := by
    induction ls with
    | nil => rfl
    | cons k ls ih =>
      simp only [List.map_cons,List.filter_cons]
      cases (bucket k).isEmpty <;> simp [ih]
  have hvalues : m.keys.map bucket = m.toList.map Prod.snd := by
    rw [← Std.TreeMap.map_fst_toList_eq_keys,List.map_map]
    apply List.map_congr_left
    intro entry hent
    have hget := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hent
    have hb := momentKeyBuckets_getD rows entry.1
    change (m[entry.1]?).getD [] = bucket entry.1 at hb
    rw [hget,Option.getD_some] at hb
    exact hb.symm
  rw [hfilter keys,← hvalues]
  exact hp.map bucket

/-- A distinct covering roster retains each row exactly once. In
    particular the sum of inner masses is the complete outer mass. -/
theorem momentKeyRoster_mass {A : Type} (rows : List (Nat × A)) (keys : List Nat)
    (hk : keys.Nodup) (hc : rows.map Prod.fst ⊆ keys) :
    (keys.map (fun k => momentKeyBucket k rows)).flatten.length = rows.length := by
  simp only [List.length_flatten,List.map_map,Function.comp_def]
  induction rows with
  | nil => simp [momentKeyBucket]
  | cons r rs ih =>
    have hr : r.1 ∈ keys := hc (by simp)
    have ht : rs.map Prod.fst ⊆ keys := fun _ h => hc (by simp [h])
    have he (ks : List Nat) :
        (ks.map (fun k => (momentKeyBucket k (r::rs)).length)).sum =
          ks.count r.1+(ks.map (fun k => (momentKeyBucket k rs).length)).sum := by
      induction ks with
      | nil => simp
      | cons k ks hks =>
        have hl : (momentKeyBucket k (r::rs)).length =
            if r.1 = k then (momentKeyBucket k rs).length+1
            else (momentKeyBucket k rs).length := by
          by_cases h : r.1 = k <;> simp [momentKeyBucket,h]
        simp only [List.map_cons,List.sum_cons,List.count_cons,hks,hl]
        by_cases h : r.1 = k
        · simp [h]; omega
        · simp [h,Ne.symm h]; omega
    rw [he,List.count_eq_one_of_mem hk hr,ih ht]
    simp [Nat.add_comm]

/-- The list of occupied inner buckets, given rows keyed by the inner key. -/
def momentSharedInner {p : Nat} (rows : List (Nat × (Fin p → Rat))) (i : Fin (p*p)) : Rat :=
  momentGroupedGram ((momentKeyBuckets rows).toList.map Prod.snd) i

theorem momentSharedInner_roster {p : Nat} (rows : List (Nat × (Fin p → Rat)))
    (keys : List Nat) (hk : keys.Nodup) (hc : rows.map Prod.fst ⊆ keys) (i : Fin (p*p)) :
    momentSharedInner rows i = momentGroupedGram (keys.map (fun k => momentKeyBucket k rows)) i := by
  rw [← momentGroupedGram_filter_empty]
  unfold momentSharedInner
  exact momentGroupedGram_perm _ _ (momentKeyBuckets_roster rows keys hk hc).symm i

theorem momentKeyBucket_perm {A : Type} (xs ys : List (Nat × A)) (hp : xs.Perm ys) (k : Nat) :
    (momentKeyBucket k xs).Perm (momentKeyBucket k ys) := by
  unfold momentKeyBucket
  exact (hp.filter _).map _

/-- A permutation inside each corresponding bucket preserves the normalized
    Gram, including its denominator. -/
theorem momentGroupedGram_congr {p : Nat} (as bs : List (List (Fin p → Rat)))
    (h : List.Forall₂ List.Perm as bs) (i : Fin (p*p)) :
    momentGroupedGram as i = momentGroupedGram bs i := by
  have hb (xs ys : List (Fin p → Rat)) (hp : xs.Perm ys) :
      momentGroupedBucketLift xs i = momentGroupedBucketLift ys i := by
    have hs : momentGroupedBucketSum xs = momentGroupedBucketSum ys := by
      funext j
      exact (hp.map (fun x => x j)).sum_eq
    simp [momentGroupedBucketLift,hs]
  have hnum : momentGroupedNumerator as i = momentGroupedNumerator bs i := by
    induction h with
    | nil => rfl
    | cons hp _ ih =>
      simp only [momentGroupedNumerator,List.map_cons,List.sum_cons] at ih ⊢
      rw [hb _ _ hp,ih]
  have hmass : as.flatten.length = bs.flatten.length := by
    clear hnum
    induction h with
    | nil => rfl
    | cons hp _ ih => simp only [List.flatten_cons,List.length_append,hp.length_eq,ih]
  simp only [momentGroupedGram,hnum,hmass]

theorem momentSharedInner_perm {p : Nat} (xs ys : List (Nat × (Fin p → Rat)))
    (hp : xs.Perm ys) (i : Fin (p*p)) : momentSharedInner xs i = momentSharedInner ys i := by
  let keys := (xs.map Prod.fst).dedup
  have hcover : xs.map Prod.fst ⊆ keys := fun _ h => List.mem_dedup.mpr h
  have hy : ys.map Prod.fst ⊆ keys := fun _ h => hcover ((hp.map Prod.fst).mem_iff.mpr h)
  rw [momentSharedInner_roster xs keys (List.nodup_dedup _) hcover,
    momentSharedInner_roster ys keys (List.nodup_dedup _) hy]
  apply momentGroupedGram_congr
  induction keys with
  | nil => exact .nil
  | cons k ks ih => exact .cons (momentKeyBucket_perm xs ys hp k) ih

/-- Put the edited inner bucket (possibly empty) first on a shared roster. -/
theorem momentSharedInner_insert_eq {p : Nat} (rows : List (Nat × (Fin p → Rat)))
    (r : Nat × (Fin p → Rat)) :
    ∃ (bucket : List (Fin p → Rat)) (rest : List (List (Fin p → Rat))),
      (∀ i, momentSharedInner (r::rows) i - momentSharedInner rows i =
        momentGroupedGram ((r.2::bucket)::rest) i - momentGroupedGram (bucket::rest) i) ∧
      (∀ x ∈ (bucket::rest).flatten, ∃ y ∈ rows, y.2 = x) := by
  let ks := ((rows.map Prod.fst).dedup).filter (· != r.1)
  let keys := r.1 :: ks
  have hnot : r.1 ∉ ks := by simp [ks]
  have hk : keys.Nodup := List.nodup_cons.mpr ⟨hnot,(List.nodup_dedup _).filter _⟩
  have hc : rows.map Prod.fst ⊆ keys := by
    intro k h
    by_cases he : k = r.1
    · simp [keys,he]
    · simp [keys,ks,he,h]
  have hc' : (r::rows).map Prod.fst ⊆ keys := by
    intro k h
    rcases List.mem_cons.mp h with h | h
    · simp [keys,h]
    · exact hc h
  let bucket := momentKeyBucket r.1 rows
  let rest := ks.map (fun k => momentKeyBucket k rows)
  have hhead : momentKeyBucket r.1 (r::rows) = r.2 :: bucket := by simp [momentKeyBucket,bucket]
  have hrest : ks.map (fun k => momentKeyBucket k (r::rows)) = rest := by
    apply List.map_congr_left
    intro k hk'
    have he : r.1 ≠ k := fun h => hnot (h ▸ hk')
    simp [momentKeyBucket,he]
  have hdiff (i : Fin (p*p)) :
      momentSharedInner (r::rows) i-momentSharedInner rows i =
        momentGroupedGram ((r.2::bucket)::rest) i-momentGroupedGram (bucket::rest) i := by
    rw [momentSharedInner_roster _ keys hk hc',momentSharedInner_roster _ keys hk hc]
    simp only [keys,List.map_cons,hhead,hrest,bucket,rest]
  refine ⟨bucket,rest,hdiff,?_⟩
  intro x hx
  obtain ⟨bs,hbs,hx'⟩ := List.mem_flatten.mp hx
  have hb : bs ∈ keys.map (fun k => momentKeyBucket k rows) := by
    simpa only [keys,List.map_cons,bucket,rest] using hbs
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx'
  exact ⟨y,(List.mem_filter.mp hy).1,rfl⟩

theorem momentSharedInner_insert_energy {p : Nat} (rows : List (Nat × (Fin p → Rat)))
    (r : Nat × (Fin p → Rat)) (R : Rat) (hR : 0 ≤ R)
    (hr : (List.ofFn (fun i => (r.2 i)^2)).sum ≤ R^2)
    (ho : ∀ x ∈ rows, (List.ofFn (fun i => (x.2 i)^2)).sum ≤ R^2) :
    (List.ofFn (fun i => (momentSharedInner (r::rows) i-momentSharedInner rows i)^2)).sum ≤
      (3*R^2)^2 := by
  obtain ⟨bucket,rest,hdiff,hsub⟩ := momentSharedInner_insert_eq rows r
  simp only [hdiff]
  apply momentGroupedGram_insert_energy bucket rest r.2 R hR hr
  intro x hx
  obtain ⟨y,hy,rfl⟩ := hsub x hx
  exact ho y hy

/-- Sum one scalar per occupied bucket, with a proof-only roster. -/
theorem momentKeySum_roster {A : Type} (rows : List (Nat × A)) (keys : List Nat)
    (hk : keys.Nodup) (hc : rows.map Prod.fst ⊆ keys) (f : List A → Rat) (hf : f [] = 0) :
    ((momentKeyBuckets rows).toList.map (fun e => f e.2)).sum =
      (keys.map (fun k => f (momentKeyBucket k rows))).sum := by
  have h (bs : List (List A)) :
      (bs.map f).sum = ((bs.filter (fun b => !b.isEmpty)).map f).sum := by
    induction bs with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [hf,ih]
  have hp := ((momentKeyBuckets_roster rows keys hk hc).map f).sum_eq
  calc
    _ = (((momentKeyBuckets rows).toList.map Prod.snd).map f).sum := by rw [List.map_map]; rfl
    _ = (((keys.map (fun k => momentKeyBucket k rows)).filter (fun b => !b.isEmpty)).map f).sum := hp.symm
    _ = _ := by rw [← h,List.map_map]; rfl

/-- Each row has an outer key and an explicit inner key. The outer mass
    is shared by all inner buckets, including buckets shared by people. -/
def momentSharedGram {p : Nat} (rows : List (Nat × (Nat × (Fin p → Rat))))
    (i : Fin (p*p)) : Rat :=
  ((momentKeyBuckets rows).toList.map (fun e => momentSharedInner e.2 i)).sum

theorem momentSharedInner_empty {p : Nat} (i : Fin (p*p)) : momentSharedInner [] i = 0 := by
  rw [momentSharedInner_roster [] [] (by simp) (by simp)]
  simp [momentGroupedGram]

theorem momentSharedGram_roster {p : Nat} (rows : List (Nat × (Nat × (Fin p → Rat))))
    (keys : List Nat) (hk : keys.Nodup) (hc : rows.map Prod.fst ⊆ keys) (i : Fin (p*p)) :
    momentSharedGram rows i = (keys.map (fun k => momentSharedInner (momentKeyBucket k rows) i)).sum :=
  momentKeySum_roster rows keys hk hc (fun rs => momentSharedInner rs i) (momentSharedInner_empty i)

theorem momentSharedGram_perm {p : Nat} (xs ys : List (Nat × (Nat × (Fin p → Rat))))
    (hp : xs.Perm ys) (i : Fin (p*p)) : momentSharedGram xs i = momentSharedGram ys i := by
  let keys := (xs.map Prod.fst).dedup
  have hc : xs.map Prod.fst ⊆ keys := fun _ h => List.mem_dedup.mpr h
  have hy : ys.map Prod.fst ⊆ keys := fun _ h => hc ((hp.map Prod.fst).mem_iff.mpr h)
  rw [momentSharedGram_roster _ keys (List.nodup_dedup _) hc,
    momentSharedGram_roster _ keys (List.nodup_dedup _) hy]
  congr 1
  exact List.map_congr_left (fun k _ => momentSharedInner_perm _ _ (momentKeyBucket_perm xs ys hp k) i)

theorem momentSharedGram_empty {p : Nat} (i : Fin (p*p)) : momentSharedGram [] i = 0 := by
  rw [momentSharedGram_roster [] [] (by simp) (by simp)]
  rfl

/-- One row changes only its outer group. -/
theorem momentSharedGram_cons_eq {p : Nat} (rows : List (Nat × (Nat × (Fin p → Rat))))
    (r : Nat × (Nat × (Fin p → Rat))) (i : Fin (p*p)) :
    momentSharedGram (r::rows) i - momentSharedGram rows i =
      momentSharedInner (r.2 :: momentKeyBucket r.1 rows) i -
        momentSharedInner (momentKeyBucket r.1 rows) i := by
  let keys := ((r::rows).map Prod.fst).dedup
  have hc : (r::rows).map Prod.fst ⊆ keys := fun _ h => List.mem_dedup.mpr h
  have ho' : rows.map Prod.fst ⊆ keys := fun _ h => hc (by simp [h])
  have hk : r.1 ∈ keys := hc (by simp)
  rw [momentSharedGram_roster _ keys (List.nodup_dedup _) hc,
    momentSharedGram_roster _ keys (List.nodup_dedup _) ho']
  let f (rs : List (Nat × (Nat × (Fin p → Rat)))) := momentSharedInner (rs.map Prod.snd) i
  have h := momentGroupSum_cons keys (List.nodup_dedup _) Prod.fst f rows r
  have he (a b : Nat) : (a == b) = decide (a = b) := by by_cases h : a = b <;> simp [h]
  simpa only [hk,ite_true,momentGroupMap,f,momentKeyBucket,he,List.map_cons] using h

theorem momentSharedGram_cons_energy {p : Nat} (rows : List (Nat × (Nat × (Fin p → Rat))))
    (r : Nat × (Nat × (Fin p → Rat))) (R : Rat) (hR : 0 ≤ R)
    (hr : (List.ofFn (fun i => (r.2.2 i)^2)).sum ≤ R^2)
    (ho : ∀ x ∈ rows, (List.ofFn (fun i => (x.2.2 i)^2)).sum ≤ R^2) :
    (List.ofFn (fun i => (momentSharedGram (r::rows) i-momentSharedGram rows i)^2)).sum ≤
      (3*R^2)^2 := by
  simp only [momentSharedGram_cons_eq]
  apply momentSharedInner_insert_energy _ _ R hR hr
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact ho y (List.mem_filter.mp hy).1

/-- Adding a whole bounded record telescopes over its rows, no matter how
    many groups and already occupied inner buckets it touches. -/
theorem momentSharedGram_append_energy {p : Nat}
    (unit rows : List (Nat × (Nat × (Fin p → Rat)))) (R : Rat) (hR : 0 ≤ R)
    (hu : ∀ x ∈ unit, (List.ofFn (fun i => (x.2.2 i)^2)).sum ≤ R^2)
    (ho : ∀ x ∈ rows, (List.ofFn (fun i => (x.2.2 i)^2)).sum ≤ R^2) :
    (List.ofFn (fun i => (momentSharedGram (unit++rows) i-momentSharedGram rows i)^2)).sum ≤
      (3*(unit.length : Rat)*R^2)^2 := by
  induction unit with
  | nil => simp
  | cons r rs ih =>
    have ht := ih (fun x hx => hu x (by simp [hx]))
    have hl := momentSharedGram_cons_energy (rs++rows) r R hR (hu r (by simp))
      (fun x hx => (List.mem_append.mp hx).elim (fun h => hu x (by simp [h])) (ho x))
    have he := momentAddScaledEnergy_le
      (fun i => momentSharedGram (r::(rs++rows)) i-momentSharedGram (rs++rows) i)
      (fun i => momentSharedGram (rs++rows) i-momentSharedGram rows i)
      1 1 (3*R^2) (3*(rs.length : Rat)*R^2) (by positivity) (by positivity) hl ht
    simp only [abs_one,one_mul] at he
    have hdiff (i : Fin (p*p)) : momentSharedGram ((r::rs)++rows) i-momentSharedGram rows i =
        (momentSharedGram (r::(rs++rows)) i-momentSharedGram (rs++rows) i)+
          (momentSharedGram (rs++rows) i-momentSharedGram rows i) := by simp only [List.cons_append]; ring
    rw [show 3*((r::rs).length : Rat)*R^2 = 3*R^2+3*(rs.length : Rat)*R^2 by
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; ring]
    simpa only [hdiff] using he

/-- The executable reduction uses two tree maps, then accumulates the
    feature sums of occupied inner buckets once. -/
def momentSharedSummaries {p : Nat} (rows : List (Nat × (Nat × (Fin p → Rat)))) :
    List (Nat × List (Vector Rat p)) :=
  (momentKeyBuckets rows).toList.map fun (_,rs) =>
    let bs := (momentKeyBuckets rs).toList.map Prod.snd
    (bs.flatten.length,bs.map fun b => Vector.ofFn (momentGroupedBucketSum b))

theorem momentSharedContractExact_eq {p : Nat} (rows : List (Nat × (Nat × (Fin p → Rat))))
    (i : Fin (p*p)) :
    momentGroupedContractExact (momentSharedSummaries rows) i = momentSharedGram rows i := by
  rw [momentGroupedContractExact_eq_sum]
  unfold momentSharedSummaries momentSharedGram momentSharedInner
  simp only [List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro entry _
  rcases entry with ⟨g,bs⟩
  simp only [momentGroupedGram,momentGroupedNumerator,momentGroupedBucketLift,
    momentOuterProduct,Vector.getElem_ofFn,List.map_map,Function.comp_def]

end OpenDP
