module

public import OpenDP.Math.ListSum
public import Mathlib.Data.List.Dedup
public import Mathlib.Logic.Equiv.List
public import Std.Data.TreeMap.Lemmas

@[expose] public section

/-!
# Key buckets

Rows grouped by key in one pass through a tree map, and the bridge from sums
over the occupied buckets to sums over any covering roster of keys. The
executor of keyed terms groups rows this way instead of scanning every row for
every key.
-/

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

/-- Rows sharing a key, as buckets of a tree map keyed by the key's encoding. -/
def momentKeyGroups {α : Type} (key : α → List Nat) (rows : List α) : List (List α) :=
  (momentKeyBuckets (rows.map fun r => (Encodable.encode (key r),r))).toList.map Prod.snd

theorem momentKeyGroups_sum {α : Type} (key : α → List Nat) (rows : List α) (f : List α → Rat)
    (hf : f [] = 0) :
    ((momentKeyGroups key rows).map f).sum =
      ∑ k ∈ (rows.map key).toFinset, f (rows.filter fun r => key r = k) := by
  have hk : ((rows.map key).dedup.map Encodable.encode).Nodup :=
    (List.nodup_dedup _).map Encodable.encode_injective
  have hc : (rows.map fun r => (Encodable.encode (key r),r)).map Prod.fst ⊆
      (rows.map key).dedup.map Encodable.encode := by
    intro x hx
    simp only [List.map_map,Function.comp_def,List.mem_map] at hx
    obtain ⟨r,hr,rfl⟩ := hx
    exact List.mem_map.mpr ⟨key r,List.mem_dedup.mpr (List.mem_map.mpr ⟨r,hr,rfl⟩),rfl⟩
  have h := momentKeySum_roster _ _ hk hc f hf
  unfold momentKeyGroups
  rw [List.map_map]
  refine h.trans ?_
  rw [List.map_map,← List.sum_toFinset _ (List.nodup_dedup _),List.toFinset_dedup]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Function.comp_apply,momentKeyBucket,List.filter_map,List.map_map,Function.comp_def,
    Encodable.encode_inj]
  simp

end OpenDP
