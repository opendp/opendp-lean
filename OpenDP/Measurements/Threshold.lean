module

public import OpenDP.Measurements.Vector
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Floor.Defs

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

open Compact (Sampler)
open FloatLib.Floats.Formats.BinaryInterchange

/-- Integer thresholding takes place before any carrier saturation.
    A negative threshold retains the strict lower tail. -/
def integerThresholdKeep (threshold z : Int) : Bool :=
  if threshold < 0 then decide (z < threshold) else decide (threshold < z)

/-- Thresholding of a release is ordinary postprocessing. -/
def thresholdOutput (keep : A → Bool) (z : A) : Option A :=
  if keep z then some z else none

/-- Absent keys and explicit zero entries must have identical releases. -/
def integerThresholdAt (noise : Int → Sampler Int) (threshold x : Int) :
    Sampler (Option Int) :=
  if x = 0 then Sampler.pure none
  else Sampler.map (thresholdOutput (integerThresholdKeep threshold)) (noise x)

theorem integerThresholdAt_normalized (noise : Int → Sampler Int)
    (hn : ∀ x, (noise x).Normalized) (threshold x : Int) :
    (integerThresholdAt noise threshold x).Normalized := by
  unfold integerThresholdAt
  split
  · exact Sampler.pure_normalized _
  · exact Sampler.map_normalized _ _ (hn x)

/-- The point mass of suppression is the complement of the retention
    event, independently of the underlying noise distribution. -/
theorem thresholdOutput_suppression (p : Sampler A) (hp : p.Normalized)
    (keep : A → Bool) :
    1 - Law.mass p.law keep ≤
      (Sampler.map (thresholdOutput keep) p).law none := by
  classical
  rw [Compact.Sampler.map_law_push]
  have hs : Law.mass p.law keep + Law.push p.law (thresholdOutput keep) none = 1 := by
    unfold Law.mass Law.push
    rw [← tsum_add]
    calc
      _ = ∑' a, p.law a := by
        apply tsum_congr
        intro a
        cases h : keep a <;> simp [thresholdOutput, h]
      _ = 1 := hp
  exact tsub_le_iff_right.mpr (by rw [add_comm, hs])

theorem integerThresholdAt_suppression (noise : Int → Sampler Int)
    (hn : ∀ x, (noise x).Normalized) (threshold x : Int) :
    1 - Law.mass (noise x).law (integerThresholdKeep threshold) ≤
      (integerThresholdAt noise threshold x).law none := by
  classical
  unfold integerThresholdAt
  split
  · simp only [Sampler.law_pure, ite_true]
    exact tsub_le_self
  · exact thresholdOutput_suppression (noise x) (hn x) _


/-- Sample each entry independently and drop suppressed entries. The order
    of the supplied list is preserved; the public map release sorts first. -/
def thresholdEntries (noise : A → Sampler (Option B)) (xs : List (K × A)) :
    Sampler (List (K × B)) :=
  Sampler.map (List.filterMap id) (vectorNoise
    (fun kv => Sampler.map (fun z => z.map (fun v => (kv.1,v))) (noise kv.2)) xs)

theorem thresholdEntries_normalized (noise : A → Sampler (Option B))
    (hn : ∀ x, (noise x).Normalized) (xs : List (K × A)) :
    (thresholdEntries noise xs).Normalized := by
  unfold thresholdEntries
  apply Sampler.map_normalized
  apply vectorNoise_normalized
  intro kv
  exact Sampler.map_normalized (fun z : Option B => z.map (fun v => (kv.1,v)))
    (noise kv.2) (hn kv.2)

private theorem thresholdEntries_run_cons (noise : A → Sampler (Option B))
    (x : K × A) (xs : List (K × A)) (c : Compact.Cursor) :
    (thresholdEntries noise (x::xs)).run c =
      ((noise x.2).run c >>= fun (v,d) =>
        ((thresholdEntries noise xs).run d).map (fun (ys,e) =>
          ((match v with | none => ys | some z => (x.1,z)::ys),e))) := by
  simp only [thresholdEntries,vectorNoise,Sampler.map,Sampler.run_bind,
    Sampler.traverse_run_cons,Sampler.pair,Sampler.run_pure]
  cases h : (noise x.2).run c with
  | none => rfl
  | some z =>
    obtain ⟨v,d⟩ := z
    cases ht : (Sampler.traverse
      (fun kv : K × A => (noise kv.2).bind fun z => Sampler.pure (z.map (fun v => (kv.1,v)))) xs).run d with
    | none => simp [ht]
    | some w =>
      obtain ⟨ys,e⟩ := w
      cases v <;> simp [ht]

/-- Attach public indices to retained coordinates. This is a single
    common postprocessing function for both aligned releases. -/
def thresholdAttach (keys : List K) (zs : List (Option B)) : List (K × B) :=
  (keys.zip zs).filterMap (fun (k,z) => z.map (fun v => (k,v)))

theorem thresholdEntries_attach_run (noise : A → Sampler (Option B))
    (keys : List K) (value : K → A) (c : Compact.Cursor) :
    (thresholdEntries noise (keys.map (fun k => (k,value k)))).run c =
      (Sampler.map (thresholdAttach keys) (vectorNoise (noise ∘ value) keys)).run c := by
  induction keys generalizing c with
  | nil =>
    simp only [List.map_nil,thresholdEntries,vectorNoise,Sampler.map,Sampler.run_bind,
      Sampler.traverse_run_nil,Sampler.run_pure]
    rfl
  | cons k ks ih =>
    rw [List.map_cons,thresholdEntries_run_cons]
    simp only [vectorNoise,Sampler.map,Sampler.run_bind,Sampler.traverse_run_cons,
      Sampler.pair,Sampler.run_pure,Function.comp_apply]
    cases h : (noise (value k)).run c with
    | none => rfl
    | some w =>
      obtain ⟨z,d⟩ := w
      simp_rw [ih]
      simp only [Sampler.map,Sampler.run_bind,Sampler.run_pure,vectorNoise]
      cases hh : (Sampler.traverse (noise ∘ value) ks).run d with
      | none => simp [hh]
      | some w =>
        obtain ⟨zs,e⟩ := w
        cases z <;> simp [hh,thresholdAttach]

theorem thresholdEntries_attach_law (noise : A → Sampler (Option B))
    (keys : List K) (value : K → A) :
    (thresholdEntries noise (keys.map (fun k => (k,value k)))).law =
      Law.push (vectorNoise (noise ∘ value) keys).law (thresholdAttach keys) := by
  rw [← Sampler.map_law_push]
  unfold Sampler.law
  congr 1
  funext tape
  unfold Sampler.logical
  rw [thresholdEntries_attach_run]

/-- Adding or removing deterministic suppressed entries preserves even
    the entropy cursor, not merely the marginal release distribution. -/
theorem thresholdEntries_filter_run_of (noise : A → Sampler (Option B))
    (keep : K × A → Bool) (xs : List (K × A))
    (h : ∀ kv ∈ xs, keep kv = false → ∀ c, (noise kv.2).run c = some (none,c))
    (c : Compact.Cursor) :
    (thresholdEntries noise xs).run c =
      (thresholdEntries noise (xs.filter keep)).run c := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    have ht := fun kv hk => h kv (List.mem_cons_of_mem _ hk)
    rw [thresholdEntries_run_cons]
    cases hs : keep x with
    | true =>
      simp only [List.filter_cons,hs,ite_true,thresholdEntries_run_cons]
      simp_rw [ih ht]
    | false =>
      simp only [List.filter_cons,hs,Bool.false_eq_true,ite_false,h x (by simp) hs c]
      change ((thresholdEntries noise xs).run c).map (fun (ys,e) => (ys,e)) = _
      rw [← ih ht]
      cases (thresholdEntries noise xs).run c with
      | none => rfl
      | some z => cases z; rfl

theorem thresholdEntries_filter_run (noise : A → Sampler (Option B))
    (skip : A → Bool) (h : ∀ x, skip x = true → noise x = Sampler.pure none)
    (xs : List (K × A)) (c : Compact.Cursor) :
    (thresholdEntries noise xs).run c =
      (thresholdEntries noise (xs.filter (fun kv => !skip kv.2))).run c := by
  apply thresholdEntries_filter_run_of
  intro kv _ hk c
  have hs : skip kv.2 = true := by simpa using hk
  rw [h _ hs,Sampler.run_pure]

/-- Embedding input values is a change of representation, not a change
    to the order or number of random draws. -/
theorem thresholdEntries_map_run (noise : B → Sampler (Option C))
    (embed : A → B) (xs : List (K × A)) (c : Compact.Cursor) :
    (thresholdEntries noise (xs.map (fun kv => (kv.1,embed kv.2)))).run c =
      (thresholdEntries (noise ∘ embed) xs).run c := by
  induction xs generalizing c with
  | nil => simp only [List.map_nil,thresholdEntries,vectorNoise,Sampler.map,Sampler.run_bind,Sampler.traverse_run_nil,Sampler.run_pure]
  | cons a xs ih =>
    simp only [List.map_cons,thresholdEntries_run_cons,Function.comp_apply]
    simp_rw [ih]

/-- Lookups agree with entries of a unique-key map. -/
theorem mapLookup_of_mem [DecidableEq K] (xs : List (K × A))
    (hu : xs.Pairwise (fun a b => a.1 ≠ b.1)) (kv : K × A) (hk : kv ∈ xs) :
    mapLookup xs kv.1 = some kv.2 := by
  induction xs with
  | nil => simp at hk
  | cons a xs ih =>
    rw [List.pairwise_cons] at hu
    rcases List.mem_cons.mp hk with rfl | hk
    · simp [mapLookup]
    · have hne := hu.1 kv hk
      simpa [mapLookup,List.find?_cons,hne] using ih hu.2 hk

/-- Looking up an absent key yields no entry. -/
theorem mapLookup_none [DecidableEq K] (xs : List (K × A)) (k : K)
    (hk : k ∉ xs.map Prod.fst) : mapLookup xs k = none := by
  unfold mapLookup
  have h : xs.find? (fun p => decide (p.1 = k)) = none := by
    apply List.find?_eq_none.mpr
    intro p hp
    have hn : p.1 ≠ k := by
      intro he
      apply hk
      exact List.mem_map.mpr ⟨p,hp,he⟩
    simp [hn]
  rw [h]
  rfl

/-- The sorted keys of a unique-key map are strictly increasing. -/
private theorem sortedMapKeys [LinearOrder K] (xs : List (K × A))
    (hu : xs.Pairwise (fun a b => a.1 ≠ b.1)) :
    ((xs.mergeSort (fun a b => decide (a.1 ≤ b.1))).map Prod.fst).SortedLT := by
  let ys := xs.mergeSort (fun a b => decide (a.1 ≤ b.1))
  have hp : ys.Pairwise (fun a b => a.1 ≠ b.1) :=
    ((List.mergeSort_perm xs _).pairwise_iff (by
      intro a b h
      exact Ne.symm h)).2 hu
  have hle : ys.Pairwise (fun a b => a.1 ≤ b.1) := by
    have h := List.pairwise_mergeSort
      (le := fun (a b : K × A) => decide (a.1 ≤ b.1))
      (fun a b c hab hbc => by
        exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by
        rcases le_total a.1 b.1 with h | h <;> simp [h])
      xs
    simpa [ys] using h
  apply List.sortedLT_iff_pairwise.mpr
  rw [List.pairwise_map]
  exact (hle.and hp).imp (fun h => lt_of_le_of_ne h.1 h.2)

/-- The embedded value of a coordinate, with a designated missing value. -/
def alignedMapValue [DecidableEq K] (embed : A → C) (missing : C)
    (xs : List (K × A)) (k : K) : C :=
  ((mapLookup xs k).map embed).getD missing

/-- Align a unique-key map to a finite superset of its keys. The finite
    set is a proof-side index, not part of mechanism execution. -/
noncomputable def alignedEntries [LinearOrder K] (keys : Finset K)
    (embed : A → C) (missing : C) (xs : List (K × A)) : List (K × C) :=
  keys.sort.map (fun k => (k,((mapLookup xs k).map embed).getD missing))

theorem alignedEntries_filter [LinearOrder K] (keys : Finset K)
    (embed : A → C) (missing : C) (xs : List (K × A))
    (hu : xs.Pairwise (fun a b => a.1 ≠ b.1))
    (hk : ∀ k ∈ xs.map Prod.fst, k ∈ keys) :
    (alignedEntries keys embed missing xs).filter (fun kv => decide (kv.1 ∈ xs.map Prod.fst)) =
      (xs.mergeSort (fun a b => decide (a.1 ≤ b.1))).map
        (fun kv => (kv.1,embed kv.2)) := by
  let ys := xs.mergeSort (fun a b => decide (a.1 ≤ b.1))
  have hkeys : keys.sort.filter (fun k => decide (k ∈ xs.map Prod.fst)) =
      ys.map Prod.fst := by
    apply List.SortedLT.eq_of_mem_iff
    · exact List.sortedLT_iff_pairwise.mpr ((Finset.sortedLT_sort keys).pairwise.filter _)
    · exact sortedMapKeys xs hu
    intro k
    simp only [List.mem_filter,Finset.mem_sort,decide_eq_true_eq,List.mem_map]
    constructor
    · rintro ⟨_,kv,hkv,rfl⟩
      exact ⟨kv,List.mem_mergeSort.mpr hkv,rfl⟩
    · rintro ⟨kv,hkv,rfl⟩
      have hx := List.mem_mergeSort.mp hkv
      exact ⟨hk _ (List.mem_map.mpr ⟨kv,hx,rfl⟩),kv,hx,rfl⟩
  unfold alignedEntries
  rw [List.filter_map]
  change ((keys.sort.filter (fun k => decide (k ∈ xs.map Prod.fst))).map
    (fun k => (k,((mapLookup xs k).map embed).getD missing))) = _
  rw [hkeys,List.map_map]
  apply List.map_congr_left
  intro kv hkv
  have hx := List.mem_mergeSort.mp hkv
  simp [mapLookup_of_mem xs hu kv hx]

/-- Integer-valued lookup, with zero at missing coordinates. -/
def integerMapValue [DecidableEq K] [IntegerCarrier A] (xs : List (K × A)) (k : K) : Int :=
  alignedMapValue IntegerCarrier.embed 0 xs k

theorem integerMapValue_cast [DecidableEq K] [IntegerCarrier A]
    (xs : List (K × A)) (k : K) :
    (integerMapValue xs k : Rat) =
      mapValue (fun x : A => (IntegerCarrier.embed x : Rat)) xs k := by
  unfold integerMapValue alignedMapValue mapValue
  cases mapLookup xs k <;> rfl

/-- Convert finite map adjacency into the three integer contribution
    bounds on a common sorted key list. Integer differences permit
    rounding sensitivity radii down without weakening the guarantee. -/
theorem integerMapClose_alignedPower [LinearOrder K] [IntegerCarrier A] [ExactRatCast Q]
    (power : Nat) (hpower : power = 1 ∨ power = 2) (xs ys : List (K × A)) (d : Nat × Q × Q) (lp linf : Rat)
    (h1 : ExactRatCast.toRat? d.2.1 = some lp)
    (hi : ExactRatCast.toRat? d.2.2 = some linf)
    (h : integerMapClose power xs ys d) :
    let keys := (mapKeys xs ys).sort
    let left := integerMapValue xs
    let right := integerMapValue ys
    (keys.map (fun k => (left k-right k).natAbs ^ power)).sum ≤ ⌊lp^power⌋₊ ∧
    (keys.filter (fun k => decide (left k ≠ right k))).length ≤ d.1 ∧
    ∀ k ∈ keys, (left k-right k).natAbs ≤ min ⌊lp⌋₊ ⌊linf⌋₊ := by
  classical
  let S := mapKeys xs ys
  let keys := S.sort
  let left := integerMapValue xs
  let right := integerMapValue ys
  let cost (k : K) : Nat := (left k-right k).natAbs
  let r (k : K) : Rat := |mapValue (fun x : A => (IntegerCarrier.embed x : Rat)) xs k -
    mapValue (fun x : A => (IntegerCarrier.embed x : Rat)) ys k|
  have hr (k : K) : (cost k : Rat) = r k := by
    unfold r cost left right
    rw [← integerMapValue_cast xs k,← integerMapValue_cast ys k,← Int.cast_sub]
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  change partitionClose power S (fun k => some (r k)) d at h
  have hnormCap := partitionClose_normCap power hpower S (fun k => some (r k)) d lp h1 h
    (fun _ _ => abs_nonneg _)
  obtain ⟨h0,h1',hi'⟩ := h
  rw [partitionRadius,h1] at h1'
  rw [partitionRadius,hi] at hi'
  have hsum : ((keys.map (fun k => cost k ^ power)).sum : Rat) = ∑ k ∈ S, r k ^ power := by
    have h := List.sum_toFinset (fun k => cost k ^ power) (Finset.sort_nodup S (· ≤ ·))
    rw [Finset.sort_toFinset] at h
    rw [← h,Nat.cast_sum]
    exact Finset.sum_congr rfl (fun k _ => by rw [Nat.cast_pow,hr])
  have hsum' : ((keys.map (fun k => cost k ^ power)).sum : Rat) ≤ lp^power := by
    rw [hsum]
    simpa only [Option.getD_some] using h1'.2.2
  have hfilter : (keys.filter (fun k => decide (left k ≠ right k))).toFinset =
      S.filter (fun k => some (r k) ≠ some 0) := by
    ext k
    simp only [List.mem_toFinset,List.mem_filter,Finset.mem_filter,
      decide_eq_true_eq,← hr]
    have he : cost k = 0 ↔ left k = right k := by dsimp [cost]; omega
    simp [he,keys]
  have hlen : (keys.filter (fun k => decide (left k ≠ right k))).length ≤ d.1 := by
    rw [← List.toFinset_card_of_nodup ((Finset.sort_nodup S (· ≤ ·)).filter _),hfilter]
    exact h0
  refine ⟨Nat.le_floor hsum',hlen,?_⟩
  intro k hk
  obtain ⟨c,hc,hle⟩ := hi'.2 k (by simpa [keys] using hk)
  have he : r k = c := Option.some.inj hc
  apply le_min
  · obtain ⟨v,hv,hvle⟩ := hnormCap k (by simpa [keys] using hk)
    apply Nat.le_floor
    rw [hr,Option.some.inj hv]
    exact hvle
  · apply Nat.le_floor
    rw [hr,he]
    exact hle

theorem integerMapClose_aligned [LinearOrder K] [IntegerCarrier A] [ExactRatCast Q]
    (xs ys : List (K × A)) (d : Nat × Q × Q) (l1 linf : Rat)
    (h1 : ExactRatCast.toRat? d.2.1 = some l1)
    (hi : ExactRatCast.toRat? d.2.2 = some linf)
    (h : integerMapClose 1 xs ys d) :
    let keys := (mapKeys xs ys).sort
    let left := integerMapValue xs
    let right := integerMapValue ys
    (keys.map (fun k => (left k-right k).natAbs)).sum ≤ ⌊l1⌋₊ ∧
    (keys.filter (fun k => decide (left k ≠ right k))).length ≤ d.1 ∧
    ∀ k ∈ keys, (left k-right k).natAbs ≤ min ⌊l1⌋₊ ⌊linf⌋₊ := by
  simpa only [pow_one] using integerMapClose_alignedPower 1 (Or.inl rfl) xs ys d l1 linf h1 hi h

/-- Canonicalize the key order before assigning independent draws to keys.
    This also avoids exposing the input's iteration order in the release. -/
def thresholdMap [LE K] [DecidableRel ((· ≤ ·) : K → K → Prop)]
    (noise : A → Sampler (Option B)) (xs : List (K × A)) :
    Sampler (List (K × B)) :=
  thresholdEntries noise (xs.mergeSort (fun a b => decide (a.1 ≤ b.1)))

theorem thresholdMap_normalized [LE K] [DecidableRel ((· ≤ ·) : K → K → Prop)]
    (noise : A → Sampler (Option B)) (hn : ∀ x, (noise x).Normalized)
    (xs : List (K × A)) : (thresholdMap noise xs).Normalized :=
  thresholdEntries_normalized noise hn _

/-- Padding a map with zero-valued entries at missing keys preserves its
    executable release, including the remaining entropy cursor. -/
theorem alignedEntries_run [LinearOrder K] (keys : Finset K)
    (embed : A → C) (missing : C) (xs : List (K × A))
    (hu : xs.Pairwise (fun a b => a.1 ≠ b.1))
    (hk : ∀ k ∈ xs.map Prod.fst, k ∈ keys)
    (noise : C → Sampler (Option B)) (hz : ∀ c, (noise missing).run c = some (none,c))
    (c : Compact.Cursor) :
    (thresholdEntries noise (alignedEntries keys embed missing xs)).run c =
      (thresholdMap (noise ∘ embed) xs).run c := by
  have h := thresholdEntries_filter_run_of noise
    (fun kv : K × C => decide (kv.1 ∈ xs.map Prod.fst))
    (alignedEntries keys embed missing xs) (by
      intro kv hkv hn c
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hkv
      have hnone : mapLookup xs k = none := mapLookup_none xs k (by simpa using hn)
      simpa [hnone] using hz c) c
  rw [alignedEntries_filter keys embed missing xs hu hk] at h
  exact h.trans (thresholdEntries_map_run noise embed _ c)

theorem alignedEntries_law [LinearOrder K] (keys : Finset K)
    (embed : A → C) (missing : C) (xs : List (K × A))
    (hu : xs.Pairwise (fun a b => a.1 ≠ b.1))
    (hk : ∀ k ∈ xs.map Prod.fst, k ∈ keys)
    (noise : C → Sampler (Option B)) (hz : ∀ c, (noise missing).run c = some (none,c)) :
    (thresholdEntries noise (alignedEntries keys embed missing xs)).law =
      (thresholdMap (noise ∘ embed) xs).law := by
  unfold Sampler.law
  congr 1
  funext tape
  unfold Sampler.logical
  rw [alignedEntries_run keys embed missing xs hu hk noise hz]

/-- Saturate only retained values, using the output carrier's bounds,
    not the input value domain's clipping bounds. -/
def integerThresholdMap [LE K] [DecidableRel ((· ≤ ·) : K → K → Prop)]
    [IntegerCarrier A] (domain : IntDomain A) (noise : Int → Sampler Int)
    (threshold : Int) (xs : List (K × A)) : Sampler (List (K × A)) :=
  thresholdMap (fun x => Sampler.map
    (Option.map (IntegerCarrier.release domain.carrierBounds))
    (integerThresholdAt noise threshold (IntegerCarrier.embed x))) xs

theorem integerThresholdMap_normalized
    [LE K] [DecidableRel ((· ≤ ·) : K → K → Prop)] [IntegerCarrier A]
    (domain : IntDomain A) (noise : Int → Sampler Int)
    (hn : ∀ x, (noise x).Normalized) (threshold : Int) (xs : List (K × A)) :
    (integerThresholdMap domain noise threshold xs).Normalized :=
  thresholdMap_normalized _ (fun x => Sampler.map_normalized _ _
    (integerThresholdAt_normalized noise hn threshold (IntegerCarrier.embed x))) xs

/-- The worst exclusive-key retention probability uses the largest allowed
    magnitude, and strict integer retention adds one to the tail offset. -/
theorem discreteLaplaceThreshold_suppression_exact
    (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (threshold x : Int) (d : Nat) (hx : x.natAbs ≤ d)
    (ht : d ≤ threshold.natAbs) :
    1 - Law.mass (laplaceAt num den hn hd x).law
      (fun z => decide (x+((threshold.natAbs-d+1 : Nat) : Int) ≤ z)) ≤
      (integerThresholdAt (laplaceAt num den hn hd) threshold x).law none := by
  let k := threshold.natAbs-d+1
  let p : Law Int := (laplaceAt num den hn hd x).law
  have hk : (k : Int) = (threshold.natAbs : Int)-(d : Int)+1 := by
    dsimp [k]
    omega
  have hret : p.mass (integerThresholdKeep threshold) ≤
      Law.mass p (fun z => decide (x+(k : Int) ≤ z)) := by
    by_cases hs : threshold < 0
    · have he : p.mass (fun z => decide (z ≤ x-(k : Int))) =
          p.mass (fun z => decide (x+(k : Int) ≤ z)) := by
        dsimp [p]
        rw [laplaceAt_lower_tail,laplaceAt_upper_tail]
      refine le_trans ?_ he.le
      unfold Law.mass
      apply tsum_le_tsum
      intro z
      by_cases hz : z < threshold
      · have hh : z ≤ x-(k : Int) := by omega
        simp [integerThresholdKeep,hs,hz,hh]
      · simp [integerThresholdKeep,hs,hz]
    · unfold Law.mass
      apply tsum_le_tsum
      intro z
      by_cases hz : threshold < z
      · have hh : x+(k : Int) ≤ z := by omega
        simp [integerThresholdKeep,hs,hz,hh]
      · simp [integerThresholdKeep,hs,hz]
  exact (tsub_le_tsub_left hret 1).trans
    (integerThresholdAt_suppression _ (laplaceAt_normalized num den hn hd) threshold x)

theorem discreteLaplaceThreshold_suppression
    (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (threshold x : Int) (d : Nat) (hx : x.natAbs ≤ d)
    (ht : d ≤ threshold.natAbs) :
    1 - slack (discreteLaplaceTailUpper num den (threshold.natAbs-d+1)) ≤
      (integerThresholdAt (laplaceAt num den hn hd) threshold x).law none :=
  (tsub_le_tsub_left (discreteLaplaceTailUpper_sound num den hn hd x _) 1).trans
    (discreteLaplaceThreshold_suppression_exact num den hn hd threshold x d hx ht)

/-- A one-sided Gaussian tail is bounded by translating the entire
    normalized law toward the tail. This works for either signed threshold
    without evaluating a Gaussian partition function. -/
def discreteGaussianThresholdTailUpper (num den k : Nat) : Rat :=
  min 1 (max 0 (Numerics.shiftedExpUpper (-gaussianRho num den k)))

theorem discreteGaussianThresholdTail_bound
    (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (threshold x : Int) (d : Nat) (hx : x.natAbs ≤ d)
    (ht : d ≤ threshold.natAbs) :
    Law.mass (gaussianAt num den hn hd x).law (integerThresholdKeep threshold) ≤
      ENNReal.ofReal (Real.exp (-(gaussianRho num den (threshold.natAbs-d+1) : ℝ))) := by
  let k := threshold.natAbs-d+1
  let y : Int := if threshold < 0 then x-(k : Int) else x+(k : Int)
  let p := gaussianAt num den hn hd x
  let q := gaussianAt num den hn hd y
  let c : ℝ := (den : ℝ)^2/(2*(num : ℝ)^2)
  let w := ENNReal.ofReal (Real.exp (-c*(k : ℝ)^2))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hk : (k : Int) = (threshold.natAbs : Int)-(d : Int)+1 := by
    dsimp [k]
    omega
  have hq : q.Normalized :=
    Sampler.map_normalized _ _ (Sampler.discreteGaussian_normalized _ _ _ _)
  have hsq (z : Int) (hz : integerThresholdKeep threshold z = true) :
      (k : ℝ)^2+((z : ℝ)-(y : ℝ))^2 ≤ ((z : ℝ)-(x : ℝ))^2 := by
    by_cases hs : threshold < 0
    · have hz' : z < threshold := by simpa [integerThresholdKeep,hs] using hz
      have h : z ≤ x-(k : Int) := by omega
      have h' : (z : ℝ) ≤ (x : ℝ)-(k : ℝ) := by exact_mod_cast h
      have hky : (y : ℝ) = (x : ℝ)-(k : ℝ) := by simp [y,hs]
      rw [hky]
      nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (sub_nonneg.mpr h')]
    · have hz' : threshold < z := by simpa [integerThresholdKeep,hs] using hz
      have h : x+(k : Int) ≤ z := by omega
      have h' : (x : ℝ)+(k : ℝ) ≤ (z : ℝ) := by exact_mod_cast h
      have hky : (y : ℝ) = (x : ℝ)+(k : ℝ) := by simp [y,hs]
      rw [hky]
      nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (sub_nonneg.mpr h')]
  have hpoint (z : Int) (hz : integerThresholdKeep threshold z = true) :
      p.law z ≤ w*q.law z := by
    dsimp only [p,q,w]
    rw [gaussianAt_law,gaussianAt_law]
    unfold gaussianWeight
    change _ ≤ ENNReal.ofReal (Real.exp (-c*(k : ℝ)^2)) *
      ((Sampler.discreteGaussian num den hn hd).law 0 *
        ENNReal.ofReal (Real.exp (-c*((z : ℝ)-(y : ℝ))^2)))
    rw [← mul_assoc,mul_comm (ENNReal.ofReal (Real.exp (-c*(k : ℝ)^2))),mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (hsq z hz) hc
    change -c*((z : ℝ)-(x : ℝ))^2 ≤ -c*(k : ℝ)^2 + -c*((z : ℝ)-(y : ℝ))^2
    linarith
  have hmass : Law.mass p.law (integerThresholdKeep threshold) ≤ w := by
    unfold Law.mass
    calc
      _ ≤ ∑' z, w*q.law z := by
        apply tsum_le_tsum
        intro z
        change (if integerThresholdKeep threshold z then p.law z else 0) ≤ w*q.law z
        split
        next hz => exact hpoint z hz
        next _ => exact zero_le
      _ = w := by rw [ENNReal.tsum_mul_left, hq, mul_one]
  have he : -c*(k : ℝ)^2 = -(gaussianRho num den k : ℝ) := by
    unfold gaussianRho
    dsimp [c]
    push_cast
    ring
  change _ ≤ ENNReal.ofReal (Real.exp (-(gaussianRho num den k : ℝ)))
  rw [← he]
  exact hmass

theorem discreteGaussianThresholdTailUpper_sound
    (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (threshold x : Int) (d : Nat) (hx : x.natAbs ≤ d)
    (ht : d ≤ threshold.natAbs) :
    Law.mass (gaussianAt num den hn hd x).law (integerThresholdKeep threshold) ≤
      slack (discreteGaussianThresholdTailUpper num den (threshold.natAbs-d+1)) := by
  let k := threshold.natAbs-d+1
  unfold discreteGaussianThresholdTailUpper slack
  rw [Rat.cast_min,Rat.cast_max,Rat.cast_one,Rat.cast_zero,ENNReal.ofReal_min]
  apply le_min
  · simpa only [ENNReal.ofReal_one] using
      (Law.mass_le_one_of_probability (gaussianAt num den hn hd x).law
        (Sampler.map_normalized _ _ (Sampler.discreteGaussian_normalized _ _ _ _))
        (integerThresholdKeep threshold))
  · apply (discreteGaussianThresholdTail_bound num den hn hd threshold x d hx ht).trans
    apply ENNReal.ofReal_le_ofReal
    simpa only [Rat.cast_neg,k] using
      (Numerics.shiftedExpUpper_sound (-gaussianRho num den k)).trans
        (le_max_right (0 : ℝ) (Numerics.shiftedExpUpper (-gaussianRho num den k) : ℝ))

theorem discreteGaussianThreshold_suppression
    (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (threshold x : Int) (d : Nat) (hx : x.natAbs ≤ d)
    (ht : d ≤ threshold.natAbs) :
    1 - slack (discreteGaussianThresholdTailUpper num den (threshold.natAbs-d+1)) ≤
      (integerThresholdAt (gaussianAt num den hn hd) threshold x).law none :=
  (tsub_le_tsub_left (discreteGaussianThresholdTailUpper_sound num den hn hd threshold x d hx ht) 1).trans
    (integerThresholdAt_suppression _ (fun _ =>
      Sampler.map_normalized _ _ (Sampler.discreteGaussian_normalized _ _ _ _)) threshold x)

/-- Support sizes corresponding to the four excess-budget candidates. -/
def thresholdSupportCandidates (s b n : Nat) : List Nat :=
  let lo := (s+b-1)/b
  let hi := min n s
  (majorizingCandidates (b-1) (s-hi) (s-lo)).map (fun v => s-v)

/-- Worst allocation at a fixed positive support size: reserve one
    contribution for each key, then concentrate the remainder. The
    callback is indexed by contribution magnitude, not tail offset. -/
def thresholdCandidateSlack (p : Nat → Rat) (s b m : Nat) : Rat :=
  let q := (s-m)/(b-1)
  let r := (s-m)%(b-1)
  let extra := if r = 0 then 0 else p (r+1)
  let ones := m-q-(if r = 0 then 0 else 1)
  productSlackUpper
    (productSlackUpper (repeatedSlackUpper (p b) q) extra)
    (repeatedSlackUpper (p 1) ones)

/-- The rounded evaluation of a candidate is conservative even when
    its tail bounds are not themselves log-concave. Convexity is needed
    only for the exact suppression law, not the numerical enclosure. -/
theorem thresholdCandidateSlack_sound (p : Nat → Rat) (f : Nat → ℝ)
    (s b m : Nat) (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1)
    (hf : ∀ a, 1-(p a : ℝ) ≤ f a) :
    let q := (s-m)/(b-1)
    let r := (s-m)%(b-1)
    let ones := m-q-(if r = 0 then 0 else 1)
    let d := thresholdCandidateSlack p s b m
    0 ≤ d ∧ d ≤ 1 ∧
      1-(d : ℝ) ≤ f b^q*(if r = 0 then 1 else f (r+1))*f 1^ones := by
  let q := (s-m)/(b-1)
  let r := (s-m)%(b-1)
  let ones := m-q-(if r = 0 then 0 else 1)
  let extra := if r = 0 then (0 : Rat) else p (r+1)
  let w := if r = 0 then (1 : ℝ) else f (r+1)
  have repeatBound (a n : Nat) :
      0 ≤ repeatedSlackUpper (p a) n ∧
      repeatedSlackUpper (p a) n ≤ 1 ∧
      1-(repeatedSlackUpper (p a) n : ℝ) ≤ f a^n := by
    have h := repeatedSlackUpper_sound (p a) n (hp a).1 (hp a).2
    have h0 : 0 ≤ 1-(1-p a)^n := sub_nonneg.mpr
      (pow_le_one₀ (sub_nonneg.mpr (hp a).2) (by linarith [(hp a).1]))
    have hcast : 1-(1-(p a : ℝ))^n ≤ (repeatedSlackUpper (p a) n : ℝ) := by
      exact_mod_cast h.1
    have hpow : (1-(p a : ℝ))^n ≤ f a^n :=
      pow_le_pow_left₀ (sub_nonneg.mpr (by exact_mod_cast (hp a).2)) (hf a) _
    exact ⟨h0.trans h.1,h.2,by linarith⟩
  have combineBound (a b : Rat) (u v : ℝ)
      (ha : 0 ≤ a ∧ a ≤ 1 ∧ 1-(a : ℝ) ≤ u)
      (hb : 0 ≤ b ∧ b ≤ 1 ∧ 1-(b : ℝ) ≤ v) :
      0 ≤ productSlackUpper a b ∧ productSlackUpper a b ≤ 1 ∧
        1-(productSlackUpper a b : ℝ) ≤ u*v := by
    have h := productSlackUpper_sound a b ha.1 ha.2.1 hb.1 hb.2.1
    have h0 := (productSlack_bounds a b ha.1 ha.2.1 hb.1 hb.2.1).1
    have hcast : (productSlack a b : ℝ) ≤ (productSlackUpper a b : ℝ) := by
      exact_mod_cast h.1
    unfold productSlack at hcast
    push_cast at hcast
    have hna : 0 ≤ 1-(a : ℝ) := sub_nonneg.mpr (by exact_mod_cast ha.2.1)
    have hnb : 0 ≤ 1-(b : ℝ) := sub_nonneg.mpr (by exact_mod_cast hb.2.1)
    have hm := mul_le_mul ha.2.2 hb.2.2 hnb (hna.trans ha.2.2)
    exact ⟨h0.trans h.1,h.2,by linarith⟩
  have he : 0 ≤ extra ∧ extra ≤ 1 ∧ 1-(extra : ℝ) ≤ w := by
    by_cases hr : r = 0
    · simp [extra,w,hr]
    · simpa [extra,w,hr] using
        (show 0 ≤ p (r+1) ∧ p (r+1) ≤ 1 ∧ 1-(p (r+1) : ℝ) ≤ f (r+1) from
          ⟨(hp _).1,(hp _).2,hf _⟩)
  have hcap := repeatBound b q
  have hones := repeatBound 1 ones
  have hfirst := combineBound (repeatedSlackUpper (p b) q) extra (f b^q) w hcap he
  exact combineBound _ _ (f b^q*w) (f 1^ones) hfirst hones

/-- The exact suppression product of a feasible concentrated candidate
    is the exponential of the negative majorizing objective. This uses
    the true suppression probabilities, independently of their numerical
    upper bounds on retention. -/
theorem thresholdCandidateSlack_log_sound (p : Nat → Rat) (f : Nat → ℝ)
    (s b m : Nat) (hb : 1 < b) (hcap : s-m ≤ m*(b-1))
    (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1)
    (hf : ∀ a, 1-(p a : ℝ) ≤ f a)
    (hpos : ∀ a, 0 < f a) :
    let h := fun a => -Real.log (f a)
    let d := thresholdCandidateSlack p s b m
    0 ≤ d ∧ d ≤ 1 ∧
      1-(d : ℝ) ≤ Real.exp (-((m : ℝ)*h 1+
        majorizingCost (fun a => h (a+1)-h 1) (b-1) (s-m))) := by
  let q := (s-m)/(b-1)
  let r := (s-m)%(b-1)
  let ones := m-q-(if r = 0 then 0 else 1)
  let w : ℝ := if r = 0 then 1 else f (r+1)
  let P := f b^q*w*f 1^ones
  have hw : 0 < w := by
    dsimp [w]
    split
    · norm_num
    · exact hpos _
  have hP : 0 < P := mul_pos (mul_pos (pow_pos (hpos _) _) hw) (pow_pos (hpos _) _)
  have hc : 0 < b-1 := by omega
  have hqm : q ≤ m := Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hcap)
  have hrm : r ≠ 0 → q < m := by
    intro hr
    by_contra hn
    have he : q = m := by omega
    have hqr : (b-1)*q+r = s-m := Nat.div_add_mod _ _
    rw [he,Nat.mul_comm (b-1) m] at hqr
    omega
  have hcount : q+(if r = 0 then 0 else 1)+ones = m := by
    by_cases hr : r = 0
    · simp only [ones,hr,ite_true,Nat.sub_zero,Nat.add_zero]
      omega
    · have hlt := hrm hr
      simp only [ones,hr,ite_false]
      omega
  have hcountR : (q : ℝ)+((if r = 0 then 0 else 1 : Nat) : ℝ)+(ones : ℝ) = m := by
    exact_mod_cast hcount
  have hlog : Real.log P =
      (q : ℝ)*Real.log (f b)+Real.log w+(ones : ℝ)*Real.log (f 1) := by
    unfold P
    rw [Real.log_mul (ne_of_gt (mul_pos (pow_pos (hpos _) _) hw))
      (ne_of_gt (pow_pos (hpos _) _)),
      Real.log_mul (ne_of_gt (pow_pos (hpos _) _)) (ne_of_gt hw),
      Real.log_pow,Real.log_pow]
  let H (a : Nat) := -Real.log (f a)
  have hq : (b-1)+1 = b := by omega
  have he : Real.log P = -((m : ℝ)*H 1+
      majorizingCost (fun a => H (a+1)-H 1) (b-1) (s-m)) := by
    rw [hlog]
    unfold majorizingCost
    change (q : ℝ)*Real.log (f b)+Real.log w+(ones : ℝ)*Real.log (f 1) =
      -((m : ℝ)*H 1+((q : ℝ)*(H (b-1+1)-H 1)+(H (r+1)-H 1)))
    rw [hq]
    by_cases hr : r = 0
    · simp only [hr,ite_true,Nat.cast_zero,add_zero] at hcountR
      simp only [w,hr,ite_true,Real.log_one,Nat.zero_add,H]
      nlinarith only [congrArg (fun x : ℝ => x*Real.log (f 1)) hcountR]
    · simp only [hr,ite_false,Nat.cast_one] at hcountR
      simp only [w,hr,ite_false,H]
      nlinarith only [congrArg (fun x : ℝ => x*Real.log (f 1)) hcountR]
  have hP' : P = Real.exp (-((m : ℝ)*H 1+
      majorizingCost (fun a => H (a+1)-H 1) (b-1) (s-m))) := by
    rw [← he,Real.exp_log hP]
  obtain ⟨hd,hd1,hbound⟩ := thresholdCandidateSlack_sound p f s b m hp hf
  exact ⟨hd,hd1,hbound.trans hP'.le⟩

/-- Candidate evaluation for integer contribution bounds, as in the
    Rust threshold privacy map. The soundness theorem below applies to log-concave suppression laws. -/
def discreteThresholdSlackCandidate (p : Nat → Rat) (l0 l1 linf : Nat) : Rat :=
  let s := min l1 (l0*linf)
  let b := min linf s
  if s = 0 then 0
  else if b ≤ 1 then repeatedSlackUpper (p 1) s
  else (thresholdSupportCandidates s b l0).foldl
    (fun d m => max d (thresholdCandidateSlack p s b m)) 0

/-- The four-candidate privacy map bounds the independent suppression
    product of every feasible positive allocation. Only the exact
    negative-log suppression function needs discrete convexity. -/
theorem discreteThresholdSlackCandidate_sound (p : Nat → Rat) (f : Nat → ℝ)
    (xs : List Nat) (l0 l1 linf : Nat)
    (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1)
    (hf : ∀ a, 1-(p a : ℝ) ≤ f a)
    (hpos : ∀ a, 0 < f a) (hf1 : ∀ a, f a ≤ 1)
    (hmono : ∀ a, 1 ≤ a → a ≤ linf → -Real.log (f 1) ≤ -Real.log (f a))
    (hconv : ∀ i j, 1 ≤ i → i ≤ j → j < linf →
      -Real.log (f (i+1))+Real.log (f i) ≤
        -Real.log (f (j+1))+Real.log (f j))
    (hcap : ∀ a ∈ xs, 0 < a ∧ a ≤ linf)
    (hlen : xs.length ≤ l0) (hsum : xs.sum ≤ l1) :
    let d := discreteThresholdSlackCandidate p l0 l1 linf
    0 ≤ d ∧ d ≤ 1 ∧ 1-(d : ℝ) ≤ (xs.map f).prod := by
  let s := min l1 (l0*linf)
  let b := min linf s
  have hbounds (ys : List Nat) (hy : ∀ a ∈ ys, 0 < a ∧ a ≤ linf) :
      ys.length ≤ ys.sum ∧ ys.sum ≤ ys.length*linf ∧
        ∀ a ∈ ys, a ≤ ys.sum := by
    induction ys with
    | nil => simp
    | cons a ys ih =>
      have ha := hy a (by simp)
      have ht := ih (fun v hv => hy v (List.mem_cons_of_mem _ hv))
      simp only [List.length_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
      refine ⟨by omega,by omega,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · omega
      · have hh := ht.2.2 v hv
        omega
  have hbxs := hbounds xs hcap
  have hsxs : xs.sum ≤ s := le_min hsum
    (hbxs.2.1.trans (Nat.mul_le_mul_right linf hlen))
  have hls : xs.length ≤ s := hbxs.1.trans hsxs
  have hcap' : ∀ a ∈ xs, 0 < a ∧ a ≤ b := by
    intro a ha
    exact ⟨(hcap a ha).1,le_min (hcap a ha).2 ((hbxs.2.2 a ha).trans hsxs)⟩
  have hsbl : s ≤ l0*linf := min_le_right _ _
  have hsb : s ≤ l0*b := by
    by_cases h : linf ≤ s
    · simpa [b,min_eq_left h] using hsbl
    · have he : b = s := min_eq_right (by omega)
      rw [he]
      by_cases hz : l0 = 0
      · simp [hz] at hsbl ⊢
        exact hsbl
      · simpa using Nat.mul_le_mul_right s (show 1 ≤ l0 by omega)
  have hlogprod (ys : List Nat) :
      (ys.map f).prod = Real.exp (-((ys.map (fun a => -Real.log (f a))).sum)) := by
    induction ys with
    | nil => simp
    | cons a ys ih =>
      simp only [List.map_cons,List.prod_cons,List.sum_cons]
      rw [ih,neg_add,Real.exp_add,neg_neg,Real.exp_log (hpos a)]
  by_cases hz : s = 0
  · have hnil : xs = [] := by
      cases xs with
      | nil => rfl
      | cons a ys => simp at hls; omega
    simp only [discreteThresholdSlackCandidate,show min l1 (l0*linf) = s from rfl,
      hz,ite_true,hnil,List.map_nil,List.prod_nil]
    norm_num
  by_cases hb : b ≤ 1
  · have hone (ys : List Nat) (hy : ∀ a ∈ ys, 0 < a ∧ a ≤ b) :
        (ys.map f).prod = f 1^ys.length := by
      induction ys with
      | nil => simp
      | cons a ys ih =>
        have ha := hy a (by simp)
        have he : a = 1 := by omega
        simp only [List.map_cons,List.prod_cons,List.length_cons,he,pow_succ']
        rw [ih (fun v hv => hy v (List.mem_cons_of_mem _ hv))]
    have hd := repeatedSlackUpper_sound (p 1) s (hp 1).1 (hp 1).2
    have hd0 : 0 ≤ repeatedSlackUpper (p 1) s :=
      (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (hp 1).2)
        (by linarith [(hp 1).1]))).trans hd.1
    have hdR : 1-(1-(p 1 : ℝ))^s ≤ (repeatedSlackUpper (p 1) s : ℝ) := by
      exact_mod_cast hd.1
    have hpow : (1-(p 1 : ℝ))^s ≤ f 1^s :=
      pow_le_pow_left₀ (sub_nonneg.mpr (by exact_mod_cast (hp 1).2)) (hf 1) _
    have hpow' : f 1^s ≤ f 1^xs.length := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hls
      rw [hk,pow_add]
      exact mul_le_of_le_one_right (pow_nonneg (hpos 1).le _)
        (pow_le_one₀ (hpos 1).le (hf1 1))
    have hprod := hone xs hcap'
    have hfinal : 1-(repeatedSlackUpper (p 1) s : ℝ) ≤ (xs.map f).prod := by
      rw [hprod]
      linarith only [hdR,hpow,hpow']
    change 0 ≤ discreteThresholdSlackCandidate p l0 l1 linf ∧
      discreteThresholdSlackCandidate p l0 l1 linf ≤ 1 ∧
      1-(discreteThresholdSlackCandidate p l0 l1 linf : ℝ) ≤ _
    simpa only [discreteThresholdSlackCandidate,show min l1 (l0*linf) = s from rfl,
      show min linf s = b from rfl,ite_eq_right hz,ite_eq_left hb] using
        (show 0 ≤ repeatedSlackUpper (p 1) s ∧ repeatedSlackUpper (p 1) s ≤ 1 ∧
          1-(repeatedSlackUpper (p 1) s : ℝ) ≤ (xs.map f).prod from ⟨hd0,hd.2,hfinal⟩)
  have hb' : 1 < b := by omega
  let H (a : Nat) := -Real.log (f a)
  have hH1 : 0 ≤ H 1 := by
    have h := Real.log_nonpos (hpos 1).le (hf1 1)
    dsimp [H]
    linarith
  have hbl : b ≤ linf := min_le_left _ _
  obtain ⟨v,hv,hvbudget,hdom⟩ := majorizingPositiveCost_candidates H xs b s l0 hb'
    hsb hcap' hsxs hlen hH1
    (fun a ha hab => hmono a ha (hab.trans hbl))
    (fun i j hi hij hj => by
      have hh := hconv i j hi hij (hj.trans_le hbl)
      dsimp [H]
      linarith)
  let lo := (s+b-1)/b
  let hi := min l0 s
  have hvS : v ≤ s := by
    change v ∈ majorizingCandidates (b-1) (s-hi) (s-lo) at hv
    have hfloor := Nat.div_mul_le_self (s-lo) (b-1)
    have hlo : s-lo ≤ s := Nat.sub_le _ _
    have hhi : s-hi ≤ s := Nat.sub_le _ _
    simp only [majorizingCandidates,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with he | he | he | he
    · omega
    · omega
    · rw [he]
      exact (min_le_left _ _).trans hlo
    · rw [he]
      exact max_le hhi (hfloor.trans hlo)
  let m := s-v
  have hmv : s-m = v := by dsimp [m]; omega
  have hmb : s-m ≤ m*(b-1) := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_one]
    change s ≤ m*b at hvbudget
    omega
  have hm : m ∈ thresholdSupportCandidates s b l0 :=
    List.mem_map.mpr ⟨v,hv,rfl⟩
  obtain ⟨hd0,hd1,hd⟩ := thresholdCandidateSlack_log_sound p f s b m hb' hmb hp hf hpos
  rw [hmv] at hd
  have hproduct : 1-(thresholdCandidateSlack p s b m : ℝ) ≤ (xs.map f).prod := by
    rw [hlogprod]
    exact hd.trans (Real.exp_le_exp.mpr (neg_le_neg hdom))
  let C := thresholdCandidateSlack p s b
  have hC (k : Nat) : 0 ≤ C k ∧ C k ≤ 1 := by
    obtain ⟨h0,h1,_⟩ := thresholdCandidateSlack_sound p f s b k hp hf
    exact ⟨h0,h1⟩
  have hfold (ys : List Nat) (d : Rat) (hd : 0 ≤ d ∧ d ≤ 1) :
      let D := ys.foldl (fun e k => max e (C k)) d
      0 ≤ D ∧ D ≤ 1 ∧ d ≤ D ∧ ∀ k ∈ ys, C k ≤ D := by
    induction ys generalizing d with
    | nil => simp [hd.1,hd.2]
    | cons a ys ih =>
      let e := max d (C a)
      have he : 0 ≤ e ∧ e ≤ 1 :=
        ⟨hd.1.trans (le_max_left _ _),max_le hd.2 (hC a).2⟩
      have hh := ih e he
      refine ⟨hh.1,hh.2.1,(le_max_left _ _).trans hh.2.2.1,?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact (le_max_right _ _).trans hh.2.2.1
      · exact hh.2.2.2 k hk
  let D := (thresholdSupportCandidates s b l0).foldl (fun e k => max e (C k)) 0
  have hD := hfold (thresholdSupportCandidates s b l0) 0 (by norm_num)
  have hle : C m ≤ D := hD.2.2.2 m hm
  have hleR : (C m : ℝ) ≤ (D : ℝ) := by exact_mod_cast hle
  have hfinal : 1-(D : ℝ) ≤ (xs.map f).prod := by
    change 1-(C m : ℝ) ≤ _ at hproduct
    linarith only [hleR,hproduct]
  change 0 ≤ discreteThresholdSlackCandidate p l0 l1 linf ∧
    discreteThresholdSlackCandidate p l0 l1 linf ≤ 1 ∧
    1-(discreteThresholdSlackCandidate p l0 l1 linf : ℝ) ≤ _
  have he : discreteThresholdSlackCandidate p l0 l1 linf = D := by
    simp only [discreteThresholdSlackCandidate,show min l1 (l0*linf) = s from rfl,
      show min linf s = b from rfl,ite_eq_right hz,ite_eq_right hb]
    rfl
  rw [he]
  exact ⟨hD.1,hD.2.1,hfinal⟩

/-- Scalar shared-key releases are ordinary postprocessing of Laplace.
    Suppressing a coordinate on both sides costs no privacy. -/
private theorem threshold_zip_self (xs : List A) (a b : A) (h : (a,b) ∈ xs.zip xs) :
    a = b ∧ a ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons c ys ih =>
    simp only [List.zip_cons_cons,List.mem_cons,Prod.mk.injEq] at h
    rcases h with ⟨ha,hb⟩ | h
    · exact ⟨ha.trans hb.symm,by simp [ha]⟩
    · obtain ⟨he,hm⟩ := ih h
      exact ⟨he,List.mem_cons_of_mem _ hm⟩

private theorem threshold_zip_sum [AddMonoid C] (cost : A → C) (xs : List A) :
    (List.zipWith (fun a _ => cost a) xs xs).sum = (xs.map cost).sum := by
  induction xs with
  | nil => rfl
  | cons a ys ih => simp only [List.zipWith,List.map_cons,List.sum_cons,ih]

/-- Compose pure-DP costs on the common support. Nonshared coordinates
    release a constant and therefore require no additional privacy loss. -/
theorem thresholdSharedDP_bound (p q : A → Sampler (Option B))
    (shared : A → Bool) (xs : List A) (cost : A → ℝ) (epsilon : ℝ)
    (hc : ∀ a ∈ xs, 0 ≤ cost a) (hcost : (xs.map cost).sum ≤ epsilon)
    (hpoint : ∀ a ∈ xs, shared a = true → ∀ z,
      (p a).law z ≤ ENNReal.ofReal (Real.exp (cost a))*(q a).law z) :
    ∀ event, Law.mass (vectorNoise (fun a => if shared a then p a else Sampler.pure none) xs).law event ≤
      ENNReal.ofReal (Real.exp epsilon) *
        Law.mass (vectorNoise (fun a => if shared a then q a else Sampler.pure none) xs).law event := by
  intro event
  apply Law.mass_le_mul
  intro z
  have h := vectorPointBoundWith
    (fun a => if shared a then p a else Sampler.pure none)
    (fun a => if shared a then q a else Sampler.pure none)
    (fun a _ => cost a) xs xs rfl (by
      intro a b hab v
      obtain ⟨he,hm⟩ := threshold_zip_self xs a b hab
      subst b
      cases hs : shared a with
      | true => simpa only [hs,ite_true] using hpoint a hm hs v
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        have hfac : 1 ≤ ENNReal.ofReal (Real.exp (cost a)) := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (hc a hm))
        simpa only [one_mul] using mul_le_mul' hfac
          (le_refl ((Sampler.pure (none : Option B)).law v))) z
  rw [threshold_zip_sum] at h
  exact h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hcost)) le_rfl)

private theorem thresholdShared_point (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (threshold x y : Int) (hx : x ≠ 0) (hy : y ≠ 0)
    (z : Option Int) :
    (integerThresholdAt (laplaceAt num den hn hd) threshold x).law z ≤
      ENNReal.ofReal (Real.exp ((den : ℝ)*((x-y).natAbs : ℝ)/num)) *
      (integerThresholdAt (laplaceAt num den hn hd) threshold y).law z := by
  classical
  simp only [integerThresholdAt,hx,hy,ite_false,Sampler.map_law_push]
  unfold Law.push
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro a
  by_cases he : thresholdOutput (integerThresholdKeep threshold) a = z
  · simp only [he,ite_true]
    exact Law.point_le_mul _ _ _
      (laplaceAt_bound num den hn hd x y (x-y).natAbs (by omega) (by omega)) a
  · simp [he]

/-- The shared-support good laws spend at most the ordinary L1 Laplace
    cost. The index list need not be the executable map representation. -/
theorem thresholdSharedLaplace_bound (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (threshold : Int) (xs : List A) (left right : A → Int) (d : Nat)
    (hcost : (xs.map (fun a => (left a-right a).natAbs)).sum ≤ d) :
    let shared (a : A) := decide (left a ≠ 0 ∧ right a ≠ 0)
    let good (f : A → Int) (a : A) :=
      if shared a then integerThresholdAt (laplaceAt num den hn hd) threshold (f a)
      else Sampler.pure none
    ∀ event, Law.mass (vectorNoise (good left) xs).law event ≤
      ENNReal.ofReal (Real.exp ((den : ℝ)*(d : ℝ)/num)) *
        Law.mass (vectorNoise (good right) xs).law event := by
  classical
  let cost (a : A) : ℝ := (den : ℝ)*((left a-right a).natAbs : ℝ)/num
  have hsum (ys : List A) : (ys.map cost).sum =
      (den : ℝ)*((ys.map (fun a => (left a-right a).natAbs)).sum : ℝ)/num := by
    induction ys with
    | nil => simp
    | cons a ys ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih,cost]
      ring
  refine thresholdSharedDP_bound
    (integerThresholdAt (laplaceAt num den hn hd) threshold ∘ left)
    (integerThresholdAt (laplaceAt num den hn hd) threshold ∘ right)
    (fun a => decide (left a ≠ 0 ∧ right a ≠ 0)) xs cost _
    (fun _ _ => by unfold cost; positivity) ?_ ?_
  · rw [hsum]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hcost) (by positivity)) (by positivity)
  · intro a _ ha z
    obtain ⟨hl,hr⟩ : left a ≠ 0 ∧ right a ≠ 0 := of_decide_eq_true ha
    exact thresholdShared_point num den hn hd threshold (left a) (right a) hl hr z

/-- Compose shared-coordinate zCDP costs; excluded coordinates release
    a constant. The coordinate sampler and cost need not be integer-valued. -/
theorem thresholdSharedZCDP_bound (p q : A → Sampler (Option B))
    (shared : A → Bool) (xs : List A) (cost : A → Rat) (rho : Rat)
    (hc : ∀ a ∈ xs, 0 ≤ cost a)
    (hcost : (xs.map cost).sum ≤ rho)
    (hpoint : ∀ a ∈ xs, shared a = true →
      ZCDP.Holds (cost a) (p a).law (q a).law) :
    ZCDP.Holds rho
      (vectorNoise (fun a => if shared a then p a else Sampler.pure none) xs).law
      (vectorNoise (fun a => if shared a then q a else Sampler.pure none) xs).law := by
  classical
  refine ZCDP.weaken ((List.zipWith (fun a _ => cost a) xs xs).sum) rho _ _ ?_
    (by rw [threshold_zip_sum]; exact hcost)
  refine vectorZCDPWith (fun a => if shared a then p a else Sampler.pure none)
    (fun a => if shared a then q a else Sampler.pure none) (fun a _ => cost a)
    (fun u v => (List.zipWith (fun a _ => cost a) u v).sum) rfl (fun _ _ _ _ => rfl)
    xs xs rfl ?_
  intro a b hab
  obtain ⟨he,hm⟩ := threshold_zip_self xs a b hab
  subst b
  cases hs : shared a with
  | false =>
    simpa only [hs,Bool.false_eq_true,ite_false] using
      (same_pure_zCDP (none : Option B) (cost a) (hc a hm))
  | true => simpa only [hs,ite_true] using hpoint a hm hs

/-- Shared-support Gaussian releases spend the sum of the coordinate
    zCDP costs; suppression is ordinary postprocessing on shared keys. -/
theorem thresholdSharedGaussian_bound (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (threshold : Int) (xs : List A) (left right : A → Int) (rho : Rat)
    (hcost : (xs.map (fun a => gaussianRho num den (left a-right a).natAbs)).sum ≤ rho) :
    let shared (a : A) := decide (left a ≠ 0 ∧ right a ≠ 0)
    let good (f : A → Int) (a : A) :=
      if shared a then integerThresholdAt (gaussianAt num den hn hd) threshold (f a)
      else Sampler.pure none
    ZCDP.Holds rho (vectorNoise (good left) xs).law (vectorNoise (good right) xs).law := by
  classical
  let shared (a : A) := decide (left a ≠ 0 ∧ right a ≠ 0)
  let p (a : A) := integerThresholdAt (gaussianAt num den hn hd) threshold (left a)
  let q (a : A) := integerThresholdAt (gaussianAt num den hn hd) threshold (right a)
  refine thresholdSharedZCDP_bound p q shared xs
    (fun a => gaussianRho num den (left a-right a).natAbs) rho
    (fun a _ => by unfold gaussianRho; positivity) hcost ?_
  intro a _ h
  obtain ⟨hl,hr⟩ : left a ≠ 0 ∧ right a ≠ 0 := of_decide_eq_true h
  let u := gaussianAt num den hn hd (left a)
  let v := gaussianAt num den hn hd (right a)
  let f := thresholdOutput (integerThresholdKeep threshold)
  have hu : u.Normalized := Sampler.map_normalized _ _ (Sampler.discreteGaussian_normalized _ _ _ _)
  have hv : v.Normalized := Sampler.map_normalized _ _ (Sampler.discreteGaussian_normalized _ _ _ _)
  have hz := gaussianAt_zCDP num den hn hd (left a) (right a)
    (left a-right a).natAbs (by omega) (by omega)
  simp only [p,q,integerThresholdAt,hl,hr,ite_false,Sampler.map_law_push]
  refine ⟨hz.1,fun z => ⟨ne_top_of_le_ne_top (by simp) (Law.push_mass_le_one u.law hu f z),
    ne_top_of_le_ne_top (by simp) (Law.push_mass_le_one v.law hv f z)⟩,?_⟩
  intro alpha ha
  exact (renyiMoment_push u.law v.law hu hv f alpha ha).trans (hz.2.2 alpha ha)

/-- A geometric upper envelope for retention yields an increasing,
    discretely convex negative-log suppression cost. The amplitude is
    the tail bound at the cap, and rate controls the decay below it. -/
noncomputable def geometricThresholdSuppression (amplitude rate : ℝ) (cap a : Nat) : ℝ :=
  1-amplitude*Real.exp (-rate*((cap-a : Nat) : ℝ))

theorem geometricThresholdSuppression_bounds (amplitude rate : ℝ) (cap a : Nat)
    (ha : 0 ≤ amplitude) (ha1 : amplitude < 1) (hr : 0 ≤ rate) :
    0 < geometricThresholdSuppression amplitude rate cap a ∧
      geometricThresholdSuppression amplitude rate cap a ≤ 1 := by
  have he : Real.exp (-rate*((cap-a : Nat) : ℝ)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (by positivity))
  have h : amplitude*Real.exp (-rate*((cap-a : Nat) : ℝ)) ≤ amplitude := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he ha
  have h0 : 0 ≤ amplitude*Real.exp (-rate*((cap-a : Nat) : ℝ)) :=
    mul_nonneg ha (Real.exp_nonneg _)
  unfold geometricThresholdSuppression
  constructor <;> linarith

theorem geometricThresholdSuppression_antitone (amplitude rate : ℝ) (cap i j : Nat)
    (ha : 0 ≤ amplitude) (hr : 0 ≤ rate) (hij : i ≤ j) :
    geometricThresholdSuppression amplitude rate cap j ≤
      geometricThresholdSuppression amplitude rate cap i := by
  have hk : ((cap-j : Nat) : ℝ) ≤ ((cap-i : Nat) : ℝ) := by
    exact_mod_cast (show cap-j ≤ cap-i by omega)
  unfold geometricThresholdSuppression
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ ha
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hk (neg_nonpos.mpr hr))

theorem geometricThresholdSuppression_convex (amplitude rate : ℝ) (cap i j : Nat)
    (ha : 0 ≤ amplitude) (ha1 : amplitude < 1) (hrate : 0 ≤ rate)
    (hij : i ≤ j) (hj : j < cap) :
    let f := geometricThresholdSuppression amplitude rate cap
    ; -Real.log (f (i+1))+Real.log (f i) ≤
      -Real.log (f (j+1))+Real.log (f j) := by
  let f := geometricThresholdSuppression amplitude rate cap
  let r := Real.exp (-rate)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 := by
    unfold r
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr hrate)
  have hstep (a : Nat) (ha : a < cap) : r*f (a+1) = f a+r-1 := by
    have hk : cap-a = cap-(a+1)+1 := by omega
    have he : Real.exp (-rate*((cap-a : Nat) : ℝ)) =
        Real.exp (-rate*((cap-(a+1) : Nat) : ℝ))*r := by
      calc
        _ = Real.exp (-rate*((cap-(a+1)+1 : Nat) : ℝ)) :=
          congrArg (fun k : Nat => Real.exp (-rate*(k : ℝ))) hk
        _ = _ := by push_cast; rw [mul_add,Real.exp_add,mul_one]
    unfold f geometricThresholdSuppression
    rw [he]
    ring
  have hi := hstep i (hij.trans_lt hj)
  have hjs := hstep j hj
  have hm : f j ≤ f i := geometricThresholdSuppression_antitone amplitude rate cap i j ha hrate hij
  have hp : f i*f (j+1) ≤ f j*f (i+1) := by
    apply (mul_le_mul_iff_right₀ hr).mp
    nlinarith only [congrArg (fun v : ℝ => f i*v) hjs,
      congrArg (fun v : ℝ => f j*v) hi,
      mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hr1)]
  have hpos (a : Nat) : 0 < f a :=
    (geometricThresholdSuppression_bounds amplitude rate cap a ha ha1 hrate).1
  have hl := Real.log_le_log (mul_pos (hpos i) (hpos (j+1))) hp
  rw [Real.log_mul (ne_of_gt (hpos i)) (ne_of_gt (hpos (j+1))),
    Real.log_mul (ne_of_gt (hpos j)) (ne_of_gt (hpos (i+1)))] at hl
  change -Real.log (f (i+1))+Real.log (f i) ≤
    -Real.log (f (j+1))+Real.log (f j)
  linarith only [hl]

/-- The discrete Laplace envelope is exact. -/
noncomputable def laplaceThresholdSuppression (num den T a : Nat) : ℝ :=
  1-Real.exp (-((den : ℝ)/num)*((T-a+1 : Nat) : ℝ))/
    (1+Real.exp (-(den : ℝ)/num))

private noncomputable def laplaceThresholdAmplitude (num den : Nat) : ℝ :=
  Real.exp (-(den : ℝ)/num)/(1+Real.exp (-(den : ℝ)/num))

private theorem laplaceThresholdAmplitude_bounds (num den : Nat) :
    0 ≤ laplaceThresholdAmplitude num den ∧ laplaceThresholdAmplitude num den < 1 := by
  have h := Real.exp_pos (-(den : ℝ)/num)
  unfold laplaceThresholdAmplitude
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

private theorem laplaceThresholdSuppression_eq (num den T a : Nat) :
    laplaceThresholdSuppression num den T a =
      geometricThresholdSuppression (laplaceThresholdAmplitude num den) ((den : ℝ)/num) T a := by
  unfold laplaceThresholdSuppression geometricThresholdSuppression laplaceThresholdAmplitude
  push_cast
  rw [mul_add,Real.exp_add,mul_one,neg_div]
  ring

theorem laplaceThresholdSuppression_bounds (num den T a : Nat)
    (_hn : 0 < num) :
    0 < laplaceThresholdSuppression num den T a ∧
      laplaceThresholdSuppression num den T a ≤ 1 := by
  rw [laplaceThresholdSuppression_eq]
  exact geometricThresholdSuppression_bounds _ _ _ _
    (laplaceThresholdAmplitude_bounds _ _).1 (laplaceThresholdAmplitude_bounds _ _).2 (by positivity)

theorem laplaceThresholdSuppression_antitone (num den T i j : Nat)
    (_hn : 0 < num) (hij : i ≤ j) :
    laplaceThresholdSuppression num den T j ≤ laplaceThresholdSuppression num den T i := by
  simp only [laplaceThresholdSuppression_eq]
  exact geometricThresholdSuppression_antitone _ _ _ _ _
    (laplaceThresholdAmplitude_bounds _ _).1 (by positivity) hij

theorem laplaceThresholdSuppression_convex (num den T i j : Nat)
    (_hn : 0 < num) (hij : i ≤ j) (hj : j < T) :
    -Real.log (laplaceThresholdSuppression num den T (i+1))+
      Real.log (laplaceThresholdSuppression num den T i) ≤
    -Real.log (laplaceThresholdSuppression num den T (j+1))+
      Real.log (laplaceThresholdSuppression num den T j) := by
  simp only [laplaceThresholdSuppression_eq]
  exact geometricThresholdSuppression_convex _ _ _ _ _
    (laplaceThresholdAmplitude_bounds _ _).1 (laplaceThresholdAmplitude_bounds _ _).2
    (by positivity) hij hj

/-- Numerical privacy map for the exclusive-key retention event. -/
def discreteLaplaceThresholdSlack (num den T l0 l1 linf : Nat) : Rat :=
  discreteThresholdSlackCandidate (fun a => discreteLaplaceTailUpper num den (T-a+1))
    l0 l1 linf

theorem discreteLaplaceThresholdSlack_sound (num den T l0 l1 linf : Nat)
    (hn : 0 < num) (hd : 0 < den) (ht : linf ≤ T)
    (xs : List Nat) (hcap : ∀ a ∈ xs, 0 < a ∧ a ≤ linf)
    (hlen : xs.length ≤ l0) (hsum : xs.sum ≤ l1) :
    let d := discreteLaplaceThresholdSlack num den T l0 l1 linf
    0 ≤ d ∧ d ≤ 1 ∧
      1-(d : ℝ) ≤ (xs.map (laplaceThresholdSuppression num den T)).prod := by
  let f := laplaceThresholdSuppression num den T
  let p (a : Nat) := discreteLaplaceTailUpper num den (T-a+1)
  have hp (a : Nat) : 0 ≤ p a ∧ p a ≤ 1 := by
    unfold p discreteLaplaceTailUpper
    exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
  have hf (a : Nat) : 1-(p a : ℝ) ≤ f a := by
    let e : Int → Bool := fun z => decide (((T-a+1 : Nat) : Int) ≤ z)
    let v := Law.mass (laplaceAt num den hn hd 0).law e
    have htail : v ≤ slack (p a) := by
      simpa [v,e,p] using discreteLaplaceTailUpper_sound num den hn hd 0 (T-a+1)
    have hv : v ≠ ∞ := ne_top_of_le_ne_top (by simp [slack]) htail
    have hh := (ENNReal.toReal_le_toReal hv (by simp [slack])).mpr htail
    rw [show v.toReal = Real.exp (-((den : ℝ)/num)*((T-a+1 : Nat) : ℝ))/
      (1+Real.exp (-(den : ℝ)/num)) by
        simpa [v,e] using laplaceAt_upper_tail_real num den hn hd 0 (T-a+1),
      slack,ENNReal.toReal_ofReal (by exact_mod_cast (hp a).1)] at hh
    unfold f laplaceThresholdSuppression
    linarith
  have hpos (a : Nat) : 0 < f a := (laplaceThresholdSuppression_bounds num den T a hn).1
  have hf1 (a : Nat) : f a ≤ 1 := (laplaceThresholdSuppression_bounds num den T a hn).2
  have hm (a : Nat) (ha : 1 ≤ a) (_ : a ≤ linf) : -Real.log (f 1) ≤ -Real.log (f a) :=
    neg_le_neg (Real.log_le_log (hpos a)
      (laplaceThresholdSuppression_antitone num den T 1 a hn ha))
  exact discreteThresholdSlackCandidate_sound p f xs l0 l1 linf hp hf hpos hf1 hm
    (fun i j _ hij hj => laplaceThresholdSuppression_convex num den T i j hn hij (hj.trans_le ht))
    hcap hlen hsum

/-- Only nonzero, nonshared keys on the specified side consume its
    exclusive-key retention budget. -/
def exclusiveMagnitudes (shared : A → Bool) (value : A → Int) (xs : List A) : List Nat :=
  (xs.filter (fun a => !shared a && decide (value a ≠ 0))).map
    (fun a => (value a).natAbs)

private theorem laplaceThresholdSuppression_le (num den : Nat)
    (hn : 0 < num) (hd : 0 < den) (threshold x : Int)
    (hx : x.natAbs ≤ threshold.natAbs) :
    ENNReal.ofReal (laplaceThresholdSuppression num den threshold.natAbs x.natAbs) ≤
      (integerThresholdAt (laplaceAt num den hn hd) threshold x).law none := by
  let k := threshold.natAbs-x.natAbs+1
  let v := Law.mass (laplaceAt num den hn hd x).law
    (fun z => decide (x+(k : Int) ≤ z))
  have hv : v ≠ ∞ := ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ∞)
    (Law.mass_le_one_of_probability _ (laplaceAt_normalized num den hn hd x) _)
  have he : v.toReal = Real.exp (-((den : ℝ)/num)*(k : ℝ))/
      (1+Real.exp (-(den : ℝ)/num)) :=
    laplaceAt_upper_tail_real num den hn hd x k
  have hf : ENNReal.ofReal
      (laplaceThresholdSuppression num den threshold.natAbs x.natAbs) = 1-v := by
    unfold laplaceThresholdSuppression
    change ENNReal.ofReal (1-Real.exp (-((den : ℝ)/num)*(k : ℝ))/
      (1+Real.exp (-(den : ℝ)/num))) = _
    rw [← he,ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hv]
  rw [hf]
  exact discreteLaplaceThreshold_suppression_exact num den hn hd threshold x x.natAbs le_rfl hx

/-- The optimized retention slack lower bounds the product of actual
    suppression probabilities. Absent keys contribute exactly one. -/
theorem discreteExclusive_product (noise : Int → Sampler (Option B))
    (shared : A → Bool) (value : A → Int) (xs : List A)
    (f : Nat → ℝ) (d : Rat) (linf : Nat)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hpos : ∀ a, 0 ≤ f a)
    (hz0 : (noise 0).law none = 1)
    (hsuppress : ∀ x : Int, x.natAbs ≤ linf →
      ENNReal.ofReal (f x.natAbs) ≤ (noise x).law none)
    (hcap : ∀ a ∈ exclusiveMagnitudes shared value xs, 0 < a ∧ a ≤ linf)
    (hbound : 1-(d : ℝ) ≤ ((exclusiveMagnitudes shared value xs).map f).prod) :
    0 ≤ d ∧ d ≤ 1 ∧
    1-slack d ≤ (xs.map (fun a => if shared a then 1 else
      (noise (value a)).law none)).prod := by
  let w (a : A) : ℝ≥0∞ := (noise (value a)).law none
  have hprod (ys : List A)
      (hc : ∀ a ∈ exclusiveMagnitudes shared value ys, 0 < a ∧ a ≤ linf) :
      ENNReal.ofReal ((exclusiveMagnitudes shared value ys).map f).prod ≤
        (ys.map (fun a => if shared a then 1 else w a)).prod := by
    induction ys with
    | nil => simp [exclusiveMagnitudes]
    | cons a ys ih =>
      have htail : ∀ v ∈ exclusiveMagnitudes shared value ys, 0 < v ∧ v ≤ linf := by
        intro v hv
        apply hc v
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
        have h := List.mem_filter.mp hk
        exact List.mem_map.mpr ⟨k,List.mem_filter.mpr
          ⟨List.mem_cons_of_mem _ h.1,h.2⟩,rfl⟩
      have hrest := ih htail
      cases hsh : shared a with
      | true =>
        simpa [exclusiveMagnitudes,hsh] using hrest
      | false =>
        by_cases hz : value a = 0
        · simpa [exclusiveMagnitudes,hsh,hz,w,hz0] using hrest
        · have hm : (value a).natAbs ∈ exclusiveMagnitudes shared value (a::ys) := by
            simp [exclusiveMagnitudes,hsh,hz]
          have hmag := (hc _ hm).2
          have hhead : ENNReal.ofReal (f (value a).natAbs) ≤ w a :=
            hsuppress (value a) hmag
          have hf : 0 ≤ f (value a).natAbs :=
            hpos _
          simp only [exclusiveMagnitudes,List.filter_cons,hsh,Bool.not_false,hz,
            ne_eq,not_false_eq_true,decide_true,Bool.and_true,ite_true,List.map_cons,
            List.prod_cons,Bool.false_eq_true,ite_false] at hrest ⊢
          rw [ENNReal.ofReal_mul hf]
          exact mul_le_mul' hhead hrest
  refine ⟨hd0,hd1,?_⟩
  have hreal : 1-slack d = ENNReal.ofReal (1-(d : ℝ)) := by
    unfold slack
    rw [ENNReal.ofReal_sub _ (by exact_mod_cast hd0),ENNReal.ofReal_one]
  rw [hreal]
  exact (ENNReal.ofReal_le_ofReal hbound).trans (hprod xs hcap)

/-- Compare aligned independent releases using a common set of shared
    coordinates. The good laws suppress all exclusive coordinates. Each
    side has its own suppression weights: absent keys cost nothing.
    The coordinate index is proof-side only. -/
theorem thresholdAligned_mixture (p q : A → Sampler (Option B))
    (shared : A → Bool) (xs : List A) (wp wq : A → ℝ≥0∞) (d : Rat)
    (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hp : ∀ x, (p x).Normalized) (hq : ∀ x, (q x).Normalized)
    (hsp : ∀ x ∈ xs, shared x = false → wp x ≤ (p x).law none)
    (hsq : ∀ x ∈ xs, shared x = false → wq x ≤ (q x).law none)
    (hwp : 1-slack d ≤ (xs.map (fun x => if shared x then 1 else wp x)).prod)
    (hwq : 1-slack d ≤ (xs.map (fun x => if shared x then 1 else wq x)).prod)
    (H : Law (List (Option B)) → Law (List (Option B)) → Prop)
    (hcore : H
      (vectorNoise (fun x => if shared x then p x else Sampler.pure none) xs).law
      (vectorNoise (fun x => if shared x then q x else Sampler.pure none) xs).law) :
    WithMixture d (vectorNoise p xs).law (vectorNoise q xs).law H := by
  classical
  let good (f : A → Sampler (Option B)) (x : A) :=
    if shared x then f x else Sampler.pure none
  let weight (w : A → ℝ≥0∞) (x : A) : ℝ≥0∞ := if shared x then 1 else w x
  have hnorm (f : A → Sampler (Option B)) (hf : ∀ x, (f x).Normalized) :
      ∀ x, (good f x).Normalized := by
    intro x
    unfold good
    split
    · exact hf x
    · exact Sampler.pure_normalized _
  have hdom (f : A → Sampler (Option B)) (w : A → ℝ≥0∞)
      (hs : ∀ x ∈ xs, shared x = false → w x ≤ (f x).law none) :
      ∀ x ∈ xs, ∀ z, weight w x * (good f x).law z ≤ (f x).law z := by
    intro x hx z
    cases h : shared x with
    | true => simp [weight,good,h]
    | false =>
      cases z with
      | none => simpa [weight,good,h,Sampler.law_pure] using hs x hx h
      | some z => simp [weight,good,h,Sampler.law_pure]
  apply WithMixture.of_dominated d _ _
    (vectorNoise (good p) xs).law (vectorNoise (good q) xs).law H hd hd1
    (vectorNoise_normalized p hp xs) (vectorNoise_normalized q hq xs)
    (vectorNoise_normalized (good p) (hnorm p hp) xs)
    (vectorNoise_normalized (good q) (hnorm q hq) xs) _ _ hcore
  · intro z
    exact (mul_le_mul' hwp le_rfl).trans (vectorNoise_dominated p (good p) (weight wp) xs (hdom p wp hsp) z)
  · intro z
    exact (mul_le_mul' hwq le_rfl).trans (vectorNoise_dominated q (good q) (weight wq) xs (hdom q wq hsq) z)

/-- The aligned discrete Laplace mechanism is a mixture of an ordinary
    private shared-support release and an exceptional exclusive-key
    release. All bounds depend only on joint contribution sensitivities. -/
theorem thresholdAlignedDiscrete_mixture (noise : Int → Sampler (Option B))
    (xs : List A) (left right : A → Int) (l0 l1 linf : Nat)
    (suppression : Nat → ℝ) (d : Rat)
    (hnorm : ∀ x, (noise x).Normalized) (hz : (noise 0).law none = 1)
    (hpos : ∀ a, 0 ≤ suppression a)
    (hsuppress : ∀ x : Int, x.natAbs ≤ linf →
      ENNReal.ofReal (suppression x.natAbs) ≤ (noise x).law none)
    (hslack : ∀ mags : List Nat, (∀ a ∈ mags, 0 < a ∧ a ≤ linf) →
      mags.length ≤ l0 → mags.sum ≤ l1 →
      0 ≤ d ∧ d ≤ 1 ∧ 1-(d : ℝ) ≤ (mags.map suppression).prod)
    (hcost : (xs.map (fun a => (left a-right a).natAbs)).sum ≤ l1)
    (hcount : (xs.filter (fun a => decide (left a ≠ right a))).length ≤ l0)
    (hcap : ∀ a ∈ xs, (left a-right a).natAbs ≤ linf)
    (H : Law (List (Option B)) → Law (List (Option B)) → Prop)
    (hcore : H
      (vectorNoise (fun a => if decide (left a ≠ 0 ∧ right a ≠ 0)
        then noise (left a) else Sampler.pure none) xs).law
      (vectorNoise (fun a => if decide (left a ≠ 0 ∧ right a ≠ 0)
        then noise (right a) else Sampler.pure none) xs).law) :
    WithMixture d (vectorNoise (noise ∘ left) xs).law
      (vectorNoise (noise ∘ right) xs).law H := by
  classical
  let shared (a : A) := decide (left a ≠ 0 ∧ right a ≠ 0)
  have hside (f g : A → Int)
      (hshared : ∀ a, shared a = decide (f a ≠ 0 ∧ g a ≠ 0))
      (hc : (xs.map (fun a => (f a-g a).natAbs)).sum ≤ l1)
      (hcnt : (xs.filter (fun a => decide (f a ≠ g a))).length ≤ l0)
      (hm : ∀ a ∈ xs, (f a-g a).natAbs ≤ linf) :
      0 ≤ d ∧ d ≤ 1 ∧
      1-slack d ≤ (xs.map (fun a => if shared a then 1 else (noise (f a)).law none)).prod := by
    have hactive (a : A)
        (ha : (!shared a && decide (f a ≠ 0)) = true) :
        f a ≠ 0 ∧ g a = 0 := by
      by_cases hf : f a = 0
      · simp [hf] at ha
      · by_cases hg : g a = 0
        · exact ⟨hf,hg⟩
        · simp [hshared a,hf,hg] at ha
    have hmag : ∀ n ∈ exclusiveMagnitudes shared f xs, 0 < n ∧ n ≤ linf := by
      intro n h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      obtain ⟨hin,hact⟩ := List.mem_filter.mp ha
      obtain ⟨hf,hg⟩ := hactive a hact
      have hp : 0 < (f a).natAbs := by omega
      exact ⟨hp,by simpa [hg] using hm a hin⟩
    have hlist (ys : List A) :
        (exclusiveMagnitudes shared f ys).length ≤
          (ys.filter (fun a => decide (f a ≠ g a))).length ∧
        (exclusiveMagnitudes shared f ys).sum ≤
          (ys.map (fun a => (f a-g a).natAbs)).sum := by
      induction ys with
      | nil => simp [exclusiveMagnitudes]
      | cons a ys ih =>
        let act (a : A) := !shared a && decide (f a ≠ 0)
        let diff (a : A) := decide (f a ≠ g a)
        have hex : exclusiveMagnitudes shared f (a::ys) =
            (if act a then (f a).natAbs :: exclusiveMagnitudes shared f ys
              else exclusiveMagnitudes shared f ys) := by
          unfold exclusiveMagnitudes
          rw [List.filter_cons]
          change (List.map _ (if act a then a :: ys.filter act else ys.filter act)) = _
          cases hh : act a with
          | false => simp only [Bool.false_eq_true,ite_false]; rfl
          | true => simp only [ite_true,List.map_cons]; rfl
        have hdiff : (List.filter diff (a::ys)) =
            if diff a then a :: ys.filter diff else ys.filter diff := List.filter_cons
        change (exclusiveMagnitudes shared f (a::ys)).length ≤
          (List.filter diff (a::ys)).length ∧
          (exclusiveMagnitudes shared f (a::ys)).sum ≤
            ((a::ys).map (fun a => (f a-g a).natAbs)).sum
        rw [hex,hdiff,List.map_cons,List.sum_cons]
        change (exclusiveMagnitudes shared f ys).length ≤ (ys.filter diff).length ∧ _ at ih
        cases ha : act a with
        | true =>
          obtain ⟨hf,hg⟩ := hactive a ha
          have he : diff a = true := by
            unfold diff
            exact decide_eq_true (by simpa [hg] using hf)
          rw [he]
          simp only [ite_true,List.length_cons,List.sum_cons,hg,sub_zero]
          exact ⟨Nat.succ_le_succ ih.1,Nat.add_le_add_left ih.2 _⟩
        | false =>
          simp only [Bool.false_eq_true,ite_false]
          have hlen : (exclusiveMagnitudes shared f ys).length ≤
              (if diff a then a :: ys.filter diff else ys.filter diff).length := by
            cases hh : diff a with
            | false => simpa only [Bool.false_eq_true,ite_false] using ih.1
            | true =>
              simp only [ite_true,List.length_cons]
              exact ih.1.trans (Nat.le_succ _)
          exact ⟨hlen,ih.2.trans (Nat.le_add_left _ _)⟩
    have hb := hlist xs
    obtain ⟨hd0,hd1,hbound⟩ := hslack (exclusiveMagnitudes shared f xs)
      hmag (hb.1.trans hcnt) (hb.2.trans hc)
    exact discreteExclusive_product noise shared f xs suppression d linf
      hd0 hd1 hpos hz hsuppress hmag hbound
  have hleft := hside left right (fun _ => rfl) hcost hcount hcap
  have hdist (a : A) : (right a-left a).natAbs = (left a-right a).natAbs := by omega
  have hright := hside right left (fun a => by simp [shared,and_comm])
    (by simpa only [hdist] using hcost)
    (by simpa [ne_comm] using hcount)
    (fun a ha => by simpa only [hdist] using hcap a ha)
  exact thresholdAligned_mixture (noise ∘ left) (noise ∘ right) shared xs
    (fun a => (noise (left a)).law none) (fun a => (noise (right a)).law none)
    d hleft.1 hleft.2.1
    (fun _ => hnorm _)
    (fun _ => hnorm _)
    (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    hleft.2.2 hright.2.2 _
    hcore

theorem thresholdAlignedLaplace_mixture (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (threshold : Int) (xs : List A) (left right : A → Int)
    (l0 l1 linf : Nat) (ht : linf ≤ threshold.natAbs)
    (hcost : (xs.map (fun a => (left a-right a).natAbs)).sum ≤ l1)
    (hcount : (xs.filter (fun a => decide (left a ≠ right a))).length ≤ l0)
    (hcap : ∀ a ∈ xs, (left a-right a).natAbs ≤ linf) :
    let p (f : A → Int) (a : A) :=
      integerThresholdAt (laplaceAt num den hn hd) threshold (f a)
    let d := discreteLaplaceThresholdSlack num den threshold.natAbs l0 l1 linf
    WithMixture d (vectorNoise (p left) xs).law (vectorNoise (p right) xs).law
      (fun u v => ∀ event, u.mass event ≤
        ENNReal.ofReal (Real.exp ((den : ℝ)*(l1 : ℝ)/num))*v.mass event) := by
  let noise := integerThresholdAt (laplaceAt num den hn hd) threshold
  exact thresholdAlignedDiscrete_mixture noise xs left right l0 l1 linf
    (laplaceThresholdSuppression num den threshold.natAbs)
    (discreteLaplaceThresholdSlack num den threshold.natAbs l0 l1 linf)
    (fun _ => integerThresholdAt_normalized _ (laplaceAt_normalized num den hn hd) _ _)
    (by simp [noise,integerThresholdAt,Sampler.law_pure])
    (fun _ => (laplaceThresholdSuppression_bounds num den threshold.natAbs _ hn).1.le)
    (fun x hx => laplaceThresholdSuppression_le num den hn hd threshold x (hx.trans ht))
    (fun mags hm hl hs => discreteLaplaceThresholdSlack_sound num den threshold.natAbs
      l0 l1 linf hn hd ht mags hm hl hs)
    hcost hcount hcap _
    (thresholdSharedLaplace_bound num den hn hd threshold xs left right l1 hcost)

/-- Bound exclusive-coordinate suppression with a uniform tail bound.
    Only changed coordinates can be exclusive and nonzero. -/
theorem thresholdExclusive_uniform [DecidableEq C] [Zero C] (noise : C → Sampler (Option B))
    (left right : A → C) (xs : List A) (p : Rat)
    (hzero : (noise 0).law none = 1)
    (hbound : ∀ a ∈ xs, left a ≠ 0 → right a = 0 →
      1-slack p ≤ (noise (left a)).law none) :
    (1-slack p)^((xs.filter (fun a => decide (left a ≠ right a))).length) ≤
      (xs.map (fun a => if decide (left a ≠ 0 ∧ right a ≠ 0) then 1
        else (noise (left a)).law none)).prod := by
  let w (a : A) : ℝ≥0∞ :=
    if decide (left a ≠ 0 ∧ right a ≠ 0) then 1 else (noise (left a)).law none
  let q : ℝ≥0∞ := 1-slack p
  have hq : q ≤ 1 := tsub_le_self
  change q^((xs.filter (fun a => decide (left a ≠ right a))).length) ≤ (xs.map w).prod
  induction xs with
  | nil => simp
  | cons a ys ih =>
    have htail := ih (fun b hb => hbound b (List.mem_cons_of_mem _ hb))
    rw [List.map_cons,List.prod_cons,List.filter_cons]
    by_cases he : left a = right a
    · have hw : w a = 1 := by
        by_cases hz : left a = 0
        · simp [w,hz,hzero]
        · simp [w,he.symm,hz]
      have hf : decide (left a ≠ right a) = false := decide_eq_false (fun h => h he)
      rw [hf]
      simpa only [Bool.false_eq_true,ite_false,hw,one_mul] using htail
    · have hw : q ≤ w a := by
        by_cases hl : left a = 0
        · simpa [w,hl,hzero] using hq
        · by_cases hr : right a = 0
          · have hew : w a = (noise (left a)).law none := by simp [w,hr]
            rw [hew]
            exact hbound a (by simp) hl hr
          · simpa [w,hl,hr] using hq
      simp only [he,ne_eq,not_false_eq_true,decide_true,ite_true,List.length_cons,pow_succ']
      exact mul_le_mul' hw htail

def discreteGaussianThresholdSlack (num den T l0 linf : Nat) : Rat :=
  repeatedSlackUpper (discreteGaussianThresholdTailUpper num den (T-linf+1)) l0

theorem thresholdRepeatedSlack_sound (p : Rat) (l0 : Nat) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    let d := repeatedSlackUpper p l0
    0 ≤ d ∧ d ≤ 1 ∧ 1-slack d ≤ (1-slack p)^l0 := by
  let d := repeatedSlackUpper p l0
  have h := repeatedSlackUpper_sound p l0 hp hp1
  have hpow : 0 ≤ (1-p)^l0 := pow_nonneg (sub_nonneg.mpr hp1) _
  have hd : 0 ≤ d :=
    (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith))).trans h.1
  have hdR : 1-(d : ℝ) ≤ (1-(p : ℝ))^l0 := by
    have he : 1-d ≤ (1-p)^l0 := by
      have hh : 1-(1-p)^l0 ≤ d := h.1
      linarith
    exact_mod_cast he
  have hw (a : Rat) (ha : 0 ≤ a) :
      1-slack a = ENNReal.ofReal (1-(a : ℝ)) := by
    unfold slack
    rw [ENNReal.ofReal_sub _ (by exact_mod_cast ha),ENNReal.ofReal_one]
  refine ⟨hd,h.2,?_⟩
  rw [hw d hd,hw p hp,← ENNReal.ofReal_pow (by exact_mod_cast sub_nonneg.mpr hp1)]
  exact ENNReal.ofReal_le_ofReal hdR

theorem discreteGaussianThresholdSlack_sound (num den T l0 linf : Nat) :
    let p := discreteGaussianThresholdTailUpper num den (T-linf+1)
    let d := discreteGaussianThresholdSlack num den T l0 linf
    0 ≤ d ∧ d ≤ 1 ∧ 1-slack d ≤ (1-slack p)^l0 :=
  thresholdRepeatedSlack_sound _ _ (le_min (by norm_num) (le_max_left _ _)) (min_le_left _ _)

/-- Uniform exclusive-coordinate accounting is independent of the
    coordinate carrier and of the privacy relation on shared support. -/
theorem thresholdUniform_mixture [DecidableEq C] [Zero C]
    (noise : C → Sampler (Option B)) (left right : A → C)
    (xs : List A) (p : Rat) (l0 : Nat) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hnrm : ∀ a, (noise a).Normalized) (hz : (noise 0).law none = 1)
    (hcount : (xs.filter (fun a => decide (left a ≠ right a))).length ≤ l0)
    (hl : ∀ a ∈ xs, left a ≠ 0 → right a = 0 → 1-slack p ≤ (noise (left a)).law none)
    (hr : ∀ a ∈ xs, right a ≠ 0 → left a = 0 → 1-slack p ≤ (noise (right a)).law none)
    (H : Law (List (Option B)) → Law (List (Option B)) → Prop)
    (hcore : H
      (vectorNoise (fun a => if decide (left a ≠ 0 ∧ right a ≠ 0)
        then noise (left a) else Sampler.pure none) xs).law
      (vectorNoise (fun a => if decide (left a ≠ 0 ∧ right a ≠ 0)
        then noise (right a) else Sampler.pure none) xs).law) :
    WithMixture (repeatedSlackUpper p l0) (vectorNoise (noise ∘ left) xs).law
      (vectorNoise (noise ∘ right) xs).law H := by
  let shared (a : A) := decide (left a ≠ 0 ∧ right a ≠ 0)
  let d := repeatedSlackUpper p l0
  obtain ⟨hd0,hd1,hslack⟩ := thresholdRepeatedSlack_sound p l0 hp hp1
  have hside (f g : A → C)
      (hc : (xs.filter (fun a => decide (f a ≠ g a))).length ≤ l0)
      (hm : ∀ a ∈ xs, f a ≠ 0 → g a = 0 → 1-slack p ≤ (noise (f a)).law none) :
      1-slack d ≤ (xs.map (fun a => if decide (f a ≠ 0 ∧ g a ≠ 0)
        then 1 else (noise (f a)).law none)).prod := by
    have hb := thresholdExclusive_uniform noise f g xs p hz hm
    obtain ⟨n,he⟩ := Nat.exists_eq_add_of_le hc
    apply hslack.trans
    apply le_trans _ hb
    rw [he,pow_add]
    calc
      _ ≤ (1-slack p)^((xs.filter (fun a => decide (f a ≠ g a))).length)*1 :=
        mul_le_mul' le_rfl (pow_le_one₀ (by positivity) tsub_le_self)
      _ = _ := mul_one _
  exact thresholdAligned_mixture (noise ∘ left) (noise ∘ right) shared xs
    (fun a => (noise (left a)).law none) (fun a => (noise (right a)).law none)
    d hd0 hd1 (fun _ => hnrm _) (fun _ => hnrm _)
    (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) (hside left right hcount hl)
    (by simpa [shared,and_comm] using hside right left (by simpa [ne_comm] using hcount) hr)
    H hcore

/-- A tangent bound on the squared Gaussian tail exponent gives a
    geometric retention envelope, equal to the existing bound at the
    contribution cap. This shares the Laplace majorization argument. -/
def gaussianThresholdRate (num den T b : Nat) : Rat :=
  2*gaussianRho num den 1*(T-b+1)

noncomputable def gaussianThresholdSuppression (num den T b : Nat) : Nat → ℝ :=
  geometricThresholdSuppression
    (Real.exp (-(gaussianRho num den (T-b+1) : ℝ)))
    (gaussianThresholdRate num den T b : ℝ) b

def gaussianThresholdEnvelope (num den T b a : Nat) : Rat :=
  min 1 (max 0 (Numerics.shiftedExpUpper
    (-(gaussianRho num den (T-b+1)+gaussianThresholdRate num den T b*(b-a : Nat)))))

private theorem gaussianThresholdEnvelope_params (num den T b : Nat)
    (hn : 0 < num) (hd : 0 < den) :
    0 ≤ Real.exp (-(gaussianRho num den (T-b+1) : ℝ)) ∧
    Real.exp (-(gaussianRho num den (T-b+1) : ℝ)) < 1 ∧
    0 ≤ (gaussianThresholdRate num den T b : ℝ) := by
  have hp : 0 < gaussianRho num den (T-b+1) := by
    unfold gaussianRho
    positivity
  have hp' : (0 : ℝ) < (gaussianRho num den (T-b+1) : ℝ) := by exact_mod_cast hp
  refine ⟨Real.exp_nonneg _,?_,?_⟩
  · rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr hp')
  · unfold gaussianThresholdRate gaussianRho
    positivity

private theorem gaussianThresholdEnvelope_exp (num den T b a : Nat) :
    Real.exp (-((gaussianRho num den (T-b+1)+
      gaussianThresholdRate num den T b*(b-a : Nat) : Rat) : ℝ)) =
      Real.exp (-(gaussianRho num den (T-b+1) : ℝ)) *
        Real.exp (-(gaussianThresholdRate num den T b : ℝ)*((b-a : Nat) : ℝ)) := by
  push_cast
  rw [neg_add,Real.exp_add,neg_mul]

def discreteGaussianMajorizedSlack (num den T l0 l1 b : Nat) : Rat :=
  discreteThresholdSlackCandidate (gaussianThresholdEnvelope num den T b) l0 l1 b

theorem discreteGaussianMajorizedSlack_sound (num den T l0 l1 b : Nat)
    (hn : 0 < num) (hd : 0 < den)
    (xs : List Nat) (hcap : ∀ a ∈ xs, 0 < a ∧ a ≤ b)
    (hlen : xs.length ≤ l0) (hsum : xs.sum ≤ l1) :
    let d := discreteGaussianMajorizedSlack num den T l0 l1 b
    0 ≤ d ∧ d ≤ 1 ∧
      1-(d : ℝ) ≤ (xs.map (gaussianThresholdSuppression num den T b)).prod := by
  let A := Real.exp (-(gaussianRho num den (T-b+1) : ℝ))
  let rate := (gaussianThresholdRate num den T b : ℝ)
  let f := geometricThresholdSuppression A rate b
  let p := gaussianThresholdEnvelope num den T b
  obtain ⟨ha,ha1,hr⟩ := gaussianThresholdEnvelope_params num den T b hn hd
  have hp (a : Nat) : 0 ≤ p a ∧ p a ≤ 1 := by
    unfold p gaussianThresholdEnvelope
    exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
  have hf (a : Nat) : 1-(p a : ℝ) ≤ f a := by
    have h := Numerics.shiftedExpUpper_sound
      (-(gaussianRho num den (T-b+1)+gaussianThresholdRate num den T b*(b-a : Nat)))
    rw [Rat.cast_neg,gaussianThresholdEnvelope_exp] at h
    have h' : A*Real.exp (-rate*((b-a : Nat) : ℝ)) ≤ 1 := by
      have he := (geometricThresholdSuppression_bounds A rate b a ha ha1 hr).1
      unfold geometricThresholdSuppression at he
      linarith
    have hle : A*Real.exp (-rate*((b-a : Nat) : ℝ)) ≤ (p a : ℝ) := by
      unfold p gaussianThresholdEnvelope
      rw [Rat.cast_min,Rat.cast_max,Rat.cast_one,Rat.cast_zero]
      exact le_min h' (h.trans (le_max_right _ _))
    unfold f geometricThresholdSuppression
    linarith
  have hpos (a : Nat) : 0 < f a :=
    (geometricThresholdSuppression_bounds A rate b a ha ha1 hr).1
  have hf1 (a : Nat) : f a ≤ 1 :=
    (geometricThresholdSuppression_bounds A rate b a ha ha1 hr).2
  have hm (a : Nat) (h1 : 1 ≤ a) (_ : a ≤ b) :
      -Real.log (f 1) ≤ -Real.log (f a) :=
    neg_le_neg (Real.log_le_log (hpos a)
      (geometricThresholdSuppression_antitone A rate b 1 a ha hr h1))
  exact discreteThresholdSlackCandidate_sound p f xs l0 l1 b hp hf hpos hf1 hm
    (fun i j _ hij hj => geometricThresholdSuppression_convex A rate b i j ha ha1 hr hij hj)
    hcap hlen hsum

private theorem gaussianThresholdSuppression_le (num den : Nat)
    (hn : 0 < num) (hd : 0 < den) (threshold x : Int) (b : Nat)
    (hx : x.natAbs ≤ b) (hb : b ≤ threshold.natAbs) :
    ENNReal.ofReal (gaussianThresholdSuppression num den threshold.natAbs b x.natAbs) ≤
      (integerThresholdAt (gaussianAt num den hn hd) threshold x).law none := by
  let T := threshold.natAbs
  let k := T-b+1
  let r := b-x.natAbs
  let E := gaussianRho num den k+gaussianThresholdRate num den T b*r
  have hkr : T-x.natAbs+1 = k+r := by dsimp [k,r]; omega
  have hE : E ≤ gaussianRho num den (T-x.natAbs+1) := by
    rw [hkr]
    unfold E gaussianThresholdRate
    change gaussianRho num den k+2*gaussianRho num den 1*k*r ≤ gaussianRho num den (k+r)
    unfold gaussianRho
    push_cast
    have hh : (0 : Rat) ≤ (r : Rat)*r*den*den/(2*(num : Rat)*num) := by positivity
    calc
      _ = gaussianRho num den (k+r)-(r : Rat)*r*den*den/(2*(num : Rat)*num) := by
        unfold gaussianRho
        push_cast
        ring
      _ ≤ _ := sub_le_self _ hh
  have hmass := discreteGaussianThresholdTail_bound num den hn hd threshold x x.natAbs
    le_rfl (hx.trans hb)
  have htail : Law.mass (gaussianAt num den hn hd x).law (integerThresholdKeep threshold) ≤
      ENNReal.ofReal (Real.exp (-(E : ℝ))) :=
    hmass.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (neg_le_neg (by exact_mod_cast hE))))
  have hsup := integerThresholdAt_suppression
    (gaussianAt num den hn hd) (fun _ =>
      Sampler.map_normalized _ _ (Sampler.discreteGaussian_normalized _ _ _ _)) threshold x
  have h := (tsub_le_tsub_left htail 1).trans hsup
  unfold gaussianThresholdSuppression geometricThresholdSuppression
  rw [← gaussianThresholdEnvelope_exp,← ENNReal.ofReal_one,
    ENNReal.ofReal_sub _ (Real.exp_nonneg _)]
  exact h

theorem thresholdAlignedGaussianMajorized_mixture (num den : Nat)
    (hn : 0 < num) (hd : 0 < den) (threshold : Int)
    (xs : List A) (left right : A → Int)
    (l0 l1 linf : Nat) (rho : Rat) (ht : linf ≤ threshold.natAbs)
    (hcost : (xs.map (fun a => gaussianRho num den (left a-right a).natAbs)).sum ≤ rho)
    (hL1 : (xs.map (fun a => (left a-right a).natAbs)).sum ≤ l1)
    (hcount : (xs.filter (fun a => decide (left a ≠ right a))).length ≤ l0)
    (hcap : ∀ a ∈ xs, (left a-right a).natAbs ≤ linf) :
    let noise := integerThresholdAt (gaussianAt num den hn hd) threshold
    WithMixture (discreteGaussianMajorizedSlack num den threshold.natAbs l0 l1 linf)
      (vectorNoise (noise ∘ left) xs).law (vectorNoise (noise ∘ right) xs).law
      (ZCDP.Holds rho) := by
  let noise := integerThresholdAt (gaussianAt num den hn hd) threshold
  obtain ⟨ha,ha1,hr⟩ := gaussianThresholdEnvelope_params num den threshold.natAbs linf hn hd
  exact thresholdAlignedDiscrete_mixture noise xs left right l0 l1 linf
    (gaussianThresholdSuppression num den threshold.natAbs linf)
    (discreteGaussianMajorizedSlack num den threshold.natAbs l0 l1 linf)
    (fun _ => integerThresholdAt_normalized _ (fun _ =>
      Sampler.map_normalized _ _ (Sampler.discreteGaussian_normalized _ _ _ _)) _ _)
    (by simp [noise,integerThresholdAt,Sampler.law_pure])
    (fun a => (geometricThresholdSuppression_bounds _ _ _ a ha ha1 hr).1.le)
    (fun x hx => gaussianThresholdSuppression_le num den hn hd threshold x linf hx ht)
    (fun mags hm hl hs => discreteGaussianMajorizedSlack_sound num den threshold.natAbs
      l0 l1 linf hn hd mags hm hl hs)
    hL1 hcount hcap _ (thresholdSharedGaussian_bound num den hn hd threshold xs left right rho hcost)

/-- The good laws agree in support and satisfy the ordinary Gaussian
    privacy bound. The exceptional probability covers all exclusive keys. -/
theorem thresholdAlignedGaussian_mixture (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (threshold : Int) (xs : List A) (left right : A → Int)
    (l0 linf : Nat) (rho : Rat) (ht : linf ≤ threshold.natAbs)
    (hcost : (xs.map (fun a => gaussianRho num den (left a-right a).natAbs)).sum ≤ rho)
    (hcount : (xs.filter (fun a => decide (left a ≠ right a))).length ≤ l0)
    (hcap : ∀ a ∈ xs, (left a-right a).natAbs ≤ linf) :
    let p (f : A → Int) (a : A) :=
      integerThresholdAt (gaussianAt num den hn hd) threshold (f a)
    let d := discreteGaussianThresholdSlack num den threshold.natAbs l0 linf
    WithMixture d (vectorNoise (p left) xs).law (vectorNoise (p right) xs).law
      (ZCDP.Holds rho) := by
  classical
  let noise := integerThresholdAt (gaussianAt num den hn hd) threshold
  let p := discreteGaussianThresholdTailUpper num den (threshold.natAbs-linf+1)
  have hnrm : ∀ a : Int, (noise a).Normalized :=
    integerThresholdAt_normalized _ (fun _ =>
      Sampler.map_normalized _ _ (Sampler.discreteGaussian_normalized _ _ _ _)) _
  have hz : (noise 0).law none = 1 := by simp [noise,integerThresholdAt,Sampler.law_pure]
  refine thresholdUniform_mixture noise left right xs p l0
    (le_min (by norm_num) (le_max_left _ _)) (min_le_left _ _)
    hnrm hz hcount ?_ ?_ _ (thresholdSharedGaussian_bound num den hn hd threshold xs left right rho hcost)
  · intro a ha _ h
    exact discreteGaussianThreshold_suppression num den hn hd threshold (left a) linf
      (by simpa [h] using hcap a ha) ht
  · intro a ha _ h
    have he : (right a).natAbs = (left a-right a).natAbs := by rw [h]; omega
    exact discreteGaussianThreshold_suppression num den hn hd threshold (right a) linf
      (by rw [he]; exact hcap a ha) ht

/-- Transfer a guarantee on zero-padded coordinates to the canonical
    sparse release. The aligned list is used only in the proof. -/
theorem thresholdMap_aligned_bound [LinearOrder K]
    (embed : A → C) (missing : C)
    (noise : C → Sampler (Option B)) (hnorm : ∀ z, (noise z).Normalized)
    (hzero : ∀ c : Compact.Cursor, (noise missing).run c = some (none,c))
    (xs ys : List (K × A))
    (hx : xs.Pairwise (fun a b => a.1 ≠ b.1))
    (hy : ys.Pairwise (fun a b => a.1 ≠ b.1))
    (g : PrivacyGuarantee)
    (hg : g.Holds
      (vectorNoise (noise ∘ alignedMapValue embed missing xs) (mapKeys xs ys).sort).law
      (vectorNoise (noise ∘ alignedMapValue embed missing ys) (mapKeys xs ys).sort).law) :
    g.Holds (thresholdMap (noise ∘ embed) xs).law
      (thresholdMap (noise ∘ embed) ys).law := by
  classical
  let S := mapKeys xs ys
  let keys := S.sort
  let p := vectorNoise (noise ∘ alignedMapValue embed missing xs) keys
  let q := vectorNoise (noise ∘ alignedMapValue embed missing ys) keys
  have hp : p.Normalized := vectorNoise_normalized _ (fun _ => hnorm _) _
  have hq : q.Normalized := vectorNoise_normalized _ (fun _ => hnorm _) _
  have hpost := g.postprocess_sound p q (thresholdAttach keys) hg hp hq
  have hleft : ∀ k ∈ xs.map Prod.fst, k ∈ S := by
    intro k hk
    simp [S,mapKeys,hk]
  have hright : ∀ k ∈ ys.map Prod.fst, k ∈ S := by
    intro k hk
    simp [S,mapKeys,hk]
  have hlaw (us : List (K × A)) (hu : us.Pairwise (fun a b => a.1 ≠ b.1))
      (hk : ∀ k ∈ us.map Prod.fst, k ∈ S) :
      (Sampler.map (thresholdAttach keys)
        (vectorNoise (noise ∘ alignedMapValue embed missing us) keys)).law =
        (thresholdMap (noise ∘ embed) us).law := by
    rw [Sampler.map_law_push,← thresholdEntries_attach_law]
    exact alignedEntries_law S embed missing us hu hk noise hzero
  change g.Holds (thresholdMap (noise ∘ embed) xs).law
    (thresholdMap (noise ∘ embed) ys).law
  simpa only [p,q,hlaw xs hx hleft,hlaw ys hy hright] using hpost

/-- Convert a common-weight mixture of pure-DP cores to the public
    approximate-DP certificate. -/
theorem thresholdMixtureLaplace_sound (e d : Rat) (he : 0 ≤ e)
    (p q : Law A) (hp : p.IsProbability)
    (hm : WithMixture d p q (fun a b => ∀ event,
      a.mass event ≤ ENNReal.ofReal (Real.exp (e : ℝ))*b.mass event)) :
    ({ approxDP := some ⟨Numerics.roundUp e,d⟩ } : DirectionalGuarantee).Holds p q := by
  have hround := Numerics.roundUp_sound e
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro b hb
    have heq : b = ⟨Numerics.roundUp e,d⟩ := (Option.some.inj hb).symm
    subst b
    refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),
      (show (0 : EReal) ≤ ((e : ℝ) : EReal) by exact_mod_cast he).trans hround,
      hm.1,hm.2.1,?_⟩
    intro t ht event
    have hle : (e : ℝ) ≤ t := by exact_mod_cast hround.trans ht
    have hbound := WithMixture.event_bound d p q _ hm
      (fun event => Law.mass_le_one_of_probability _ hp event)
      (ENNReal.ofReal (Real.exp (e : ℝ))) 0
      (fun a b h event => by simpa only [add_zero] using h event) event
    simp only [mul_zero,zero_add] at hbound
    apply hbound.trans
    apply add_le_add _ le_rfl
    apply mul_le_mul' _ le_rfl
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hle)
  all_goals intro b hb; contradiction

/-- Lift the aligned Laplace privacy theorem to the actual sparse
    map release. The padded index set is used only in the proof. -/
theorem thresholdMapLaplace_bound [LinearOrder K] [IntegerCarrier A]
    (num den : Nat) (hn : 0 < num) (hd : 0 < den) (threshold : Int)
    (xs ys : List (K × A))
    (hx : xs.Pairwise (fun a b => a.1 ≠ b.1))
    (hy : ys.Pairwise (fun a b => a.1 ≠ b.1))
    (l0 l1 linf : Nat) (ht : linf ≤ threshold.natAbs)
    (hcost : ((mapKeys xs ys).sort.map
      (fun k => (integerMapValue xs k-integerMapValue ys k).natAbs)).sum ≤ l1)
    (hcount : ((mapKeys xs ys).sort.filter
      (fun k => decide (integerMapValue xs k ≠ integerMapValue ys k))).length ≤ l0)
    (hcap : ∀ k ∈ (mapKeys xs ys).sort,
      (integerMapValue xs k-integerMapValue ys k).natAbs ≤ linf) :
    let noise := integerThresholdAt (laplaceAt num den hn hd) threshold
    let g := PrivacyGuarantee.symmetric { approxDP := some ⟨Numerics.roundUp ((den : Rat)*l1/num),
        discreteLaplaceThresholdSlack num den threshold.natAbs l0 l1 linf⟩ }
    g.Holds
      (thresholdMap (noise ∘ IntegerCarrier.embed) xs).law
      (thresholdMap (noise ∘ IntegerCarrier.embed) ys).law := by
  classical
  let S := mapKeys xs ys
  let keys := S.sort
  let noise := integerThresholdAt (laplaceAt num den hn hd) threshold
  let e : Rat := (den : Rat)*l1/num
  let d := discreteLaplaceThresholdSlack num den threshold.natAbs l0 l1 linf
  let g := PrivacyGuarantee.symmetric { approxDP := some ⟨Numerics.roundUp e,d⟩ }
  let p := vectorNoise (noise ∘ integerMapValue xs) keys
  let q := vectorNoise (noise ∘ integerMapValue ys) keys
  have hnorm (z : Int) : (noise z).Normalized :=
    integerThresholdAt_normalized _ (laplaceAt_normalized num den hn hd) _ _
  have hp : p.Normalized := vectorNoise_normalized _ (fun _ => hnorm _) _
  have hq : q.Normalized := vectorNoise_normalized _ (fun _ => hnorm _) _
  have hmix := thresholdAlignedLaplace_mixture num den hn hd threshold keys
    (integerMapValue xs) (integerMapValue ys) l0 l1 linf ht hcost hcount hcap
  have hdist (k : K) : (integerMapValue ys k-integerMapValue xs k).natAbs =
      (integerMapValue xs k-integerMapValue ys k).natAbs := by omega
  have hmix' := thresholdAlignedLaplace_mixture num den hn hd threshold keys
    (integerMapValue ys) (integerMapValue xs) l0 l1 linf ht
    (by simpa only [hdist] using hcost)
    (by simpa [ne_comm] using hcount)
    (fun k hk => by simpa only [hdist] using hcap k hk)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hcert (u v : Sampler (List (Option Int))) (hu : u.Normalized)
      (hm : WithMixture d u.law v.law
        (fun a b => ∀ event, a.mass event ≤
          ENNReal.ofReal (Real.exp ((den : ℝ)*(l1 : ℝ)/num))*b.mass event)) :
      g.forward.Holds u.law v.law := by
    apply thresholdMixtureLaplace_sound e d he u.law v.law hu
    push_cast [e]
    exact hm
  have hg : g.Holds p.law q.law := ⟨hcert p q hp hmix,hcert q p hq hmix'⟩
  exact thresholdMap_aligned_bound IntegerCarrier.embed 0 noise hnorm (by
    intro c
    simp [noise,integerThresholdAt,Sampler.run_pure]) xs ys hx hy g hg

/-- Gaussian accounting uses the integer sum of squared coordinate
    differences, not the square of a rounded-down L2 radius. -/
def gaussianSquaredCost (num den sq : Nat) : Rat :=
  (sq : Rat)*den*den/(2*(num : Rat)*num)

theorem thresholdMapGaussian_bound [LinearOrder K] [IntegerCarrier A]
    (num den : Nat) (hn : 0 < num) (hd : 0 < den) (threshold : Int)
    (xs ys : List (K × A))
    (hx : xs.Pairwise (fun a b => a.1 ≠ b.1))
    (hy : ys.Pairwise (fun a b => a.1 ≠ b.1))
    (l0 sq linf : Nat) (ht : linf ≤ threshold.natAbs)
    (hcost : ((mapKeys xs ys).sort.map
      (fun k => (integerMapValue xs k-integerMapValue ys k).natAbs^2)).sum ≤ sq)
    (hcount : ((mapKeys xs ys).sort.filter
      (fun k => decide (integerMapValue xs k ≠ integerMapValue ys k))).length ≤ l0)
    (hcap : ∀ k ∈ (mapKeys xs ys).sort,
      (integerMapValue xs k-integerMapValue ys k).natAbs ≤ linf) :
    let noise := integerThresholdAt (gaussianAt num den hn hd) threshold
    let g := PrivacyGuarantee.symmetric { zcdp := some ⟨gaussianSquaredCost num den sq,
        discreteGaussianThresholdSlack num den threshold.natAbs l0 linf⟩ }
    g.Holds (thresholdMap (noise ∘ IntegerCarrier.embed) xs).law
      (thresholdMap (noise ∘ IntegerCarrier.embed) ys).law := by
  classical
  let keys := (mapKeys xs ys).sort
  let left := integerMapValue xs
  let right := integerMapValue ys
  let noise := integerThresholdAt (gaussianAt num den hn hd) threshold
  let rho := gaussianSquaredCost num den sq
  let d := discreteGaussianThresholdSlack num den threshold.natAbs l0 linf
  let g := PrivacyGuarantee.symmetric { zcdp := some ⟨rho,d⟩ }
  have hsum (ks : List K) :
      (ks.map (fun k => gaussianRho num den (left k-right k).natAbs)).sum =
        gaussianSquaredCost num den (ks.map (fun k => (left k-right k).natAbs^2)).sum := by
    induction ks with
    | nil => simp [gaussianSquaredCost]
    | cons k ks ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [ih]
      unfold gaussianRho gaussianSquaredCost
      push_cast
      ring
  have hc : (keys.map (fun k => gaussianRho num den (left k-right k).natAbs)).sum ≤ rho := by
    rw [hsum]
    unfold gaussianSquaredCost rho
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcost) (by positivity)) (by positivity))
      (by positivity)
  have hdist (k : K) : (right k-left k).natAbs = (left k-right k).natAbs := by omega
  have hm := thresholdAlignedGaussian_mixture num den hn hd threshold keys left right
    l0 linf rho ht hc hcount hcap
  have hm' := thresholdAlignedGaussian_mixture num den hn hd threshold keys right left
    l0 linf rho ht (by simpa only [hdist] using hc)
    (by simpa [ne_comm] using hcount) (fun k hk => by simpa only [hdist] using hcap k hk)
  have hcert (u v : Law (List (Option Int))) (h : WithMixture d u v (ZCDP.Holds rho)) :
      g.forward.Holds u v := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro b hb; contradiction
    · intro b hb; contradiction
    · intro b hb; contradiction
    · intro b hb
      have he : b = ⟨rho,d⟩ := (Option.some.inj hb).symm
      subst b
      exact ⟨by unfold rho gaussianSquaredCost; positivity,h⟩
    · intro b hb; contradiction
  exact thresholdMap_aligned_bound IntegerCarrier.embed 0 noise
    (fun _ => integerThresholdAt_normalized _ (fun _ =>
      Sampler.map_normalized _ _ (Sampler.discreteGaussian_normalized _ _ _ _)) _ _)
    (by intro c; simp [noise,integerThresholdAt,Sampler.run_pure])
    xs ys hx hy g ⟨hcert _ _ hm,hcert _ _ hm'⟩

/-- Positive-scale discrete Gaussian thresholding with joint L02Inf
    sensitivity and exact rational approximate-zCDP accounting. -/
def makeIntegerGaussianThreshold [Domain K] [LinearOrder (Domain.Carrier K)]
    [LE A] [IntegerCarrier A] [ExactRatCast Q]
    (domain : MapDomain K (IntDomain A)) (metric : L02InfDistance (AbsoluteDistance Q))
    (num den : Nat) (hn : 0 < num) (hd : 0 < den) (threshold : Int) :
    VerifiedMeasurement (MapDomain K (IntDomain A))
      (L02InfDistance (AbsoluteDistance Q)) (List (Domain.Carrier K × A)) :=
  let noise := integerThresholdAt (gaussianAt num den hn hd) threshold
  let m : VerifiedMeasurement (MapDomain K (IntDomain A))
      (L02InfDistance (AbsoluteDistance Q)) (List (Domain.Carrier K × Int)) := {
    inputDomain := domain
    inputMetric := metric
    inputCompatible := show 0 < (2 : Nat) from by decide
    eval := thresholdMap (noise ∘ IntegerCarrier.embed)
    map d :=
      match ExactRatCast.toRat? d.2.1,ExactRatCast.toRat? d.2.2 with
      | some l2,some linf =>
        if (min ⌊l2⌋₊ ⌊linf⌋₊) ≤ threshold.natAbs then
          .symmetric { zcdp := some ⟨gaussianSquaredCost num den ⌊l2^2⌋₊,
            discreteGaussianThresholdSlack num den threshold.natAbs d.1 (min ⌊l2⌋₊ ⌊linf⌋₊)⟩ }
        else .symmetric {}
      | _,_ => .symmetric {}
    normalized x _ := thresholdMap_normalized _ (fun _ =>
      integerThresholdAt_normalized _ (fun _ =>
        Sampler.map_normalized _ _ (Sampler.discreteGaussian_normalized _ _ _ _)) _ _) x
    private' x y d hx hy h := by
      have hclose : integerMapClose 2 x y d := by
        have hc : (letI : DecidableEq (Domain.Carrier K) := Classical.decEq _;
            integerMapClose 2 x y d) := h
        have he : Classical.decEq (Domain.Carrier K) = (inferInstance : DecidableEq (Domain.Carrier K)) :=
          Subsingleton.elim _ _
        rwa [he] at hc
      split
      next l2 linf h2 hi =>
        split
        next ht =>
          have hb := integerMapClose_alignedPower 2 (Or.inr rfl) x y d l2 linf h2 hi hclose
          exact thresholdMapGaussian_bound num den hn hd threshold x y hx.1 hy.1
            d.1 ⌊l2^2⌋₊ (min ⌊l2⌋₊ ⌊linf⌋₊) ht hb.1 hb.2.1 hb.2.2
        next _ =>
          constructor <;> repeat' first | constructor | intro b hb; contradiction
      constructor <;> repeat' first | constructor | intro b hb; contradiction
  }
  m.postprocess (List.map (fun kv => (kv.1,IntegerCarrier.release domain.valueDomain.carrierBounds kv.2)))

/-- Positive-scale thresholded Laplace on integer maps. Unsupported
    sensitivity bounds return no certificate, consistent with the
    other MultiDP measurement constructors. -/
def makeIntegerLaplaceThreshold [Domain K] [LinearOrder (Domain.Carrier K)]
    [LE A] [IntegerCarrier A] [ExactRatCast Q]
    (domain : MapDomain K (IntDomain A)) (metric : L01InfDistance (AbsoluteDistance Q))
    (num den : Nat) (hn : 0 < num) (hd : 0 < den) (threshold : Int) :
    VerifiedMeasurement (MapDomain K (IntDomain A))
      (L01InfDistance (AbsoluteDistance Q)) (List (Domain.Carrier K × A)) :=
  let noise := integerThresholdAt (laplaceAt num den hn hd) threshold
  let m : VerifiedMeasurement (MapDomain K (IntDomain A))
      (L01InfDistance (AbsoluteDistance Q)) (List (Domain.Carrier K × Int)) := {
    inputDomain := domain
    inputMetric := metric
    inputCompatible := show 0 < (1 : Nat) from by decide
    eval := thresholdMap (noise ∘ IntegerCarrier.embed)
    map d :=
      match ExactRatCast.toRat? d.2.1,ExactRatCast.toRat? d.2.2 with
      | some l1,some linf =>
        if (min ⌊l1⌋₊ ⌊linf⌋₊) ≤ threshold.natAbs then
          .symmetric { approxDP := some ⟨Numerics.roundUp ((den : Rat)*(⌊l1⌋₊ : Nat)/num),
            discreteLaplaceThresholdSlack num den threshold.natAbs d.1 ⌊l1⌋₊ (min ⌊l1⌋₊ ⌊linf⌋₊)⟩ }
        else .symmetric {}
      | _,_ => .symmetric {}
    normalized x _ := thresholdMap_normalized _ (fun _ =>
      integerThresholdAt_normalized _ (laplaceAt_normalized num den hn hd) _ _) x
    private' x y d hx hy h := by
      have hclose : integerMapClose 1 x y d := by
        have hc : (letI : DecidableEq (Domain.Carrier K) := Classical.decEq _;
            integerMapClose 1 x y d) := h
        have he : Classical.decEq (Domain.Carrier K) = (inferInstance : DecidableEq (Domain.Carrier K)) :=
          Subsingleton.elim _ _
        rwa [he] at hc
      split
      next l1 linf h1 hi =>
        split
        next ht =>
          have hb := integerMapClose_aligned x y d l1 linf h1 hi hclose
          exact thresholdMapLaplace_bound num den hn hd threshold x y hx.1 hy.1
            d.1 ⌊l1⌋₊ (min ⌊l1⌋₊ ⌊linf⌋₊) ht hb.1 hb.2.1 hb.2.2
        next _ =>
          constructor <;> repeat' first | constructor | intro b hb; contradiction
      constructor <;> repeat' first | constructor | intro b hb; contradiction
  }
  m.postprocess (List.map (fun kv => (kv.1,IntegerCarrier.release domain.valueDomain.carrierBounds kv.2)))

/-- Any subunit integer sensitivity radius forces identical coordinates. -/
def integerThresholdMapZero [ExactRatCast Q] (d : Nat × Q × Q) : Bool :=
  d.1 == 0 || decide ((ExactRatCast.toRat? d.2.1).getD 1 < 1) ||
    decide ((ExactRatCast.toRat? d.2.2).getD 1 < 1)

theorem integerThresholdMapZero_sound [LinearOrder K] [IntegerCarrier A] [ExactRatCast Q]
    (power : Nat) (hpower : 0 < power) (xs ys : List (K × A)) (d : Nat × Q × Q)
    (hz : integerThresholdMapZero d = true) (h : integerMapClose power xs ys d) :
    ∀ k ∈ mapKeys xs ys, integerMapValue xs k = integerMapValue ys k := by
  classical
  let S := mapKeys xs ys
  let cost (k : K) : Rat := |mapValue (fun x : A => (IntegerCarrier.embed x : Rat)) xs k -
    mapValue (fun x : A => (IntegerCarrier.embed x : Rat)) ys k|
  change partitionClose power S (fun k => some (cost k)) d at h
  simp only [integerThresholdMapZero,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hz
  intro k hk
  have hcast : ((integerMapValue xs k-integerMapValue ys k).natAbs : Rat) = cost k := by
    unfold cost
    rw [← integerMapValue_cast xs k,← integerMapValue_cast ys k,← Int.cast_sub]
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  have hsmall : cost k < 1 := by
    rcases hz with (hz | hz) | hz
    · have hcost : cost k = 0 := by
        by_contra hn
        have hm : k ∈ S.filter (fun j => some (cost j) ≠ some 0) :=
          Finset.mem_filter.mpr ⟨hk,by simpa using hn⟩
        have hp := Finset.card_pos.mpr ⟨k,hm⟩
        have h0 : (S.filter (fun j => some (cost j) ≠ some 0)).card ≤ 0 := by
          simpa only [hz] using h.1
        exact (not_lt_of_ge h0) hp
      rw [hcost]
      norm_num
    · cases hq : ExactRatCast.toRat? d.2.1 with
      | none => simp [hq] at hz
      | some q =>
        have hq' : q < 1 := by simpa [hq] using hz
        have hp := h.2.1
        rw [partitionRadius,hq] at hp
        have hsum : ∑ j ∈ S, cost j ^ power ≤ q ^ power := by
          simpa only [Option.getD_some] using hp.2.2
        have hkpow := (Finset.single_le_sum
          (f := fun j => cost j ^ power) (fun j _ => pow_nonneg (abs_nonneg _) _) hk).trans hsum
        have hqpow : q ^ power < 1 := by
          obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpower)
          rw [hn,pow_succ]
          calc
            q ^ n * q ≤ 1 * q := mul_le_mul_of_nonneg_right
              (pow_le_one₀ hp.1 hq'.le) hp.1
            _ < 1 := by simpa using hq'
        by_contra hn
        have hge : (1 : Rat) ≤ cost k := le_of_not_gt hn
        have hgepow : (1 : Rat) ≤ cost k ^ power := by
          simpa using pow_le_pow_left₀ (by norm_num : (0 : Rat) ≤ 1) hge power
        exact (not_lt_of_ge (hgepow.trans hkpow)) hqpow
    · cases hq : ExactRatCast.toRat? d.2.2 with
      | none => simp [hq] at hz
      | some q =>
        have hq' : q < 1 := by simpa [hq] using hz
        have hp := h.2.2
        rw [partitionRadius,hq] at hp
        obtain ⟨v,hv,hvle⟩ := hp.2 k hk
        exact lt_of_le_of_lt ((Option.some.inj hv).le.trans hvle) hq'
  rw [← hcast] at hsmall
  have he : (integerMapValue xs k-integerMapValue ys k).natAbs = 0 := by
    by_contra hn
    have hn' : 1 ≤ (integerMapValue xs k-integerMapValue ys k).natAbs := by omega
    have hn'' : (1 : Rat) ≤ ((integerMapValue xs k-integerMapValue ys k).natAbs : Rat) := by
      exact_mod_cast hn'
    exact (not_lt_of_ge hn'') hsmall
  omega

/-- Identical zero-padded values induce identical sparse releases, even
    when the explicit key sets or their iteration order differ. -/
theorem thresholdMap_law_eq_of_values [LinearOrder K]
    (embed : A → C) (missing : C)
    (xs ys : List (K × A))
    (hx : xs.Pairwise (fun a b => a.1 ≠ b.1))
    (hy : ys.Pairwise (fun a b => a.1 ≠ b.1))
    (he : ∀ k ∈ mapKeys xs ys, alignedMapValue embed missing xs k = alignedMapValue embed missing ys k)
    (noise : C → Sampler (Option B)) (hz : ∀ c, (noise missing).run c = some (none,c)) :
    (thresholdMap (noise ∘ embed) xs).law =
      (thresholdMap (noise ∘ embed) ys).law := by
  let S := mapKeys xs ys
  have hleft : ∀ k ∈ xs.map Prod.fst, k ∈ S := by
    intro k hk
    simp [S,mapKeys,hk]
  have hright : ∀ k ∈ ys.map Prod.fst, k ∈ S := by
    intro k hk
    simp [S,mapKeys,hk]
  have ha : alignedEntries S embed missing xs =
      alignedEntries S embed missing ys := by
    unfold alignedEntries
    apply List.map_congr_left
    intro k hk
    exact congrArg (fun z : C => (k,z)) (he k ((by simpa using hk)))
  rw [← alignedEntries_law S embed missing xs hx hleft noise hz,
    ← alignedEntries_law S embed missing ys hy hright noise hz,ha]

/-- Zero scale retains only the deterministic thresholded values. -/
def makeZeroIntegerThreshold [Domain K] [LinearOrder (Domain.Carrier K)]
    [LE A] [IntegerCarrier A] [ExactRatCast Q]
    {power : Nat} (hpower : 0 < power)
    (domain : MapDomain K (IntDomain A)) (metric : L0PInfDistance power (AbsoluteDistance Q))
    (threshold : Int) :
    VerifiedMeasurement (MapDomain K (IntDomain A))
      (L0PInfDistance power (AbsoluteDistance Q)) (List (Domain.Carrier K × A)) :=
  let noise := integerThresholdAt Sampler.pure threshold
  let m : VerifiedMeasurement (MapDomain K (IntDomain A))
      (L0PInfDistance power (AbsoluteDistance Q)) (List (Domain.Carrier K × Int)) := {
    inputDomain := domain
    inputMetric := metric
    inputCompatible := hpower
    eval := thresholdMap (noise ∘ IntegerCarrier.embed)
    map d := if integerThresholdMapZero d then
        PrivacyGuarantee.pureDP (Model.posZero FloatFormat.binary64)
      else .symmetric {}
    normalized x _ := thresholdMap_normalized _ (fun _ =>
      integerThresholdAt_normalized _ Sampler.pure_normalized _ _) x
    private' x y d hx hy h := by
      have hclose : integerMapClose power x y d := by
        have hc : (letI : DecidableEq (Domain.Carrier K) := Classical.decEq _;
            integerMapClose power x y d) := h
        have he : Classical.decEq (Domain.Carrier K) = (inferInstance : DecidableEq (Domain.Carrier K)) :=
          Subsingleton.elim _ _
        rwa [he] at hc
      split
      next hz =>
        have he := thresholdMap_law_eq_of_values IntegerCarrier.embed 0 x y hx.1 hy.1
          (integerThresholdMapZero_sound power hpower x y d hz hclose) noise (by
            intro c
            simp [noise,integerThresholdAt,Sampler.run_pure])
        rw [he]
        exact PrivacyGuarantee.pureDP_sound _ _ _
          (MaxDivergence.reflexive _) (MaxDivergence.reflexive _)
      next =>
        constructor <;> repeat' first | constructor | intro b hb; contradiction
  }
  m.postprocess (List.map (fun kv => (kv.1,IntegerCarrier.release domain.valueDomain.carrierBounds kv.2)))

def makeIntegerLaplaceThresholdFloat [Domain K] [LinearOrder (Domain.Carrier K)]
    [LE A] [IntegerCarrier A] [ExactRatCast Q]
    (domain : MapDomain K (IntDomain A)) (metric : L01InfDistance (AbsoluteDistance Q))
    (scale : Float) (threshold : Int) :
    Option (VerifiedMeasurement (MapDomain K (IntDomain A))
      (L01InfDistance (AbsoluteDistance Q)) (List (Domain.Carrier K × A))) :=
  match decodeFloat scale with
  | none => none
  | some s =>
    integerNoiseAtScale s (fun _ => makeZeroIntegerThreshold (by decide) domain metric threshold)
      (fun num den hn hd => makeIntegerLaplaceThreshold domain metric num den hn hd threshold)

def makeIntegerGaussianThresholdFloat [Domain K] [LinearOrder (Domain.Carrier K)]
    [LE A] [IntegerCarrier A] [ExactRatCast Q]
    (domain : MapDomain K (IntDomain A)) (metric : L02InfDistance (AbsoluteDistance Q))
    (scale : Float) (threshold : Int) :
    Option (VerifiedMeasurement (MapDomain K (IntDomain A))
      (L02InfDistance (AbsoluteDistance Q)) (List (Domain.Carrier K × A))) :=
  match decodeFloat scale with
  | none => none
  | some s =>
    integerNoiseAtScale s (fun _ => makeZeroIntegerThreshold (by decide) domain metric threshold)
      (fun num den hn hd => makeIntegerGaussianThreshold domain metric num den hn hd threshold)

/-- Independent exclusive-key releases have a common suppression outcome.
    On that outcome, the complete release reduces to its shared-key law. -/
theorem Law.suppressed_product_lower (p : Law A) (r : Law B)
    (join : A × B → C) (shared : A → C) (empty : B)
    (h : ∀ a, join (a,empty) = shared a) (z : C) :
    r empty * p.push shared z ≤ (p.product r).push join z := by
  classical
  unfold Law.push
  rw [← ENNReal.tsum_mul_left, tsum_prod']
  apply tsum_le_tsum
  intro a
  by_cases ha : shared a = z
  · simp only [ha, ite_true]
    simpa [Law.product, h a, ha, mul_comm] using
      (le_tsum (fun b : B => if join (a,b) = z then p a * r b else 0) empty)
  · simp [ha]

/-- Thresholding reduces privacy to the law on the shared nonzero support,
    plus the chance of retaining any exclusive key on either input.
    No independence between the two hypothetical neighboring executions is
    needed; only independence of shared and exclusive draws within each. -/
theorem threshold_mixture (d : Rat) (p q : Law A) (r : Law B) (s : Law C)
    (joinL : A × B → D) (joinR : A × C → D) (shared : A → D)
    (emptyL : B) (emptyR : C)
    (hl : ∀ a, joinL (a,emptyL) = shared a)
    (hr : ∀ a, joinR (a,emptyR) = shared a)
    (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hpr : r.IsProbability) (hps : s.IsProbability)
    (hsl : 1-slack d ≤ r emptyL) (hsr : 1-slack d ≤ s emptyR)
    (H : Law D → Law D → Prop)
    (hcore : H (p.push shared) (q.push shared)) :
    WithMixture d ((p.product r).push joinL) ((q.product s).push joinR) H := by
  apply WithMixture.of_dominated d _ _ (p.push shared) (q.push shared) H hd hd1
    ((p.product r).push_probability (p.product_probability r hp hpr) joinL)
    ((q.product s).push_probability (q.product_probability s hq hps) joinR)
    (p.push_probability hp shared) (q.push_probability hq shared) _ _ hcore
  · intro z
    exact (mul_le_mul' hsl le_rfl).trans
      (Law.suppressed_product_lower p r joinL shared emptyL hl z)
  · intro z
    exact (mul_le_mul' hsr le_rfl).trans
      (Law.suppressed_product_lower q s joinR shared emptyR hr z)

end OpenDP
