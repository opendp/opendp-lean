module

public import OpenDP.Metrics
public import OpenDP.Measurements.Independent
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Floor.Defs

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

open Compact (Sampler)
open FloatLib.Floats.Formats.BinaryInterchange

/-- Thresholding of a release is ordinary postprocessing. -/
def thresholdOutput (keep : A → Bool) (z : A) : Option A :=
  if keep z then some z else none

/-- Absent keys and explicit zero entries must have identical releases. -/
def thresholdCoordinate [Zero A] [DecidableEq A] (noise : A → Sampler B)
    (keep : B → Bool) (x : A) : Sampler (Option B) :=
  if x = 0 then Sampler.pure none
  else Sampler.map (thresholdOutput keep) (noise x)

theorem thresholdCoordinate_normalized [Zero A] [DecidableEq A] (noise : A → Sampler B)
    (hn : ∀ x, (noise x).Normalized) (keep : B → Bool) (x : A) :
    (thresholdCoordinate noise keep x).Normalized := by
  unfold thresholdCoordinate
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

/-- Attach public indices to retained coordinates. This is a single
    common postprocessing function for both aligned releases. -/
def thresholdAttach (keys : List K) (zs : List (Option B)) : List (K × B) :=
  (keys.zip zs).filterMap (fun (k,z) => z.map (fun v => (k,v)))

/-- Sample in input order, then attach the keys of retained coordinates. -/
def thresholdEntries (noise : A → Sampler (Option B)) (xs : List (K × A)) :
    Sampler (List (K × B)) :=
  Sampler.map (thresholdAttach (xs.map Prod.fst)) (vectorNoise (noise ∘ Prod.snd) xs)

theorem thresholdEntries_normalized (noise : A → Sampler (Option B))
    (hn : ∀ x, (noise x).Normalized) (xs : List (K × A)) :
    (thresholdEntries noise xs).Normalized :=
  Sampler.map_normalized _ _ (vectorNoise_normalized (noise ∘ Prod.snd) (fun kv => hn kv.2) xs)

private theorem thresholdEntries_run_cons (noise : A → Sampler (Option B))
    (x : K × A) (xs : List (K × A)) (c : Compact.Cursor) :
    (thresholdEntries noise (x::xs)).run c =
      ((noise x.2).run c >>= fun (v,d) =>
        ((thresholdEntries noise xs).run d).map (fun (ys,e) =>
          ((match v with | none => ys | some z => (x.1,z)::ys),e))) := by
  simp only [thresholdEntries,vectorNoise,Sampler.map,Sampler.run_bind,
    Sampler.traverse_run_cons,Sampler.pair,Sampler.run_pure,Function.comp_apply,List.map_cons]
  cases h : (noise x.2).run c with
  | none => rfl
  | some w =>
    obtain ⟨z,d⟩ := w
    cases ht : (Sampler.traverse (noise ∘ Prod.snd) xs).run d with
    | none => simp [ht]
    | some w =>
      obtain ⟨zs,e⟩ := w
      cases z <;> simp [ht,thresholdAttach]

/-- Candidate traversal: only retained entries enter the accumulator. -/
def thresholdEntriesFoldAcc (noise : A → Sampler (Option B))
    (acc : List (K × B)) (xs : List (K × A)) : Sampler (List (K × B)) :=
  Sampler.map List.reverse (Sampler.foldl (fun acc kv =>
    Sampler.map (fun z => match z with
      | none => acc
      | some v => (kv.1,v)::acc) (noise kv.2)) acc xs)

private theorem thresholdEntriesFoldAcc_run (noise : A → Sampler (Option B))
    (acc : List (K × B)) (xs : List (K × A)) (c : Compact.Cursor) :
    (thresholdEntriesFoldAcc noise acc xs).run c =
      ((thresholdEntries noise xs).run c).map (fun (ys,d) => (acc.reverse ++ ys,d)) := by
  induction xs generalizing acc c with
  | nil =>
    simp [thresholdEntriesFoldAcc,thresholdEntries,thresholdAttach,vectorNoise,
      Sampler.map,Sampler.run_bind,Sampler.foldl_run,Sampler.traverse_run_nil,Sampler.run_pure]; rfl
  | cons x xs ih =>
    have he : (thresholdEntriesFoldAcc noise acc (x::xs)).run c =
        ((noise x.2).run c >>= fun (v,d) =>
          (thresholdEntriesFoldAcc noise (match v with
            | none => acc | some z => (x.1,z)::acc) xs).run d) := by
      simp only [thresholdEntriesFoldAcc,Sampler.map,Sampler.run_bind,
        Sampler.foldl_run_cons,Sampler.run_pure]
      cases (noise x.2).run c with
      | none => rfl
      | some z => cases z; rfl
    rw [he,thresholdEntries_run_cons]
    cases h : (noise x.2).run c with
    | none => rfl
    | some w =>
      obtain ⟨v,d⟩ := w
      change (thresholdEntriesFoldAcc noise _ xs).run d = _
      rw [ih]
      cases ht : (thresholdEntries noise xs).run d with
      | none => simp [ht]
      | some w =>
        obtain ⟨ys,e⟩ := w
        cases v <;> simp [ht,List.reverse_cons,List.append_assoc]

def thresholdEntriesFold (noise : A → Sampler (Option B)) (xs : List (K × A)) :
    Sampler (List (K × B)) := thresholdEntriesFoldAcc noise [] xs

/-- The candidate preserves the output and remaining entropy exactly. -/
theorem thresholdEntriesFold_run (noise : A → Sampler (Option B))
    (xs : List (K × A)) (c : Compact.Cursor) :
    (thresholdEntriesFold noise xs).run c = (thresholdEntries noise xs).run c := by
  unfold thresholdEntriesFold
  rw [thresholdEntriesFoldAcc_run]
  cases (thresholdEntries noise xs).run c with
  | none => rfl
  | some w => cases w; rfl

theorem thresholdEntries_attach_run (noise : A → Sampler (Option B))
    (keys : List K) (value : K → A) (c : Compact.Cursor) :
    (thresholdEntries noise (keys.map (fun k => (k,value k)))).run c =
      (Sampler.map (thresholdAttach keys) (vectorNoise (noise ∘ value) keys)).run c := by
  simp only [thresholdEntries,vectorNoise,Sampler.map,Sampler.run_bind,
    Sampler.traverse_map_run,List.map_map,Function.comp_def,List.map_id']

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

/-- Embedding values does not change the order or number of draws. -/
theorem thresholdEntries_map_run (noise : B → Sampler (Option C))
    (embed : A → B) (xs : List (K × A)) (c : Compact.Cursor) :
    (thresholdEntries noise (xs.map (fun kv => (kv.1,embed kv.2)))).run c =
      (thresholdEntries (noise ∘ embed) xs).run c := by
  simp only [thresholdEntries,vectorNoise,Sampler.map,Sampler.run_bind,
    Sampler.traverse_map_run,List.map_map,Function.comp_def]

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

/-- The good component of a thresholded release spends the ordinary
    additive-noise privacy cost. Only the bad mass is threshold-specific. -/
abbrev thresholdCore (gaussian : Bool) (cost : Rat) (p q : Law A) : Prop :=
  if gaussian then ZCDP.Holds cost p q
  else ∀ event, p.mass event ≤ ENNReal.ofReal (Real.exp (cost : ℝ))*q.mass event

def thresholdGuarantee (gaussian : Bool) (cost delta : Rat) : PrivacyGuarantee :=
  .symmetric (if gaussian then { zcdp := some ⟨cost,delta⟩ }
    else { approxDP := some ⟨Numerics.roundUp cost,delta⟩ })

theorem thresholdMixture_sound (gaussian : Bool) (cost delta : Rat) (hc : 0 ≤ cost)
    (p q : Law A) (hp : p.IsProbability)
    (hm : WithMixture delta p q (thresholdCore gaussian cost)) :
    (thresholdGuarantee gaussian cost delta).forward.Holds p q := by
  cases gaussian
  · exact thresholdMixtureLaplace_sound cost delta hc p q hp hm
  · refine ⟨?_,?_,?_,?_,?_⟩
    · intro b hb; contradiction
    · intro b hb; contradiction
    · intro b hb; contradiction
    · intro b hb
      have he : b = ⟨cost,delta⟩ := (Option.some.inj hb).symm
      subst b
      exact ⟨hc,hm⟩
    · intro b hb; contradiction

/-- Construct the common sparse release. The carrier supplies its exact
    coordinate cost and sampler; calibration supplies the cost and bad
    mass of the aligned mixture. All interpretation of partition radii,
    zero-distance handling, alignment and postprocessing is shared. -/
def makeThresholdMap [Domain K] [Domain V] [LinearOrder (Domain.Carrier K)]
    [ExactRatCast Q] [DecidableEq C] [Zero C]
    {power : Nat} (hpower : power = 1 ∨ power = 2)
    [MetricSpace (MapDomain K V) (L0PInfDistance power (AbsoluteDistance Q))]
    (gaussian integral : Bool)
    (domain : MapDomain K V) (metric : L0PInfDistance power (AbsoluteDistance Q))
    (compatible : MetricSpace.compatible domain metric)
    (embed : Domain.Carrier V → C) (noise : C → Sampler (Option B))
    (hnorm : ∀ z, (noise z).Normalized)
    (hmissing : ∀ c : Compact.Cursor, (noise 0).run c = some (none,c))
    (cost : C → C → Option Rat)
    (hzero : ∀ x y, cost x y = some 0 ↔ x = y)
    (hnonneg : ∀ x y, 0 ≤ (cost x y).getD 0)
    (hcomm : ∀ x y, cost x y = cost y x)
    (hintegral : integral = true → ∀ x y, ∃ n : Nat, (cost x y).getD 0 = n)
    (hclose : ∀ x y d, MetricSpace.close domain metric x y d →
      partitionClose power (mapKeys x y)
        (fun k => cost (alignedMapValue embed 0 x k) (alignedMapValue embed 0 y k)) d)
    (calibrate : Nat → PartitionBounds → Option (Rat × Rat))
    (hcalibrate : ∀ (keys : List (Domain.Carrier K)) (left right : Domain.Carrier K → C)
      (n : Nat) (b : PartitionBounds) (e delta : Rat),
      0 ≤ b.powered → 0 ≤ b.cap → calibrate n b = some (e,delta) →
      (keys.filter (fun k => decide (left k ≠ right k))).length ≤ n →
      (keys.map (fun k => (cost (left k) (right k)).getD 0 ^ power)).sum ≤ b.powered →
      (∀ k ∈ keys, ∃ v, cost (left k) (right k) = some v ∧ v ≤ b.cap) →
      0 ≤ e ∧ WithMixture delta (vectorNoise (noise ∘ left) keys).law
        (vectorNoise (noise ∘ right) keys).law (thresholdCore gaussian e)) :
    VerifiedMeasurement (MapDomain K V) (L0PInfDistance power (AbsoluteDistance Q))
      (List (Domain.Carrier K × B)) where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := compatible
  eval := thresholdMap (noise ∘ embed)
  map d :=
    match partitionBounds power d with
    | none => .symmetric {}
    | some raw =>
      let b := raw.round integral
      if b.isZero then .pureDP (Model.posZero FloatFormat.binary64)
      else match calibrate d.1 b with
      | none => .symmetric {}
      | some (e,delta) => thresholdGuarantee gaussian e delta
  normalized x _ := thresholdMap_normalized _ (fun _ => hnorm _) x
  private' x y d hx hy h := by
    let S := mapKeys x y
    let keys := S.sort
    let left := alignedMapValue embed 0 x
    let right := alignedMapValue embed 0 y
    let c (k : Domain.Carrier K) := cost (left k) (right k)
    have hpart : partitionClose power S c d := hclose x y d h
    split
    next => constructor <;> repeat' first | constructor | intro b hb; contradiction
    next raw he =>
      let b := raw.round integral
      have hb : b.Holds power S c :=
        PartitionBounds.round_sound raw integral power S c
          (partitionBounds_sound power hpower S c d (fun _ _ => hnonneg _ _) hpart raw he)
          (fun hi k _ => hintegral hi (left k) (right k))
      change (if b.isZero then PrivacyGuarantee.pureDP (Model.posZero FloatFormat.binary64)
        else match calibrate d.1 b with
        | none => .symmetric {}
        | some (e,delta) => thresholdGuarantee gaussian e delta).Holds
        (thresholdMap (noise ∘ embed) x).law (thresholdMap (noise ∘ embed) y).law
      split
      next hz =>
        have hpow : 0 < power := by rcases hpower with rfl | rfl <;> decide
        have hEq (k : Domain.Carrier K) (hk : k ∈ S) : left k = right k :=
          (hzero _ _).mp (b.zero_sound power hpow S c hb hz (fun _ _ => hnonneg _ _) k hk)
        rw [thresholdMap_law_eq_of_values embed 0 x y hx.1 hy.1 hEq noise hmissing]
        exact PrivacyGuarantee.pureDP_sound _ _ _
          (MaxDivergence.reflexive _) (MaxDivergence.reflexive _)
      next _ =>
        cases hcal : calibrate d.1 b with
        | none =>
          simp only
          constructor <;> repeat' first | constructor | intro b hb; contradiction
        | some pair =>
          rcases pair with ⟨e,delta⟩
          simp only
          have hsum : (keys.map (fun k => (c k).getD 0 ^ power)).sum ≤ b.powered := by
            have h := List.sum_toFinset (fun k => (c k).getD 0 ^ power) (Finset.sort_nodup S (· ≤ ·))
            rw [Finset.sort_toFinset] at h
            rw [← h]
            exact hb.2.2.1
          have hfilter : (keys.filter (fun k => decide (left k ≠ right k))).toFinset =
              S.filter (fun k => c k ≠ some 0) := by
            ext k
            simp [keys,c,hzero]
          have hcount : (keys.filter (fun k => decide (left k ≠ right k))).length ≤ d.1 := by
            rw [← List.toFinset_card_of_nodup ((Finset.sort_nodup S (· ≤ ·)).filter _),hfilter]
            exact hpart.1
          have hcap : ∀ k ∈ keys, ∃ v, c k = some v ∧ v ≤ b.cap :=
            fun k hk => hb.2.2.2 k (by simpa [keys] using hk)
          have hswap (k : Domain.Carrier K) : cost (right k) (left k) = c k := hcomm _ _
          obtain ⟨hE,hm⟩ := hcalibrate keys left right d.1 b e delta hb.1 hb.2.1
            hcal hcount hsum hcap
          obtain ⟨_,hm'⟩ := hcalibrate keys right left d.1 b e delta hb.1 hb.2.1
            hcal (by simpa [ne_comm] using hcount) (by simpa only [hswap] using hsum)
            (fun k hk => by simpa only [hswap] using hcap k hk)
          exact thresholdMap_aligned_bound embed 0 noise hnorm hmissing x y hx.1 hy.1
            (thresholdGuarantee gaussian e delta)
            ⟨thresholdMixture_sound gaussian e delta hE _ _
              (vectorNoise_normalized _ (fun _ => hnorm _) _) hm,
             thresholdMixture_sound gaussian e delta hE _ _
              (vectorNoise_normalized _ (fun _ => hnorm _) _) hm'⟩

end OpenDP
