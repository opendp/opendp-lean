module

public import OpenDP.Transformations.MomentPersonCalendar
public import Std.Data.TreeMap.Lemmas

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- Positive horizons, in addition to the mandatory current slot. -/
structure MomentWindow where
  lags : List Nat
  nodup : lags.Nodup
  positive : ∀ h ∈ lags, 0 < h

/-- An occupied key stores one row or a duplicate marker, never a dense
    calendar or the additional rows from a duplicated slot. -/
abbrev MomentSlotIndex (A : Type) := Std.TreeMap Nat (Option A)

def momentSlotIndex {A : Type} (xs : List (Nat × A)) : MomentSlotIndex A :=
  xs.foldr (fun (t,row) m => m.insert t (if (m[t]?).isNone then some row else none)) ∅

theorem momentSlotIndex_lookup {A : Type} (xs : List (Nat × A)) (t : Nat) :
    (momentSlotIndex xs)[t]? = match xs.filter (fun r => r.1 == t) with
      | [] => none
      | [r] => some (some r.2)
      | _ => some none := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    rcases r with ⟨k,row⟩
    simp only [momentSlotIndex,List.foldr_cons] at ih ⊢
    rw [Std.TreeMap.getElem?_insert]
    by_cases he : k = t
    · subst k
      rw [ite_eq_left (compare_eq_iff_eq.mpr rfl),ih]
      simp only [List.filter_cons,beq_self_eq_true,ite_true]
      cases xs.filter (fun r => r.1 == t) with
      | nil => rfl
      | cons r rs => cases rs <;> rfl
    · have hc : compare k t ≠ .eq := by simpa [compare_eq_iff_eq] using he
      rw [ite_eq_right hc,ih]
      simp [he]

def momentSlotLookup {A : Type} (m : MomentSlotIndex A) (t : Nat) : Option A := (m[t]?).join

theorem momentSlotIndex_map_get {A B : Type} (f : A → B) (xs : List (Nat × A)) (t : Nat) :
    (momentSlotIndex (xs.map (fun (k,v) => (k,f v))))[t]? =
      ((momentSlotIndex xs)[t]?).map (Option.map f) := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    rcases r with ⟨k,v⟩
    simp only [List.map_cons,momentSlotIndex,List.foldr_cons] at ih ⊢
    rw [Std.TreeMap.getElem?_insert,Std.TreeMap.getElem?_insert]
    by_cases he : k = t
    · subst k
      rw [ite_eq_left (compare_eq_iff_eq.mpr rfl),ite_eq_left (compare_eq_iff_eq.mpr rfl),ih]
      simp only [Option.isNone_map,Option.map_some]
      split <;> rfl
    · have hc : compare k t ≠ .eq := by simpa [compare_eq_iff_eq] using he
      rw [ite_eq_right hc,ite_eq_right hc,ih]

theorem momentSlotLookup_map {A B : Type} (f : A → B) (xs : List (Nat × A)) (t : Nat) :
    momentSlotLookup (momentSlotIndex (xs.map (fun (k,v) => (k,f v)))) t =
      (momentSlotLookup (momentSlotIndex xs) t).map f := by
  rw [momentSlotLookup,momentSlotIndex_map_get,momentSlotLookup]
  cases (momentSlotIndex xs)[t]? <;> rfl

theorem momentSlotLookup_eq (xs : List (Nat × Array FloatArray)) (t : Nat) :
    momentSlotLookup (momentSlotIndex xs) t = momentCalendarSelect xs t := by
  rw [momentSlotLookup,momentSlotIndex_lookup,momentCalendarSelect]
  cases xs.filter (fun r => r.1 == t) with
  | nil => rfl
  | cons r rs => cases rs <;> rfl

theorem momentCalendarSelect_present (xs : List (Nat × Array FloatArray)) (t : Nat)
    (h : (momentCalendarSelect xs t).isSome = true) : t ∈ xs.map Prod.fst := by
  unfold momentCalendarSelect at h
  cases hf : xs.filter (fun r => r.1 == t) with
  | nil => simp [hf] at h
  | cons r rs =>
    have hr : r ∈ xs.filter (fun r => r.1 == t) := by simp [hf]
    obtain ⟨hm,he⟩ := List.mem_filter.mp hr
    exact List.mem_map.mpr ⟨r,hm,beq_iff_eq.mp he⟩

def MomentWindow.accepts {A : Type} (w : MomentWindow) (slots : Nat) (m : MomentSlotIndex A) (t : Nat) : Bool :=
  t < slots && (momentSlotLookup m t).isSome &&
    w.lags.all (fun h => h ≤ t && (momentSlotLookup m (t-h)).isSome)

def MomentWindow.targets {A : Type} (w : MomentWindow) (slots : Nat) (m : MomentSlotIndex A) : List Nat :=
  m.keys.filter (w.accepts slots m)

theorem MomentWindow.targets_map {A B : Type} (w : MomentWindow) (slots : Nat)
    (f : A → B) (xs : List (Nat × A)) :
    w.targets slots (momentSlotIndex (xs.map (fun (k,v) => (k,f v)))) =
      w.targets slots (momentSlotIndex xs) := by
  have he : Std.TreeMap.Equiv (momentSlotIndex (xs.map (fun (k,v) => (k,f v))))
      ((momentSlotIndex xs).map (fun _ => Option.map f)) :=
    Std.TreeMap.Equiv.of_forall_constGet?_eq (fun t => by
      rw [Std.TreeMap.getElem?_map, momentSlotIndex_map_get])
  unfold targets
  rw [he.keys_eq,Std.TreeMap.keys_map]
  congr 1
  funext t
  simp [accepts,momentSlotLookup_map]

theorem MomentWindow.mem_targets (w : MomentWindow) (slots : Nat)
    (xs : List (Nat × Array FloatArray)) (t : Nat) :
    t ∈ w.targets slots (momentSlotIndex xs) ↔
      t < slots ∧ (momentCalendarSelect xs t).isSome = true ∧
        ∀ h ∈ w.lags, h ≤ t ∧ (momentCalendarSelect xs (t-h)).isSome = true := by
  rw [MomentWindow.targets,List.mem_filter]
  simp only [MomentWindow.accepts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,momentSlotLookup_eq]
  constructor
  · rintro ⟨_,⟨ht,hs⟩,hl⟩
    exact ⟨ht,hs,hl⟩
  · rintro ⟨ht,hs,hl⟩
    have hget : (momentSlotIndex xs)[t]?.isSome := by
      cases h : (momentSlotIndex xs)[t]? with
      | none => simp [← momentSlotLookup_eq, momentSlotLookup,h] at hs
      | some x => rfl
    have hk := Std.TreeMap.mem_keys.mpr (Std.TreeMap.mem_iff_isSome_getElem?.mpr hget)
    exact ⟨hk,⟨ht,hs⟩,hl⟩

def MomentWindow.start (w : MomentWindow) : Nat := w.lags.foldr max 0

theorem MomentWindow.start_le (w : MomentWindow) (t : Nat)
    (h : ∀ k ∈ w.lags, k ≤ t) : w.start ≤ t := by
  suffices aux : ∀ (ks : List Nat), (∀ k ∈ ks, k ≤ t) → ks.foldr max 0 ≤ t by
    exact aux w.lags h
  intro ks hk
  induction ks with
  | nil => simp
  | cons k ks ih =>
    exact max_le (hk k (by simp)) (ih (fun j hj => hk j (by simp [hj])))

def MomentWindow.cap (w : MomentWindow) (slots rows : Nat) : Nat :=
  min (slots-w.start) (rows-w.lags.length)

theorem MomentWindow.targets_le (w : MomentWindow) (slots rows : Nat)
    (xs : List (Nat × Array FloatArray)) (hx : xs.length ≤ rows) :
    (w.targets slots (momentSlotIndex xs)).length ≤ w.cap slots rows := by
  let ts := w.targets slots (momentSlotIndex xs)
  change ts.length ≤ _
  have hn : ts.Nodup := (momentSlotIndex xs).nodup_keys.filter _
  have ht (t : Nat) (hm : t ∈ ts) := (w.mem_targets slots xs t).mp hm
  apply le_min
  · have hsub : ts ⊆ List.range' w.start (slots-w.start) := by
      intro t hm
      have hh := ht t hm
      have hl := w.start_le t (fun k hk => (hh.2.2 k hk).1)
      have hu := hh.1
      simp only [List.mem_range'_1]
      omega
    simpa using hn.length_le_of_subset hsub
  · by_cases he : ts = []
    · simp [he]
    have hne : ts ≠ [] := he
    let t := ts.min hne
    have hmem : t ∈ ts := List.min_mem hne
    have hmin (j : Nat) (hj : j ∈ ts) : t ≤ j := List.min_le_of_mem hj
    let early := w.lags.map (t - ·)
    have hlag (k : Nat) (hk : k ∈ w.lags) := (ht t hmem).2.2 k hk
    have hnd : early.Nodup := w.nodup.map_on fun a ha b hb hab => by
      have ha' := (hlag a ha).1
      have hb' := (hlag b hb).1
      omega
    have hdis : ∀ j ∈ ts, ∀ q ∈ early, j ≠ q := by
      intro j hj q hearly heq
      subst q
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hearly
      have hp := w.positive k hk
      have hl := hmin (t-k) hj
      have ht' := (hlag k hk).1
      omega
    have hsub : ts ++ early ⊆ xs.map Prod.fst := by
      intro j hj
      rcases List.mem_append.mp hj with hj | hj
      · exact momentCalendarSelect_present xs j (ht j hj).2.1
      · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
        exact momentCalendarSelect_present xs (t-k) (hlag k hk).2
    have hlen := (List.nodup_append.mpr ⟨hn,hnd,hdis⟩).length_le_of_subset hsub
    simp only [List.length_append,List.length_map,early] at hlen
    omega

/-- A referenced source field keeps its original vector geometry. Its
    selected components are handled by the ordinary linear term compiler. -/
structure MomentWindowField (d : MomentFieldDomain) (w : MomentWindow) where
  field : Fin d.fields.size
  offset : Nat
  supported : offset = 0 ∨ offset ∈ w.lags

def MomentWindow.fields {d : MomentFieldDomain} {w : MomentWindow}
    (refs : Array (MomentWindowField d w)) : MomentFieldDomain :=
  ⟨refs.map (fun r => d.fields[r.field])⟩

def MomentWindow.align {d : MomentFieldDomain} (w : MomentWindow) (slots : Nat)
    (refs : Array (MomentWindowField d w)) (xs : List (Nat × Array FloatArray)) :
    List (List Nat × Array FloatArray) :=
  let m := momentSlotIndex xs
  (w.targets slots m).map fun t => ([],refs.map fun r =>
    momentField ((momentSlotLookup m (t-r.offset)).getD #[]) r.field)

theorem MomentWindow.align_valid (d : MomentCalendarDomain) (w : MomentWindow) (rows : Nat)
    (refs : Array (MomentWindowField d.row w)) (xs : List (Nat × Array FloatArray))
    (hx : Domain.member d xs) (hn : xs.length ≤ rows) :
    Domain.member (momentDatasetDomain (⟨w.fields refs,none⟩ : MomentKeyedRowDomain (List Nat))
      (w.cap d.slots rows) false) (w.align d.slots refs xs) := by
  unfold momentDatasetDomain
  refine ⟨⟨trivial,?_⟩,?_⟩
  · intro row hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    have ht := (w.mem_targets d.slots xs t).mp ht
    refine ⟨⟨by simp [MomentWindow.fields],?_⟩,by simp⟩
    intro i
    have hi : i.val < refs.size := by simpa [MomentWindow.fields] using i.isLt
    let r := refs[i.val]'hi
    have hs : (momentCalendarSelect xs (t-r.offset)).isSome = true := by
      rcases r.supported with h | h
      · simpa [h] using ht.2.1
      · exact (ht.2.2 r.offset h).2
    cases hsel : momentCalendarSelect xs (t-r.offset) with
    | none => simp [hsel] at hs
    | some val =>
      have hv := (momentCalendarSelect_member d xs hx _ val hsel).2 r.field
      simpa [MomentWindow.fields,momentField,Array.getElem?_map,hi,r,momentSlotLookup_eq,hsel]
        using hv
  · simpa only [MomentWindow.align,List.length_map] using w.targets_le d.slots rows xs hn

/-- A complete window inherits grouping keys from its current observation.
    Lagged observations contribute fields, not group memberships. -/
def MomentWindow.alignGrouped {d : MomentFieldDomain} (w : MomentWindow) (slots : Nat)
    (refs : Array (MomentWindowField d w)) (xs : List (Nat × (List Nat × Array FloatArray))) :
    List (List Nat × Array FloatArray) :=
  let m := momentSlotIndex xs
  (w.targets slots m).map fun t =>
    let key := ((momentSlotLookup m t).map Prod.fst).getD []
    (key,refs.map fun r =>
      momentField (((momentSlotLookup m (t-r.offset)).map Prod.snd).getD #[]) r.field)

theorem MomentWindow.alignGrouped_erase {d : MomentFieldDomain} (w : MomentWindow) (slots : Nat)
    (refs : Array (MomentWindowField d w)) (xs : List (Nat × (List Nat × Array FloatArray))) :
    (w.alignGrouped slots refs xs).map (fun r => ([],r.2)) =
      w.align slots refs (xs.map fun (t,r) => (t,r.2)) := by
  simp [alignGrouped,align,List.map_map,targets_map,momentSlotLookup_map,Function.comp_def]

/-- Pull back a grouped reduction on complete windows to whole-person
    adjacency. Every derived row remains in its original protected unit. -/
def MomentPersonCalendar.groupedWindowMap {d : MomentGroupedDomain (List Nat)}
    (p : MomentPersonCalendar d) (w : MomentWindow)
    (refs : Array (MomentWindowField p.domain.row w)) (fixed : Bool) :=
  let b := d.vector.elementDomain.maxRows
  makeMomentUnitMap d.vector.elementDomain
    (momentDatasetDomain (⟨w.fields refs,none⟩ : MomentKeyedRowDomain (List Nat))
      (w.cap p.slots b) false) d.maxRows fixed
    (fun (xs : List (List Nat × Array FloatArray)) =>
      w.alignGrouped p.slots refs (xs.map fun r => (r.1[p.time]?.getD p.slots,r)))
    (fun xs hx => by
      let keyed := xs.map fun r => (r.1[p.time]?.getD p.slots,r)
      have hv := MomentWindow.align_valid p.domain w b refs (p.project xs) (p.valid xs hx)
        (by simpa [MomentPersonCalendar.project,b] using hx.2)
      have hp : keyed.map (fun (t,r) => (t,r.2)) = p.project xs := by
        unfold keyed MomentPersonCalendar.project
        rw [List.map_map]
        rfl
      have he := w.alignGrouped_erase p.slots refs keyed
      have he' : (w.alignGrouped p.slots refs keyed).map (fun r => ([],r.2)) =
          w.align p.slots refs (p.project xs) := he.trans (congrArg (w.align p.slots refs) hp)
      change Domain.member (momentDatasetDomain (⟨w.fields refs,none⟩ : MomentKeyedRowDomain (List Nat))
        (w.cap p.slots b) false) (w.align p.slots refs (p.project xs)) at hv
      rw [← he'] at hv
      change Domain.member (momentDatasetDomain (⟨w.fields refs,none⟩ : MomentKeyedRowDomain (List Nat))
        (w.cap p.slots b) false) (w.alignGrouped p.slots refs keyed)
      refine ⟨⟨trivial,?_⟩,?_⟩
      · intro row hr
        have hm := hv.1.2 _ (List.mem_map_of_mem hr)
        exact ⟨hm.1,fun _ h => by cases h⟩
      · simpa only [List.length_map] using hv.2)

end OpenDP
