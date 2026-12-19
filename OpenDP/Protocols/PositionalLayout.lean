module

public import Mathlib.Data.List.Nodup

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- A public index table relates the live slots to a larger accounting
    list that can also contain internal one-shot occurrences. `decode`
    drops the internal occurrence and projects the live slot's state. -/
structure PositionalLayout (decode : T → Option S) (all : List T) (indices : List Nat)
    (live : List S) : Prop where
  size : indices.length = live.length
  distinct : indices.Nodup
  entry : ∀ (k j : Nat), indices[k]? = some j → ∃ v, all[j]? = some v ∧ decode v = live[k]?

namespace PositionalLayout

variable {decode : T → Option S} {all : List T} {indices : List Nat} {live : List S}

theorem nil (decode : T → Option S) : PositionalLayout decode [] [] [] :=
  ⟨rfl,List.nodup_nil,by simp⟩

theorem locate (h : PositionalLayout decode all indices live) {k : Nat} {s : S}
    (hs : live[k]? = some s) : ∃ j v, indices[k]? = some j ∧ all[j]? = some v ∧ decode v = some s := by
  cases hk : indices[k]? with
  | none =>
    have past := List.getElem?_eq_none_iff.mp hk
    rw [h.size] at past
    rw [List.getElem?_eq_none past] at hs
    contradiction
  | some j =>
    obtain ⟨v,hv,hd⟩ := h.entry k j hk
    exact ⟨j,v,rfl,hv,hd.trans hs⟩

theorem missing (h : PositionalLayout decode all indices live) {k : Nat} (hs : live[k]? = none) :
    indices[k]? = none := List.getElem?_eq_none (h.size.symm ▸ List.getElem?_eq_none_iff.mp hs)

theorem appendHidden (h : PositionalLayout decode all indices live) (v : T) :
    PositionalLayout decode (all ++ [v]) indices live := by
  refine ⟨h.size,h.distinct,?_⟩
  intro k j hk
  obtain ⟨a,ha,hd⟩ := h.entry k j hk
  have lt : j < all.length := List.getElem?_eq_some_iff.mp ha |>.choose
  exact ⟨a,by rwa [List.getElem?_append_left lt],hd⟩

theorem appendLive (h : PositionalLayout decode all indices live) {v : T} {s : S} (hs : decode v = some s) :
    PositionalLayout decode (all ++ [v]) (indices ++ [all.length]) (live ++ [s]) := by
  have fresh : all.length ∉ indices := by
    intro hm
    obtain ⟨k,hk,hit⟩ := List.getElem_of_mem hm
    have opt : indices[k]? = some all.length := by rw [List.getElem?_eq_getElem hk,hit]
    obtain ⟨a,ha,_⟩ := h.entry k all.length opt
    simp at ha
  refine ⟨by simp [h.size],List.nodup_append.mpr ⟨h.distinct,by simp,?_⟩,?_⟩
  · intro a ha b hb ne
    subst b
    exact fresh (List.mem_singleton.mp hb ▸ ha)
  · intro k j hk
    by_cases lt : k < indices.length
    · rw [List.getElem?_append_left lt] at hk
      obtain ⟨a,ha,hd⟩ := (h.appendHidden v).entry k j hk
      exact ⟨a,ha,hd.trans (List.getElem?_append_left (h.size ▸ lt)).symm⟩
    · have equal : k = indices.length := by
        have bound := List.getElem?_eq_some_iff.mp hk |>.choose
        simp only [List.length_append,List.length_singleton] at bound
        omega
      subst k
      simp at hk
      subst j
      refine ⟨v,by simp,?_⟩
      rw [h.size]
      simpa using hs

theorem setLive (h : PositionalLayout decode all indices live) {k j : Nat} (hk : indices[k]? = some j)
    {v : T} {s : S} (hs : decode v = some s) : PositionalLayout decode (all.set j v) indices (live.set k s) := by
  refine ⟨by simpa using h.size,h.distinct,?_⟩
  intro k' j' hit
  obtain ⟨a,ha,hd⟩ := h.entry k' j' hit
  by_cases eq : k' = k
  · subst k'
    have jj : j' = j := Option.some.inj (hit.symm.trans hk)
    subst j'
    have kl : k < live.length := h.size ▸ (List.getElem?_eq_some_iff.mp hk).choose
    have jl : j < all.length := (List.getElem?_eq_some_iff.mp ha).choose
    exact ⟨v,by simp [jl],by simpa [List.getElem?_set,kl] using hs⟩
  · have jj : j' ≠ j := by
      intro tied
      subst j'
      have left := (List.getElem?_eq_some_iff.mp hit).choose_spec
      have right := (List.getElem?_eq_some_iff.mp hk).choose_spec
      exact eq (List.Nodup.getElem_inj_iff h.distinct |>.mp (left.trans right.symm))
    exact ⟨a,by simpa [List.getElem?_set,Ne.symm jj] using ha,
      by simpa [List.getElem?_set,Ne.symm eq] using hd⟩

end PositionalLayout
end OpenDP
