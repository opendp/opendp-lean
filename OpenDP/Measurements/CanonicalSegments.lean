module

public import OpenDP.Measurements.CanonicalAlgebra

@[expose] public section

set_option warningAsError true

namespace OpenDP.Canonical

/-- Choose the lowest line at u, breaking ties toward the smaller slope.
    This convention makes the next nonempty segment unique up to
    duplicate lines. -/
abbrev lineLeAt (u : Rat) (l m : Line) : Prop :=
  l.eval u < m.eval u ∨ (l.eval u = m.eval u ∧ l.a ≤ m.a)

theorem lineLeAt_refl (u : Rat) (l : Line) : lineLeAt u l l :=
  Or.inr ⟨rfl,le_rfl⟩

theorem lineLeAt_eval (u : Rat) (l m : Line) (h : lineLeAt u l m) :
    l.eval u ≤ m.eval u := by
  rcases h with h | h
  · exact h.le
  · exact h.1.le

theorem lineLeAt_slope (u : Rat) (l m : Line) (h : lineLeAt u l m)
    (he : l.eval u = m.eval u) : l.a ≤ m.a := by
  rcases h with h | h
  · exact (ne_of_lt h he).elim
  · exact h.2

theorem lineLeAt_trans (u : Rat) (l m n : Line)
    (h : lineLeAt u l m) (k : lineLeAt u m n) : lineLeAt u l n := by
  rcases h with h | ⟨h,ha⟩
  · exact Or.inl (h.trans_le (lineLeAt_eval u m n k))
  · rcases k with k | ⟨k,ka⟩
    · exact Or.inl (h ▸ k)
    · exact Or.inr ⟨h.trans k,ha.trans ka⟩

theorem lineLeAt_total (u : Rat) (l m : Line) :
    lineLeAt u l m ∨ lineLeAt u m l := by
  rcases lt_trichotomy (l.eval u) (m.eval u) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total l.a m.a with ha | ha
    · exact Or.inl (Or.inr ⟨h,ha⟩)
    · exact Or.inr (Or.inr ⟨h.symm,ha⟩)
  · exact Or.inr (Or.inl h)

def pickLine (u : Rat) (l m : Line) : Line :=
  if lineLeAt u l m then l else m

theorem pickLine_eq (u : Rat) (l m : Line) :
    pickLine u l m = l ∨ pickLine u l m = m := by
  unfold pickLine
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem pickLine_left (u : Rat) (l m : Line) :
    lineLeAt u (pickLine u l m) l := by
  unfold pickLine
  split
  · exact lineLeAt_refl u l
  · rename_i h
    exact (lineLeAt_total u l m).resolve_left h

theorem pickLine_right (u : Rat) (l m : Line) :
    lineLeAt u (pickLine u l m) m := by
  unfold pickLine
  split
  · assumption
  · exact lineLeAt_refl u m

def activeLine (u : Rat) (l : Line) (ls : List Line) : Line :=
  match ls with
  | [] => l
  | m :: ms => pickLine u l (activeLine u m ms)

theorem activeLine_spec (u : Rat) (l : Line) (ls : List Line) :
    activeLine u l ls ∈ l :: ls ∧
      ∀ m ∈ l :: ls, lineLeAt u (activeLine u l ls) m := by
  induction ls generalizing l with
  | nil =>
    refine ⟨by simp [activeLine],?_⟩
    intro m hm
    have he : m = l := by simpa using hm
    subst m
    exact lineLeAt_refl u l
  | cons k ks ih =>
    obtain ⟨hm,hs⟩ := ih k
    rw [activeLine]
    refine ⟨?_,?_⟩
    · rcases pickLine_eq u l (activeLine u k ks) with h | h
      · rw [h]
        exact List.mem_cons_self
      · rw [h]
        exact List.mem_cons.mpr (Or.inr hm)
    · intro m hm'
      rcases List.mem_cons.mp hm' with h | h
      · subst m
        exact pickLine_left u l (activeLine u k ks)
      · exact lineLeAt_trans u _ _ _
          (pickLine_right u l (activeLine u k ks)) (hs m h)

def Constraints.active (s : Constraints) (u : Rat) : Line :=
  activeLine u s.head s.tail

theorem Constraints.active_mem (s : Constraints) (u : Rat) :
    s.active u ∈ s.head :: s.tail :=
  (activeLine_spec u s.head s.tail).1

theorem Constraints.active_le (s : Constraints) (u : Rat) (m : Line)
    (hm : m ∈ s.head :: s.tail) : lineLeAt u (s.active u) m :=
  (activeLine_spec u s.head s.tail).2 m hm

theorem Constraints.active_eval (s : Constraints) (u : Rat) :
    (s.active u).eval u = s.drift u := by
  apply le_antisymm
  · exact s.le_drift u _ (fun m hm => lineLeAt_eval u _ _ (s.active_le u m hm))
  · exact s.drift_le u _ (s.active_mem u)

/-- Intersection with a strictly smaller slope. Only used under that
    slope ordering, so the denominator is nonzero. -/
def intersection (l m : Line) : Rat :=
  (m.delta-l.delta)/(l.a-m.a)

def segmentEnd (l : Line) (c : Rat) (ls : List Line) : Rat :=
  match ls with
  | [] => c
  | m :: ms =>
    if m.a < l.a then min (intersection l m) (segmentEnd l c ms)
    else segmentEnd l c ms

theorem segmentEnd_le_fixed (l : Line) (c : Rat) (ls : List Line) :
    segmentEnd l c ls ≤ c := by
  induction ls with
  | nil => exact le_rfl
  | cons m ms ih =>
    by_cases h : m.a < l.a
    · rw [segmentEnd,ite_eq_left h]
      exact (min_le_right _ _).trans ih
    · simpa [segmentEnd,h] using ih

theorem segmentEnd_le_intersection (l m : Line) (c : Rat) (ls : List Line)
    (hm : m ∈ ls) (ha : m.a < l.a) :
    segmentEnd l c ls ≤ intersection l m := by
  induction ls with
  | nil => simp at hm
  | cons k ks ih =>
    rcases List.mem_cons.mp hm with h | h
    · subst k
      rw [segmentEnd,ite_eq_left ha]
      exact min_le_left _ _
    · by_cases hk : k.a < l.a
      · rw [segmentEnd,ite_eq_left hk]
        exact (min_le_right _ _).trans (ih h)
      · simpa [segmentEnd,hk] using ih h

theorem lt_segmentEnd (l : Line) (c u : Rat) (ls : List Line)
    (hc : u < c) (h : ∀ m ∈ ls, m.a < l.a → u < intersection l m) :
    u < segmentEnd l c ls := by
  induction ls with
  | nil => exact hc
  | cons m ms ih =>
    have ht := ih (fun k hk => h k (List.mem_cons.mpr (Or.inr hk)))
    by_cases ha : m.a < l.a
    · rw [segmentEnd,ite_eq_left ha]
      exact lt_min (h m List.mem_cons_self ha) ht
    · simpa [segmentEnd,ha] using ht

theorem segmentEnd_attained (l : Line) (c : Rat) (ls : List Line) :
    segmentEnd l c ls = c ∨
      ∃ m ∈ ls, m.a < l.a ∧ segmentEnd l c ls = intersection l m := by
  induction ls with
  | nil => exact Or.inl rfl
  | cons m ms ih =>
    by_cases ha : m.a < l.a
    · rw [segmentEnd,ite_eq_left ha]
      by_cases h : intersection l m ≤ segmentEnd l c ms
      · exact Or.inr ⟨m,List.mem_cons_self,ha,min_eq_left h⟩
      · rw [min_eq_right (le_of_not_ge h)]
        rcases ih with he | ⟨k,hk,hka,he⟩
        · exact Or.inl he
        · exact Or.inr ⟨k,List.mem_cons.mpr (Or.inr hk),hka,he⟩
    · rw [segmentEnd,ite_eq_right ha]
      rcases ih with he | ⟨k,hk,hka,he⟩
      · exact Or.inl he
      · exact Or.inr ⟨k,List.mem_cons.mpr (Or.inr hk),hka,he⟩

def Constraints.nextEnd (s : Constraints) (u : Rat) : Rat :=
  segmentEnd (s.active u) s.fixed (s.head :: s.tail)

theorem Constraints.nextEnd_le_fixed (s : Constraints) (u : Rat) :
    s.nextEnd u ≤ s.fixed :=
  segmentEnd_le_fixed _ _ _

theorem Constraints.lt_nextEnd (s : Constraints) (u : Rat) (hu : u < s.fixed) :
    u < s.nextEnd u := by
  apply lt_segmentEnd _ _ _ _ hu
  intro m hm ha
  have h := s.active_le u m hm
  have he : (s.active u).eval u < m.eval u := by
    rcases h with h | ⟨_,hb⟩
    · exact h
    · exact (not_le.mpr ha hb).elim
  unfold intersection
  apply (lt_div_iff₀ (sub_pos.mpr ha)).mpr
  unfold Line.eval at he
  linarith

/-- The selected line is the exact lower envelope on the entire closed
    segment, including the crossing shared with its successor. -/
theorem Constraints.active_segment (s : Constraints) (u v : Rat)
    (huv : u ≤ v) (hv : v ≤ s.nextEnd u) :
    s.drift v = (s.active u).eval v := by
  apply le_antisymm
  · exact s.drift_le v _ (s.active_mem u)
  · apply s.le_drift
    intro m hm
    by_cases ha : m.a < (s.active u).a
    · have h := hv.trans (segmentEnd_le_intersection (s.active u) m s.fixed
        (s.head :: s.tail) hm ha)
      unfold intersection at h
      have he := (le_div_iff₀ (sub_pos.mpr ha)).mp h
      unfold Line.eval
      linarith
    · have h := lineLeAt_eval u _ _ (s.active_le u m hm)
      have he := mul_nonneg (sub_nonneg.mpr (le_of_not_gt ha)) (sub_nonneg.mpr huv)
      unfold Line.eval at *
      linarith

/-- Every interior segment boundary lowers the active slope. A
    traversal cannot cycle or revisit a larger slope. -/
theorem Constraints.active_slope_drop (s : Constraints) (u : Rat)
    (hu : u < s.fixed) (hr : s.nextEnd u < s.fixed) :
    (s.active (s.nextEnd u)).a < (s.active u).a := by
  rcases segmentEnd_attained (s.active u) s.fixed (s.head :: s.tail) with h | ⟨m,hm,ha,he⟩
  · have h' : s.nextEnd u = s.fixed := h
    linarith
  · have he' : s.nextEnd u = intersection (s.active u) m := he
    have hc : (s.nextEnd u)*((s.active u).a-m.a) = m.delta-(s.active u).delta := by
      rw [he']
      unfold intersection
      exact div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr ha))
    have hval : (s.active u).eval (s.nextEnd u) = m.eval (s.nextEnd u) := by
      unfold Line.eval
      linarith
    have hd := s.active_segment u (s.nextEnd u) (s.lt_nextEnd u hu).le le_rfl
    have hnew := s.active_eval (s.nextEnd u)
    have hslope := lineLeAt_slope (s.nextEnd u) _ _ (s.active_le (s.nextEnd u) m hm)
      (hnew.trans (hd.trans hval))
    exact hslope.trans_lt ha

end OpenDP.Canonical
