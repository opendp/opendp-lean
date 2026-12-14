module

public import OpenDP.Measurements.CanonicalAlgebra

@[expose] public section

set_option warningAsError true

namespace OpenDP.Canonical

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Symmetric approximate-DP tradeoff for a rational slope certificate. -/
def Line.tradeoff (l : Line K) (u : K) : K :=
  max 0 (max (1-l.delta-(1+l.a)*u) ((1-l.delta-u)/(1+l.a)))

theorem Line.tradeoff_le_iff (l : Line K) (h : l.Valid) (u v : K) :
    l.tradeoff u ≤ v ↔
      0 ≤ v ∧ 1-l.delta ≤ (1+l.a)*u+v ∧
        1-l.delta ≤ (1+l.a)*v+u := by
  have hp : 0 < 1+l.a := by linarith [h.1]
  unfold Line.tradeoff
  rw [max_le_iff,max_le_iff,div_le_iff₀ hp]
  constructor
  · rintro ⟨hv,h1,h2⟩
    exact ⟨hv,by linarith,by linarith⟩
  · rintro ⟨hv,h1,h2⟩
    exact ⟨hv,by linarith,by linarith⟩

def envelope (u : K) (l : Line K) (ls : List (Line K)) : K :=
  match ls with
  | [] => l.tradeoff u
  | k :: ks => max (l.tradeoff u) (envelope u k ks)

def Constraints.tradeoff (s : Constraints K) (u : K) : K :=
  envelope u s.head s.tail

omit [IsStrictOrderedRing K] in
theorem envelope_le_iff (u v : K) (l : Line K) (ls : List (Line K)) :
    envelope u l ls ≤ v ↔ ∀ k ∈ l :: ls, k.tradeoff u ≤ v := by
  induction ls generalizing l with
  | nil => simp [envelope]
  | cons k ks ih =>
    rw [envelope,max_le_iff,ih]
    constructor
    · rintro ⟨hl,ht⟩ m hm
      rcases List.mem_cons.mp hm with he | hm
      · subst m
        exact hl
      · exact ht m hm
    · intro h
      exact ⟨h l (by simp),fun m hm => h m (List.mem_cons.mpr (Or.inr hm))⟩

theorem Constraints.tradeoff_le_iff (s : Constraints K) (hs : s.Valid) (u v : K) :
    s.tradeoff u ≤ v ↔ 0 ≤ v ∧
      (∀ l ∈ s.head :: s.tail,
        1-l.delta ≤ (1+l.a)*u+v ∧ 1-l.delta ≤ (1+l.a)*v+u) := by
  change envelope u s.head s.tail ≤ v ↔ _
  rw [envelope_le_iff]
  constructor
  · intro h
    have hv := ((s.head.tradeoff_le_iff (hs s.head (by simp)) u v).mp
      (h s.head (by simp))).1
    exact ⟨hv,fun l hl => ((l.tradeoff_le_iff (hs l hl) u v).mp (h l hl)).2⟩
  · rintro ⟨hv,h⟩ l hl
    exact (l.tradeoff_le_iff (hs l hl) u v).mpr ⟨hv,h l hl⟩

/-- Symmetry is an epigraph property, including flat parts of the curve. -/
theorem Constraints.tradeoff_symm (s : Constraints K) (hs : s.Valid)
    (u v : K) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    s.tradeoff u ≤ v ↔ s.tradeoff v ≤ u := by
  rw [s.tradeoff_le_iff hs,s.tradeoff_le_iff hs]
  constructor
  · rintro ⟨_,h⟩
    exact ⟨hu,fun l hl => ⟨(h l hl).2,(h l hl).1⟩⟩
  · rintro ⟨_,h⟩
    exact ⟨hv,fun l hl => ⟨(h l hl).2,(h l hl).1⟩⟩

omit [IsStrictOrderedRing K] in
theorem lower_attained (u : K) (l : Line K) (ls : List (Line K)) :
    ∃ m ∈ l :: ls, lower u l ls = m.eval u := by
  induction ls generalizing l with
  | nil => exact ⟨l,by simp,rfl⟩
  | cons k ks ih =>
    rw [lower]
    by_cases h : l.eval u ≤ lower u k ks
    · exact ⟨l,by simp,min_eq_left h⟩
    · obtain ⟨m,hm,he⟩ := ih k
      exact ⟨m,List.mem_cons.mpr (Or.inr hm),(min_eq_right (le_of_not_ge h)).trans he⟩

theorem Constraints.tradeoff_lowerHalf (s : Constraints K) (hs : s.Valid)
    (u : K) (hu : 0 ≤ u) (hc : u ≤ s.fixed) :
    s.tradeoff u = 1-u-s.drift u := by
  let v := 1-u-s.drift u
  have hmono := s.drift_mono hs hc
  rw [s.drift_fixed hs] at hmono
  have huv : u ≤ v := by
    dsimp [v]
    unfold Constraints.width at hmono
    linarith
  apply le_antisymm
  · apply (s.tradeoff_le_iff hs u v).mpr
    refine ⟨hu.trans huv,?_⟩
    intro l hl
    have h := s.drift_le u l hl
    unfold Line.eval at h
    have he : 1-l.delta ≤ (1+l.a)*u+v := by
      dsimp [v]
      linarith
    have ha := mul_le_mul_of_nonneg_left huv (hs l hl).1
    exact ⟨he,by linarith⟩
  · obtain ⟨l,hl,he⟩ := lower_attained u s.head s.tail
    have hd : s.drift u = l.eval u := he
    have h := ((s.tradeoff_le_iff hs u (s.tradeoff u)).mp le_rfl).2 l hl
    rw [hd]
    unfold Line.eval
    linarith [h.1]

theorem Constraints.tradeoff_fixed (s : Constraints K) (hs : s.Valid)
    (hc : 0 ≤ s.fixed) : s.tradeoff s.fixed = s.fixed := by
  rw [s.tradeoff_lowerHalf hs s.fixed hc le_rfl,s.drift_fixed hs]
  unfold Constraints.width
  ring

theorem Constraints.tradeoff_le_diagonal (s : Constraints K) (hs : s.Valid)
    (u : K) (hu : 0 ≤ u) (h1 : u ≤ 1) : s.tradeoff u ≤ 1-u := by
  apply (s.tradeoff_le_iff hs u (1-u)).mpr
  refine ⟨by linarith,?_⟩
  intro l hl
  obtain ⟨ha,hd,_⟩ := hs l hl
  have ha1 := mul_nonneg ha hu
  have ha2 := mul_nonneg ha (sub_nonneg.mpr h1)
  exact ⟨by linarith,by linarith⟩

theorem Constraints.tradeoff_antitone (s : Constraints K) (hs : s.Valid) :
    Antitone s.tradeoff := by
  intro u v huv
  apply (s.tradeoff_le_iff hs v (s.tradeoff u)).mpr
  obtain ⟨h0,h⟩ := (s.tradeoff_le_iff hs u (s.tradeoff u)).mp le_rfl
  refine ⟨h0,?_⟩
  intro l hl
  have hp : 0 ≤ 1+l.a := by linarith [(hs l hl).1]
  have hh := mul_le_mul_of_nonneg_left huv hp
  obtain ⟨h1,h2⟩ := h l hl
  exact ⟨by linarith,by linarith⟩

/-- The unrounded hockey-stick objective on the lower half is bounded
    by every compiled sample at its own slope. -/
theorem Constraints.sample_bound (s : Constraints K) (u : K) (l : Line K)
    (hl : l ∈ s.head :: s.tail) : s.drift u-l.a*u ≤ l.delta := by
  have h := s.drift_le u l hl
  unfold Line.eval at h
  linarith

/-- A reported slope can be smaller than the true exponential slope:
    weakening in this direction preserves the upper privacy bound. -/
theorem Constraints.report_bound (s : Constraints K) (u a b d : K)
    (hu : 0 ≤ u) (hab : a ≤ b) (h : s.drift u-a*u ≤ d) :
    s.drift u-b*u ≤ d := by
  have hmul := mul_le_mul_of_nonneg_right hab hu
  linarith

theorem Line.tradeoff_after_cross (l : Line K) (hl : l.Valid) (u : K)
    (hu : l.cross ≤ u) :
    l.tradeoff u = max 0 ((1-l.delta-u)/(1+l.a)) := by
  have hq : 0 < 1+l.a := by linarith [hl.1]
  have hd : 0 < 2+l.a := by linarith [hl.1]
  have hc := (div_le_iff₀ hd).mp (show (1-l.delta)/(2+l.a) ≤ u from hu)
  have h := mul_nonneg hl.1 (show 0 ≤ u*(2+l.a)-(1-l.delta) by linarith)
  have hb : 1-l.delta-(1+l.a)*u ≤ (1-l.delta-u)/(1+l.a) := by
    apply (le_div_iff₀ hq).mpr
    linarith
  simp only [Line.tradeoff, max_eq_right hb]

theorem Line.tradeoff_drop (l : Line K) (hl : l.Valid) (c u : K)
    (hc : l.cross ≤ c) (hcu : c ≤ u) :
    l.tradeoff c ≤ l.tradeoff u + (u-c) := by
  rw [l.tradeoff_after_cross hl c hc, l.tradeoff_after_cross hl u (hc.trans hcu)]
  apply max_le
  · have hz : 0 ≤ max 0 ((1-l.delta-u)/(1+l.a)) := le_max_left _ _
    linarith
  · have hq : 0 < 1+l.a := by linarith [hl.1]
    have h : (1-l.delta-c)/(1+l.a) ≤ (1-l.delta-u)/(1+l.a) + (u-c) := by
      apply (div_le_iff₀ hq).mpr
      have he : (1-l.delta-u)/(1+l.a)*(1+l.a) = 1-l.delta-u :=
        div_mul_cancel₀ _ (ne_of_gt hq)
      have hp := mul_nonneg hl.1 (sub_nonneg.mpr hcu)
      linarith
    exact h.trans (add_le_add_left (le_max_right _ _) _)

theorem Constraints.tradeoff_drop (s : Constraints K) (hs : s.Valid)
    (u : K) (hu : s.fixed ≤ u) :
    s.tradeoff s.fixed ≤ s.tradeoff u + (u-s.fixed) := by
  change envelope s.fixed s.head s.tail ≤ _
  rw [envelope_le_iff]
  intro l hl
  apply (l.tradeoff_drop (hs l hl) s.fixed u (cross_le_crossing s.head s.tail l hl) hu).trans
  have h := (envelope_le_iff u (s.tradeoff u) s.head s.tail).mp
    (show envelope u s.head s.tail ≤ s.tradeoff u from le_rfl)
  exact add_le_add_left (h l hl) _

/-- No point above the fixed point improves the hockey-stick objective
    when its query slope is nonnegative. -/
theorem Constraints.objective_upperHalf (s : Constraints K) (hs : s.Valid)
    (u a : K) (hu : s.fixed ≤ u) (ha : 0 ≤ a) :
    1-s.tradeoff u-(1+a)*u ≤ 1-s.tradeoff s.fixed-(1+a)*s.fixed := by
  have h := s.tradeoff_drop hs u hu
  have hm := mul_nonneg ha (sub_nonneg.mpr hu)
  linarith

end OpenDP.Canonical
