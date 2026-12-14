module

public import OpenDP.Measurements.CanonicalQuantile

@[expose] public section

namespace OpenDP.Canonical

set_option warningAsError true

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

omit [FloorRing K] in
theorem Constraints.tradeoff_nonneg (s : Constraints K) (hs : s.Valid) (u : K) :
    0 ≤ s.tradeoff u :=
  ((s.tradeoff_le_iff hs u (s.tradeoff u)).mp le_rfl).1

omit [FloorRing K] [IsStrictOrderedRing K] in
theorem envelope_attained (u : K) (l : Line K) (ls : List (Line K)) :
    ∃ m ∈ l :: ls, envelope u l ls = m.tradeoff u := by
  induction ls generalizing l with
  | nil => exact ⟨l,by simp,rfl⟩
  | cons k ks ih =>
    rw [envelope]
    by_cases h : envelope u k ks ≤ l.tradeoff u
    · exact ⟨l,by simp,max_eq_left h⟩
    · obtain ⟨m,hm,he⟩ := ih k
      exact ⟨m,List.mem_cons.mpr (Or.inr hm),(max_eq_right (le_of_not_ge h)).trans he⟩

omit [FloorRing K] in
theorem Constraints.tradeoff_involution (s : Constraints K) (hs : s.Valid)
    (hc : 0 ≤ s.fixed) (u : K) (hu : s.fixed ≤ u) (hf : 0 < s.tradeoff u) :
    s.tradeoff (s.tradeoff u) = u := by
  apply le_antisymm
  · exact (s.tradeoff_symm hs u (s.tradeoff u) (hc.trans hu) hf.le).mp le_rfl
  · obtain ⟨l,hl,he⟩ := envelope_attained u s.head s.tail
    change s.tradeoff u = l.tradeoff u at he
    have hbranch := l.tradeoff_after_cross (hs l hl) u
      ((cross_le_crossing s.head s.tail l hl).trans hu)
    rw [hbranch] at he
    have hp : 0 < (1-l.delta-u)/(1+l.a) := by
      by_contra! h
      rw [max_eq_left h] at he
      linarith
    rw [max_eq_right hp.le] at he
    have hq : 0 < 1+l.a := by linarith [(hs l hl).1]
    have heq := (eq_div_iff (ne_of_gt hq)).mp he
    have h := ((s.tradeoff_le_iff hs (s.tradeoff u) (s.tradeoff (s.tradeoff u))).mp
      le_rfl).2 l hl
    linarith [h.1]

omit [FloorRing K] in
theorem Constraints.drift_zero_ge_of_tradeoff_zero (s : Constraints K) (hs : s.Valid)
    (u : K) (hf : s.tradeoff u = 0) : 1-u ≤ s.drift 0 := by
  apply s.le_drift
  intro l hl
  have h := ((s.tradeoff_le_iff hs u (s.tradeoff u)).mp le_rfl).2 l hl
  rw [hf] at h
  unfold Line.eval
  linarith [h.2]

omit [FloorRing K] in
theorem centralQuantile_fixed (s : Constraints K) (hc : s.fixed < 1/2) :
    centralQuantile s s.fixed = -1/2 := by
  unfold centralQuantile
  apply (div_eq_iff (ne_of_gt (s.width_pos hc))).mpr
  unfold Constraints.width
  ring

omit [FloorRing K] in
theorem centralQuantile_one_sub_fixed (s : Constraints K) (hc : s.fixed < 1/2) :
    centralQuantile s (1-s.fixed) = 1/2 := by
  unfold centralQuantile
  apply (div_eq_iff (ne_of_gt (s.width_pos hc))).mpr
  unfold Constraints.width
  ring

theorem quantile_lower_eq (s : Constraints K) (hc : s.fixed < 1/2)
    (u : K) (hu : u ≤ 1-s.fixed) : quantile s u = lowerQuantile s u := by
  by_cases h : u ≤ 1/2
  · rw [quantile,ite_eq_left h]
  · have huc : s.fixed ≤ u := by linarith
    have huc' : s.fixed ≤ 1-u := by linarith
    rw [quantile,ite_eq_right h,lowerQuantile_central s _ huc',lowerQuantile_central s _ huc]
    unfold centralQuantile
    ring

theorem quantile_step (s : Constraints K) (hs : s.Valid) (hc : s.fixed < 1/2)
    (u : K) (hu : 0 < u) (huc : u ≤ s.fixed) :
    quantile s (s.step u) = quantile s u+1 := by
  rw [quantile_lower_eq s hc _ (s.step_le hs u huc),quantile_lower_eq s hc u (by linarith)]
  rcases lt_or_eq_of_le huc with h | h
  · linarith [lowerQuantile_tail s hs hc u hu h]
  · subst u
    have hstep : s.step s.fixed = 1-s.fixed := by
      unfold Constraints.step
      rw [s.drift_fixed hs]
      unfold Constraints.width
      ring
    rw [hstep,lowerQuantile_central s _ (by linarith),lowerQuantile_central s _ le_rfl,
      centralQuantile_fixed s hc,centralQuantile_one_sub_fixed s hc]
    ring

/-- Increasing the canonical quantile by one unit corresponds to the
    complement of the tradeoff. The endpoint at probability one is
    handled separately, since bounded-support curves have no interior
    quantile there. -/
theorem quantile_transport (s : Constraints K) (hs : s.Valid)
    (hc0 : 0 < s.fixed) (hc : s.fixed < 1/2) (u : K)
    (hu : 0 < u) (_hu1 : u < 1) (hf : 0 < s.tradeoff u) :
    quantile s (1-s.tradeoff u) = quantile s u+1 := by
  by_cases h : u ≤ s.fixed
  · rw [s.tradeoff_lowerHalf hs u hu.le h]
    have he : 1-(1-u-s.drift u) = s.step u := by unfold Constraints.step; ring
    rw [he]
    exact quantile_step s hs hc u hu h
  · let v := s.tradeoff u
    have hv : 0 < v := hf
    have hvc : v ≤ s.fixed := by
      have hm := s.tradeoff_antitone hs (le_of_not_ge h)
      rw [s.tradeoff_fixed hs hc0.le] at hm
      exact hm
    have hinv : s.tradeoff v = u := s.tradeoff_involution hs hc0.le u (le_of_not_ge h) hf
    have hstep : s.step v = 1-u := by
      have he := s.tradeoff_lowerHalf hs v hv.le hvc
      rw [hinv] at he
      unfold Constraints.step
      linarith
    have he := quantile_step s hs hc v hv hvc
    rw [hstep,quantile_reflect s hc u] at he
    change quantile s (1-v) = _
    rw [quantile_reflect s hc v]
    linarith

theorem quantile_transport_endpoint (s : Constraints K) (hs : s.Valid)
    (hc0 : 0 < s.fixed) (hc : s.fixed < 1/2) (u v : K)
    (_hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (hf : s.tradeoff u = 0) :
    quantile s v < quantile s u+1 := by
  have huc : s.fixed < u := by
    by_contra! h
    have hm := s.tradeoff_antitone hs h
    rw [s.tradeoff_fixed hs hc0.le,hf] at hm
    linarith
  let w := 1-v
  have hw : 0 < w := by dsimp [w]; linarith
  have hw1 : w < 1 := by dsimp [w]; linarith
  have hbound := s.drift_zero_ge_of_tradeoff_zero hs u hf
  have hwu : quantile s (1-u) < quantile s w+1 := by
    by_cases h : w < s.fixed
    · have hpos : 1-u < s.step w := by
        have hm := s.drift_mono hs hw.le
        unfold Constraints.step
        linarith
      have hstep := s.step_le hs w h.le
      have hm := quantile_strict s hs hc (1-u) (s.step w)
        (by linarith) hpos (by linarith)
      rw [quantile_step s hs hc w hw h.le] at hm
      exact hm
    · have hf1 : 1-u < 1-s.fixed := by linarith
      have hq1 := quantile_strict s hs hc (1-u) (1-s.fixed)
        (by linarith) hf1 (by linarith)
      rw [quantile_lower_eq s hc _ le_rfl,lowerQuantile_central s _ (by linarith),
        centralQuantile_one_sub_fixed s hc] at hq1
      have hq2 : -(1/2 : K) ≤ quantile s w := by
        have hq0 : quantile s s.fixed = -(1/2 : K) := by
          rw [quantile_lower_eq s hc _ (by linarith),lowerQuantile_central s _ le_rfl,
            centralQuantile_fixed s hc]
          ring
        rcases lt_or_eq_of_le (le_of_not_gt h) with h' | h'
        · exact (le_of_eq hq0.symm).trans (quantile_strict s hs hc _ _ hc0 h' hw1).le
        · rw [← h',hq0]
      linarith
  have he : quantile s w = -quantile s v := quantile_reflect s hc v
  rw [quantile_reflect s hc u,he] at hwu
  linarith

/-- The entire unit translation law in quantile coordinates, including
    the flat endpoint of a truncated distribution. -/
theorem quantile_transport_lt_iff (s : Constraints K) (hs : s.Valid)
    (hc0 : 0 < s.fixed) (hc : s.fixed < 1/2) (u v : K)
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    v < 1-s.tradeoff u ↔ quantile s v < quantile s u+1 := by
  have h0 := s.tradeoff_nonneg hs u
  by_cases h : s.tradeoff u = 0
  · have hv' : v < 1-s.tradeoff u := by simpa [h] using hv1
    exact ⟨fun _ => quantile_transport_endpoint s hs hc0 hc u v hu hu1 hv hv1 h,
      fun _ => hv'⟩
  · have hf : 0 < s.tradeoff u := lt_of_le_of_ne h0 (Ne.symm h)
    have he := quantile_transport s hs hc0 hc u hu hu1 hf
    have ht0 : 0 < 1-s.tradeoff u := by linarith [s.tradeoff_le_diagonal hs u hu.le hu1.le]
    have ht1 : 1-s.tradeoff u < 1 := by linarith
    rw [← he]
    constructor
    · intro hv'
      exact quantile_strict s hs hc v _ hv hv' ht1
    · intro hv'
      by_contra! h'
      rcases lt_or_eq_of_le h' with h'' | h''
      · have hh := quantile_strict s hs hc _ v ht0 h'' hv1
        exact (not_lt_of_ge hh.le) hv'
      · rw [h''] at hv'
        exact (lt_irrefl _ hv')

end OpenDP.Canonical
