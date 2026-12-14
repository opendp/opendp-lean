module

public import OpenDP.Protocols

@[expose] public section

open scoped ENNReal BigOperators

namespace OpenDP

set_option warningAsError true

/-- Sum an arbitrary nonnegative score over the leaves of a finite
    public interaction tree. Scores need not be normalized. -/
noncomputable def leafSum (w : History Q A → ℝ≥0∞)
    (analyst : Analyst Q A) (n : Nat) (h : History Q A) : ℝ≥0∞ := by
  classical
  exact ∑' out, if transcriptLeaf analyst n h out then w out else 0

theorem leafSum_zero (w : History Q A → ℝ≥0∞) (analyst : Analyst Q A)
    (h : History Q A) : leafSum w analyst 0 h = w h := by
  classical
  unfold leafSum
  rw [tsum_eq_single h]
  · simp [transcriptLeaf]
  · intro out hout
    simp [transcriptLeaf,hout]

theorem leafSum_stop (w : History Q A → ℝ≥0∞) (analyst : Analyst Q A)
    (n : Nat) (h : History Q A) (ha : analyst h = none) :
    leafSum w analyst (n+1) h = w h := by
  classical
  unfold leafSum
  rw [tsum_eq_single h]
  · simp [transcriptLeaf,ha]
  · intro out hout
    simp [transcriptLeaf,ha,hout]

theorem leafSum_step (w : History Q A → ℝ≥0∞) (analyst : Analyst Q A)
    (n : Nat) (h : History Q A) (q : Q) (hq : analyst h = some q) :
    leafSum w analyst (n+1) h = ∑' a, leafSum w analyst n ((q,a)::h) := by
  classical
  unfold leafSum
  calc
    _ = ∑' out, ∑' a, if transcriptLeaf analyst n ((q,a)::h) out then w out else 0 := by
      apply tsum_congr
      intro out
      by_cases he : ∃ a, transcriptLeaf analyst n ((q,a)::h) out
      · obtain ⟨a,ha⟩ := he
        have hl : transcriptLeaf analyst (n+1) h out := by
          rw [transcriptLeaf,hq]
          exact ⟨a,ha⟩
        rw [ite_eq_left hl,tsum_eq_single a,ite_eq_left ha]
        intro b hb
        exact ite_eq_right (fun hh =>
          hb (transcriptLeaf_answer_unique analyst n h out q b a hh ha))
      · have hl : ¬ transcriptLeaf analyst (n+1) h out := by
          simpa only [transcriptLeaf,hq] using he
        rw [ite_eq_right hl]
        symm
        apply tsum_eq_zero_iff.mpr
        intro a
        exact ite_eq_right (fun hh => he ⟨a,hh⟩)
    _ = _ := tsum_comm

theorem leafSum_congr_suffix (w : History Q A → ℝ≥0∞)
    (analyst other : Analyst Q A) (n : Nat) (h : History Q A)
    (he : ∀ k, (∃ rest, k = rest ++ h) → analyst k = other k) :
    leafSum w analyst n h = leafSum w other n h := by
  classical
  unfold leafSum
  apply tsum_congr
  intro out
  have hleaf := transcriptLeaf_congr_suffix analyst other n h out he
  by_cases ha : transcriptLeaf analyst n h out
  · rw [ite_eq_left ha,ite_eq_left (hleaf.mp ha)]
  · rw [ite_eq_right ha,ite_eq_right (fun hb => ha (hleaf.mpr hb))]

/-- After query q at h, use the continuation selected by the first answer.
    Since histories retain all previous queries, the branches are disjoint. -/
noncomputable def branchAnalyst (h : History Q A) (q : Q)
    (next : A → Analyst Q A) : Analyst Q A := by
  classical
  exact fun k => if k = h then some q else
    match k.reverse[h.length]? with
    | some (_,a) => next a k
    | none => none

theorem branchAnalyst_root (h : History Q A) (q : Q) (next : A → Analyst Q A) :
    branchAnalyst h q next h = some q := by
  simp [branchAnalyst]

theorem branchAnalyst_child (h : History Q A) (q : Q) (next : A → Analyst Q A)
    (a : A) (k : History Q A) (hk : ∃ rest, k = rest ++ ((q,a)::h)) :
    branchAnalyst h q next k = next a k := by
  classical
  obtain ⟨rest,rfl⟩ := hk
  have hn : rest ++ ((q,a)::h) ≠ h := by
    intro he
    have hl := congrArg List.length he
    simp only [List.length_append,List.length_cons] at hl
    omega
  rw [branchAnalyst,ite_eq_right hn]
  have hi : (rest ++ ((q,a)::h)).reverse[h.length]? = some (q,a) := by
    simp only [List.reverse_append,List.reverse_cons,List.append_assoc]
    rw [List.getElem?_append_right (by simp : h.reverse.length ≤ h.length)]
    simp
  rw [hi]

theorem leafSum_branch (w : History Q A → ℝ≥0∞) (n : Nat) (h : History Q A)
    (q : Q) (next : A → Analyst Q A) :
    leafSum w (branchAnalyst h q next) (n+1) h =
      ∑' a, leafSum w (next a) n ((q,a)::h) := by
  rw [leafSum_step w (branchAnalyst h q next) n h q (branchAnalyst_root h q next)]
  apply tsum_congr
  intro a
  exact leafSum_congr_suffix w (branchAnalyst h q next) (next a) n ((q,a)::h)
    (branchAnalyst_child h q next a)

/-- Pad the analyst with a public stop at its original horizon. -/
def cutoffAnalyst (analyst : Analyst Q A) (cutoff : Nat) : Analyst Q A :=
  fun h => if cutoff ≤ h.length then none else analyst h

theorem transcriptLeaf_cutoff (analyst : Analyst Q A) (n m : Nat) (hn : n ≤ m)
    (h out : History Q A) :
    transcriptLeaf (cutoffAnalyst analyst (h.length+n)) m h out ↔
      transcriptLeaf analyst n h out := by
  induction n generalizing m h with
  | zero =>
    cases m with
    | zero => rfl
    | succ m => simp [transcriptLeaf,cutoffAnalyst]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hq : cutoffAnalyst analyst (h.length+(n+1)) h = analyst h := by
        unfold cutoffAnalyst
        rw [ite_eq_right (by omega)]
      simp only [transcriptLeaf,hq]
      cases analyst h with
      | none => rfl
      | some q =>
        apply exists_congr
        intro a
        have he : h.length+(n+1) = ((q,a)::h).length+n := by
          simp only [List.length_cons]
          omega
        rw [he]
        exact ih m (Nat.le_of_succ_le_succ hn) ((q,a)::h)

theorem leafSum_cutoff (w : History Q A → ℝ≥0∞) (analyst : Analyst Q A)
    (n m : Nat) (hn : n ≤ m) (h : History Q A) :
    leafSum w (cutoffAnalyst analyst (h.length+n)) m h = leafSum w analyst n h := by
  classical
  unfold leafSum
  apply tsum_congr
  intro out
  have he := transcriptLeaf_cutoff analyst n m hn h out
  by_cases ha : transcriptLeaf analyst n h out
  · rw [ite_eq_left (he.mpr ha),ite_eq_left ha]
  · rw [ite_eq_right (fun hh => ha (he.mp hh)),ite_eq_right ha]

/-- Worst-case remaining leaf score over all finite-horizon analysts.
    The supremum need not be attained. -/
noncomputable def prefixPotentialAt (w : History Q A → ℝ≥0∞)
    (n : Nat) (h : History Q A) : ℝ≥0∞ :=
  ⨆ analyst : Analyst Q A, leafSum w analyst n h

theorem prefixPotentialAt_mono (w : History Q A → ℝ≥0∞) (h : History Q A) :
    Monotone (fun n => prefixPotentialAt w n h) := by
  intro n m hn
  unfold prefixPotentialAt
  apply iSup_le
  intro analyst
  rw [← leafSum_cutoff w analyst n m hn h]
  exact le_iSup (fun other : Analyst Q A => leafSum w other m h)
    (cutoffAnalyst analyst (h.length+n))

/-- Branchwise optimization distributes over a discrete sum: for each
    finite subset we may independently choose a continuation analyst. -/
theorem prefixPotentialAt_step (w : History Q A → ℝ≥0∞)
    (n : Nat) (h : History Q A) (q : Q) :
    (∑' a, prefixPotentialAt w n ((q,a)::h)) ≤ prefixPotentialAt w (n+1) h := by
  classical
  rw [tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  let F : A → (A → Analyst Q A) → ℝ≥0∞ :=
    fun a next => leafSum w (next a) n ((q,a)::h)
  have he (a : A) : prefixPotentialAt w n ((q,a)::h) = ⨆ next, F a next := by
    unfold prefixPotentialAt
    apply le_antisymm
    · apply iSup_le
      intro analyst
      exact le_iSup (F a) (fun _ => analyst)
    · apply iSup_le
      intro next
      exact le_iSup (fun analyst : Analyst Q A => leafSum w analyst n ((q,a)::h)) (next a)
  have hd : ∀ i j : A → Analyst Q A, ∃ k : A → Analyst Q A,
      ∀ a, F a i ≤ F a k ∧ F a j ≤ F a k := by
    intro i j
    let k : A → Analyst Q A := fun a => if F a i ≤ F a j then j a else i a
    refine ⟨k,?_⟩
    intro a
    by_cases hh : F a i ≤ F a j
    · have hk : F a k = F a j := by
        have hk' : k a = j a := by simp [k,hh]
        exact congrArg (fun t : Analyst Q A => leafSum w t n ((q,a)::h)) hk'
      rw [hk]
      exact ⟨hh,le_rfl⟩
    · have hk : F a k = F a i := by
        have hk' : k a = i a := by simp [k,hh]
        exact congrArg (fun t : Analyst Q A => leafSum w t n ((q,a)::h)) hk'
      rw [hk]
      exact ⟨le_rfl,le_of_not_ge hh⟩
  calc
    _ = ∑ a ∈ s, ⨆ next, F a next := Finset.sum_congr rfl fun a _ => he a
    _ = ⨆ next, ∑ a ∈ s, F a next := ENNReal.finsetSum_iSup hd
    _ ≤ _ := by
      apply iSup_le
      intro next
      calc
        _ ≤ ∑' a, F a next := sum_le_tsum s
        _ = leafSum w (branchAnalyst h q next) (n+1) h :=
          (leafSum_branch w n h q next).symm
        _ ≤ _ := le_iSup (fun analyst : Analyst Q A => leafSum w analyst (n+1) h)
          (branchAnalyst h q next)

/-- The finite-horizon envelope is sufficient for arbitrary finite
    concurrent interactions, without finite response spaces. -/
noncomputable def prefixPotential (w : History Q A → ℝ≥0∞)
    (h : History Q A) : ℝ≥0∞ :=
  ⨆ n, prefixPotentialAt w n h

theorem prefixPotential_score (w : History Q A → ℝ≥0∞) (h : History Q A) :
    w h ≤ prefixPotential w h := by
  rw [← leafSum_zero w (fun _ => none) h]
  exact (le_iSup (fun analyst : Analyst Q A => leafSum w analyst 0 h)
    (fun _ => none)).trans (le_iSup (fun n => prefixPotentialAt w n h) 0)

theorem prefixPotential_step (w : History Q A → ℝ≥0∞) (h : History Q A) (q : Q) :
    (∑' a, prefixPotential w ((q,a)::h)) ≤ prefixPotential w h := by
  classical
  rw [tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  unfold prefixPotential
  rw [ENNReal.finsetSum_iSup_of_monotone (fun a => prefixPotentialAt_mono w ((q,a)::h))]
  apply iSup_le
  intro n
  exact (sum_le_tsum (f := fun a => prefixPotentialAt w n ((q,a)::h)) s).trans
    ((prefixPotentialAt_step w n h q).trans (le_iSup (fun m => prefixPotentialAt w m h) (n+1)))

/-- Any superharmonic bound on prefix scores controls every finite
    analyst tree. This is the converse to construction of the envelope. -/
theorem leafSum_le_potential (w V : History Q A → ℝ≥0∞)
    (hscore : ∀ h, w h ≤ V h)
    (hstep : ∀ h q, (∑' a, V ((q,a)::h)) ≤ V h)
    (analyst : Analyst Q A) (n : Nat) (h : History Q A) :
    leafSum w analyst n h ≤ V h := by
  induction n generalizing h with
  | zero => rw [leafSum_zero]; exact hscore h
  | succ n ih =>
    cases hq : analyst h with
    | none => rw [leafSum_stop w analyst n h hq]; exact hscore h
    | some q =>
      rw [leafSum_step w analyst n h q hq]
      exact (tsum_le_tsum fun a => ih ((q,a)::h)).trans (hstep h q)

end OpenDP
