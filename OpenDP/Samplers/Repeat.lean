module

public import OpenDP.Samplers

@[expose] public section

open scoped ENNReal

namespace OpenDP.Compact.Sampler

set_option warningAsError true

/-- A bounded repeated update needs only a remaining count, an
    accumulator and the suspended state of the current draw. -/
def repeatCountBody (f : B → Sampler B) : Nat × B → Sampler (Sum B (Nat × B))
  | (0,b) => pure (.inl b)
  | (n+1,b) => f b |>.bind (fun a => pure (.inr (n,a)))

private theorem repeatCountBody_succ (f : B → Sampler B) (n : Nat) (b : B) (c : Cursor) :
    (repeatCountBody f (n+1,b)).run c =
      ((f b).run c).map (fun (a,d) => (.inr (n,a),d)) := by
  change ((f b).bind fun a => pure (Sum.inr (n,a) : Sum B (Nat × B))).run c = _
  rw [run_bind]
  cases he : (f b).run c with
  | none => rfl
  | some z => obtain ⟨a,d⟩ := z; rfl

theorem repeatCountProgress (f : B → Sampler B) :
    FiniteSampler.RankedProgress (initialBody (repeatCountBody f)) Prod.fst := by
  intro s c t d h
  obtain ⟨n,b⟩ := s
  change (repeatCountBody f (n,b)).run c = some (.inr t,d) at h
  cases n with
  | zero =>
    change (pure (Sum.inl b : Sum B (Nat × B))).run c = some (.inr t,d) at h
    rw [run_pure] at h
    simp at h
  | succ n =>
    rw [repeatCountBody_succ] at h
    cases he : (f b).run c with
    | none => simp [he] at h
    | some z =>
      obtain ⟨a,e⟩ := z
      have heq : (Sum.inr (n,a),e) = (.inr t,d) :=
        Option.some.inj (by simpa only [he,Option.map_some] using h)
      obtain ⟨ht,hd⟩ := Prod.mk.inj heq
      have ht' := Sum.inr.inj ht
      subst t
      subst d
      obtain ⟨used,hu,_⟩ := ((f b).spec (f b).initial).causal c a e he
      have hle : e.view.length ≤ c.view.length := by
        rw [hu,List.length_append]
        omega
      apply Prod.lex_def.mpr
      change e.view.length < c.view.length ∨ e.view.length = c.view.length ∧ n < n+1
      omega

def repeatCount (f : B → Sampler B) (n : Nat) (b : B) : Sampler B :=
  rankedLoop (repeatCountBody f) Prod.fst (repeatCountProgress f) (n,b)

theorem repeatCount_run_zero (f : B → Sampler B) (b : B) (c : Cursor) :
    (repeatCount f 0 b).run c = some (b,c) := by
  unfold repeatCount
  rw [run_rankedLoop,FiniteSampler.rankedRun]
  rfl

theorem repeatCount_run_succ (f : B → Sampler B) (n : Nat) (b : B) (c : Cursor) :
    (repeatCount f (n+1) b).run c =
      ((f b).bind (repeatCount f n)).run c := by
  rw [run_bind]
  unfold repeatCount
  rw [run_rankedLoop,FiniteSampler.rankedRun]
  have hbody := repeatCountBody_succ f n b c
  change (initialBody (repeatCountBody f) (n+1,b)).run c = _ at hbody
  rw [hbody]
  cases he : (f b).run c with
  | none => rfl
  | some z =>
    obtain ⟨a,d⟩ := z
    exact (run_rankedLoop _ _ _ _ _).symm

theorem repeatCount_law_zero (f : B → Sampler B) (b : B) :
    (repeatCount f 0 b).law = (pure b).law := by
  unfold law
  congr 1
  funext xs
  unfold logical
  rw [repeatCount_run_zero,run_pure]

theorem repeatCount_law_succ (f : B → Sampler B) (n : Nat) (b : B) (z : B) :
    (repeatCount f (n+1) b).law z = ∑' a,(f b).law a*(repeatCount f n a).law z := by
  have h : (repeatCount f (n+1) b).logical = ((f b).bind (repeatCount f n)).logical := by
    funext xs
    unfold logical
    rw [repeatCount_run_succ]
  change Sampling.denote (repeatCount f (n+1) b).logical z = _
  rw [h]
  exact law_bind _ _ _

theorem repeatCount_normalized (f : B → Sampler B) (hf : ∀ b, (f b).Normalized)
    (n : Nat) (b : B) : (repeatCount f n b).Normalized := by
  induction n generalizing b with
  | zero =>
    change (∑' z,(repeatCount f 0 b).law z) = 1
    rw [repeatCount_law_zero]
    exact pure_normalized _
  | succ n ih =>
    change (∑' z,(repeatCount f (n+1) b).law z) = 1
    simp only [repeatCount_law_succ]
    rw [tsum_comm]
    simp only [ENNReal.tsum_mul_left,show ∀ a, (∑' z,(repeatCount f n a).law z) = 1
      from ih,mul_one]
    exact hf b

/-- The same loop law with the final update exposed, rather than the
    first. Useful for induction on ordinary independent folds. -/
theorem repeatCount_law_last (f : B → Sampler B) (n : Nat) (b z : B) :
    (repeatCount f (n+1) b).law z = ∑' a,(repeatCount f n b).law a*(f a).law z := by
  classical
  induction n generalizing b with
  | zero =>
    rw [repeatCount_law_succ]
    simp only [repeatCount_law_zero]
    rw [tsum_eq_single z,tsum_eq_single b]
    · simp [law_pure]
    · intro a ha
      simp [law_pure,ha]
    · intro a ha
      simp [law_pure,Ne.symm ha]
  | succ n ih =>
    rw [repeatCount_law_succ]
    simp only [ih]
    simp only [repeatCount_law_succ (n := n)]
    simp only [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right,mul_assoc]
    exact tsum_comm

end OpenDP.Compact.Sampler
