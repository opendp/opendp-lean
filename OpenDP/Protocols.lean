module

public import OpenDP.Measures
public import OpenDP.Samplers

public import OpenDP.Protocols.Definitions

@[expose] public section

open scoped ENNReal

set_option warningAsError true

namespace OpenDP

open Compact (Sampler)

theorem Protocol.run_probability (p : Protocol X Q A) (x : X)
    (analyst : Analyst Q A) (n : Nat) (s : p.State) (history : History Q A) :
    (p.run x analyst n s history).IsProbability := by
  induction n generalizing s history with
  | zero => exact Law.dirac_probability _
  | succ n ih =>
    rw [Protocol.run]
    split
    · exact Law.dirac_probability _
    next q _ =>
      apply Law.bind_probability _ _ (p.step_probability x s q)
      rintro ⟨next,a⟩
      exact ih next ((q,a)::history)

theorem Protocol.view_probability (p : Protocol X Q A) (x : X)
    (analyst : Analyst Q A) (n : Nat) :
    (p.view x analyst n).IsProbability :=
  Law.bind_probability _ _ (p.init_probability x) fun s =>
    p.run_probability x analyst n s []

/-- A local state abstraction that preserves the joint next-state and
    answer law also preserves every finite adaptive interaction. The
    abstract state need not expose concrete allocation identities or
    bookkeeping. -/
theorem Protocol.run_refinement (p : Protocol X Q A) (v : Protocol Y Q A) (project : p.State → v.State)
    (x : X) (y : Y)
    (hstep : ∀ s q, Law.push (p.step x s q) (fun a => (project a.1,a.2)) =
      v.step y (project s) q)
    (analyst : Analyst Q A) (n : Nat) (s : p.State) (history : History Q A) :
    p.run x analyst n s history = v.run y analyst n (project s) history := by
  induction n generalizing s history with
  | zero => rfl
  | succ n ih =>
    rw [Protocol.run,Protocol.run]
    cases analyst history with
    | none => rfl
    | some q =>
      change (p.step x s q).bind (fun a =>
        p.run x analyst n a.1 ((q,a.2)::history)) =
        (v.step y (project s) q).bind (fun a =>
          v.run y analyst n a.1 ((q,a.2)::history))
      rw [← hstep s q,Law.push_bind]
      apply congrArg (Law.bind (p.step x s q))
      funext a
      exact ih a.1 ((q,a.2)::history)

/-- Local refinement on reachable states. The invariant can mention the
    complete call history (for example, live mutex ownership in a native
    execution). Only transitions of nonzero mass must preserve it. -/
theorem Protocol.run_refinement_on (p : Protocol X Q A) (v : Protocol Y Q A)
    (project : p.State → v.State) (x : X) (y : Y)
    (valid : p.State → History Q A → Prop)
    (step : ∀ s h q, valid s h →
      (p.step x s q).push (fun a => (project a.1,a.2)) = v.step y (project s) q)
    (closed : ∀ s h q a, valid s h → p.step x s q a ≠ 0 → valid a.1 ((q,a.2)::h))
    (analyst : Analyst Q A) (n : Nat) (s : p.State) (h : History Q A) (hs : valid s h) :
    p.run x analyst n s h = v.run y analyst n (project s) h := by
  induction n generalizing s h with
  | zero => rfl
  | succ n ih =>
    rw [Protocol.run,Protocol.run]
    cases analyst h with
    | none => rfl
    | some q =>
      change (p.step x s q).bind (fun a => p.run x analyst n a.1 ((q,a.2)::h)) =
        (v.step y (project s) q).bind (fun a => v.run y analyst n a.1 ((q,a.2)::h))
      rw [← step s h q hs,Law.push_bind]
      apply Law.bind_congr_support
      intro a ha
      exact ih a.1 ((q,a.2)::h) (closed s h q a hs ha)

/-- The full view equality follows from the two local obligations,
    initialization and a joint transition law, even for adaptive analysts.
    This is a conditional simulation theorem, not an axiom about IO. -/
theorem Protocol.view_refinement (p : Protocol X Q A) (v : Protocol Y Q A) (project : p.State → v.State)
    (x : X) (y : Y) (hinit : Law.push (p.init x) project = v.init y)
    (hstep : ∀ s q, Law.push (p.step x s q) (fun a => (project a.1,a.2)) =
      v.step y (project s) q)
    (analyst : Analyst Q A) (n : Nat) :
    p.view x analyst n = v.view y analyst n := by
  rw [Protocol.view,Protocol.view,← hinit,Law.push_bind]
  apply congrArg (Law.bind (p.init x))
  funext s
  exact p.run_refinement v project x y hstep analyst n s []

/-- The two local obligations of a state refinement, bundled so that an
    enclosing dispatcher can consume the joint kernels, not just the
    already-erased transcript equality. -/
structure Protocol.StateRefinement (p : Protocol X Q A) (v : Protocol Y Q A) (x : X) (y : Y) where
  project : p.State → v.State
  init_eq : Law.push (p.init x) project = v.init y
  step_eq : ∀ s q, Law.push (p.step x s q) (fun a => (project a.1,a.2)) = v.step y (project s) q

/-- Bundled local refinement preserves every finite adaptive transcript. -/
theorem Protocol.StateRefinement.view_eq {p : Protocol X Q A} {v : Protocol Y Q A} {x : X} {y : Y}
    (r : p.StateRefinement v x y) (analyst : Analyst Q A) (n : Nat) :
    p.view x analyst n = v.view y analyst n :=
  p.view_refinement v r.project x y r.init_eq r.step_eq analyst n

/-- Transport a single good protocol, fixed before the analyst and
    horizon are chosen. Two separate per-view mixture proofs would not
    suffice for subsequent concurrent composition. -/
theorem Protocol.StateRefinement.strongMixture.{uq, us} {X Y A : Type} {Q : Type uq}
    {delta : Rat} {core : Law (History Q A) → Law (History Q A) → Prop} {p : Protocol.{uq, us} X Q A} {v : Protocol.{uq, us} Y Q A}
    {x x' : X} {y y' : Y} (left : p.StateRefinement v x y) (right : p.StateRefinement v x' y')
    (h : v.StrongMixture y y' delta core) : p.StrongMixture x x' delta core := by
  obtain ⟨hn,hp,good,hgood⟩ := h
  refine ⟨hn,hp,good,fun analyst n => ?_⟩
  rw [left.view_eq analyst n,right.view_eq analyst n]
  exact hgood analyst n

/-- Joint refinement need hold only on an invariant containing the
    initial support. This permits runtime guards on unreachable states
    without imposing those guards on the abstract protocol. -/
theorem Protocol.view_refinement_on (p : Protocol X Q A) (v : Protocol Y Q A)
    (project : p.State → v.State) (valid : p.State → Prop) (x : X) (y : Y)
    (hinit : Law.push (p.init x) project = v.init y)
    (hstart : ∀ s, p.init x s ≠ 0 → valid s)
    (hstep : ∀ s q, valid s → Law.push (p.step x s q) (fun a => (project a.1,a.2)) =
      v.step y (project s) q)
    (hnext : ∀ s q t a, valid s → p.step x s q (t,a) ≠ 0 → valid t)
    (analyst : Analyst Q A) (n : Nat) : p.view x analyst n = v.view y analyst n := by
  have run (s : p.State) (hs : valid s) (h : History Q A) :
      p.run x analyst n s h = v.run y analyst n (project s) h := by
    induction n generalizing s h with
    | zero => rfl
    | succ n ih =>
      rw [Protocol.run,Protocol.run]
      cases analyst h with
      | none => rfl
      | some q =>
        change (p.step x s q).bind _ = (v.step y (project s) q).bind _
        rw [← hstep s q hs,Law.push_bind]
        funext b
        apply tsum_congr
        rintro ⟨t,a⟩
        by_cases zero : p.step x s q (t,a) = 0
        · simp only [zero,zero_mul]
        · exact congrArg (fun l : Law (History Q A) => p.step x s q (t,a) * l b)
            (ih t (hnext s q t a hs zero) ((q,a)::h))
  rw [Protocol.view,Protocol.view,← hinit,Law.push_bind]
  funext b
  apply tsum_congr
  intro s
  by_cases zero : p.init x s = 0
  · simp only [zero,zero_mul]
  · exact congrArg (fun l : Law (History Q A) => p.init x s * l b) (run s (hstart s zero) [])

/-- Unnormalized hidden-state law after a prescribed query-response
    history. Histories are newest first; no analyst probabilities enter. -/
noncomputable def Protocol.prefixState (p : Protocol X Q A) (x : X) :
    History Q A → Law p.State
  | [] => p.init x
  | (q,a)::h => fun t => ∑' s, p.prefixState x h s * p.step x s q (t,a)

/-- Extend the fixed prefix by one prescribed query and response,
    integrating any function of the new hidden state. -/
theorem Protocol.prefixState_expectation_cons (p : Protocol X Q A) (x : X)
    (h : History Q A) (q : Q) (a : A) (f : p.State → ℝ≥0∞) :
    (∑' t, p.prefixState x ((q,a)::h) t * f t) =
      ∑' s, p.prefixState x h s * ∑' t, p.step x s q (t,a) * f t := by
  change (∑' t, (∑' s, p.prefixState x h s * p.step x s q (t,a)) * f t) = _
  simp only [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  apply tsum_congr
  intro s
  simp only [mul_assoc,ENNReal.tsum_mul_left]

/-- Probability of the prescribed responses to the prescribed queries. -/
noncomputable def Protocol.prefixWeight (p : Protocol X Q A) (x : X)
    (h : History Q A) : ℝ≥0∞ :=
  ∑' s, p.prefixState x h s

theorem Protocol.prefixWeight_nil (p : Protocol X Q A) (x : X) :
    p.prefixWeight x [] = 1 :=
  p.init_probability x

/-- Prefix consistency requires only normalization of transitions.
    Neither a finite response type nor a finite history space is needed. -/
theorem Protocol.prefixWeight_sum (p : Protocol X Q A) (x : X)
    (h : History Q A) (q : Q) :
    (∑' a, p.prefixWeight x ((q,a)::h)) = p.prefixWeight x h := by
  change (∑' a : A, ∑' t : p.State, ∑' s : p.State,
    p.prefixState x h s * p.step x s q (t,a)) = ∑' s, p.prefixState x h s
  calc
    _ = ∑' a : A, ∑' s : p.State, ∑' t : p.State,
        p.prefixState x h s * p.step x s q (t,a) := by
      apply tsum_congr
      intro a
      exact tsum_comm
    _ = ∑' s : p.State, ∑' a : A, ∑' t : p.State,
        p.prefixState x h s * p.step x s q (t,a) := tsum_comm
    _ = _ := by
      apply tsum_congr
      intro s
      simp only [ENNReal.tsum_mul_left]
      rw [tsum_comm]
      have hs : (∑' t : p.State, ∑' a : A, p.step x s q (t,a)) = 1 :=
        (tsum_prod' (f := p.step x s q)).symm.trans (p.step_probability x s q)
      rw [hs,mul_one]

theorem Protocol.prefixWeight_le_one (p : Protocol X Q A) (x : X)
    (h : History Q A) : p.prefixWeight x h ≤ 1 := by
  induction h with
  | nil => rw [p.prefixWeight_nil]
  | cons qa h ih =>
    obtain ⟨q,a⟩ := qa
    calc
      _ ≤ ∑' b, p.prefixWeight x ((q,b)::h) := le_tsum _ a
      _ = p.prefixWeight x h := p.prefixWeight_sum x h q
      _ ≤ 1 := ih

/-- The unnormalized continuation from a prescribed prefix. Keeping
    the prefix's hidden-state mass avoids conditional probabilities
    and zero-probability cases in transcript composition. -/
noncomputable def Protocol.prefixRun (p : Protocol X Q A) (x : X)
    (analyst : Analyst Q A) (n : Nat) (h : History Q A) : Law (History Q A) :=
  (p.prefixState x h).bind fun s => p.run x analyst n s h

theorem Protocol.prefixRun_zero (p : Protocol X Q A) (x : X)
    (analyst : Analyst Q A) (h out : History Q A) :
    p.prefixRun x analyst 0 h out = p.prefixWeight x h * Law.dirac h out := by
  change (∑' s, p.prefixState x h s * Law.dirac h out) = _
  rw [ENNReal.tsum_mul_right]
  rfl

theorem Protocol.prefixRun_stop (p : Protocol X Q A) (x : X)
    (analyst : Analyst Q A) (n : Nat) (h out : History Q A)
    (ha : analyst h = none) :
    p.prefixRun x analyst (n+1) h out = p.prefixWeight x h * Law.dirac h out := by
  unfold Protocol.prefixRun Law.bind
  simp only [Protocol.run,ha,ENNReal.tsum_mul_right]
  rfl

/-- Group the next transition by its public answer, marginalizing the
    hidden state. This is just reassociation of nonnegative sums. -/
theorem Protocol.prefixRun_step (p : Protocol X Q A) (x : X)
    (analyst : Analyst Q A) (n : Nat) (h out : History Q A) (q : Q)
    (ha : analyst h = some q) :
    p.prefixRun x analyst (n+1) h out =
      ∑' a, p.prefixRun x analyst n ((q,a)::h) out := by
  unfold Protocol.prefixRun Law.bind
  simp only [Protocol.run,ha]
  calc
    _ = ∑' s : p.State, ∑' v : p.State × A,
        (p.prefixState x h s * p.step x s q v) *
          p.run x analyst n v.1 ((q,v.2)::h) out := by
      apply tsum_congr
      intro s
      unfold Law.bind
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro v
      rw [mul_assoc]
    _ = ∑' s : p.State, ∑' t : p.State, ∑' a : A,
        (p.prefixState x h s * p.step x s q (t,a)) *
          p.run x analyst n t ((q,a)::h) out := by
      apply tsum_congr
      intro s
      exact tsum_prod' (f := fun v : p.State × A =>
        (p.prefixState x h s * p.step x s q v) *
          p.run x analyst n v.1 ((q,v.2)::h) out)
    _ = ∑' t : p.State, ∑' s : p.State, ∑' a : A,
        (p.prefixState x h s * p.step x s q (t,a)) *
          p.run x analyst n t ((q,a)::h) out := tsum_comm
    _ = ∑' t : p.State, ∑' a : A, ∑' s : p.State,
        (p.prefixState x h s * p.step x s q (t,a)) *
          p.run x analyst n t ((q,a)::h) out := by
      apply tsum_congr
      intro t
      exact tsum_comm
    _ = ∑' a : A, ∑' t : p.State, ∑' s : p.State,
        (p.prefixState x h s * p.step x s q (t,a)) *
          p.run x analyst n t ((q,a)::h) out := tsum_comm
    _ = _ := by
      apply tsum_congr
      intro a
      apply tsum_congr
      intro t
      rw [ENNReal.tsum_mul_right]
      rfl

/-- The public condition that a prescribed transcript is a leaf of an
    analyst's finite interaction tree. It does not depend on the input or
    the mechanism. -/
def transcriptLeaf (analyst : Analyst Q A) :
    Nat → History Q A → History Q A → Prop
  | 0, h, out => out = h
  | n+1, h, out =>
    match analyst h with
    | none => out = h
    | some q => ∃ a, transcriptLeaf analyst n ((q,a)::h) out

theorem transcriptLeaf_suffix (analyst : Analyst Q A) (n : Nat)
    (h out : History Q A) (he : transcriptLeaf analyst n h out) :
    ∃ rest, out = rest ++ h := by
  induction n generalizing h with
  | zero => exact ⟨[],he⟩
  | succ n ih =>
    rw [transcriptLeaf] at he
    cases ha : analyst h with
    | none => exact ⟨[],by simpa only [ha,List.nil_append] using he⟩
    | some q =>
      rw [ha] at he
      obtain ⟨a,ha'⟩ := he
      obtain ⟨rest,hr⟩ := ih ((q,a)::h) ha'
      exact ⟨rest ++ [(q,a)],by simpa only [List.append_assoc,List.singleton_append] using hr⟩

theorem transcriptLeaf_answer_unique (analyst : Analyst Q A)
    (n : Nat) (h out : History Q A) (q : Q) (a b : A)
    (ha : transcriptLeaf analyst n ((q,a)::h) out)
    (hb : transcriptLeaf analyst n ((q,b)::h) out) : a = b := by
  obtain ⟨r,hr⟩ := transcriptLeaf_suffix analyst n ((q,a)::h) out ha
  obtain ⟨s,hs⟩ := transcriptLeaf_suffix analyst n ((q,b)::h) out hb
  have he := hr.symm.trans hs
  have hl : r.length = s.length := by
    have hlen := congrArg List.length he
    simp only [List.length_append,List.length_cons] at hlen
    omega
  have hc := List.append_inj_right he hl
  exact congrArg Prod.snd (List.cons.inj hc).1

/-- At most one answer can lead to a prescribed leaf, because the
    transcript retains the full public history. -/
theorem transcriptLeaf_step_sum (w : History Q A → ℝ≥0∞)
    (analyst : Analyst Q A) (n : Nat) (h out : History Q A) (q : Q)
    (hq : analyst h = some q) :
    (by classical exact
      (if transcriptLeaf analyst (n+1) h out then w out else 0) =
        ∑' a : A, if transcriptLeaf analyst n ((q,a)::h) out then w out else 0) := by
  classical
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

/-- A reachable leaf has exactly its prescribed prefix mass, and every
    other history has zero mass. This transfers pointwise Rényi factors
    to the public interaction tree. -/
theorem Protocol.prefixRun_leaf (p : Protocol X Q A) (x : X)
    (analyst : Analyst Q A) (n : Nat) (h out : History Q A) :
    p.prefixRun x analyst n h out =
      (by classical exact if transcriptLeaf analyst n h out then p.prefixWeight x out else 0) := by
  classical
  induction n generalizing h with
  | zero =>
    rw [p.prefixRun_zero]
    by_cases he : out = h
    · subst out; simp [transcriptLeaf,Law.dirac]
    · simp [transcriptLeaf,Law.dirac,he]
  | succ n ih =>
    cases hq : analyst h with
    | none =>
      rw [p.prefixRun_stop x analyst n h out hq]
      by_cases he : out = h
      · subst out; simp [transcriptLeaf,hq,Law.dirac]
      · simp [transcriptLeaf,hq,Law.dirac,he]
    | some q =>
      rw [p.prefixRun_step x analyst n h out q hq]
      simp only [ih]
      exact (transcriptLeaf_step_sum (p.prefixWeight x) analyst n h out q hq).symm

theorem transcriptLeaf_congr_suffix (analyst other : Analyst Q A) (n : Nat)
    (h out : History Q A)
    (he : ∀ k, (∃ rest, k = rest ++ h) → analyst k = other k) :
    transcriptLeaf analyst n h out ↔ transcriptLeaf other n h out := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    have hh := he h ⟨[],rfl⟩
    simp only [transcriptLeaf,hh]
    cases other h with
    | none => rfl
    | some q =>
      apply exists_congr
      intro a
      apply ih
      intro k hk
      obtain ⟨rest,hr⟩ := hk
      exact he k ⟨rest ++ [(q,a)],by simpa only [List.append_assoc,List.singleton_append] using hr⟩

theorem transcriptLeaf_congr (analyst other : Analyst Q A) (n : Nat)
    (h out : History Q A)
    (he : ∀ k, h.length ≤ k.length → analyst k = other k) :
    transcriptLeaf analyst n h out ↔ transcriptLeaf other n h out :=
  transcriptLeaf_congr_suffix analyst other n h out (by
    intro k hk
    obtain ⟨rest,rfl⟩ := hk
    apply he
    simp)

/-- Every prescribed prefix is a leaf for some deterministic analyst.
    The analyst is free to behave arbitrarily off the prescribed path. -/
theorem transcriptLeaf_exists (h rest : History Q A) :
    ∃ analyst : Analyst Q A, transcriptLeaf analyst rest.length h (rest.reverse ++ h) := by
  induction rest generalizing h with
  | nil => exact ⟨fun _ => none,rfl⟩
  | cons qa rest ih =>
    obtain ⟨q,a⟩ := qa
    obtain ⟨analyst,ha⟩ := ih ((q,a)::h)
    let other : Analyst Q A := fun k => if k.length = h.length then some q else analyst k
    have hq : other h = some q := by simp [other]
    have he : transcriptLeaf other rest.length ((q,a)::h) (rest.reverse ++ ((q,a)::h)) := by
      apply (transcriptLeaf_congr analyst other rest.length _ _ ?_).mp ha
      intro k hk
      have hn : k.length ≠ h.length := by simp only [List.length_cons] at hk; omega
      simp [other,hn]
    refine ⟨other,?_⟩
    simp only [List.length_cons,transcriptLeaf,hq,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨a,he⟩

theorem Protocol.view_at_prefix (p : Protocol X Q A) (x : X)
    (analyst : Analyst Q A) (n : Nat) (h : History Q A)
    (he : transcriptLeaf analyst n [] h) :
    p.view x analyst n h = p.prefixWeight x h := by
  change p.prefixRun x analyst n [] h = _
  rw [p.prefixRun_leaf,ite_eq_left he]

/-- A common good protocol yields an ordinary mixture for every view. -/
theorem Protocol.StrongMixture.view (p : Protocol X Q A) (x y : X) (delta : Rat)
    (core : Law (History Q A) → Law (History Q A) → Prop)
    (h : p.StrongMixture x y delta core) (analyst : Analyst Q A) (n : Nat) :
    WithMixture delta (p.view x analyst n) (p.view y analyst n) core := by
  obtain ⟨hd,hd1,v,hv⟩ := h
  obtain ⟨hx,hy,hcore⟩ := hv analyst n
  exact WithMixture.of_dominated delta _ _ _ _ core hd hd1.le
    (p.view_probability x analyst n) (p.view_probability y analyst n)
    (v.view_probability false analyst n) (v.view_probability true analyst n) hx hy hcore

/-- The common good protocol dominates every prescribed prefix. -/
theorem Protocol.StrongMixture.prefixDomination.{uq, us} {X A : Type} {Q : Type uq} (p : Protocol.{uq, us} X Q A) (x y : X)
    (delta : Rat) (core : Law (History Q A) → Law (History Q A) → Prop)
    (h : p.StrongMixture x y delta core) :
    ∃ v : Protocol.{uq, us} Bool Q A,
      (∀ h, (1-slack delta)*v.prefixWeight false h ≤ p.prefixWeight x h) ∧
      (∀ h, (1-slack delta)*v.prefixWeight true h ≤ p.prefixWeight y h) ∧
      (∀ analyst n, core (v.view false analyst n) (v.view true analyst n)) := by
  obtain ⟨_,_,v,hv⟩ := h
  have dom (z : X) (b : Bool) (hm : ∀ analyst n out,
      (1-slack delta)*v.view b analyst n out ≤ p.view z analyst n out)
      (h : History Q A) : (1-slack delta)*v.prefixWeight b h ≤ p.prefixWeight z h := by
    obtain ⟨analyst,ha⟩ := transcriptLeaf_exists ([] : History Q A) h.reverse
    have hl : transcriptLeaf analyst h.length [] h := by simpa using ha
    have he := hm analyst h.length h
    rw [v.view_at_prefix b analyst h.length h hl,p.view_at_prefix z analyst h.length h hl] at he
    exact he
  exact ⟨v,dom x false (fun a n => (hv a n).1),
    dom y true (fun a n => (hv a n).2.1),fun a n => (hv a n).2.2⟩

/-- A common prefix domination certificate suffices for all finite views. -/
theorem Protocol.strongMixture_of_prefixDomination.{uq, us} {X A : Type} {Q : Type uq} (p : Protocol.{uq, us} X Q A) (x y : X)
    (v : Protocol.{uq, us} Bool Q A) (delta : Rat)
    (core : Law (History Q A) → Law (History Q A) → Prop)
    (hd : 0 ≤ delta) (hd1 : delta < 1)
    (hx : ∀ h, (1-slack delta)*v.prefixWeight false h ≤ p.prefixWeight x h)
    (hy : ∀ h, (1-slack delta)*v.prefixWeight true h ≤ p.prefixWeight y h)
    (hc : ∀ analyst n, core (v.view false analyst n) (v.view true analyst n)) :
    p.StrongMixture x y delta core := by
  classical
  have dom (z : X) (b : Bool) (hdom : ∀ h,
      (1-slack delta)*v.prefixWeight b h ≤ p.prefixWeight z h)
      (analyst : Analyst Q A) (n : Nat) (out : History Q A) :
      (1-slack delta)*v.view b analyst n out ≤ p.view z analyst n out := by
    change (1-slack delta)*v.prefixRun b analyst n [] out ≤ p.prefixRun z analyst n [] out
    rw [v.prefixRun_leaf,p.prefixRun_leaf]
    by_cases hl : transcriptLeaf analyst n [] out
    · simpa only [hl,ite_true] using hdom out
    · simp [hl]
  exact ⟨hd,hd1,v,fun analyst n => ⟨dom x false hx analyst n,dom y true hy analyst n,hc analyst n⟩⟩

/-- Embed executable, normalized transitions in the mathematical semantics. -/
noncomputable def Protocol.ofSampler (init : X → Sampler S)
    (step : X → S → Q → Sampler (S × A))
    (hi : ∀ x, (init x).Normalized)
    (hs : ∀ x s q, (step x s q).Normalized) : Protocol X Q A where
  State := S
  init x := (init x).law
  step x s q := (step x s q).law
  init_probability := hi
  step_probability := hs

/-- Executable finite interaction, using the same public stopping rule. -/
def runSamplerProtocol (step : S → Q → Sampler (S × A))
    (analyst : Analyst Q A) : Nat → S → History Q A → Sampler (History Q A)
  | 0, _, history => Sampler.pure history
  | n+1, s, history =>
    match analyst history with
    | none => Sampler.pure history
    | some q => (step s q).bind fun (next,a) =>
      runSamplerProtocol step analyst n next ((q,a)::history)

theorem runSamplerProtocol_law (p : Protocol X Q A) (x : X)
    (step : p.State → Q → Sampler (p.State × A))
    (hs : ∀ s q, (step s q).law = p.step x s q)
    (analyst : Analyst Q A) (n : Nat) (s : p.State) (history : History Q A) :
    (runSamplerProtocol step analyst n s history).law = p.run x analyst n s history := by
  induction n generalizing s history with
  | zero => exact Sampler.pure_law_dirac _
  | succ n ih =>
    rw [runSamplerProtocol,Protocol.run]
    cases analyst history with
    | none => exact Sampler.pure_law_dirac _
    | some q =>
      funext out
      rw [Sampler.law_bind]
      change (∑' v : p.State × A, (step s q).law v *
        (runSamplerProtocol step analyst n v.1 ((q,v.2)::history)).law out) =
        ∑' v : p.State × A, p.step x s q v *
          p.run x analyst n v.1 ((q,v.2)::history) out
      apply tsum_congr
      rintro ⟨next,a⟩
      rw [hs s q, ih next ((q,a)::history)]

def viewSamplerProtocol (init : Sampler S) (step : S → Q → Sampler (S × A))
    (analyst : Analyst Q A) (n : Nat) : Sampler (History Q A) :=
  init.bind fun s => runSamplerProtocol step analyst n s []

theorem viewSamplerProtocol_law (p : Protocol X Q A) (x : X)
    (init : Sampler p.State) (step : p.State → Q → Sampler (p.State × A))
    (hi : init.law = p.init x) (hs : ∀ s q, (step s q).law = p.step x s q)
    (analyst : Analyst Q A) (n : Nat) :
    (viewSamplerProtocol init step analyst n).law = p.view x analyst n := by
  funext out
  rw [viewSamplerProtocol,Sampler.law_bind,Protocol.view]
  change (∑' s, init.law s * (runSamplerProtocol step analyst n s []).law out) =
    ∑' s, p.init x s * p.run x analyst n s [] out
  apply tsum_congr
  intro s
  rw [hi,runSamplerProtocol_law p x step hs]

/-- For an exact certificate, the good protocol is just the original
    protocol restricted to the two inputs. Existing exact interactive
    measurements therefore need no new decomposition proof. -/
theorem Protocol.strongMixture_exact (p : Protocol X Q A) (x y : X)
    (core : Law (History Q A) → Law (History Q A) → Prop)
    (h : ∀ analyst n, core (p.view x analyst n) (p.view y analyst n)) :
    p.StrongMixture x y 0 core := by
  let select (b : Bool) := if b then y else x
  let v : Protocol Bool Q A := {
    State := p.State
    init := fun b => p.init (select b)
    step := fun b => p.step (select b)
    init_probability := fun b => p.init_probability (select b)
    step_probability := fun b => p.step_probability (select b) }
  have hv (b : Bool) (analyst : Analyst Q A) (n : Nat) :
      v.view b analyst n = p.view (select b) analyst n := by
    refine Protocol.view_refinement v p id b (select b) ?_ ?_ analyst n
    · exact Law.push_id _
    · intro s q
      exact Law.push_id _
  refine ⟨le_rfl,by decide,v,fun analyst n => ?_⟩
  have hf : v.view false analyst n = p.view x analyst n := hv false analyst n
  have ht : v.view true analyst n = p.view y analyst n := hv true analyst n
  rw [hf,ht]
  exact ⟨fun _ => by simp [slack],fun _ => by simp [slack],h analyst n⟩

end OpenDP
