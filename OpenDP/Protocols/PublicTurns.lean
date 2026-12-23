module

public import OpenDP.Protocols
public import OpenDP.Probability.Push

@[expose] public section

namespace OpenDP

open scoped ENNReal

set_option warningAsError true

/-- Both stateful calls and deterministic public turns are counted in the
    analyst's horizon. Public turns do not use the underlying protocol's
    state or its step kernel; they can precede the first call. -/
noncomputable def Protocol.withPublicTurns (p : Protocol X Q A) (answer : History Q A → R → B) :
    Protocol X (Q ⊕ R) (A ⊕ B) where
  State := History Q A × p.State
  init x := (p.init x).push fun s => ([],s)
  step x s
    | .inl q => (p.step x s.2 q).push fun (t,a) => (((q,a)::s.1,t),.inl a)
    | .inr r => Law.dirac (s,.inr (answer s.1 r))
  init_probability x := (p.init x).push_probability (p.init_probability x) _
  step_probability x s
    | .inl q => (p.step x s.2 q).push_probability (p.step_probability x s.2 q) _
    | .inr _ => Law.dirac_probability _

/-- Feed previously obtained underlying answers, in chronological order,
    to the public analyst. Run public turns even with an empty tape, but
    suspend at the next stateful request if its answer is not yet known.
    The returned history includes those public turns and the stop point. -/
def publicTurnReplay (answer : History Q A → R → B) (analyst : Analyst (Q ⊕ R) (A ⊕ B)) :
    Nat → History Q A → History (Q ⊕ R) (A ⊕ B) → List A →
      Option Q × History (Q ⊕ R) (A ⊕ B)
  | 0, _, log, _ => (none,log)
  | n+1, h, log, tape =>
    match analyst log with
    | none => (none,log)
    | some (.inr r) => publicTurnReplay answer analyst n h ((.inr r,.inr (answer h r))::log) tape
    | some (.inl q) => match tape with
      | [] => (some q,log)
      | a::tail => publicTurnReplay answer analyst n ((q,a)::h) ((.inl q,.inl a)::log) tail

private theorem run_publicTurns (p : Protocol X Q A) (answer : History Q A → R → B) (x : X)
    (analyst : Analyst (Q ⊕ R) (A ⊕ B)) (drive : Analyst Q A) (render : History Q A → History (Q ⊕ R) (A ⊕ B))
    (n m : Nat) (room : n ≤ m) (s : p.State) (h : History Q A) (log : History (Q ⊕ R) (A ⊕ B))
    (replay : ∀ tail : History Q A, (drive (tail ++ h),render (tail ++ h)) =
      publicTurnReplay answer analyst n h log (tail.reverse.map Prod.snd)) :
    (p.withPublicTurns answer).run x analyst n (h,s) log = (p.run x drive m s h).push render := by
  have empty := replay []
  simp only [List.nil_append,List.reverse_nil,List.map_nil] at empty
  induction n generalizing m s h log with
  | zero =>
    have eq : drive h = none ∧ render h = log := by simpa [publicTurnReplay] using empty
    cases m <;> simp [Protocol.run,eq.1,eq.2,Law.dirac_push]
  | succ n ih =>
    simp only [Protocol.run]
    cases pick : analyst log with
    | none =>
      have eq : drive h = none ∧ render h = log := by simpa [publicTurnReplay,pick] using empty
      cases m <;> simp [Protocol.run,eq.1,eq.2,Law.dirac_push]
    | some turn =>
      cases turn with
      | inr r =>
        simp only [Protocol.withPublicTurns,Law.dirac_bind]
        apply ih m (Nat.le_trans (Nat.le_succ _) room) s h
        · intro tail
          simpa only [publicTurnReplay,pick] using replay tail
        · simpa only [publicTurnReplay,pick] using empty
      | inl q =>
        have eq : drive h = some q ∧ render h = log := by simpa [publicTurnReplay,pick] using empty
        cases m with
        | zero => omega
        | succ m =>
          simp only [Protocol.run,eq.1,Protocol.withPublicTurns,Law.push_bind,Law.push_bind_right]
          congr 1
          funext z
          obtain ⟨t,a⟩ := z
          have next (tail : History Q A) :
              (drive (tail ++ (q,a)::h),render (tail ++ (q,a)::h)) =
                publicTurnReplay answer analyst n ((q,a)::h) ((.inl q,.inl a)::log) (tail.reverse.map Prod.snd) := by
            simpa only [List.append_assoc,List.singleton_append,List.reverse_append,List.reverse_singleton,
              List.map_cons,List.nil_append,publicTurnReplay,pick] using replay (tail ++ [(q,a)])
          exact ih m (Nat.le_of_succ_le_succ room) t _ _ next (next [])

/-- Compress a finite mixed schedule into a single underlying analyst and
    a public rendering of its transcript. Both maps are independent of
    the mechanism, the hidden state, and the private input. -/
theorem Protocol.withPublicTurns_view (p : Protocol X Q A) (answer : History Q A → R → B) (x : X)
    (analyst : Analyst (Q ⊕ R) (A ⊕ B)) (n : Nat) :
    let replay := fun h : History Q A => publicTurnReplay answer analyst n [] [] (h.reverse.map Prod.snd)
    (p.withPublicTurns answer).view x analyst n = (p.view x (fun h => (replay h).1) n).push (fun h => (replay h).2) := by
  let replay := fun h : History Q A => publicTurnReplay answer analyst n [] [] (h.reverse.map Prod.snd)
  dsimp only
  rw [Protocol.view,Protocol.view,Law.push_bind_right]
  change ((p.init x).push (fun s => ([],s))).bind _ = _
  erw [Law.push_bind]
  congr 1
  funext s
  apply run_publicTurns p answer x analyst (fun h => (replay h).1) (fun h => (replay h).2) n n le_rfl s [] []
  intro tail
  simp only [List.append_nil,Prod.eta,replay]

/-- Forget public turns while retaining the actual stateful requests
    and replies in newest-first order. Mismatched tags have zero weight. -/
def publicTurnCalls : History (Q ⊕ R) (A ⊕ B) → History Q A
  | [] => []
  | (.inl q,.inl a)::h => (q,a)::publicTurnCalls h
  | _::h => publicTurnCalls h

private theorem nonzero_term {S : Type*} (f : S → ℝ≥0∞) (h : (∑' s,f s) ≠ 0) : ∃ s, f s ≠ 0 := by
  classical
  by_contra no
  exact h (tsum_eq_zero_iff.mpr fun s => by_contra fun nz => no ⟨s,nz⟩)

/-- In a supported mixed prefix the saved call history is precisely the
    underlying projection of the visible log, and the underlying state
    is still supported at that prefix. No success conditioning is used. -/
theorem Protocol.withPublicTurns_prefix (p : Protocol X Q A) (answer : History Q A → R → B)
    (x : X) (log : History (Q ⊕ R) (A ⊕ B)) (seen : History Q A) (s : p.State)
    (nz : (p.withPublicTurns answer).prefixState x log (seen,s) ≠ 0) :
    seen = publicTurnCalls log ∧ p.prefixState x seen s ≠ 0 := by
  classical
  induction log generalizing seen s with
  | nil =>
    change (p.init x).push (fun t => (([] : History Q A),t)) (seen,s) ≠ 0 at nz
    unfold Law.push at nz
    obtain ⟨t,nonzero⟩ := nonzero_term _ nz
    have eq : (([] : History Q A),t) = (seen,s) := by
      by_contra no
      exact nonzero (by simp [no])
    cases eq
    exact ⟨rfl,by simpa [Protocol.prefixState] using nonzero⟩
  | cons pair log ih =>
    obtain ⟨turn,reply⟩ := pair
    rw [Protocol.prefixState] at nz
    obtain ⟨⟨prior,t⟩,nzTerm⟩ := nonzero_term _ nz
    obtain ⟨rfl,base⟩ := ih prior t (left_ne_zero_of_mul nzTerm)
    have nzStep := right_ne_zero_of_mul nzTerm
    cases turn with
    | inr r =>
      change Law.dirac ((publicTurnCalls log,t),Sum.inr (answer (publicTurnCalls log) r)) ((seen,s),reply) ≠ 0 at nzStep
      have eq : ((seen,s),reply) = ((publicTurnCalls log,t),Sum.inr (answer (publicTurnCalls log) r)) := by
        by_contra no
        exact nzStep (by simp [Law.dirac,no])
      cases eq
      exact ⟨rfl,base⟩
    | inl q =>
      change (p.step x t q).push (fun (u,a) => (((q,a)::publicTurnCalls log,u),Sum.inl a)) ((seen,s),reply) ≠ 0 at nzStep
      unfold Law.push at nzStep
      obtain ⟨⟨u,a⟩,atom⟩ := nonzero_term _ nzStep
      have eq : (((q,a)::publicTurnCalls log,u),Sum.inl a) = ((seen,s),reply) := by
        by_contra no
        exact atom (by simp [no])
      cases eq
      refine ⟨rfl,?_⟩
      have weight : p.step x t q (s,a) ≠ 0 := by simpa only [ite_true] using atom
      rw [Protocol.prefixState]
      exact ne_of_gt ((pos_iff_ne_zero.mpr (mul_ne_zero base weight)).trans_le
        (le_tsum (fun v => p.prefixState x (publicTurnCalls log) v * p.step x v q (s,a)) t))

/-- Ordinary privacy is preserved by arbitrary finite schedules of
    deterministic public turns, subject to the underlying transcript bound. -/
theorem Protocol.withPublicTurns_private (p : Protocol X Q A) (answer : History Q A → R → B)
    (x y : X) (g : PrivacyGuarantee) (h : p.TranscriptPrivate x y g) :
    (p.withPublicTurns answer).TranscriptPrivate x y g := by
  intro analyst n
  rw [p.withPublicTurns_view,p.withPublicTurns_view]
  exact g.push_sound _ _ _ (h _ _) (p.view_probability x _ _) (p.view_probability y _ _)

/-- Reuse the same good protocol for all schedules and horizons, adding
    precisely the same deterministic public operations to it. -/
theorem Protocol.withPublicTurns_strongMixture (p : Protocol X Q A) (answer : History Q A → R → B)
    (x y : X) (h : p.StrongMixture x y delta core)
    (closed : ∀ a b (f : History Q A → History (Q ⊕ R) (A ⊕ B)), a.IsProbability → b.IsProbability →
      core a b → mixedCore (a.push f) (b.push f)) :
    (p.withPublicTurns answer).StrongMixture x y delta mixedCore := by
  obtain ⟨hn,hp,good,hgood⟩ := h
  refine ⟨hn,hp,good.withPublicTurns answer,fun analyst n => ?_⟩
  rw [good.withPublicTurns_view,good.withPublicTurns_view,p.withPublicTurns_view,p.withPublicTurns_view]
  let replay := fun h : History Q A => publicTurnReplay answer analyst n [] [] (h.reverse.map Prod.snd)
  let drive := fun h => (replay h).1
  obtain ⟨hx,hy,hcore⟩ := hgood drive n
  exact ⟨Law.weighted_push_le _ _ _ _ hx,Law.weighted_push_le _ _ _ _ hy,
    closed _ _ (fun h => (replay h).2) (good.view_probability false drive n) (good.view_probability true drive n) hcore⟩

end OpenDP
