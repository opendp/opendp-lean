module

public import OpenDP.Protocols
public import OpenDP.Probability.Push

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- A public controller processes one logical turn in one or two underlying
    calls. It can see the first answer before choosing the second request.
    The final answer and the updated public state use no private inputs. -/
structure Protocol.Block (C J B Q A : Type*) where
  initial : C
  first : C → J → Q
  rest : C → J → A → (C × B) ⊕ (Q × (A → C × B))

namespace Protocol.Block

variable (b : Protocol.Block C J B Q A)

noncomputable def protocol (p : Protocol X Q A) : Protocol X J B where
  State := C × p.State
  init x := (p.init x).push (b.initial, ·)
  step x s j := (p.step x s.2 (b.first s.1 j)).bind fun (t,a) =>
    match b.rest s.1 j a with
    | .inl (c,v) => Law.dirac ((c,t),v)
    | .inr (q,finish) => (p.step x t q).push fun (u,d) => ((finish d |>.1,u),finish d |>.2)
  init_probability x := (p.init x).push_probability (p.init_probability x) _
  step_probability x s j := by
    apply Law.bind_probability _ _ (p.step_probability x s.2 (b.first s.1 j))
    rintro ⟨t,a⟩
    change (match b.rest s.1 j a with
      | .inl (c,v) => Law.dirac ((c,t),v)
      | .inr (q,f) => (p.step x t q).push fun (u,d) => (((f d).1,u),(f d).2)).IsProbability
    split <;> first | exact Law.dirac_probability _ | exact Law.push_probability _ (p.step_probability _ _ _) _

/-- Replay the controller with an underlying answer tape, suspending at
    the first unanswered underlying query. The tape is chronological. -/
def replay (analyst : Analyst J B) : Nat → C → History J B → List A → Option Q × History J B
  | 0, _, log, _ => (none,log)
  | n+1, c, log, tape =>
    match analyst log with
    | none => (none,log)
    | some j => match tape with
      | [] => (some (b.first c j),log)
      | a::tail => match b.rest c j a with
        | .inl (d,v) => replay analyst n d ((j,v)::log) tail
        | .inr (q,finish) => match tail with
          | [] => (some q,log)
          | d::more => replay analyst n (finish d).1 ((j,(finish d).2)::log) more

private theorem run_eq (p : Protocol X Q A) (x : X) (analyst : Analyst J B)
    (drive : Analyst Q A) (render : History Q A → History J B)
    (n m : Nat) (room : 2*n ≤ m) (s : p.State) (h : History Q A) (c : C) (log : History J B)
    (replays : ∀ tail : History Q A, (drive (tail ++ h),render (tail ++ h)) =
      b.replay analyst n c log (tail.reverse.map Prod.snd)) :
    (b.protocol p).run x analyst n (c,s) log = (p.run x drive m s h).push render := by
  have empty := replays []
  simp only [List.nil_append,List.reverse_nil,List.map_nil] at empty
  induction n generalizing m s h c log with
  | zero =>
    have eq : drive h = none ∧ render h = log := by simpa [replay] using empty
    cases m <;> simp [Protocol.run,eq.1,eq.2,Law.dirac_push]
  | succ n ih =>
    cases pick : analyst log with
    | none =>
      have eq : drive h = none ∧ render h = log := by simpa [replay,pick] using empty
      cases m <;> simp [Protocol.run,pick,eq.1,eq.2,Law.dirac_push]
    | some j =>
      let q := b.first c j
      have ask : drive h = some q := (Prod.mk.inj (by simpa only [replay,pick] using empty)).1
      cases m with
      | zero => omega
      | succ m =>
        cases m with
        | zero => omega
        | succ m =>
        simp only [Protocol.run,pick,ask,protocol,Law.bind_assoc,Law.push_bind_right]
        congr 1
        funext z
        obtain ⟨t,a⟩ := z
        cases rest : b.rest c j a with
        | inl out =>
          obtain ⟨d,v⟩ := out
          simp only [Law.dirac_bind]
          apply ih (m+1) (by omega) t ((q,a)::h) d ((j,v)::log)
          · intro tail
            simpa only [List.append_assoc,List.singleton_append,List.reverse_append,List.reverse_singleton,
              List.map_cons,List.nil_append,replay,pick,rest] using replays (tail ++ [(q,a)])
          · simpa only [List.singleton_append,List.reverse_singleton,List.map_cons,List.map_nil,replay,pick,rest]
              using replays [(q,a)]
        | inr more =>
          obtain ⟨r,finish⟩ := more
          have ask₂ : drive ((q,a)::h) = some r := by
            have eq := replays [(q,a)]
            simp only [List.singleton_append,List.reverse_singleton,List.map_cons,List.map_nil,replay,pick,rest] at eq
            exact (Prod.mk.inj eq).1
          simp only [Law.push_bind,ask₂,Law.push_bind_right]
          congr 1
          funext z
          obtain ⟨u,d⟩ := z
          apply ih m (by omega) u ((r,d)::(q,a)::h) (finish d).1 ((j,(finish d).2)::log)
          · intro tail
            simpa only [List.append_assoc,List.cons_append,List.nil_append,List.reverse_append,List.reverse_cons,
              List.reverse_nil,List.singleton_append,List.map_cons,replay,pick,rest] using replays (tail ++ [(r,d),(q,a)])
          · simpa [replay,pick,rest] using replays [(r,d),(q,a)]

/-- The public controller is independent of input and protocol. In
    particular it can be applied unchanged to a good protocol. -/
theorem view_eq (p : Protocol X Q A) (x : X) (analyst : Analyst J B) (n : Nat) :
    let replay := fun h : History Q A => b.replay analyst n b.initial [] (h.reverse.map Prod.snd)
    (b.protocol p).view x analyst n =
      (p.view x (fun h => (replay h).1) (2*n)).push (fun h => (replay h).2) := by
  let replay := fun h : History Q A => b.replay analyst n b.initial [] (h.reverse.map Prod.snd)
  dsimp only
  rw [Protocol.view,Protocol.view,Law.push_bind_right]
  change ((p.init x).push (b.initial, ·)).bind _ = _
  erw [Law.push_bind]
  congr 1
  funext s
  apply b.run_eq p x analyst (fun h => (replay h).1) (fun h => (replay h).2) n (2*n) le_rfl s [] b.initial []
  intro tail
  simp only [List.append_nil,Prod.eta,replay]

/-- Lift a single common-good protocol across all logical schedules. -/
theorem strongMixture (p : Protocol X Q A) (x y : X) (h : p.StrongMixture x y delta core)
    (closed : ∀ a d (f : History Q A → History J B), a.IsProbability → d.IsProbability →
      core a d → blockCore (a.push f) (d.push f)) :
    (b.protocol p).StrongMixture x y delta blockCore := by
  obtain ⟨hn,hp,good,hgood⟩ := h
  refine ⟨hn,hp,b.protocol good,fun analyst n => ?_⟩
  rw [b.view_eq,b.view_eq,b.view_eq,b.view_eq]
  let replay := fun h : History Q A => b.replay analyst n b.initial [] (h.reverse.map Prod.snd)
  let drive := fun h => (replay h).1
  obtain ⟨hx,hy,hcore⟩ := hgood drive (2*n)
  exact ⟨Law.weighted_push_le _ _ _ _ hx,Law.weighted_push_le _ _ _ _ hy,
    closed _ _ (fun h => (replay h).2) (good.view_probability false drive _) (good.view_probability true drive _) hcore⟩

end Protocol.Block
end OpenDP
