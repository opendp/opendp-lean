module

public import OpenDP.Samplers

@[expose] public section

namespace OpenDP.Compact

open OpenDP.Sampling (Byte)

set_option warningAsError true

/-- A completed chunk returns an output and unused cursor. A suspended
    chunk retains the state and only the input needed to resume. -/
abbrev Chunk (A S : Type) := Sum (A × Cursor) (S × Cursor)

/-- Only a chunk transition is executable. Finite-tape semantics are
    derived from it; there is no separately stored sampler. -/
def Chunk.result : Chunk A S → Option (A × Cursor)
  | .inl r => some r
  | .inr _ => none

structure Checkpoint (A : Type) where
  State : Type
  initial : State
  step : State → Cursor → Chunk A State
  causal : ∀ s, Causal (fun c => (step s c).result)
  resume : ∀ s c t d, step s c = .inr (t,d) →
    ∀ tail : List Byte,
      viewResult ((step s (cursor (c.view ++ tail))).result) =
      viewResult ((step t (cursor (d.view ++ tail))).result)

namespace Checkpoint

/-- A view for reusing the existing probability theorems. It contains
    exactly the projection of step, not an independent implementation. -/
def spec (p : Checkpoint A) (s : p.State) : Sampler A :=
  ⟨fun c => (p.step s c).result,p.causal s⟩

def run (p : Checkpoint A) (c : Cursor) : Option (A × Cursor) :=
  (p.step p.initial c).result

theorem waiting (p : Checkpoint A) (s : p.State) (c : Cursor) (t : p.State)
    (d : Cursor) (h : p.step s c = .inr (t,d)) :
    (p.spec t).logical d.view = none := by
  have hr := p.resume s c t d h []
  simp only [List.append_nil] at hr
  change (p.spec s).logical c.view = (p.spec t).logical d.view at hr
  rw [← hr,← (p.spec s).refines c]
  change viewResult (p.step s c).result = none
  rw [h]
  rfl

theorem correct (p : Checkpoint A) (s : p.State) (c : Cursor) (tail : List Byte) :
    (p.spec s).logical (c.view ++ tail) =
    match p.step s c with
    | .inl (a,d) => some (a,d.view ++ tail)
    | .inr (t,d) => (p.spec t).logical (d.view ++ tail) := by
  cases h : p.step s c with
  | inl z =>
    obtain ⟨a,d⟩ := z
    apply (p.spec s).extend
    rw [← (p.spec s).refines c]
    change viewResult (p.step s c).result = _
    rw [h]
    rfl
  | inr z =>
    obtain ⟨t,d⟩ := z
    exact p.resume s c t d h tail

/-- Transport causality along equality of observed cursor executions. -/
theorem causal_of_observation (run : Cursor → Option (A × Cursor)) (p : Sampler A)
    (h : ∀ c, viewResult (run c) = p.logical c.view) : Causal run := by
  intro c a d he
  have hl := h c
  rw [he] at hl
  have ht : p.logical c.view = some (a,d.view) := hl.symm
  obtain ⟨used,hu,hp⟩ := p.logical_causal _ _ _ ht
  refine ⟨used,hu,?_⟩
  intro e tail he'
  have hr := h e
  rw [he',hp tail] at hr
  cases hx : run e with
  | none => simp [hx,viewResult] at hr
  | some z =>
    obtain ⟨b,f⟩ := z
    have hh : (b,f.view) = (a,tail) := Option.some.inj (by simpa only [hx,viewResult,Option.map_some] using hr)
    have hab : b = a := congrArg Prod.fst hh
    exact ⟨f,by rw [hab],congrArg Prod.snd hh⟩

/-- The old sampler is only a proof witness at construction time.
    Neither it nor its execution is stored in the machine. -/
@[inline]
def ofSpec (initial : S) (reference : S → Sampler A)
    (step : S → Cursor → Chunk A S)
    (correct : ∀ s c tail, (reference s).logical (c.view ++ tail) =
      match step s c with
      | .inl (a,d) => some (a,d.view ++ tail)
      | .inr (t,d) => (reference t).logical (d.view ++ tail))
    (waiting : ∀ s c t d, step s c = .inr (t,d) → (reference t).logical d.view = none) :
    Checkpoint A := by
  have obs (s : S) (c : Cursor) :
      viewResult (step s c).result = (reference s).logical c.view := by
    have h := correct s c []
    simp only [List.append_nil] at h
    cases he : step s c with
    | inl z =>
      obtain ⟨a,d⟩ := z
      rw [he] at h
      exact h.symm
    | inr z =>
      obtain ⟨t,d⟩ := z
      rw [he] at h
      change (reference s).logical c.view = (reference t).logical d.view at h
      rw [waiting s c t d he] at h
      exact h.symm
  exact {
    State := S
    initial := initial
    step := step
    causal := fun s => causal_of_observation _ (reference s) (obs s)
    resume := by
      intro s c t d he tail
      rw [obs,obs,view_cursor,view_cursor,correct s c tail,he]
  }

theorem ofSpec_logical (initial : S) (reference : S → Sampler A)
    (step : S → Cursor → Chunk A S) (correct) (waiting) (s : S) :
    ((ofSpec initial reference step correct waiting).spec s).logical = (reference s).logical := by
  funext xs
  have h := correct s (cursor xs) []
  simp only [view_cursor,List.append_nil] at h
  change viewResult (step s (cursor xs)).result = _
  cases he : step s (cursor xs) with
  | inl z =>
    obtain ⟨a,d⟩ := z
    rw [he] at h
    exact h.symm
  | inr z =>
    obtain ⟨t,d⟩ := z
    rw [he] at h
    change (reference s).logical xs = (reference t).logical d.view at h
    rw [waiting s (cursor xs) t d he] at h
    exact h.symm

/-- Atomic operations keep their entire input on exhaustion. -/
def atomicStep (run : Cursor → Option (A × Cursor)) (_ : Unit) (c : Cursor) :
    Chunk A Unit :=
  match run c with
  | some z => .inl z
  | none => .inr ((),c)

theorem atomicStep_result (run : Cursor → Option (A × Cursor)) (u : Unit) (c : Cursor) :
    (atomicStep run u c).result = run c := by
  unfold atomicStep
  cases run c <;> rfl

def atomic (p : Sampler A) : Checkpoint A where
  State := Unit
  initial := ()
  step := atomicStep p.run
  causal := by
    intro u
    simpa only [atomicStep_result] using p.causal
  resume := by
    intro u c t d h tail
    have hd : c = d := by
      unfold atomicStep at h
      split at h
      next => contradiction
      next => exact congrArg Prod.snd (Sum.inr.inj h)
    subst d
    simp only [atomicStep_result]

/-- The residual after a bind either remains in the left computation or
    contains the right state. Neither a finished left computation nor
    its consumed entropy is retained as replay input. -/
abbrev BindState (p : Checkpoint A) (f : A → Checkpoint B) :=
  Sum p.State (Σ a : A, (f a).State)

def rightStep (p : Checkpoint A) (f : A → Checkpoint B)
    (a : A) (s : (f a).State) (c : Cursor) : Chunk B (BindState p f) :=
  match (f a).step s c with
  | .inl z => .inl z
  | .inr (t,d) => .inr (.inr ⟨a,t⟩,d)

def bindStep (p : Checkpoint A) (f : A → Checkpoint B) :
    BindState p f → Cursor → Chunk B (BindState p f)
  | .inr ⟨a,s⟩, c => rightStep p f a s c
  | .inl s, c =>
    match p.step s c with
    | .inr (t,d) => .inr (.inl t,d)
    | .inl (a,d) => rightStep p f a (f a).initial d

def bindSpec (p : Checkpoint A) (f : A → Checkpoint B) :
    BindState p f → Sampler B
  | .inr ⟨a,s⟩ => (f a).spec s
  | .inl s => (p.spec s).bind fun a => (f a).spec (f a).initial

def bind (p : Checkpoint A) (f : A → Checkpoint B) : Checkpoint B :=
  ofSpec (.inl p.initial) (bindSpec p f) (bindStep p f)
    (by
      intro s c tail
      cases s with
      | inr s =>
        obtain ⟨a,s⟩ := s
        have h := (f a).correct s c tail
        cases he : (f a).step s c <;> simpa [bindSpec,bindStep,rightStep,he] using h
      | inl s =>
        simp only [bindSpec,Sampler.logical_bind,bindStep]
        change ((p.spec s).logical (c.view ++ tail) >>= fun (a,xs) =>
          ((f a).spec (f a).initial).logical xs) = _
        rw [p.correct s c tail]
        cases he : p.step s c with
        | inr z =>
          obtain ⟨t,d⟩ := z
          simp only [Sampler.logical_bind]
          rfl
        | inl z =>
          obtain ⟨a,d⟩ := z
          change ((f a).spec (f a).initial).logical (d.view ++ tail) = _
          have h := (f a).correct (f a).initial d tail
          cases hf : (f a).step (f a).initial d <;>
            simpa [rightStep,bindSpec,hf] using h)
    (by
      intro s c t d h
      cases s with
      | inr s =>
        obtain ⟨a,s⟩ := s
        cases he : (f a).step s c with
        | inl z => simp [bindStep,rightStep,he] at h
        | inr z =>
          obtain ⟨u,e⟩ := z
          have heq : (.inr ⟨a,u⟩,e) = (t,d) := Sum.inr.inj (by simpa only [bindStep,rightStep,he] using h)
          have hw := (f a).waiting s c u e he
          obtain ⟨ht,hd⟩ := Prod.mk.inj heq
          subst t
          subst d
          exact hw
      | inl s =>
        cases he : p.step s c with
        | inr z =>
          obtain ⟨u,e⟩ := z
          have heq : (.inl u,e) = (t,d) := Sum.inr.inj (by simpa only [bindStep,he] using h)
          obtain ⟨ht,hd⟩ := Prod.mk.inj heq
          subst t
          subst d
          simp only [bindSpec,Sampler.logical_bind]
          change ((p.spec u).logical e.view >>= fun (a,xs) =>
            ((f a).spec (f a).initial).logical xs) = none
          rw [p.waiting s c u e he]
          rfl
        | inl z =>
          obtain ⟨a,e⟩ := z
          cases hf : (f a).step (f a).initial e with
          | inl v => simp [bindStep,rightStep,he,hf] at h
          | inr v =>
            obtain ⟨u,b⟩ := v
            have heq : (.inr ⟨a,u⟩,b) = (t,d) := Sum.inr.inj (by simpa only [bindStep,rightStep,he,hf] using h)
            have hw := (f a).waiting (f a).initial e u b hf
            obtain ⟨ht,hd⟩ := Prod.mk.inj heq
            subst t
            subst d
            exact hw)

/-- Cursor equations expose the familiar finite execution interface to
    mechanism proofs without requiring them to unfold residual states. -/
theorem run_atomic (p : Sampler A) (c : Cursor) :
    (atomic p).run c = p.run c :=
  atomicStep_result p.run () c

theorem run_bind (p : Checkpoint A) (f : A → Checkpoint B) (c : Cursor) :
    (p.bind f).run c = (p.run c >>= fun (a,d) => (f a).run d) := by
  change (bindStep p f (.inl p.initial) c).result =
    ((p.step p.initial c).result >>= fun (a,d) => ((f a).step (f a).initial d).result)
  rw [bindStep]
  cases he : p.step p.initial c with
  | inr z => cases z; rfl
  | inl z =>
    obtain ⟨a,d⟩ := z
    change (rightStep p f a (f a).initial d).result =
      ((f a).step (f a).initial d).result
    unfold rightStep
    cases hf : (f a).step (f a).initial d with
    | inl z => rfl
    | inr z => cases z; rfl

/-- A suspended iteration retains its index and the dependent body state.
    This keeps the state in Type, avoiding a universe increase per nested loop. -/
abbrev LoopState (body : S → Checkpoint (Sum A S)) := Σ s : S, (body s).State

abbrev initialBody (body : S → Checkpoint (Sum A S)) (s : S) :=
  (body s).spec (body s).initial

def loopNext (body : S → Checkpoint (Sum A S))
    (h : Sampler.Progress (initialBody body)) : Sum A S → Sampler A
  | .inl a => Sampler.pure a
  | .inr t => Sampler.loop (initialBody body) h t

def loopSpec (body : S → Checkpoint (Sum A S))
    (h : Sampler.Progress (initialBody body)) (s : LoopState body) : Sampler A :=
  ((body s.1).spec s.2).bind (loopNext body h)

theorem loopSpec_initial (body : S → Checkpoint (Sum A S))
    (h : Sampler.Progress (initialBody body)) (s : S) :
    (loopSpec body h ⟨s,(body s).initial⟩).logical =
      (Sampler.loop (initialBody body) h s).logical := by
  funext xs
  change viewResult ((initialBody body s).run (cursor xs) >>= fun (z,d) =>
    (loopNext body h z).run d) =
      viewResult (Sampler.loopRun (initialBody body) h s (cursor xs))
  rw [Sampler.loopRun]
  split
  next he => rw [he]; rfl
  next a d he => rw [he]; rfl
  next t d he => rw [he]; rfl

/-- Only fresh iterations recurse. Their complete continuing executions
    consume entropy, exactly as in the original finite-tape semantics. -/
def freshStep (body : S → Checkpoint (Sum A S))
    (h : Sampler.Progress (initialBody body)) (s : S)
    (c : Cursor) : Chunk A (LoopState body) :=
  match _he : (body s).step (body s).initial c with
  | .inr (u,d) => .inr (⟨s,u⟩,d)
  | .inl (.inl a,d) => .inl (a,d)
  | .inl (.inr t,d) => freshStep body h t d
termination_by c.view.length
decreasing_by
  apply h s c t d
  change ((body s).step (body s).initial c).result = _
  rw [_he]
  rfl

theorem freshStep_eq (body : S → Checkpoint (Sum A S))
    (h : Sampler.Progress (initialBody body)) (s : S) (c : Cursor) :
    freshStep body h s c =
      match (body s).step (body s).initial c with
      | .inr (u,d) => .inr (⟨s,u⟩,d)
      | .inl (.inl a,d) => .inl (a,d)
      | .inl (.inr t,d) => freshStep body h t d := by
  rw [freshStep]
  split <;> simp_all

/-- A resumed body runs once without a progress requirement. Subsequent
    fresh iterations use the decreasing entropy length measure. -/
def nestedStep (body : S → Checkpoint (Sum A S))
    (h : Sampler.Progress (initialBody body)) (s : LoopState body)
    (c : Cursor) : Chunk A (LoopState body) :=
  match (body s.1).step s.2 c with
  | .inr (u,d) => .inr (⟨s.1,u⟩,d)
  | .inl (.inl a,d) => .inl (a,d)
  | .inl (.inr t,d) => freshStep body h t d

theorem freshStep_correct (body : S → Checkpoint (Sum A S))
    (h : Sampler.Progress (initialBody body)) (s : S) (c : Cursor)
    (tail : List Byte) :
    (Sampler.loop (initialBody body) h s).logical (c.view ++ tail) =
      match freshStep body h s c with
      | .inl (a,d) => some (a,d.view ++ tail)
      | .inr (u,d) => (loopSpec body h u).logical (d.view ++ tail) := by
  rw [← loopSpec_initial body h s, freshStep_eq]
  unfold loopSpec
  rw [Sampler.logical_bind]
  change ((initialBody body s).logical (c.view ++ tail) >>= fun (z,rest) =>
    (loopNext body h z).logical rest) = _
  rw [(body s).correct (body s).initial c tail]
  cases he : (body s).step (body s).initial c with
  | inr z =>
    obtain ⟨u,d⟩ := z
    simp only [Sampler.logical_bind]
    rfl
  | inl z =>
    obtain ⟨z,d⟩ := z
    cases z with
    | inl a =>
      change (Sampler.pure a).logical (d.view ++ tail) = some (a,d.view ++ tail)
      simp [Sampler.logical,Sampler.pure,viewResult]
    | inr t =>
      change (Sampler.loop (initialBody body) h t).logical (d.view ++ tail) = _
      exact freshStep_correct body h t d tail
termination_by c.view.length
decreasing_by
  apply h s c t d
  change ((body s).step (body s).initial c).result = _
  rw [he]
  rfl

theorem freshStep_waiting (body : S → Checkpoint (Sum A S))
    (h : Sampler.Progress (initialBody body)) (s : S) (c : Cursor)
    (u : LoopState body) (d : Cursor)
    (he : freshStep body h s c = .inr (u,d)) :
    (loopSpec body h u).logical d.view = none := by
  rw [freshStep_eq] at he
  cases hr : (body s).step (body s).initial c with
  | inr z =>
    obtain ⟨v,e⟩ := z
    rw [hr] at he
    have eq : (⟨s,v⟩,e) = (u,d) := Sum.inr.inj he
    have hw := (body s).waiting (body s).initial c v e hr
    obtain ⟨hu,hd⟩ := Prod.mk.inj eq
    subst u
    subst d
    unfold loopSpec
    rw [Sampler.logical_bind]
    change ((body s).spec v).logical e.view >>= _ = none
    rw [hw]
    rfl
  | inl z =>
    obtain ⟨z,e⟩ := z
    rw [hr] at he
    cases z with
    | inl a => contradiction
    | inr t =>
      exact freshStep_waiting body h t e u d he
termination_by c.view.length
decreasing_by
  apply h s c t e
  change ((body s).step (body s).initial c).result = _
  rw [hr]
  rfl

def loop (body : S → Checkpoint (Sum A S))
    (h : Sampler.Progress (initialBody body)) (s : S) : Checkpoint A :=
  ofSpec ⟨s,(body s).initial⟩ (loopSpec body h) (nestedStep body h)
    (by
      intro u c tail
      obtain ⟨s,v⟩ := u
      let p := body s
      unfold loopSpec
      rw [Sampler.logical_bind]
      change ((p.spec v).logical (c.view ++ tail) >>= fun (z,rest) =>
        (loopNext body h z).logical rest) = _
      rw [p.correct v c tail]
      unfold nestedStep
      cases he : p.step v c with
      | inr z =>
        obtain ⟨w,d⟩ := z
        simp only [Sampler.logical_bind]
        rfl
      | inl z =>
        obtain ⟨z,d⟩ := z
        cases z with
        | inl a =>
          change (Sampler.pure a).logical (d.view ++ tail) = some (a,d.view ++ tail)
          simp [Sampler.logical,Sampler.pure,viewResult]
        | inr t =>
          change (Sampler.loop (initialBody body) h t).logical (d.view ++ tail) = _
          have hc := freshStep_correct body h t d tail
          dsimp only
          cases hf : freshStep body h t d with
          | inl z =>
            obtain ⟨a,e⟩ := z
            simpa only [hf] using hc
          | inr z =>
            obtain ⟨u,e⟩ := z
            simpa only [hf,loopSpec] using hc)
    (by
      intro u c v d he
      obtain ⟨s,u⟩ := u
      let p := body s
      unfold nestedStep at he
      cases hr : p.step u c with
      | inr z =>
        obtain ⟨w,e⟩ := z
        rw [hr] at he
        have eq : (⟨s,w⟩,e) = (v,d) := Sum.inr.inj he
        have hw := p.waiting u c w e hr
        obtain ⟨hv,hd⟩ := Prod.mk.inj eq
        subst v
        subst d
        unfold loopSpec
        rw [Sampler.logical_bind]
        change (p.spec w).logical e.view >>= _ = none
        rw [hw]
        rfl
      | inl z =>
        obtain ⟨z,e⟩ := z
        rw [hr] at he
        cases z with
        | inl a => contradiction
        | inr t =>
          exact freshStep_waiting body h t e v d he)

/-- Arbitrary finite refill schedules have exactly the original tape
    semantics, including the unused suffix. This also covers schedules
    that never supply enough entropy. -/
def replay (p : Checkpoint A) (s : p.State) (buf : List Byte) :
    List (List Byte) → Option (A × List Byte)
  | [] =>
    match p.step s (cursor buf) with
    | .inl (a,d) => some (a,d.view)
    | .inr _ => none
  | chunk::chunks =>
    match p.step s (cursor buf) with
    | .inl (a,d) => some (a,d.view ++ (chunk::chunks).flatten)
    | .inr (t,d) => replay p t (d.view ++ chunk) chunks

theorem replay_eq (p : Checkpoint A) (s : p.State) (buf : List Byte)
    (chunks : List (List Byte)) :
    replay p s buf chunks = (p.spec s).logical (buf++chunks.flatten) := by
  induction chunks generalizing s buf with
  | nil =>
    have hc := p.correct s (cursor buf) []
    rw [view_cursor] at hc
    cases he : p.step s (cursor buf) with
    | inl z => obtain ⟨a,d⟩ := z; simpa [replay,he] using hc.symm
    | inr z =>
      obtain ⟨t,d⟩ := z
      rw [he] at hc
      simpa [replay,he,p.waiting s (cursor buf) t d he] using hc.symm
  | cons chunk chunks ih =>
    have hc := p.correct s (cursor buf) (chunk::chunks).flatten
    rw [view_cursor] at hc
    cases he : p.step s (cursor buf) with
    | inl z => obtain ⟨a,d⟩ := z; simpa [replay,he] using hc.symm
    | inr z =>
      obtain ⟨t,d⟩ := z
      rw [he] at hc
      rw [replay,he]
      change replay p t (d.view ++ chunk) chunks = _
      rw [ih]
      simpa only [List.flatten_cons,List.append_assoc] using hc.symm

/-- Same entropy refill policy as the original driver, but discard
    committed input at each suspension. -/
def runBuffered (p : Checkpoint A) (h : IO.FS.Handle)
    (initial : Cursor) : IO (A × Cursor) := do
  let mut c := initial
  let mut s := p.initial
  repeat
    match p.step s c with
    | .inl r => return r
    | .inr (t,d) =>
      s := t
      let mut bytes := d.bytes.extract d.pos d.bytes.size
      let mut remaining := max 4096 bytes.size
      while remaining > 0 do
        let more ← h.read (USize.ofNat (min remaining 1048576))
        if more.isEmpty then throw (IO.userError "entropy source exhausted")
        bytes := bytes ++ more
        remaining := remaining - more.size
      c := ⟨bytes,0,Nat.zero_le _⟩

end Checkpoint
end OpenDP.Compact
