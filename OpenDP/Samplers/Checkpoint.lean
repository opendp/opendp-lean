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

private theorem success_extend (p : Sampler A) (c d : Cursor) (a : A)
    (h : p.run c = some (a,d)) (tail : List Byte) :
    p.logical (c.view ++ tail) = some (a,d.view ++ tail) := by
  apply p.extend
  rw [← p.refines c,h]
  rfl

/-- Arbitrary existing cursor samplers can serve as atomic chunks. No
    continuation is allocated during a successful atomic execution. -/
def atomic (p : Sampler A) : Checkpoint A :=
  ofSpec () (fun _ => p)
    (fun _ c => match p.run c with
      | some (a,d) => .inl (a,d)
      | none => .inr ((),c))
    (by
      intro _ c tail
      cases h : p.run c with
      | none => rfl
      | some z =>
        obtain ⟨a,d⟩ := z
        exact success_extend p c d a h tail)
    (by
      intro _ c _ d h
      cases hr : p.run c with
      | none =>
        have he : c = d := congrArg Prod.snd (Sum.inr.inj (by simpa only [hr] using h))
        subst d
        rw [← p.refines c,hr]
        rfl
      | some z => simp [hr] at h)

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

/-- Checkpoint a loop at completed iterations, leaving only the
    unfinished body to replay. Termination of the chunk follows from
    the original consuming-iteration invariant. -/
def loopStep (body : S → Sampler (Sum A S)) (h : Sampler.Progress body)
    (s : S) (c : Cursor) : Chunk A S :=
  match _he : (body s).run c with
  | none => .inr (s,c)
  | some (.inl a,d) => .inl (a,d)
  | some (.inr t,d) => loopStep body h t d
termination_by c.view.length
decreasing_by exact h s c t d _he

/-- Nondependent equation for use in correspondence proofs. -/
theorem loopStep_eq (body : S → Sampler (Sum A S)) (h : Sampler.Progress body)
    (s : S) (c : Cursor) :
    loopStep body h s c =
      match (body s).run c with
      | none => .inr (s,c)
      | some (.inl a,d) => .inl (a,d)
      | some (.inr t,d) => loopStep body h t d := by
  rw [loopStep]
  split <;> rename_i he <;> simp_all

theorem loopStep_correct (body : S → Sampler (Sum A S)) (h : Sampler.Progress body)
    (s : S) (c : Cursor) (tail : List Byte) :
    (Sampler.loop body h s).logical (c.view ++ tail) =
      match loopStep body h s c with
      | .inl (a,d) => some (a,d.view ++ tail)
      | .inr (t,d) => (Sampler.loop body h t).logical (d.view ++ tail) := by
  rw [loopStep_eq]
  cases he : (body s).run c with
  | none => rfl
  | some z =>
    obtain ⟨z,d⟩ := z
    obtain ⟨used,hu,hc⟩ := (body s).causal c z d he
    let e := cursor (c.view ++ tail)
    obtain ⟨f,hf,hview⟩ := hc e (d.view ++ tail) (by simp [e,hu,List.append_assoc])
    change viewResult (Sampler.loopRun body h s e) = _
    rw [Sampler.loopRun,hf]
    cases z with
    | inl a => simp [viewResult,hview]
    | inr t =>
      change viewResult (Sampler.loopRun body h t f) = _
      have ih := loopStep_correct body h t d tail
      rw [← ih,← hview,← (Sampler.loop body h t).refines f]
      rfl
termination_by c.view.length
decreasing_by exact h s c _ _ he

theorem loopStep_waiting (body : S → Sampler (Sum A S)) (h : Sampler.Progress body)
    (s : S) (c : Cursor) (t : S) (d : Cursor)
    (he : loopStep body h s c = .inr (t,d)) :
    (Sampler.loop body h t).logical d.view = none := by
  rw [loopStep_eq] at he
  cases hr : (body s).run c with
  | none =>
    rw [hr] at he
    have heq : (s,c) = (t,d) := Sum.inr.inj he
    cases heq
    rw [← (Sampler.loop body h s).refines c]
    change viewResult (Sampler.loopRun body h s c) = none
    rw [Sampler.loopRun,hr]
    rfl
  | some z =>
    obtain ⟨z,e⟩ := z
    rw [hr] at he
    cases z with
    | inl a => contradiction
    | inr u =>
      exact loopStep_waiting body h u e t d he
termination_by c.view.length
decreasing_by exact h s c _ _ hr

def loop (body : S → Sampler (Sum A S)) (h : Sampler.Progress body)
    (s : S) : Checkpoint A :=
  ofSpec s (Sampler.loop body h) (loopStep body h)
    (loopStep_correct body h) (loopStep_waiting body h)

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
