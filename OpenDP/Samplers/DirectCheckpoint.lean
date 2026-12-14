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

structure DirectCheckpoint (A : Type) where
  State : Type
  initial : State
  step : State → Cursor → Chunk A State
  causal : ∀ s, Causal (fun c => (step s c).result)
  resume : ∀ s c t d, step s c = .inr (t,d) →
    ∀ tail : List Byte,
      viewResult ((step s (cursor (c.view ++ tail))).result) =
      viewResult ((step t (cursor (d.view ++ tail))).result)

namespace DirectCheckpoint

/-- A view for reusing the existing probability theorems. It contains
    exactly the projection of step, not an independent implementation. -/
def spec (p : DirectCheckpoint A) (s : p.State) : Sampler A :=
  ⟨fun c => (p.step s c).result,p.causal s⟩

def run (p : DirectCheckpoint A) (c : Cursor) : Option (A × Cursor) :=
  (p.step p.initial c).result

theorem waiting (p : DirectCheckpoint A) (s : p.State) (c : Cursor) (t : p.State)
    (d : Cursor) (h : p.step s c = .inr (t,d)) :
    (p.spec t).logical d.view = none := by
  have hr := p.resume s c t d h []
  simp only [List.append_nil] at hr
  change (p.spec s).logical c.view = (p.spec t).logical d.view at hr
  rw [← hr,← (p.spec s).refines c]
  change viewResult (p.step s c).result = none
  rw [h]
  rfl

theorem correct (p : DirectCheckpoint A) (s : p.State) (c : Cursor) (tail : List Byte) :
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

/-- The existing sampler is used only as a proof view during this
    experiment. No reference function is stored beside the transition. -/
def atomic (p : Sampler A) : DirectCheckpoint A where
  State := Unit
  initial := ()
  step _ c := match p.run c with
    | some z => .inl z
    | none => .inr ((),c)
  causal _ := by
    have he : (fun c => Chunk.result (match p.run c with
        | some z => (Sum.inl z : Chunk A Unit)
        | none => .inr ((),c))) = p.run := by
      funext c
      cases p.run c <;> rfl
    rw [he]
    exact p.causal
  resume := by
    intro s c t d h tail
    cases hr : p.run c with
    | some z => simp [hr] at h
    | none =>
      simp only [hr, Sum.inr.injEq, Prod.mk.injEq] at h
      obtain ⟨_,rfl⟩ := h
      rfl

theorem run_atomic (p : Sampler A) (c : Cursor) :
    (atomic p).run c = p.run c := by
  change Chunk.result (match p.run c with
    | some z => (Sum.inl z : Chunk A Unit)
    | none => .inr ((),c)) = _
  cases p.run c <;> rfl

abbrev BindState (p : DirectCheckpoint A) (f : A → DirectCheckpoint B) :=
  Sum p.State (Σ a : A, (f a).State)

def rightStep (p : DirectCheckpoint A) (f : A → DirectCheckpoint B)
    (a : A) (s : (f a).State) (c : Cursor) : Chunk B (BindState p f) :=
  match (f a).step s c with
  | .inl z => .inl z
  | .inr (t,d) => .inr (.inr ⟨a,t⟩,d)

def bindStep (p : DirectCheckpoint A) (f : A → DirectCheckpoint B) :
    BindState p f → Cursor → Chunk B (BindState p f)
  | .inr ⟨a,s⟩, c => rightStep p f a s c
  | .inl s, c =>
    match p.step s c with
    | .inr (t,d) => .inr (.inl t,d)
    | .inl (a,d) => rightStep p f a (f a).initial d

private def bindSpec (p : DirectCheckpoint A) (f : A → DirectCheckpoint B) :
    BindState p f → Sampler B
  | .inr ⟨a,s⟩ => (f a).spec s
  | .inl s => (p.spec s).bind fun a => (f a).spec (f a).initial

private theorem right_result (p : DirectCheckpoint A) (f : A → DirectCheckpoint B)
    (a : A) (s : (f a).State) (c : Cursor) :
    (rightStep p f a s c).result = ((f a).step s c).result := by
  unfold rightStep
  cases (f a).step s c with
  | inl z => rfl
  | inr z => cases z; rfl

private theorem bind_result (p : DirectCheckpoint A) (f : A → DirectCheckpoint B)
    (s : BindState p f) (c : Cursor) :
    (bindStep p f s c).result = (bindSpec p f s).run c := by
  cases s with
  | inr z =>
    obtain ⟨a,s⟩ := z
    exact right_result p f a s c
  | inl s =>
    unfold bindStep
    change Chunk.result (match p.step s c with
      | .inr (t,d) => (.inr (.inl t,d) : Chunk B (BindState p f))
      | .inl (a,d) => rightStep p f a (f a).initial d) =
        ((p.step s c).result >>= fun (a,d) => ((f a).step (f a).initial d).result)
    cases he : p.step s c with
    | inr z => cases z; rfl
    | inl z =>
      obtain ⟨a,d⟩ := z
      exact right_result p f a (f a).initial d

/-- Prove the entire extension law once; the suspension case alone
    supplies the resumption proof. No separate waiting proof is needed. -/
private theorem bind_correct (p : DirectCheckpoint A) (f : A → DirectCheckpoint B)
    (s : BindState p f) (c : Cursor) (tail : List Byte) :
    (bindSpec p f s).logical (c.view ++ tail) =
      match bindStep p f s c with
      | .inl (b,d) => some (b,d.view ++ tail)
      | .inr (t,d) => (bindSpec p f t).logical (d.view ++ tail) := by
  cases s with
  | inr z =>
    obtain ⟨a,s⟩ := z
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
        simpa [rightStep,bindSpec,hf] using h

def bind (p : DirectCheckpoint A) (f : A → DirectCheckpoint B) : DirectCheckpoint B where
  State := BindState p f
  initial := .inl p.initial
  step := bindStep p f
  causal s := by
    have he : (fun c => (bindStep p f s c).result) = (bindSpec p f s).run :=
      funext (bind_result p f s)
    rw [he]
    exact (bindSpec p f s).causal
  resume s c t d h tail := by
    rw [bind_result,bind_result]
    have hc := bind_correct p f s c tail
    rw [h] at hc
    exact hc

theorem run_bind (p : DirectCheckpoint A) (f : A → DirectCheckpoint B) (c : Cursor) :
    (p.bind f).run c = (p.run c >>= fun (a,d) => (f a).run d) :=
  bind_result p f (.inl p.initial) c

/-- A suspended iteration retains its index and the dependent body state.
    This keeps the state in Type, avoiding a universe increase per nested loop. -/
abbrev LoopState (body : S → DirectCheckpoint (Sum A S)) := Σ s : S, (body s).State

abbrev initialBody (body : S → DirectCheckpoint (Sum A S)) (s : S) :=
  (body s).spec (body s).initial

def RankedProgress (body : S → Sampler (Sum A S)) (rank : S → Nat) : Prop :=
  ∀ s c t d, (body s).run c = some (.inr t,d) →
    Prod.Lex (· < ·) (· < ·) (d.view.length,rank t) (c.view.length,rank s)

def rankedRun (body : S → Sampler (Sum A S)) (rank : S → Nat) (h : RankedProgress body rank)
    (s : S) (c : Cursor) : Option (A × Cursor) :=
  match _h : (body s).run c with
  | none => none
  | some (.inl a,d) => some (a,d)
  | some (.inr t,d) => rankedRun body rank h t d
termination_by (c.view.length,rank s)
decreasing_by exact h s c t d _h

theorem ranked_causal (body : S → Sampler (Sum A S)) (rank : S → Nat) (h : RankedProgress body rank)
    (s : S) (c : Cursor) (a : A) (e : Cursor)
    (he : rankedRun body rank h s c = some (a,e)) :
    ∃ used, c.view = used ++ e.view ∧
      ∀ c' tail, c'.view = used ++ tail →
        ∃ e', rankedRun body rank h s c' = some (a,e') ∧ e'.view = tail := by
  rw [rankedRun] at he
  split at he
  next => contradiction
  next b d hb =>
    cases he
    obtain ⟨u,hu,ht⟩ := (body s).causal c (.inl a) e hb
    refine ⟨u,hu,?_⟩
    intro c' tail hc
    obtain ⟨e',he',hv⟩ := ht c' tail hc
    exact ⟨e',by rw [rankedRun,he'],hv⟩
  next t d hb =>
    obtain ⟨u,hu,ht⟩ := (body s).causal c (.inr t) d hb
    obtain ⟨v,hv,hs⟩ := ranked_causal body rank h t d a e he
    refine ⟨u ++ v,by rw [hu,hv,List.append_assoc],?_⟩
    intro c' tail hc
    obtain ⟨d',hd',hview⟩ := ht c' (v ++ tail) (by simpa [List.append_assoc] using hc)
    obtain ⟨e',he',hv'⟩ := hs d' tail hview
    exact ⟨e',by rw [rankedRun,hd']; exact he',hv'⟩
termination_by (c.view.length,rank s)
decreasing_by exact h s c _ _ (by assumption)

def finiteRankedLoop (body : S → Sampler (Sum A S)) (rank : S → Nat) (h : RankedProgress body rank) (s : S) : Sampler A :=
  ⟨rankedRun body rank h s, fun c a e he => ranked_causal body rank h s c a e he⟩

def loopNext (body : S → DirectCheckpoint (Sum A S))
    (rank : S → Nat) (h : RankedProgress (initialBody body) rank) : Sum A S → Sampler A
  | .inl a => Sampler.pure a
  | .inr t => finiteRankedLoop (initialBody body) rank h t

def loopSpec (body : S → DirectCheckpoint (Sum A S))
    (rank : S → Nat) (h : RankedProgress (initialBody body) rank) (s : LoopState body) : Sampler A :=
  ((body s.1).spec s.2).bind (loopNext body rank h)

theorem loopSpec_initial (body : S → DirectCheckpoint (Sum A S))
    (rank : S → Nat) (h : RankedProgress (initialBody body) rank) (s : S) :
    (loopSpec body rank h ⟨s,(body s).initial⟩).logical =
      (finiteRankedLoop (initialBody body) rank h s).logical := by
  funext xs
  change viewResult ((initialBody body s).run (cursor xs) >>= fun (z,d) =>
    (loopNext body rank h z).run d) =
      viewResult (rankedRun (initialBody body) rank h s (cursor xs))
  rw [rankedRun]
  split
  next he => rw [he]; rfl
  next a d he => rw [he]; rfl
  next t d he => rw [he]; rfl

/-- Only fresh iterations recurse. Their complete continuing executions
    decrease the lexicographic entropy and state measure. -/
def freshStep (body : S → DirectCheckpoint (Sum A S))
    (rank : S → Nat) (h : RankedProgress (initialBody body) rank) (s : S)
    (c : Cursor) : Chunk A (LoopState body) :=
  match _he : (body s).step (body s).initial c with
  | .inr (u,d) => .inr (⟨s,u⟩,d)
  | .inl (.inl a,d) => .inl (a,d)
  | .inl (.inr t,d) => freshStep body rank h t d
termination_by (c.view.length,rank s)
decreasing_by
  apply h s c t d
  change ((body s).step (body s).initial c).result = _
  rw [_he]
  rfl

theorem freshStep_eq (body : S → DirectCheckpoint (Sum A S))
    (rank : S → Nat) (h : RankedProgress (initialBody body) rank) (s : S) (c : Cursor) :
    freshStep body rank h s c =
      match (body s).step (body s).initial c with
      | .inr (u,d) => .inr (⟨s,u⟩,d)
      | .inl (.inl a,d) => .inl (a,d)
      | .inl (.inr t,d) => freshStep body rank h t d := by
  rw [freshStep]
  split <;> simp_all

/-- A resumed body runs once without a progress requirement. Subsequent
    fresh iterations use the ranked termination measure. -/
def nestedStep (body : S → DirectCheckpoint (Sum A S))
    (rank : S → Nat) (h : RankedProgress (initialBody body) rank) (s : LoopState body)
    (c : Cursor) : Chunk A (LoopState body) :=
  match (body s.1).step s.2 c with
  | .inr (u,d) => .inr (⟨s.1,u⟩,d)
  | .inl (.inl a,d) => .inl (a,d)
  | .inl (.inr t,d) => freshStep body rank h t d

theorem freshStep_correct (body : S → DirectCheckpoint (Sum A S))
    (rank : S → Nat) (h : RankedProgress (initialBody body) rank) (s : S) (c : Cursor)
    (tail : List Byte) :
    (finiteRankedLoop (initialBody body) rank h s).logical (c.view ++ tail) =
      match freshStep body rank h s c with
      | .inl (a,d) => some (a,d.view ++ tail)
      | .inr (u,d) => (loopSpec body rank h u).logical (d.view ++ tail) := by
  rw [← loopSpec_initial body rank h s, freshStep_eq]
  unfold loopSpec
  rw [Sampler.logical_bind]
  change ((initialBody body s).logical (c.view ++ tail) >>= fun (z,rest) =>
    (loopNext body rank h z).logical rest) = _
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
      change (finiteRankedLoop (initialBody body) rank h t).logical (d.view ++ tail) = _
      exact freshStep_correct body rank h t d tail
termination_by (c.view.length,rank s)
decreasing_by
  apply h s c t d
  change ((body s).step (body s).initial c).result = _
  rw [he]
  rfl

/-- Nondependent equation for the existing finite loop observation. -/
private theorem finite_loop_eq (body : S → DirectCheckpoint (Sum A S))
    (rank : S → Nat) (h : RankedProgress (initialBody body) rank) (s : S) (c : Cursor) :
    rankedRun (initialBody body) rank h s c =
      match ((body s).step (body s).initial c).result with
      | none => none
      | some (.inl a,d) => some (a,d)
      | some (.inr t,d) => rankedRun (initialBody body) rank h t d := by
  rw [rankedRun]
  split
  next he => rw [show ((body s).step (body s).initial c).result = none from he]
  next a d he =>
    rw [show ((body s).step (body s).initial c).result = some (.inl a,d) from he]
  next t d he =>
    rw [show ((body s).step (body s).initial c).result = some (.inr t,d) from he]

private theorem fresh_result (body : S → DirectCheckpoint (Sum A S))
    (rank : S → Nat) (h : RankedProgress (initialBody body) rank) (s : S) (c : Cursor) :
    (freshStep body rank h s c).result = rankedRun (initialBody body) rank h s c := by
  rw [freshStep_eq,finite_loop_eq]
  cases he : (body s).step (body s).initial c with
  | inr z => cases z; rfl
  | inl z =>
    obtain ⟨z,d⟩ := z
    cases z with
    | inl a => rfl
    | inr t => exact fresh_result body rank h t d
termination_by (c.view.length,rank s)
decreasing_by
  apply h s c t d
  change ((body s).step (body s).initial c).result = _
  rw [he]
  rfl

private theorem nested_result (body : S → DirectCheckpoint (Sum A S))
    (rank : S → Nat) (h : RankedProgress (initialBody body) rank) (u : LoopState body) (c : Cursor) :
    (nestedStep body rank h u c).result = (loopSpec body rank h u).run c := by
  obtain ⟨s,v⟩ := u
  simp only [nestedStep,loopSpec,Sampler.bind,spec]
  cases he : (body s).step v c with
  | inr z => cases z; rfl
  | inl z =>
    obtain ⟨z,d⟩ := z
    cases z with
    | inl a => rfl
    | inr t => exact fresh_result body rank h t d

private theorem nested_correct (body : S → DirectCheckpoint (Sum A S))
    (rank : S → Nat) (h : RankedProgress (initialBody body) rank) (u : LoopState body) (c : Cursor)
    (tail : List Byte) :
    (loopSpec body rank h u).logical (c.view ++ tail) =
      match nestedStep body rank h u c with
      | .inl (a,d) => some (a,d.view ++ tail)
      | .inr (v,d) => (loopSpec body rank h v).logical (d.view ++ tail) := by
  obtain ⟨s,v⟩ := u
  let p := body s
  unfold loopSpec
  rw [Sampler.logical_bind]
  change ((p.spec v).logical (c.view ++ tail) >>= fun (z,rest) =>
    (loopNext body rank h z).logical rest) = _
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
      change (finiteRankedLoop (initialBody body) rank h t).logical (d.view ++ tail) = _
      have hc := freshStep_correct body rank h t d tail
      dsimp only
      cases hf : freshStep body rank h t d with
      | inl z =>
        obtain ⟨a,e⟩ := z
        simpa only [hf] using hc
      | inr z =>
        obtain ⟨u,e⟩ := z
        simpa only [hf,loopSpec] using hc

def rankedLoop (body : S → DirectCheckpoint (Sum A S))
    (rank : S → Nat) (h : RankedProgress (initialBody body) rank) (s : S) : DirectCheckpoint A where
  State := LoopState body
  initial := ⟨s,(body s).initial⟩
  step := nestedStep body rank h
  causal u := by
    have he : (fun c => (nestedStep body rank h u c).result) = (loopSpec body rank h u).run :=
      funext (nested_result body rank h u)
    rw [he]
    exact (loopSpec body rank h u).causal
  resume u c v d he tail := by
    rw [nested_result,nested_result]
    have hc := nested_correct body rank h u c tail
    rw [he] at hc
    exact hc

/-- Entropy-consuming rejection loops are the constant-rank specialization. -/
def loop (body : S → DirectCheckpoint (Sum A S))
    (h : Sampler.Progress (initialBody body)) (s : S) : DirectCheckpoint A :=
  rankedLoop body (fun _ => 0) (fun s c t d he => Prod.Lex.left _ _ (h s c t d he)) s

/-- The finite observation of a ranked loop is its ordinary loop semantics. -/
theorem run_rankedLoop (body : S → DirectCheckpoint (Sum A S))
    (rank : S → Nat) (h : RankedProgress (initialBody body) rank)
    (s : S) (c : Cursor) :
    (rankedLoop body rank h s).run c = rankedRun (initialBody body) rank h s c := by
  change (nestedStep body rank h ⟨s,(body s).initial⟩ c).result = _
  rw [← fresh_result body rank h s c, freshStep_eq]
  simp only [nestedStep]
  cases he : (body s).step (body s).initial c with
  | inr z => cases z; rfl
  | inl z =>
    obtain ⟨z,d⟩ := z
    cases z <;> rfl

def foldBody (f : B → X → DirectCheckpoint B) :
    List X × B → DirectCheckpoint (Sum B (List X × B))
  | ([], b) => atomic (Sampler.pure (.inl b))
  | (x::xs, b) => (f b x).bind fun a => atomic (Sampler.pure (.inr (xs,a)))

private theorem foldBody_nil (f : B → X → DirectCheckpoint B) (b : B) (c : Cursor) :
    (foldBody f ([],b)).run c = some (.inl b,c) := rfl

private theorem foldBody_cons (f : B → X → DirectCheckpoint B)
    (x : X) (xs : List X) (b : B) (c : Cursor) :
    (foldBody f (x::xs,b)).run c =
      ((f b x).run c).map (fun (a,d) => (.inr (xs,a),d)) := by
  change ((f b x).bind fun a => atomic (Sampler.pure (Sum.inr (xs,a) : Sum B (List X × B)))).run c = _
  rw [run_bind]
  cases he : (f b x).run c with
  | none => rfl
  | some z =>
    obtain ⟨a,d⟩ := z
    rfl

theorem foldProgress (f : B → X → DirectCheckpoint B) :
    RankedProgress (initialBody (foldBody f)) (fun s => s.1.length) := by
  intro s c t d h
  obtain ⟨xs,b⟩ := s
  change (foldBody f (xs,b)).run c = some (.inr t,d) at h
  cases xs with
  | nil => rw [foldBody_nil] at h; simp at h
  | cons x xs =>
    rw [foldBody_cons] at h
    cases he : (f b x).run c with
    | none => simp [he] at h
    | some z =>
      obtain ⟨a,e⟩ := z
      have heq : (Sum.inr (xs,a),e) = (.inr t,d) :=
        Option.some.inj (by simpa only [he,Option.map_some] using h)
      obtain ⟨ht,hd⟩ := Prod.mk.inj heq
      have ht' := Sum.inr.inj ht
      subst t
      subst d
      obtain ⟨used,hu,_⟩ := ((f b x).spec (f b x).initial).causal c a e he
      have hle : e.view.length ≤ c.view.length := by
        rw [hu,List.length_append]
        omega
      apply Prod.lex_def.mpr
      change e.view.length < c.view.length ∨
        e.view.length = c.view.length ∧ xs.length < (x::xs).length
      simp only [List.length_cons]
      omega

/-- Bounded sequential sampling retains only the remaining inputs, accumulator,
    and unfinished draw. Iterations may consume no entropy. -/
def foldl (f : B → X → DirectCheckpoint B) (b : B) (xs : List X) : DirectCheckpoint B :=
  rankedLoop (foldBody f) (fun s => s.1.length) (foldProgress f) (xs,b)

/-- The iterative sampler has the ordinary monadic fold's finite behavior. -/
theorem foldl_run (f : B → X → DirectCheckpoint B) (b : B) (xs : List X)
    (c : Cursor) :
    (foldl f b xs).run c =
      (xs.foldlM (fun b x => (f b x).spec (f b x).initial) b).run c := by
  unfold foldl
  rw [run_rankedLoop]
  induction xs generalizing b c with
  | nil =>
    rw [finite_loop_eq]
    rfl
  | cons x xs ih =>
    rw [finite_loop_eq]
    have hs := foldBody_cons f x xs b c
    change ((foldBody f (x::xs,b)).step (foldBody f (x::xs,b)).initial c).result =
      ((f b x).run c).map (fun (a,d) => (Sum.inr (xs,a),d)) at hs
    rw [hs]
    rw [List.foldlM_cons]
    change _ = ((f b x).run c >>= fun (a,d) =>
      (xs.foldlM (fun b x => (f b x).spec (f b x).initial) a).run d)
    cases he : (f b x).run c with
    | none => rfl
    | some z =>
      obtain ⟨a,d⟩ := z
      exact ih a d

/-- Arbitrary finite refill schedules have exactly the original tape
    semantics, including the unused suffix. This also covers schedules
    that never supply enough entropy. -/
def replay (p : DirectCheckpoint A) (s : p.State) (buf : List Byte) :
    List (List Byte) → Option (A × List Byte)
  | [] =>
    match p.step s (cursor buf) with
    | .inl (a,d) => some (a,d.view)
    | .inr _ => none
  | chunk::chunks =>
    match p.step s (cursor buf) with
    | .inl (a,d) => some (a,d.view ++ (chunk::chunks).flatten)
    | .inr (t,d) => replay p t (d.view ++ chunk) chunks

theorem replay_eq (p : DirectCheckpoint A) (s : p.State) (buf : List Byte)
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
def runBuffered (p : DirectCheckpoint A) (h : IO.FS.Handle)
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

end DirectCheckpoint
end OpenDP.Compact
