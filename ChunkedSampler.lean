import Std

set_option warningAsError true

namespace OpenDP.Chunked

/-- A blocked computation has consumed the entire chunk. -/
inductive Result (σ α : Type) where
  | done : α → List UInt8 → Result σ α
  | blocked : σ → Result σ α

def feed (run : σ → List UInt8 → Result σ α)
    (r : Result σ α) (ys : List UInt8) : Result σ α :=
  match r with
  | .done a rest => .done a (rest ++ ys)
  | .blocked s => run s ys

/-- Chunk boundaries cannot change the result or remaining computation. -/
def ChunkLaw (run : σ → List UInt8 → Result σ α) : Prop :=
  ∀ s xs ys, run s (xs ++ ys) = feed run (run s xs) ys

/-- Successful execution may not inspect or manufacture the unconsumed suffix. -/
def PrefixLaw (run : σ → List UInt8 → Result σ α) : Prop :=
  ∀ s xs a rest, run s xs = .done a rest →
    ∃ used, xs = used ++ rest ∧ run s used = .done a []

structure Sampler (α : Type) where
  State : Type
  init : State
  run : State → List UInt8 → Result State α
  chunkLaw : ChunkLaw run
  prefixLaw : PrefixLaw run

namespace Sampler

def pure (a : α) : Sampler α where
  State := Unit
  init := ()
  run _ xs := .done a xs
  chunkLaw := by intro s xs ys; rfl
  prefixLaw := by
    intro s xs b rest h
    cases h
    exact ⟨[], rfl, rfl⟩

def byte : Sampler UInt8 where
  State := Unit
  init := ()
  run _ xs := match xs with
    | [] => .blocked ()
    | b :: rest => .done b rest
  chunkLaw := by
    intro s xs ys
    cases s
    cases xs <;> rfl
  prefixLaw := by
    intro s xs a rest h
    cases s
    cases xs with
    | nil => contradiction
    | cons b bs =>
      change Result.done b bs = .done a rest at h
      cases h
      exact ⟨[a], rfl, rfl⟩

private def second (p : Sampler α) (f : α → Sampler β) (a : α)
    (r : Result (f a).State β) : Result (Sum p.State (Σ a, (f a).State)) β :=
  match r with
  | .done b rest => .done b rest
  | .blocked t => .blocked (.inr ⟨a, t⟩)

private def first (p : Sampler α) (f : α → Sampler β)
    (r : Result p.State α) : Result (Sum p.State (Σ a, (f a).State)) β :=
  match r with
  | .done a rest => second p f a ((f a).run (f a).init rest)
  | .blocked t => .blocked (.inl t)

private def bindRun (p : Sampler α) (f : α → Sampler β) :
    Sum p.State (Σ a, (f a).State) → List UInt8 →
    Result (Sum p.State (Σ a, (f a).State)) β
  | .inl s, xs => first p f (p.run s xs)
  | .inr ⟨a, s⟩, xs => second p f a ((f a).run s xs)

private theorem second_feed (p : Sampler α) (f : α → Sampler β)
    (a : α) (r : Result (f a).State β) (ys : List UInt8) :
    second p f a (feed (f a).run r ys) =
      feed (bindRun p f) (second p f a r) ys := by
  cases r <;> rfl

def bind (p : Sampler α) (f : α → Sampler β) : Sampler β where
  State := Sum p.State (Σ a, (f a).State)
  init := .inl p.init
  run := bindRun p f
  chunkLaw := by
    intro s xs ys
    cases s with
    | inr t =>
      obtain ⟨a, t⟩ := t
      simp only [bindRun, (f a).chunkLaw t xs ys]
      exact second_feed p f a _ ys
    | inl t =>
      simp only [bindRun, p.chunkLaw t xs ys]
      cases h : p.run t xs with
      | blocked t' => rfl
      | done a rest =>
        simp only [feed, first, (f a).chunkLaw (f a).init rest ys]
        exact second_feed p f a _ ys

  prefixLaw := by
    intro s xs b rest h
    cases s with
    | inr t =>
      obtain ⟨a, t⟩ := t
      cases hq : (f a).run t xs with
      | blocked t' => simp [bindRun, second, hq] at h
      | done b' rest' =>
        have he : b' = b ∧ rest' = rest := by
          simpa [bindRun, second, hq] using h
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨u, hu, hrun⟩ := (f a).prefixLaw t xs b' rest' hq
        exact ⟨u, hu, by simp [bindRun, second, hrun]⟩
    | inl t =>
      cases hp : p.run t xs with
      | blocked t' => simp [bindRun, first, hp] at h
      | done a mid =>
        cases hq : (f a).run (f a).init mid with
        | blocked t' => simp [bindRun, first, second, hp, hq] at h
        | done b' rest' =>
          have he : b' = b ∧ rest' = rest := by
            simpa [bindRun, first, second, hp, hq] using h
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨u, hu, hpu⟩ := p.prefixLaw t xs a mid hp
          obtain ⟨v, hv, hqv⟩ := (f a).prefixLaw (f a).init mid b' rest' hq
          refine ⟨u ++ v, by rw [hu, hv, List.append_assoc], ?_⟩
          have he : p.run t (u ++ v) = .done a v := by
            rw [p.chunkLaw, hpu]
            rfl
          simp [bindRun, first, second, he, hqv]

instance : Monad Sampler where
  pure := Sampler.pure
  bind := Sampler.bind

/-- Direct recursion over a whole chunk; save the loop state only at its end. -/
@[specialize]
def scan (step : σ → UInt8 → Sum α σ) (s : σ) :
    List UInt8 → Result σ α
  | [] => .blocked s
  | b :: xs => match step s b with
    | .inl a => .done a xs
    | .inr t => scan step t xs

theorem scan_law (step : σ → UInt8 → Sum α σ) : ChunkLaw (scan step) := by
  intro s xs ys
  induction xs generalizing s with
  | nil => rfl
  | cons b xs ih =>
    cases h : step s b with
    | inl a => simp [scan, h, feed]
    | inr t => simpa [scan, h] using ih t

theorem scan_prefix (step : σ → UInt8 → Sum α σ) : PrefixLaw (scan step) := by
  intro s xs
  induction xs generalizing s with
  | nil => intro a rest h; contradiction
  | cons b xs ih =>
    intro a rest h
    cases hs : step s b with
    | inl v =>
      simp [scan, hs] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[b], rfl, by simp [scan, hs]⟩
    | inr t =>
      obtain ⟨u, hu, hr⟩ := ih t a rest (by simpa [scan, hs] using h)
      exact ⟨b :: u, by simp [hu], by simpa [scan, hs] using hr⟩

def loop (step : σ → UInt8 → Sum α σ) (s : σ) : Sampler α :=
  ⟨σ, s, scan step, scan_law step, scan_prefix step⟩

end Sampler

/-- Many chunk boundaries, one logical run. -/
def runChunks (p : Sampler α) (r : Result p.State α) :
    List (List UInt8) → Result p.State α
  | [] => r
  | xs :: xss => runChunks p (feed p.run r xs) xss

theorem runChunks_eq (p : Sampler α) (s : p.State) (pre : List UInt8)
    (chunks : List (List UInt8)) :
    runChunks p (p.run s pre) chunks = p.run s (pre ++ chunks.flatten) := by
  induction chunks generalizing pre with
  | nil => simp [runChunks]
  | cons xs xss ih =>
    simp only [runChunks]
    rw [← p.chunkLaw s pre xs, ih]
    simp [List.append_assoc]

#print axioms Sampler.bind
#print axioms Sampler.scan_law

end OpenDP.Chunked
