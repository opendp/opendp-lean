import ChunkedSampler

set_option warningAsError true

namespace OpenDP.ByteSampler

/-- A total deterministic transducer: a completed value or a suspended state
    requesting exactly one more byte. Deterministic computation is ordinary Lean. -/
structure Sampler (α : Type) where
  State : Type
  init : Sum α State
  step : State → UInt8 → Sum α State

namespace Sampler

def pure (a : α) : Sampler α := ⟨Empty, .inl a, nofun⟩

def byte : Sampler UInt8 := ⟨Unit, .inr (), fun _ b => .inl b⟩

private def second (p : Sampler α) (f : α → Sampler β) (a : α) :
    Sum β (f a).State → Sum β (Sum p.State (Σ a, (f a).State))
  | .inl b => .inl b
  | .inr t => .inr (.inr ⟨a,t⟩)

private def first (p : Sampler α) (f : α → Sampler β) :
    Sum α p.State → Sum β (Sum p.State (Σ a, (f a).State))
  | .inl a => second p f a (f a).init
  | .inr s => .inr (.inl s)

def bind (p : Sampler α) (f : α → Sampler β) : Sampler β where
  State := Sum p.State (Σ a, (f a).State)
  init := first p f p.init
  step s b := match s with
    | .inl t => first p f (p.step t b)
    | .inr ⟨a,t⟩ => second p f a ((f a).step t b)

instance : Monad Sampler where
  pure := Sampler.pure
  bind := Sampler.bind

/-- No iteration may request another iteration without consuming entropy.
    Immediate successful termination is allowed. -/
def Progress (body : σ → Sampler (Sum α σ)) : Prop :=
  ∀ s t, (body s).init ≠ .inl (.inr t)

private def start (body : σ → Sampler (Sum α σ)) (h : Progress body)
    (s : σ) : Sum α (Σ s, (body s).State) :=
  match he : (body s).init with
  | .inl (.inl a) => .inl a
  | .inl (.inr t) => False.elim (h s t he)
  | .inr t => .inr ⟨s,t⟩

def iterate (body : σ → Sampler (Sum α σ)) (h : Progress body)
    (initial : σ) : Sampler α where
  State := Σ s, (body s).State
  init := start body h initial
  step s b := match s with
    | ⟨t,u⟩ => match (body t).step u b with
      | .inl (.inl a) => .inl a
      | .inl (.inr t') => start body h t'
      | .inr u' => .inr ⟨t,u'⟩

def scan (step : σ → UInt8 → Sum α σ) (s : σ) : Sampler α :=
  ⟨σ, .inr s, step⟩

/-- All transducers inherit the chunk and prefix proofs from scan. -/
def toChunked (p : Sampler α) : OpenDP.Chunked.Sampler α where
  State := Sum α p.State
  init := p.init
  run s xs := match s with
    | .inl a => .done a xs
    | .inr t => match OpenDP.Chunked.Sampler.scan p.step t xs with
      | .done a rest => .done a rest
      | .blocked u => .blocked (.inr u)
  chunkLaw := by
    intro s xs ys
    cases s with
    | inl a => rfl
    | inr t =>
      have h := OpenDP.Chunked.Sampler.scan_law p.step t xs ys
      change OpenDP.Chunked.Sampler.scan p.step t (xs ++ ys) = _ at h
      simp only [h]
      cases he : OpenDP.Chunked.Sampler.scan p.step t xs <;>
        simp [OpenDP.Chunked.feed]
  prefixLaw := by
    intro s xs a rest h
    cases s with
    | inl b =>
      change OpenDP.Chunked.Result.done b xs = .done a rest at h
      cases h
      exact ⟨[], rfl, rfl⟩
    | inr t =>
      cases he : OpenDP.Chunked.Sampler.scan p.step t xs with
      | blocked u => simp [he] at h
      | done b rem =>
        simp [he] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨used, hu, hr⟩ := OpenDP.Chunked.Sampler.scan_prefix p.step t xs b rem he
        exact ⟨used, hu, by simp [hr]⟩

end Sampler

#print axioms Sampler.toChunked

end OpenDP.ByteSampler
