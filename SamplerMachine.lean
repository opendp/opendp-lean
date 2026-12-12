import Std

set_option warningAsError true

namespace OpenDP.SamplerMachine

/-- One total transition. Only byte requests consume entropy. -/
inductive Step (σ α : Type) where
  | done : α → Step σ α
  | next : σ → Step σ α
  | byte : (UInt8 → σ) → Step σ α

structure Sampler (α : Type) where
  State : Type
  init : State
  step : State → Step State α

namespace Sampler

def pure (a : α) : Sampler α :=
  ⟨Unit, (), fun _ => .done a⟩

def byte : Sampler UInt8 :=
  ⟨Option UInt8, none, fun s =>
    match s with
    | none => .byte some
    | some b => .done b⟩

/-- Sequence without exposing state or introducing a syntax tree. -/
def bind (p : Sampler α) (f : α → Sampler β) : Sampler β where
  State := Sum p.State (Σ a, (f a).State)
  init := .inl p.init
  step s := match s with
    | .inl x => match p.step x with
      | .done a => .next (.inr ⟨a, (f a).init⟩)
      | .next x' => .next (.inl x')
      | .byte k => .byte (fun b => .inl (k b))
    | .inr ⟨a, x⟩ => match (f a).step x with
      | .done b => .done b
      | .next x' => .next (.inr ⟨a, x'⟩)
      | .byte k => .byte (fun b => .inr ⟨a, k b⟩)

instance : Monad Sampler where
  pure := Sampler.pure
  bind := Sampler.bind

/-- A loop may perform any number of deterministic or random transitions. -/
def loop (body : σ → Sampler (Sum α σ)) (initial : σ) : Sampler α where
  State := Σ s, (body s).State
  init := ⟨initial, (body initial).init⟩
  step x := match x with
    | ⟨s, t⟩ => match (body s).step t with
      | .done (.inl a) => .done a
      | .done (.inr s') => .next ⟨s', (body s').init⟩
      | .next t' => .next ⟨s, t'⟩
      | .byte k => .byte (fun b => ⟨s, k b⟩)

end Sampler

inductive Status (σ α : Type) where
  | done : α → Status σ α
  | paused : σ → Status σ α
  | blocked : σ → Status σ α

/-- Total bounded execution. A blocked byte request has not changed state;
    resuming never reruns an already consumed prefix. -/
def runFor (step : σ → Step σ α) :
    Nat → σ → List UInt8 → Status σ α × List UInt8
  | 0, s, xs => (.paused s, xs)
  | n+1, s, xs =>
    match step s with
    | .done a => (.done a, xs)
    | .next t => runFor step n t xs
    | .byte k => match xs with
      | [] => (.blocked s, [])
      | b :: rest => runFor step n (k b) rest

def resume (step : σ → Step σ α) (n : Nat) :
    Status σ α × List UInt8 → Status σ α × List UInt8
  | (.paused s, xs) => runFor step n s xs
  | result => result

/-- Splitting a computation into time slices does not change its result. -/
theorem runFor_add (step : σ → Step σ α) (m n : Nat) (s : σ) (xs : List UInt8) :
    runFor step (m+n) s xs = resume step n (runFor step m s xs) := by
  induction m generalizing s xs with
  | zero => simp [runFor, resume]
  | succ m ih =>
    rw [Nat.succ_add]
    cases h : step s with
    | done a => simp [runFor, h, resume]
    | next t => simpa [runFor, h] using ih t xs
    | byte k =>
      cases xs with
      | nil => simp [runFor, h, resume]
      | cons b rest => simpa [runFor, h] using ih (k b) rest

/-- Logical execution on precisely the consumed byte prefix. -/
inductive Returns (step : σ → Step σ α) : σ → List UInt8 → α → Prop where
  | done (h : step s = .done a) : Returns step s [] a
  | next (h : step s = .next t) (r : Returns step t xs a) : Returns step s xs a
  | byte (h : step s = .byte k) (r : Returns step (k b) xs a) :
      Returns step s (b :: xs) a

/-- A successful bounded execution exhibits a logical terminating trace. -/
theorem runFor_sound (step : σ → Step σ α) (n : Nat) (s : σ)
    (xs : List UInt8) (a : α) (rest : List UInt8)
    (h : runFor step n s xs = (.done a, rest)) :
    ∃ used, xs = used ++ rest ∧ Returns step s used a := by
  induction n generalizing s xs with
  | zero => simp [runFor] at h
  | succ n ih =>
    cases hs : step s with
    | done b =>
      simp [runFor, hs] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, .done hs⟩
    | next t =>
      obtain ⟨used, he, hr⟩ := ih t xs (by simpa [runFor, hs] using h)
      exact ⟨used, he, .next hs hr⟩
    | byte k =>
      cases xs with
      | nil => simp [runFor, hs] at h
      | cons b bs =>
        obtain ⟨used, he, hr⟩ := ih (k b) bs (by simpa [runFor, hs] using h)
        exact ⟨b :: used, by simp [he], .byte hs hr⟩

/-- Every terminating trace executes successfully with enough fuel, regardless
    of the unconsumed suffix. -/
theorem runFor_complete {step : σ → Step σ α} (h : Returns step s used a) :
    ∃ n, ∀ rest, runFor step n s (used ++ rest) = (.done a, rest) := by
  induction h with
  | done hs => exact ⟨1, fun rest => by simp [runFor, hs]⟩
  | next hs _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n+1, fun rest => by simpa [runFor, hs] using hn rest⟩
  | byte hs _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n+1, fun rest => by simpa [runFor, hs] using hn rest⟩

/-- IO is only a driver for the same total function used in proofs. Refill
    must supply fresh bytes or raise an error, never return an empty chunk. -/
def runIO (p : Sampler α) (refill : IO (List UInt8)) : IO α := do
  let mut s := p.init
  let mut xs : List UInt8 := []
  repeat
    let (status, rest) := runFor p.step 4096 s xs
    xs := rest
    match status with
    | .done a => return a
    | .paused t => s := t
    | .blocked t =>
      s := t
      xs ← refill
      if xs.isEmpty then throw (IO.userError "empty entropy buffer")

#print axioms runFor_add
#print axioms runFor_sound
#print axioms runFor_complete

end OpenDP.SamplerMachine
