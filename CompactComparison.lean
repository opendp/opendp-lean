import Std
import Init.Internal.Order.MonadTail

set_option warningAsError true

namespace OpenDP.Compact

/-- A noncopying cursor on a compact entropy buffer. In benchmarks the buffer
    is a preallocated scripted source; end limits the currently supplied prefix. -/
structure Cursor where
  bytes : ByteArray
  pos : Nat
  stop : Nat

def Cursor.remaining (c : Cursor) : Nat := c.stop - c.pos

def Cursor.read (c : Cursor) : Option (UInt8 × Cursor) :=
  if h : c.pos < c.stop ∧ c.pos < c.bytes.size then
    some (c.bytes[c.pos]'h.2, { c with pos := c.pos+1 })
  else none

theorem read_progress (c d : Cursor) (b : UInt8) (h : c.read = some (b,d)) :
    d.remaining < c.remaining ∧ d.bytes = c.bytes ∧ d.stop = c.stop := by
  unfold Cursor.read at h
  split at h
  next hlt =>
    cases h
    simp [Cursor.remaining]
    omega
  next => contradiction

abbrev Tape := StateT Cursor Option

def draw : Tape UInt8 := Cursor.read

/-- Bounded execution is total. A continuing attempt must consume entropy.
    Fuel is not a production cap: start with the number of available bytes + 1.
    Progress of the specific benchmark bodies is an outstanding proof. -/
@[specialize]
def tapeLoop (body : σ → Tape (Sum α σ)) :
    Nat → σ → Tape α
  | 0, _ => fun _ => none
  | n+1, s => fun c => do
    let (r,d) ← body s c
    match r with
    | .inl a => some (a,d)
    | .inr t => tapeLoop body n t d

@[specialize]
def loop (body : σ → Tape (Sum α σ)) (s : σ) : Tape α :=
  fun c => tapeLoop body (c.remaining+1) s c

/-- Exact geometric(1/2), counting failures. -/
def geom : Tape Nat := loop (fun n => do
  let b ← draw
  return if b < 128 then .inl n else .inr (n+1)) 0

def laplace : Tape Int := do
  let x ← geom
  let y ← geom
  return (x : Int) - (y : Int)

/-- Accept with probability 2^(-k), stopping at the first failed bit. -/
def accept : Nat → Tape Bool
  | 0 => pure true
  | k+1 => do
    let b ← draw
    if b < 128 then accept k else pure false

/-- Discrete Gaussian with mass proportional to 2^(-z^2), using the difference
    of independent geometrics as proposal and exact dyadic rejection. -/
def gaussianAttempt (_ : Unit) : Tape (Sum Int Unit) := do
  let z ← laplace
  let k := z.natAbs
  if ← accept (k*k-k) then return .inl z
  else return .inr ()

def gaussian : Tape Int := loop gaussianAttempt ()

/-- Compact resumable machine, only returns at chunk exhaustion or completion.
    State transitions use ordinary terminating Lean functions. -/
inductive Result (σ α : Type) where
  | done : α → Cursor → Result σ α
  | blocked : σ → Result σ α

structure Chunk (α : Type) where
  State : Type
  init : State
  run : State → Cursor → Result State α

namespace Chunk

def pure (a : α) : Chunk α := ⟨Unit, (), fun _ c => .done a c⟩

def byte : Chunk UInt8 := ⟨Unit, (), fun _ c =>
  match c.read with
  | none => .blocked ()
  | some (b,d) => .done b d⟩

private def second (p : Chunk α) (f : α → Chunk β) (a : α) :
    Result (f a).State β → Result (Sum p.State (Σ a, (f a).State)) β
  | .done b c => .done b c
  | .blocked t => .blocked (.inr ⟨a,t⟩)

private def first (p : Chunk α) (f : α → Chunk β) :
    Result p.State α → Result (Sum p.State (Σ a, (f a).State)) β
  | .done a c => second p f a ((f a).run (f a).init c)
  | .blocked t => .blocked (.inl t)

def bind (p : Chunk α) (f : α → Chunk β) : Chunk β where
  State := Sum p.State (Σ a, (f a).State)
  init := .inl p.init
  run s c := match s with
    | .inl t => first p f (p.run t c)
    | .inr ⟨a,t⟩ => second p f a ((f a).run t c)

instance : Monad Chunk where
  pure := Chunk.pure
  bind := Chunk.bind

/-- Direct loop across the buffer. Only its actual suspended state is saved. -/
@[specialize]
def scan (step : σ → UInt8 → Sum α σ) :
    Nat → σ → Cursor → Result σ α
  | 0, s, _ => .blocked s
  | n+1, s, c => match c.read with
    | none => .blocked s
    | some (b,d) => match step s b with
      | .inl a => .done a d
      | .inr t => scan step n t d

def scanSampler (step : σ → UInt8 → Sum α σ) (s : σ) : Chunk α :=
  ⟨σ, s, fun t c => scan step c.remaining t c⟩

/-- Loop over a compositional body, not one byte at a time. For this experiment
    fuel is bounded by the buffer; verify progress before making this public. -/
def iterateRun (body : σ → Chunk (Sum α σ)) :
    Nat → (Σ s, (body s).State) → Cursor → Result (Σ s, (body s).State) α
  | 0, s, _ => .blocked s
  | n+1, ⟨s,t⟩, c => match (body s).run t c with
    | .blocked u => .blocked ⟨s,u⟩
    | .done (.inl a) d => .done a d
    | .done (.inr s') d => iterateRun body n ⟨s',(body s').init⟩ d

def iterate (body : σ → Chunk (Sum α σ)) (s : σ) : Chunk α :=
  ⟨Σ s, (body s).State, ⟨s,(body s).init⟩,
    fun t c => iterateRun body (c.remaining+2) t c⟩

end Chunk

def cGeom : Chunk Nat := Chunk.scanSampler
  (fun n b => if b < 128 then .inl n else .inr (n+1)) 0

def cLaplace : Chunk Int := do
  let x ← cGeom
  let y ← cGeom
  return (x : Int) - (y : Int)

/-- State is the number of successful bits still required. -/
def cAccept (k : Nat) : Chunk Bool :=
  ⟨Nat, k, fun n c => if n == 0 then .done true c
    else Chunk.scan (fun j b =>
      if b ≥ 128 then .inl false
      else if j == 1 then .inl true else .inr (j-1)) c.remaining n c⟩

def cGaussian : Chunk Int := Chunk.iterate (fun (_ : Unit) => do
  let z ← cLaplace
  let k := z.natAbs
  if ← cAccept (k*k-k) then return .inl z
  else return .inr ()) ()

/-- Replay only the current finite-tape sampler. A whole-buffer view models
    growth without copying; this is favorable to replay. -/
def replay (p : Tape α) (size : Nat) :
    Nat → Cursor → Option (α × Cursor)
  | 0, _ => none
  | fuel+1, c =>
    match p c with
    | some r => some r
    | none =>
      if c.stop ≥ c.bytes.size then none
      else replay p (size*2) fuel { c with stop := min c.bytes.size (c.stop+size) }

/-- Resume across a fixed-size buffer view. -/
def resume (p : Chunk α) (size : Nat) :
    Nat → p.State → Cursor → Option (α × Cursor)
  | 0, _, _ => none
  | fuel+1, s, c =>
    match p.run s c with
    | .done a d => some (a,d)
    | .blocked t =>
      if c.stop ≥ c.bytes.size then none
      else resume p size fuel t { c with pos := c.stop, stop := min c.bytes.size (c.stop+size) }

/-- Refill and replay only the active loop body. A completed rejection is
    a checkpoint; a subsequent refill cannot rerun prior proposals. -/
@[specialize]
def checkpointLoop (body : σ → Tape (Sum α σ)) (size : Nat) :
    Nat → σ → Tape α
  | 0, _ => fun _ => none
  | n+1, s => fun c => do
    let (r,d) ← replay (body s) size 64 c
    match r with
    | .inl a => some (a,d)
    | .inr t => checkpointLoop body size n t d

/-- No probabilistic correctness depends on this scripted LCG. It only produces
    varied benchmark bytes, reproducibly and outside the timed region. -/
def scripted (n : Nat) : ByteArray := Id.run do
  let mut x : UInt64 := 1729
  let mut buf := ByteArray.empty
  for _ in [:n] do
    x := x * 6364136223846793005 + 1442695040888963407
    buf := buf.push ((x >>> 56).toUInt8)
  return buf

def many (p : Cursor → Option (Int × Cursor)) :
    Nat → Cursor → Array Int → Option (Array Int × Nat)
  | 0, c, acc => some (acc, c.pos)
  | n+1, c, acc => do
    let (a,d) ← p c
    many p n d (acc.push a)

@[noinline]
def bench (name : String) (p : Cursor → Option (Int × Cursor))
    (n : Nat) (c : Cursor) (expected : Option (Array Int × Nat)) : IO Unit := do
  let start ← IO.monoNanosNow
  let actual := many p n c #[]
  unless actual == expected && actual.isSome do
    throw (IO.userError s!"{name}: output or entropy mismatch")
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"{name}: {elapsed / 1000} us"

/-- Native direct-effect baseline. This deliberately does not claim a
    correspondence theorem between the IO and pure interpretations. -/
open Lean.Order
open scoped Lean.Order

@[specialize]
def directLoop [Monad m] [MonadTail m] [Nonempty α]
    (body : σ → m (Sum α σ)) (s : σ) : m α := do
  match ← body s with
  | .inl a => pure a
  | .inr t => directLoop body t
partial_fixpoint monotonicity by
  intro f g h
  apply MonadTail.bind_mono_right
  intro x
  cases x with
  | inl a => exact Lean.Order.PartialOrder.rel_refl
  | inr t => first | exact h t | exact h

@[specialize]
def directGeom [Monad m] [MonadTail m] (byte : m UInt8) : m Nat :=
  directLoop (fun n => do
    let b ← byte
    return if b < 128 then .inl n else .inr (n+1)) 0

@[specialize]
def directLaplace [Monad m] [MonadTail m] (byte : m UInt8) : m Int := do
  let x ← directGeom byte
  let y ← directGeom byte
  return (x : Int) - (y : Int)

@[specialize]
def directAccept [Monad m] (byte : m UInt8) : Nat → m Bool
  | 0 => pure true
  | k+1 => do
    let b ← byte
    if b < 128 then directAccept byte k else pure false

@[specialize]
def directGaussian [Monad m] [MonadTail m] (byte : m UInt8) : m Int :=
  directLoop (fun (_ : Unit) => do
    let z ← directLaplace byte
    let k := z.natAbs
    if ← directAccept byte (k*k-k) then return .inl z
    else return .inr ()) ()

def ioDraw (size : Nat) : StateT Cursor IO UInt8 := fun c => do
  let c := if c.pos ≥ c.stop then
    { c with stop := min c.bytes.size (c.stop+size) } else c
  match c.read with
  | some r => pure r
  | none => throw (IO.userError "scripted entropy exhausted")

def manyIO (p : StateT Cursor IO Int) :
    Nat → Cursor → Array Int → IO (Array Int × Nat)
  | 0, c, acc => pure (acc, c.pos)
  | n+1, c, acc => do
    let (a,d) ← p c
    manyIO p n d (acc.push a)

@[noinline]
def benchIO (name : String) (p : StateT Cursor IO Int)
    (n : Nat) (c : Cursor) (expected : Option (Array Int × Nat)) : IO Unit := do
  let start ← IO.monoNanosNow
  let actual ← manyIO p n c #[]
  unless some actual == expected do
    throw (IO.userError s!"{name}: output or entropy mismatch")
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"{name}: {elapsed / 1000} us"

def main : IO Unit := do
  let bytes := scripted 2000000
  let n := 100000
  for (name, p, q) in [("Laplace", laplace, cLaplace), ("Gaussian", gaussian, cGaussian)] do
    let expected := many p n ⟨bytes,0,bytes.size⟩ #[]
    let some (_, used) := expected | throw (IO.userError "insufficient scripted source")
    IO.println s!"{name}: samples={n}, used={used}"
    bench "full compact tape" p n ⟨bytes,0,bytes.size⟩ expected
    for size in [16, 64, 4096] do
      IO.println s!"chunk size={size}"
      bench "compact replay" (replay p size 64) n ⟨bytes,0,0⟩ expected
      bench "compact chunked" (resume q size 100000 q.init) n ⟨bytes,0,0⟩ expected
      let direct := if name == "Gaussian" then directGaussian (ioDraw size)
        else directLaplace (ioDraw size)
      benchIO "direct IO" direct n ⟨bytes,0,0⟩ expected
      if name == "Gaussian" then
        bench "checkpoint replay" (checkpointLoop gaussianAttempt size 100000 ()) n ⟨bytes,0,0⟩ expected
  -- A stress workload: each rejected proposal is individually cheap, but a
  -- sample needs many proposals. Every implementation sees identical bytes.
  for rejects in [128, 512] do
    let pattern : List UInt8 := (List.replicate rejects [255,255,0,0,255]).flatten ++ [0,0]
    let n := 1000
    let bytes := (List.replicate n pattern).flatten.toByteArray
    let expected := many gaussian n ⟨bytes,0,bytes.size⟩ #[]
    unless expected == some (Array.replicate n 0, bytes.size) do
      throw (IO.userError "invalid rejection workload")
    IO.println s!"Gaussian forced rejects={rejects}, samples={n}, used={bytes.size}"
    for size in [16, 64, 4096] do
      IO.println s!"chunk size={size}"
      bench "compact replay" (replay gaussian size 64) n ⟨bytes,0,0⟩ expected
      bench "compact chunked" (resume cGaussian size 100000 cGaussian.init) n ⟨bytes,0,0⟩ expected
      bench "checkpoint replay" (checkpointLoop gaussianAttempt size 100000 ()) n ⟨bytes,0,0⟩ expected
      benchIO "direct IO" (directGaussian (ioDraw size)) n ⟨bytes,0,0⟩ expected

#print axioms read_progress
#print axioms directLoop.eq_1

end OpenDP.Compact

def main : IO Unit := OpenDP.Compact.main
