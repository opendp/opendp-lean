import SamplerMachine
import ChunkedSampler
import ByteSampler

set_option warningAsError true

open OpenDP.SamplerMachine

abbrev Tape (α : Type) := List UInt8 → Option (α × List UInt8)

/-- A restricted but total random loop: each continuing iteration consumes
    exactly one byte. No partial recursion, interpreter or suspended state. -/
def tapeLoop (step : σ → UInt8 → Sum α σ) (s : σ) : Tape α
  | [] => none
  | b :: xs => match step s b with
    | .inl a => some (a, xs)
    | .inr t => tapeLoop step t xs

theorem tapeLoop_causal (step : σ → UInt8 → Sum α σ) (s : σ)
    (xs : List UInt8) (a : α) (rest : List UInt8)
    (h : tapeLoop step s xs = some (a, rest)) :
    ∃ used, xs = used ++ rest ∧ ∀ tail,
      tapeLoop step s (used ++ tail) = some (a, tail) := by
  induction xs generalizing s with
  | nil => simp [tapeLoop] at h
  | cons b bs ih =>
    cases hs : step s b with
    | inl v =>
      simp [tapeLoop, hs] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[b], rfl, fun _ => by simp [tapeLoop, hs]⟩
    | inr t =>
      obtain ⟨used, he, hr⟩ := ih t (by simpa [tapeLoop, hs] using h)
      exact ⟨b :: used, by simp [he], fun tail => by
        simpa [tapeLoop, hs] using hr tail⟩

/-- Geometric sample with success probability 1/2. The same transition is
    used by both representations. -/
def geomStep (n : Nat) (b : UInt8) : Sum Nat Nat :=
  if b.toNat < 128 then .inl n else .inr (n+1)

def tapeLaplace : Tape Int := fun xs => do
  let (x, rest) ← tapeLoop geomStep 0 xs
  let (y, rest) ← tapeLoop geomStep 0 rest
  pure ((x : Int) - (y : Int), rest)

def machineGeom : Sampler Nat :=
  Sampler.loop (fun n => do
    let b ← Sampler.byte
    pure (geomStep n b)) 0

def machineLaplace : Sampler Int := do
  let x ← machineGeom
  let y ← machineGeom
  return (x : Int) - (y : Int)

/-- A direct state machine, for comparison with generic monadic composition. -/
inductive LaplaceState where
  | first : Nat → LaplaceState
  | second : Nat → Nat → LaplaceState
  | done : Int → LaplaceState

def directLaplace : Sampler Int :=
  ⟨LaplaceState, .first 0, fun s => match s with
    | .first n => .byte fun b =>
      match geomStep n b with
      | .inl x => .second x 0
      | .inr t => .first t
    | .second x n => .byte fun b =>
      match geomStep n b with
      | .inl y => .done ((x : Int) - (y : Int))
      | .inr t => .second x t
    | .done z => .done z⟩

def machineTape (p : Sampler Int) : Tape Int := fun xs =>
  match runFor p.step 100000 p.init xs with
  | (.done a, rest) => some (a, rest)
  | _ => none

def many (sample : Tape Int) : Nat → Int → Tape Int
  | 0, acc => fun xs => some (acc, xs)
  | n+1, acc => fun xs => do
    let (a, rest) ← sample xs
    many sample n (acc+a) rest

def bench (name : String) (sample : Tape Int) (n : Nat) (xs : List UInt8) : IO Unit := do
  let start ← IO.monoNanosNow
  let result := many sample n 0 xs
  unless result == some (-(n : Int), []) do
    throw (IO.userError s!"{name}: incorrect result")
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"{name}: {elapsed / 1000} us"

/-- A scripted entropy reservoir. The unread source represents entropy that
    has not yet been requested; unused buffered bytes carry to the next sample. -/
abbrev Reservoir := List UInt8 × List UInt8

def refill (n : Nat) (r : Reservoir) : Reservoir :=
  let (more, rest) := r.2.splitAt n
  (r.1 ++ more, rest)

/-- Replay the same prefix, geometrically extending it only on exhaustion. -/
def replay (sample : Tape Int) : Nat → Nat → Reservoir → Option (Int × Reservoir)
  | 0, _, _ => none
  | fuel+1, size, r =>
    match sample r.1 with
    | some (a, rest) => some (a, (rest, r.2))
    | none =>
      if r.2.isEmpty then none
      else replay sample fuel (size*2) (refill size r)

/-- Resume the direct machine against the same scripted entropy reservoir.
    Fixed-size refills are sufficient because consumed bytes need not be saved. -/
def resumeSample (p : Sampler Int) :
    Nat → p.State → Reservoir → Option (Int × Reservoir)
  | 0, _, _ => none
  | fuel+1, s, r =>
    match runFor p.step 4096 s r.1 with
    | (.done a, rest) => some (a, (rest, r.2))
    | (.paused t, rest) => resumeSample p fuel t (rest, r.2)
    | (.blocked t, rest) =>
      if r.2.isEmpty then none
      else resumeSample p fuel t (refill 64 (rest, r.2))

def manyBuffered (sample : Reservoir → Option (Int × Reservoir)) :
    Nat → Int → Reservoir → Option (Int × Reservoir)
  | 0, acc, r => some (acc, r)
  | n+1, acc, r => do
    let (a, rest) ← sample r
    manyBuffered sample n (acc+a) rest

def benchBuffered (name : String) (sample : Reservoir → Option (Int × Reservoir))
    (n : Nat) (xs : List UInt8) : IO Unit := do
  let start ← IO.monoNanosNow
  let result := manyBuffered sample n 0 ([], xs)
  unless result == some (-(n : Int), ([], [])) do
    throw (IO.userError s!"{name}: incorrect result or consumption")
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"{name}: {elapsed / 1000} us"

def chunkGeom : OpenDP.Chunked.Sampler Nat :=
  OpenDP.Chunked.Sampler.loop geomStep 0

def chunkLaplace : OpenDP.Chunked.Sampler Int := do
  let x ← chunkGeom
  let y ← chunkGeom
  return (x : Int) - (y : Int)

def chunkSample (p : OpenDP.Chunked.Sampler Int) :
    Nat → p.State → Reservoir → Option (Int × Reservoir)
  | 0, _, _ => none
  | fuel+1, s, r =>
    match p.run s r.1 with
    | .done a rest => some (a, (rest, r.2))
    | .blocked t =>
      if r.2.isEmpty then none
      else chunkSample p fuel t (refill 64 ([], r.2))

def byteGeom : OpenDP.ByteSampler.Sampler Nat :=
  OpenDP.ByteSampler.Sampler.scan geomStep 0

def byteLaplace : OpenDP.Chunked.Sampler Int :=
  OpenDP.ByteSampler.Sampler.toChunked (do
    let x ← byteGeom
    let y ← byteGeom
    return (x : Int) - (y : Int))

/-- Multi-byte rejection example with a generic monadic loop. Draw a uniform
    integer in [0,32769) by rejecting the upper part of a two-byte word. -/
def uniformBody (_ : Unit) : OpenDP.ByteSampler.Sampler (Sum Nat Unit) := do
  let hi ← OpenDP.ByteSampler.Sampler.byte
  let lo ← OpenDP.ByteSampler.Sampler.byte
  let n := hi.toNat * 256 + lo.toNat
  return if n < 32769 then .inl n else .inr ()

def uniformWord : OpenDP.Chunked.Sampler Nat :=
  (OpenDP.ByteSampler.Sampler.iterate uniformBody (by
    intro s t h
    contradiction) ()).toChunked

def checkUniform : IO Unit := do
  -- Split both rejected and accepted words across chunk boundaries.
  let p := uniformWord
  let r := OpenDP.Chunked.runChunks p (p.run p.init []) [[255], [255,128], [0,42]]
  match r with
  | .done a rest =>
    unless a == 32768 && rest == [42] do
      throw (IO.userError "wrong uniform result or remaining bytes")
  | .blocked _ => throw (IO.userError "uniform sampler failed to finish")

def main : IO Unit := do
  checkUniform
  -- Fixed scripted tape, not a statistical test. Vary rejection length and
  -- compare identical outputs and entropy consumption. No entropy IO timed.
  for rejections in [0, 4, 64, 512] do
    let pattern : List UInt8 := List.replicate rejections 255 ++ [0] ++
      List.replicate (rejections+1) 255 ++ [0]
    let n := min 50000 (500000 / pattern.length)
    let xs := (List.replicate n pattern).flatten
    IO.println s!"rejections={rejections}, samples={n}, bytes={xs.length}"
    bench "total tape" tapeLaplace n xs
    bench "direct machine" (machineTape directLaplace) n xs
    bench "generic machine" (machineTape machineLaplace) n xs
    benchBuffered "buffered replay" (replay tapeLaplace 64 64) n xs
    benchBuffered "buffered direct machine" (resumeSample directLaplace 100000 directLaplace.init) n xs
    benchBuffered "buffered chunked monad" (chunkSample chunkLaplace 100000 chunkLaplace.init) n xs
    benchBuffered "buffered byte transducer" (chunkSample byteLaplace 100000 byteLaplace.init) n xs

#print axioms tapeLoop_causal
