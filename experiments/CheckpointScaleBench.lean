import OpenDP.Samplers.DirectCheckpoint

open OpenDP.Compact

/-- A cheap draw isolates traversal overhead from the distribution's cost. -/
def draw : DirectCheckpoint Nat :=
  (DirectCheckpoint.atomic Sampler.byte).bind fun b =>
    DirectCheckpoint.atomic (Sampler.pure b.val)

/-- Ordinary right-associated binds with a tail accumulator. -/
def linear (p : DirectCheckpoint Nat) : Nat → Nat → DirectCheckpoint Nat
  | 0, acc => DirectCheckpoint.atomic (Sampler.pure acc)
  | n+1, acc => p.bind fun a => linear p n (acc+a)

/-- Equal work but logarithmic bind nesting. The result is a checksum,
    so no output list concatenation confounds this comparison. -/
def balanced (p : DirectCheckpoint Nat) : Nat → DirectCheckpoint Nat
  | 0 => p
  | n+1 =>
    let q := balanced p n
    q.bind fun a => q.bind fun b => DirectCheckpoint.atomic (Sampler.pure (a+b))

def timeDraws (label : String) (n : Nat) (p : DirectCheckpoint Nat) : IO Unit := do
  let h ← IO.FS.Handle.mk "/dev/urandom" .read
  let mut c : Cursor := ⟨ByteArray.empty,0,Nat.zero_le _⟩
  let start ← IO.monoNanosNow
  let mut checksum : Nat := 0
  for _ in [:4] do
    let (a,d) ← p.runBuffered h c
    c := d
    unless a ≤ 255*n do throw (IO.userError "checksum outside expected range")
    checksum := checksum + a
  IO.println s!"{label}: {n} bytes, {((← IO.monoNanosNow)-start)/(4*n)} ns/byte, checksum {checksum}"

def iterative (p : DirectCheckpoint Nat) (n : Nat) : DirectCheckpoint Nat :=
  DirectCheckpoint.foldl (fun acc (_ : Unit) => p.bind fun a =>
    DirectCheckpoint.atomic (Sampler.pure (acc+a))) 0 (List.replicate n ())

def main : IO Unit := do
  for k in [8,10,12,14,18,20] do
    let n := 2^k
    timeDraws "balanced" n (balanced draw k)
    if k ≤ 14 then
      timeDraws "linear" n (linear draw n 0)
    timeDraws "iterative" n (iterative draw n)
