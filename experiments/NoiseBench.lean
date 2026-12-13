import OpenDP.Measurements.Laplace

open OpenDP.Compact
open OpenDP.Compact.Sampler

/-- Measure the actual native sampler with amortized OS entropy reads.
    Keep the input scale fixed and retain unused entropy between draws. -/
def bench (num den : Nat) (hn : 0 < num) (hd : 0 < den) (n : Nat) : IO Unit := do
  let p := discreteLaplace num den hn hd
  let h ← IO.FS.Handle.mk "/dev/urandom" .read
  let mut c : Cursor := ⟨ByteArray.empty, 0, Nat.zero_le _⟩
  let mut checksum : Int := 0
  let start ← IO.monoNanosNow
  for _ in [:n] do
    let (x, next) ← p.runBuffered h c
    c := next
    checksum := checksum + x
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"Laplace scale {num}/{den}: {elapsed/n} ns/draw ({n} draws), checksum {checksum}"

def main : IO Unit := do
  bench 1 10 (by decide) (by decide) 10000
  bench 1 1 (by decide) (by decide) 10000
  bench 1000 1 (by decide) (by decide) 10000
  bench (2^40) 1 (by decide) (by decide) 10000
