import OpenDP.Measurements.Gaussian
import OpenDP.Samplers.CanonicalFast

open OpenDP.Compact
open OpenDP.Compact.Sampler

/-- Measure the actual native sampler with amortized OS entropy reads.
    Keep the input scale fixed and retain unused entropy between draws. -/
def bench (label : String) (p : Sampler Int) (n : Nat) : IO Unit := do
  let h ← IO.FS.Handle.mk "/dev/urandom" .read
  let mut c : Cursor := ⟨ByteArray.empty, 0, Nat.zero_le _⟩
  let mut checksum : Int := 0
  let start ← IO.monoNanosNow
  for _ in [:n] do
    let (x, next) ← p.runBuffered h c
    c := next
    checksum := checksum + x
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"{label}: {elapsed/n} ns/draw ({n} draws), checksum {checksum}"

def benchScale (num den : Nat) (hn : 0 < num) (hd : 0 < den) : IO Unit := do
  bench s!"Laplace scale {num}/{den}" (discreteLaplace num den hn hd) 10000
  bench s!"Gaussian scale {num}/{den}" (discreteGaussian num den hn hd) 10000

def benchCanonical (a : Rat) (reference : Bool) : IO Unit := do
  let s : OpenDP.Canonical.Constraints := ⟨⟨a,0⟩,[]⟩
  let fmt := OpenDP.Numerics.release64
  let p := if reference then canonicalRelease fmt s 0 1 else fastCanonicalRelease fmt s 0 1
  let label := if reference then "reference" else "directed"
  bench s!"Canonical {label} slope {a}" (map (fun w => Int.ofNat w.toNatBits) p) 1000

def main (args : List String) : IO Unit := do
  if args == ["canonical"] then
    benchCanonical 1 true
    benchCanonical 1 false
    benchCanonical (1/1000000000000) false
    return
  benchScale 1 10 (by decide) (by decide)
  benchScale 1 1 (by decide) (by decide)
  benchScale 1000 1 (by decide) (by decide)
  benchScale (2^40) 1 (by decide) (by decide)
  benchScale (2^100+1) (2^60) (by decide) (by decide)
  benchCanonical 1 true
  benchCanonical 1 false
  benchCanonical (1/1000000000000) false
