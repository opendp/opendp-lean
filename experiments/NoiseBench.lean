import OpenDP.Measurements.Gaussian
import OpenDP.Samplers.Bulk

open OpenDP.Compact
open OpenDP.Compact.Sampler

def direct (p : X → Sampler A) (xs : List X) : Sampler (List A) :=
  Sampler.map List.reverse (Sampler.foldl (fun acc x => Sampler.map (fun a => a::acc) (p x)) [] xs)

def timeVector (label : String) (p : Nat → Sampler Int) (n reps : Nat)
    (indexed : Bool) : IO Unit := do
  let h ← IO.FS.Handle.mk "/dev/urandom" .read
  let mut c : Cursor := ⟨ByteArray.empty,0,Nat.zero_le _⟩
  let mut checksum : Int := 0
  let inputs := List.range n
  let start ← IO.monoNanosNow
  for r in [:reps] do
    let f := fun i => Sampler.map (· + Int.ofNat r) (p i)
    let sampler := if indexed then traverse f inputs else direct f inputs
    let (xs,d) ← sampler.runBuffered h c
    c := d
    unless xs.length == n do throw (IO.userError "vector length mismatch")
    checksum := checksum+xs.sum
  IO.println s!"{label} {n} {if indexed then "indexed" else "direct"}: {((← IO.monoNanosNow)-start)/(n*reps)} ns/coordinate, checksum {checksum}"

def main : IO Unit := do
  for (label,p) in [("pure",fun i => Sampler.pure (Int.ofNat i)),
      ("Laplace",fun _ => discreteLaplace 1 1 (by decide) (by decide)),
      ("Gaussian",fun _ => discreteGaussian 1 1 (by decide) (by decide))] do
    for n in [2048,32768,262144] do
      let reps := max 2 (262144/n)
      for r in [:3] do
        timeVector label p n reps (r % 2 == 1)
        timeVector label p n reps (r % 2 == 0)
