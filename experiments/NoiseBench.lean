import OpenDP.Measurements.Gaussian
import OpenDP.Samplers.Bulk
import OpenDP.Samplers.DirectCheckpoint

open OpenDP.Compact
open OpenDP.Compact.Sampler

def timeDraws (label : String) (p : Sampler Int) (n : Nat) : IO Unit := do
  let h ← IO.FS.Handle.mk "/dev/urandom" .read
  let mut c : Cursor := ⟨ByteArray.empty,0,Nat.zero_le _⟩
  let mut checksum : Int := 0
  let start ← IO.monoNanosNow
  for _ in [:n] do
    let (a,d) ← p.runBuffered h c
    c := d
    checksum := checksum+a
  IO.println s!"{label} {((← IO.monoNanosNow)-start)/n} ns/draw, checksum {checksum}"

def timeVector (label : String) (p : Sampler Int) (n reps : Nat) : IO Unit := do
  let h ← IO.FS.Handle.mk "/dev/urandom" .read
  let mut c : Cursor := ⟨ByteArray.empty,0,Nat.zero_le _⟩
  let mut checksum : Int := 0
  let inputs := List.replicate n ()
  let sampler := DirectCheckpoint.foldl (fun acc (_ : Unit) =>
    DirectCheckpoint.atomic (Sampler.map (fun a => a::acc) p)) ([] : List Int) inputs
  let start ← IO.monoNanosNow
  for _ in [:reps] do
    let (rev,d) ← sampler.runBuffered h c
    let xs := rev.reverse
    c := d
    unless xs.length == n do throw (IO.userError "vector length mismatch")
    checksum := checksum+xs.sum
  IO.println s!"{label} {n}: {((← IO.monoNanosNow)-start)/(n*reps)} ns/coordinate, checksum {checksum}"

def benchScale (num den : Nat) (hn : 0 < num) (hd : 0 < den) : IO Unit := do
  let lap := discreteLaplace num den hn hd
  let gau := discreteGaussian num den hn hd
  for (label,p) in [(s!"Laplace {num}/{den}",lap),(s!"Gaussian {num}/{den}",gau)] do
    timeDraws label p 20000
    for n in [2048,32768] do
      timeVector label p n (max 2 (65536/n))

def main : IO Unit := do
  benchScale 1 10 (by decide) (by decide)
  benchScale 1 1 (by decide) (by decide)
  benchScale 1000 1 (by decide) (by decide)
