import OpenDP.Samplers.Checkpoint
import OpenDP.Samplers.Bulk
import OpenDP.Measurements.Gaussian

open OpenDP.Compact
open OpenDP.Compact.Sampler
open OpenDP.Sampling (Byte)

def emptyCursor : Cursor := ⟨ByteArray.empty,0,Nat.zero_le _⟩

-- Time the same runtime and entropy source for each variant.
def timeDraws (label : String) (draw : IO.FS.Handle → Cursor → IO (Int × Cursor))
    (n : Nat) : IO Unit := do
  let h ← IO.FS.Handle.mk "/dev/urandom" .read
  let mut c := emptyCursor
  let mut checksum : Int := 0
  let start ← IO.monoNanosNow
  for _ in [:n] do
    let (x,d) ← draw h c
    c := d
    checksum := checksum + x
  IO.println s!"{label}: {((← IO.monoNanosNow)-start)/n} ns/draw, checksum {checksum}"

def compareScalar (label : String) (p : Sampler Int) : IO Unit := do
  let q := Checkpoint.atomic p
  timeDraws (label ++ " baseline") p.runBuffered 20000
  timeDraws (label ++ " atomic checkpoint") q.runBuffered 20000

-- This construction intentionally uses the same product shape as iid.
def checkpointIid (p : Checkpoint Int) : Nat → Checkpoint (List Int)
  | 0 => Checkpoint.atomic (Sampler.pure [])
  | n+1 => p.bind fun a => (checkpointIid p n).bind fun as =>
    Checkpoint.atomic (Sampler.pure (a::as))

def timeVector (label : String)
    (draw : IO.FS.Handle → Cursor → IO (List Int × Cursor)) (n : Nat) : IO Unit := do
  let h ← IO.FS.Handle.mk "/dev/urandom" .read
  let start ← IO.monoNanosNow
  let mut c := emptyCursor
  let mut checksum : Int := 0
  for _ in [:10] do
    let (xs,d) ← draw h c
    c := d
    unless xs.length == n do throw (IO.userError "vector length mismatch")
    checksum := checksum + xs.sum
  IO.println s!"{label}: {((← IO.monoNanosNow)-start)/(10*n)} ns/coordinate, checksum {checksum}"

def main : IO Unit := do
  let lap := discreteLaplace 1 1 (by decide) (by decide)
  let gauss := discreteGaussian 1 1 (by decide) (by decide)
  compareScalar "Laplace" lap
  compareScalar "Gaussian" gauss
  let n := 2048
  let xs := List.replicate n ()
  let p := Sampler.traverse (fun _ => gauss) xs
  let q := checkpointIid (Checkpoint.atomic gauss) n
  timeVector "Gaussian vector baseline" p.runBuffered n
  timeVector "Gaussian vector bulk" (runBufferedTraverse (fun _ => gauss) xs) n
  timeVector "Gaussian vector checkpoint" q.runBuffered n
