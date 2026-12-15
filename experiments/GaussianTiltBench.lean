import OpenDP.Samplers.Gaussian
import OpenDP.Samplers.Staircase

open OpenDP.Compact
open OpenDP.Compact.Sampler

-- Benchmark-only candidate. The current Gaussian completes the square
-- against a fused sign/magnitude proposal; this version uses the existing
-- discrete Laplace proposal and the same exponential acceptance cost.
def tiltedGaussian (num den : Nat) (hn : 0 < num) (hd : 0 < den) : Sampler Int :=
  let t := num/den+1
  expTilt (discreteLaplace t 1 (Nat.succ_pos _) (by decide))
    (fun z => let a := (((z.natAbs*t*den*den : Nat) : Int) - ((num*num : Nat) : Int)).natAbs
              a*a)
    (2*num*num*t*t*den*den) (by positivity)

private def bench (label : String) (p : Sampler Int) (bytes : ByteArray)
    (count : Nat) : IO Unit := do
  let mut c : Cursor := ⟨bytes,0,Nat.zero_le _⟩
  let mut checksum : Int := 0
  let start ← IO.monoNanosNow
  for _ in [:count] do
    match p.run c with
    | none => throw (IO.userError "benchmark exhausted entropy")
    | some (z,d) =>
      checksum := checksum+z
      c := d
  let stop ← IO.monoNanosNow
  IO.println s!"{label}: ns/draw={(stop-start)/count} bytes/draw={c.pos.toFloat/count.toFloat} checksum={checksum}"

def main : IO Unit := do
  let mut bytes := ByteArray.empty
  for _ in [:1048576] do
    bytes := bytes.push (UInt8.ofNat (← IO.rand 0 255))
  for (num,den) in [(1,16),(1,1),(16,1),(1024,1)] do
    if hn : 0 < num then
      if hd : 0 < den then
        for trial in [:3] do
          IO.println s!"scale={num}/{den} trial={trial}"
          bench "fused" (discreteGaussian num den hn hd) bytes 4096
          bench "tilted" (tiltedGaussian num den hn hd) bytes 4096
