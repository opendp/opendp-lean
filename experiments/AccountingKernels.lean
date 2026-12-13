import OpenDP
import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Addition

open OpenDP
open FloatLib.Floats.Formats.BinaryInterchange

-- Compare the original kernel against the candidate on the same runner.
-- Both use the same exact binary64 inputs; retain a final checksum.
def directedAdd (x y : Numerics.Binary64) : Numerics.Binary64 :=
  if Model.isFinite x && Model.isFinite y then
    let z := Model.add x y (mode := .up)
    if Model.isNaN z then Model.posInf FloatFormat.binary64 else z
  else Model.posInf FloatFormat.binary64

def benchAdd (label : String)
    (add : Numerics.Binary64 → Numerics.Binary64 → Numerics.Binary64) : IO Unit := do
  let grid := (Array.range 128).map fun i =>
    Numerics.roundUp (((i+1 : Nat) : Rat)^2 / 1000000)
  let start ← IO.monoNanosNow
  let mut acc := grid
  for _ in [:1023] do
    acc := acc.mapIdx fun i x => add x grid[i]!
  let stop ← IO.monoNanosNow
  IO.println s!"{label} ns={stop-start} endpoint_bits={acc[0]!.toNatBits},{acc[127]!.toNatBits}"

def benchRational (n : Nat) (heterogeneous : Bool) : IO Unit := do
  let start ← IO.monoNanosNow
  let mut rho : Rat := 0
  let mut delta : Rat := 0
  for i in [:n] do
    let scale : Rat := if heterogeneous then (i+3 : Nat) else 100
    let d : Rat := if heterogeneous then 1 / (10000+i : Nat) else 1/10000
    rho := rho + 1/(2*scale^2)
    delta := productSlack delta d
  let stop ← IO.monoNanosNow
  IO.println s!"n={n} heterogeneous={heterogeneous} ns={stop-start} rho_den_bits={Nat.log2 rho.den+1} delta_den_bits={Nat.log2 delta.den+1}"

def main : IO Unit := do
  benchAdd "rational add" addRenyi
  benchAdd "directed add" directedAdd
  for n in [128,1024,4096] do
    benchRational n false
    benchRational n true
