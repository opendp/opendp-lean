import OpenDP.Numerics

open OpenDP.Numerics
open FloatLib.Floats.Formats.BinaryInterchange

def search (rho eps : Float) : Float := Id.run do
  let mut best := 2.0
  let mut score := Float.inf
  for i in [:256] do
    let a := 1 + Float.exp2 ((i.toUInt64.toFloat - 128) / 8)
    if a > 1 then
      let b := fixedOrder approximate a (rho*a) eps
      if b < score then
        best := a
        score := b
  return best

def main : IO Unit := do
  let lap := laplaceEpsilon 1 3
  IO.println s!"Laplace epsilon 1/3 upper: {toFloat lap}, bits={lap.toNatBits}"
  unless lap.toNatBits == 0x3fd5555555555556 do
    throw (IO.userError "upward rounding 1/3")
  let start ← IO.monoNanosNow
  let mut sum := 0.0
  for i in [:200] do
    sum := sum + search 0.01 (0.5 + i.toUInt64.toFloat / 200)
  let stop ← IO.monoNanosNow
  IO.println s!"search: {(stop-start)/200} ns per 256-order grid; checksum {sum}"
  let order := search 0.01 1.0
  let start ← IO.monoNanosNow
  let mut bits := 0
  for i in [:20] do
    let some b := certifyZCDP (1/100) (1 + (i : Rat)/100) order 80
      | throw (IO.userError "invalid chosen order")
    bits := bits + b.toNatBits
  let stop ← IO.monoNanosNow
  IO.println s!"certification: {(stop-start)/20} ns per order; order {order}, checksum {bits}"
  let some b := certifyZCDP (1/100) 1 order 80
    | throw (IO.userError "invalid chosen order")
  IO.println s!"approx={fixedOrder approximate order (0.01*order) 1}, upper={toFloat b}"
  for (x,y) in [(1, 11/10), (8, 801/100), (50, 50001/1000)] do
    let start ← IO.monoNanosNow
    let some i := gdpTail x y 128 | throw (IO.userError "GDP tail not resolved")
    let stop ← IO.monoNanosNow
    IO.println s!"GDP x={x}, upper={toFloat (upper i)}, elapsed={stop-start} ns"
  let q : Rat := 7/5
  let i := expNeg q 80
  IO.println s!"exp(-7/5) upper={toFloat (upper i)}"
  unless i.lo < i.hi do throw (IO.userError "invalid exp enclosure")
