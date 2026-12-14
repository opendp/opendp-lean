import OpenDP.PLD.Convolution

open OpenDP.PLD

def main (args : List String) : IO Unit := do
  let some n := args.head?.bind String.toNat?
    | throw (IO.userError "expected grid size")
  -- Dense total mass near 2^64, forcing multiword coefficients.
  let a := (List.range n).map fun i => (2^64 : Nat)/n + i%17
  let b := (List.range n).map fun i => (2^64 : Nat)/n + i%23
  let start ← IO.monoNanosNow
  let c := convolve a b
  let s := c.sum
  unless s == a.sum*b.sum && c.length == 2*n do
    throw (IO.userError "packed convolution checksum")
  let stop ← IO.monoNanosNow
  IO.println s!"n={n} ns={stop-start} sum={s}"
