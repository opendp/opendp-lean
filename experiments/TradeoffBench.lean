import OpenDP

open OpenDP

-- Explicit baseline rather than a second use of the same curried function.
def unshared (xs : Array Numerics.Binary64)
    (u v : Vector Numerics.Binary64 xs.size) (alpha : Rat) : Rat :=
  ((List.finRange xs.size).map fun i =>
    max (tradeoffLine true xs[i.val] u[i.val] alpha)
      (tradeoffLine false xs[i.val] v[i.val] alpha)).foldr max 0

def main (args : List String) : IO Unit := do
  let m := makeDiscreteLaplace {} .unit 1 1 (by decide) (by decide)
  let g := m.map (2 : Nat)
  let xs := tradeoffGrid g
  let some u := g.forward.logDeltaBatch xs
    | throw (IO.userError "forward profile")
  let some v := g.reverse.logDeltaBatch xs
    | throw (IO.userError "reverse profile")
  let alphas := (Array.range 101).map fun (i : Nat) => (i : Rat)/100
  let result := if args == ["unshared"] then
    alphas.map (unshared xs u v)
  else
    let lower := tradeoffLower xs u v
    alphas.map lower
  IO.println s!"{result}"
