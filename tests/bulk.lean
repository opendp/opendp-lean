import OpenDP.Samplers.Bulk

open OpenDP.Compact (Sampler)
open OpenDP.Compact.Sampler
open OpenDP.Sampling (Byte)

-- Each geometric draw terminates at a high byte. The second draw
-- needs a refill after the first has already been committed.
#eval show IO Unit from do
  let inputs := [(),(),()]
  let p := fun (_ : Unit) => geom
  let buf : List Byte := [200,1]
  let chunks : List (List Byte) := [[2],[200,200,17],[99]]
  unless (traverseFold p inputs).replay buf chunks ==
      some ([0,2,0],[17,99]) do
    throw (IO.userError "bulk replay lost a draw or the unread suffix")
  unless (traverseFold p inputs).replay buf [[2]] == none do
    throw (IO.userError "bulk replay returned a partial result")

-- A single bounded fold can mix deterministic and randomized iterations.
#eval show IO Unit from do
  let f (acc : Nat) (draw : Bool) :=
    if draw then (byte).bind fun b =>
      Sampler.pure (acc+b.val)
    else Sampler.pure (acc+1)
  let p := Sampler.foldl f 0 (List.replicate 10000 false ++ [true,false,true])
  unless p.replay [17] [[99,42]] == some (10117,[42]) do
    throw (IO.userError "bounded fold failed to retain state or preserve entropy")
