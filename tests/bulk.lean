import OpenDP.Samplers.Bulk

open OpenDP.Compact.Sampler
open OpenDP.Sampling (Byte)

-- Each geometric draw terminates at a high byte. The second draw
-- needs a refill after the first has already been committed.
#eval show IO Unit from do
  let inputs := [(),(),()]
  let p := fun (_ : Unit) => geom
  let buf : List Byte := [200,1]
  let chunks : List (List Byte) := [[2],[200,200,17],[99]]
  unless replayTraverse p inputs buf chunks ==
      some ([0,2,0],([17],[[99]])) do
    throw (IO.userError "bulk replay lost a draw or the unread suffix")
  unless replayTraverse p inputs buf [[2]] == none do
    throw (IO.userError "bulk replay returned a partial result")
