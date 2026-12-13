import OpenDP.Samplers.Checkpoint

open OpenDP.Compact
open OpenDP.Compact.Sampler
open OpenDP.Sampling (Byte)

-- An unfinished geometric draw retains its count rather than replaying
-- the consumed prefix. Then bind commits that result before reading
-- the next draw.
#eval show IO Unit from do
  let g := Checkpoint.loop geomBody geomProgress 0
  let p := g.bind fun x => (Checkpoint.atomic byte).bind fun b =>
    Checkpoint.atomic (Sampler.pure (x,b.val))
  let buf : List Byte := [1,2,3]
  let chunks : List (List Byte) := [[4,200],[17,99],[42]]
  unless p.replay p.initial buf chunks == some ((4,17),[99,42]) do
    throw (IO.userError "checkpoint bind/loop replay mismatch")
  match g.step g.initial (cursor buf) with
  | .inl _ => throw (IO.userError "loop completed before success")
  | .inr (n,d) =>
    unless d.view.isEmpty && g.replay n [200] [] == some (3,[]) do
      throw (IO.userError "completed iterations not committed")
