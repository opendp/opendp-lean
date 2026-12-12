import RandomStream

open OpenDP.RandomStream

def main : IO Unit := do
  -- Compile and exercise the pure tape semantics, including long rejection runs.
  let tape : List UInt8 := List.replicate 100000 255 ++ [84, 85]
  unless bernoulliThird readByte tape == some (true, [85]) do
    throw (IO.userError "finite tape: wrong result or suffix")
  unless bernoulliThird readByte [255, 255] == none do
    throw (IO.userError "finite tape: expected exhaustion")
  -- The same polymorphic sampler, now consuming bytes on demand in IO.
  let ref ← IO.mkRef tape
  let draw : IO UInt8 := do
    match ← ref.get with
    | [] => throw (IO.userError "unexpected entropy exhaustion")
    | b :: rest => ref.set rest; pure b
  let first ← bernoulliThird draw
  let second ← bernoulliThird draw
  unless first && !second && (← ref.get).isEmpty do
    throw (IO.userError "IO stream: wrong results or consumption")
  IO.println "Random stream native tests passed"
