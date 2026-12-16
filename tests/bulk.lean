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
  unless (traverse p inputs).replay buf chunks ==
      some ([0,2,0],[17,99]) do
    throw (IO.userError "bulk replay lost a draw or the unread suffix")
  unless (traverse p inputs).replay buf [[2]] == none do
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

-- Exercise the real file-backed driver across two refills, then reuse its
-- cursor for an independent draw. Compare both values and unread entropy
-- against the fused finite-tape computation.
#eval IO.FS.withTempFile fun _ path => do
  let payload := (List.range 8195).map fun n => UInt8.ofNat n
  IO.FS.writeBinFile path ⟨payload.toArray⟩
  let h ← IO.FS.Handle.mk path .read
  let initial := OpenDP.Compact.cursor [17]
  let p := traverse (fun (_ : Unit) => byte) (List.replicate 4098 ())
  let (xs,c) ← p.runBuffered h initial
  let (b,d) ← byte.runBuffered h c
  let tape := initial.view ++ ((payload.take 8192).map fun (b : UInt8) => (⟨b.toNat,b.toNat_lt⟩ : Byte))
  unless (Sampler.pair p byte).logical tape == some ((xs,b),d.view) do
    throw (IO.userError "buffered IO lost a release or the unread suffix")
  -- The final three bytes make a short read, followed by EOF, not an ideal
  -- refill. It must fail rather than fabricate the rest of the refill.
  let exhausted ← try
    let _ ← byte.runBuffered h (OpenDP.Compact.cursor [])
    pure false
  catch
    | .userError "entropy source exhausted" => pure true
    | e => throw e
  unless exhausted do throw (IO.userError "truncated refill was silently accepted")
