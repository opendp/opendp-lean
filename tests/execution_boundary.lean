import OpenDP.ExecutionDefinitions
import OpenDP.Dynamic.EntropyLaw

open OpenDP OpenDP.Dynamic

-- The review entry point exposes the same contracts consumed by the proofs.
-- No output law or mechanism-specific execution assumption is supplied for
-- this mixed deterministic/randomized native composition.
private def pairedRelease : Release (Nat × Sampling.Byte) := do
  let a ← samplerRelease Compact.Sampler.byte
  let n ← pure (a.val + 1)
  let b ← samplerRelease Compact.Sampler.byte
  return (n,b)

private def pairedSampler : Compact.Sampler (Nat × Sampling.Byte) :=
  Compact.Sampler.byte.bind fun a =>
    (Compact.Sampler.pure (a.val + 1)).bind fun n =>
      Compact.Sampler.byte.bind fun b => Compact.Sampler.pure (n,b)

example : Release.Refines pairedRelease pairedSampler :=
  (samplerRelease_refines _).bind fun a =>
    (Release.Refines.pure (a.val + 1)).bind fun n =>
      (samplerRelease_refines _).bind fun b => Release.Refines.pure (n,b)

-- Exercise the actual EIO release composition with a preexisting cursor
-- and a file-backed refill, then reuse its suffix in a subsequent release.
-- The file is deterministic; this tests transport, not entropy quality.
#eval IO.FS.withTempFile fun _ path => do
  let bytes := (List.range 4096).map fun i => UInt8.ofNat (29 + i)
  IO.FS.writeBinFile path ⟨bytes.toArray⟩
  let h ← IO.FS.Handle.mk path .read
  let initial := Compact.cursor [11]
  let (answer,c) ← EIO.toIO (fun _ => IO.userError "paired release failed") (pairedRelease h initial)
  unless answer.1 == 12 && answer.2.val == 29 do
    throw (IO.userError "native release composition changed a value")
  let tape := initial.view ++ (Compact.cursor (bytes.map fun (b : UInt8) => ⟨b.toNat,b.toNat_lt⟩)).view
  unless pairedSampler.logical tape == some (answer,c.view) do
    throw (IO.userError "native release composition lost the unused interval")
  let (next,d) ← EIO.toIO (fun _ => IO.userError "suffix release failed")
    (samplerRelease Compact.Sampler.byte h c)
  unless next.val == 30 && d.view.length == 4094 do
    throw (IO.userError "subsequent release failed to reuse prefetched entropy")

-- Observation semantics must not silently identify unrelated errors with
-- public admission denial, even though neither is a successful value.
example (e : Error) (u : Void IO.RealWorld) :
    (EST.Out.error e u : EST.Out Error IO.RealWorld Value) = submissionResponse none u ↔
      e = .failedFunction := by
  simp [submissionResponse]
