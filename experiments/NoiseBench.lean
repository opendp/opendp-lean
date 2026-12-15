import OpenDP.Measurements.Threshold.Core

open OpenDP
open OpenDP.Compact
open OpenDP.Compact.Sampler

-- Baseline from before the traversal refactor.
def oldEntries (noise : Int → Sampler (Option Int)) (xs : List (Nat × Int)) :
    Sampler (List (Nat × Int)) :=
  Sampler.map (List.filterMap id) (vectorNoise
    (fun kv => Sampler.map (fun z => z.map (fun v => (kv.1,v))) (noise kv.2)) xs)

def benchEntries (label : String)
    (release : List (Nat × Int) → Sampler (List (Nat × Int)))
    (xs : List (Nat × Int)) (n : Nat) : IO Unit := do
  let h ← IO.FS.Handle.mk "/dev/urandom" .read
  let mut c : Cursor := ⟨ByteArray.empty, 0, Nat.zero_le _⟩
  let mut checksum : Nat := 0
  let start ← IO.monoNanosNow
  for _ in [:n] do
    let (out, next) ← (release xs).runBuffered h c
    c := next
    checksum := checksum + out.length
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"{label}: {elapsed/n} ns/release; checksum {checksum}"

def benchCase (size stride reps : Nat) : IO Unit := do
  let xs : List (Nat × Int) := (List.range size).map fun i =>
    (i, if i % stride = 0 then 1 else 0)
  let noise : Int → Sampler (Option Int) := fun x =>
    Sampler.pure (if x = 0 then none else some x)
  let old := oldEntries noise
  let new := thresholdEntries noise
  unless (old xs).logical [] == (new xs).logical [] do
    throw (IO.userError "traversal results differ")
  IO.println s!"coordinates {size}, retain 1/{stride}, repetitions {reps}"
  benchEntries "old" old xs reps
  benchEntries "new" new xs reps
  benchEntries "new" new xs reps
  benchEntries "old" old xs reps

def main : IO Unit := do
  benchCase 1024 1 200
  benchCase 1024 100 200
  benchCase 32768 1 20
  benchCase 32768 100 20
