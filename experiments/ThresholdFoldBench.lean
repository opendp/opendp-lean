import OpenDP.Measurements.Threshold.Core

open OpenDP
open OpenDP.Compact
open OpenDP.Compact.Sampler

private def bench (label : String) (p : Sampler (List (Nat × Nat)))
    (c : Cursor) (count : Nat) : IO Unit := do
  let mut checksum := 0
  let start ← IO.monoNanosNow
  for _ in [:count] do
    match p.run c with
    | none => throw (IO.userError "exhausted entropy")
    | some (zs,d) => checksum := checksum + zs.length + d.pos
  let stop ← IO.monoNanosNow
  IO.println s!"{label}: ns/release={(stop-start)/count} checksum={checksum}"

def main : IO Unit := do
  for n in [1024,32768] do
    let xs := (List.range n).map fun k => (k,k)
    let bytes := ByteArray.mk ((List.range n).map fun k => UInt8.ofNat k).toArray
    let c : Cursor := ⟨bytes,0,Nat.zero_le _⟩
    for keep in [0,3,256] do
      let noise (x : Nat) := Sampler.map (fun b => if b.val < keep then some x else none) byte
      let p := thresholdEntries noise xs
      let q := thresholdEntriesFold noise xs
      unless (p.run c).map (fun (zs,d) => (zs,d.pos)) ==
          (q.run c).map (fun (zs,d) => (zs,d.pos)) do
        throw (IO.userError "sparse traversal mismatch")
      for trial in [:3] do
        IO.println s!"n={n} keep={keep}/256 trial={trial}"
        bench "existing" p c 10
        bench "fold" q c 10
