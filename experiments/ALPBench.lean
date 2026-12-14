import OpenDP.Measurements.ALP

open OpenDP OpenDP.Compact

-- Measure public synthetic workloads using the actual buffered sampler.
def benchRelease (n s m : Nat) (p : ALP.Parameters)
    (entropy : IO.FS.Handle) : IO Unit :=
  letI : LinearOrder (Domain.Carrier (IntDomain Nat)) := inferInstanceAs (LinearOrder Nat)
  do
    let (seeds,c) ← (ALP.sampleSeeds m).runBuffered entropy (cursor [])
    let hs : List (UInt64 → Nat) := seeds.map (ALP.hash (Nat.log2 s))
    let xs : List (UInt64 × Int) := (List.range n).map fun i =>
      (UInt64.ofNat (i*2654435761), Int.ofNat (i%15+1))
    let start ← IO.monoNanosNow
    let (bits,c) ← (ALP.projectArray p s hs xs (Array.replicate s false)).runBuffered entropy c
    let projected ← IO.monoNanosNow
    let (noisy,c) ← (vectorNoise (ALP.flip p) bits).runBuffered entropy c
    let released ← IO.monoNanosNow
    let state : ALP.State := ⟨seeds,noisy.toArray⟩
    let mut checksum : Nat := 0
    for i in [:1000] do
      checksum := checksum + (ALP.estimate p (Nat.log2 s) id state (UInt64.ofNat (i*2654435761))).num.natAbs
    let queried ← IO.monoNanosNow
    let domain : MapDomain (IntDomain Nat) (IntDomain Int) := ⟨{},{}⟩
    let metric : L01InfDistance (AbsoluteDistance Nat) := ⟨.unit⟩
    if h : 0 < s then
      let config : ALP.Config := ⟨p,m,s,Nat.log2 s,h⟩
      let measurement := ALP.makeStateWithSeeds domain metric config
        (fun (k : Nat) => UInt64.ofNat (k*2654435761)) seeds
      let entries : List (Nat × Int) := (List.range n).map fun i =>
        let k := (i*2654435761) % n
        (k,Int.ofNat (k%15+1))
      let fullStart ← IO.monoNanosNow
      let (state,_) ← (measurement.eval entries).runBuffered entropy c
      let fullEnd ← IO.monoNanosNow
      IO.println s!"n={n} s={s} m={m}: full measurement {(fullEnd-fullStart)/1000} us; bits {state.bits.size}"
    IO.println s!"n={n} s={s} m={m}: projection {(projected-start)/1000} us; response {(released-projected)/1000} us; query {(queried-released)/1000} ns/key; checksum {checksum}"

def main : IO Unit := do
  let entropy ← IO.FS.Handle.mk "/dev/urandom" .read
  let p : ALP.Parameters := ⟨4,2,by decide,by decide⟩
  benchRelease 1000 8192 16 p entropy
  benchRelease 10000 65536 32 p entropy
  benchRelease 100000 524288 32 p entropy
