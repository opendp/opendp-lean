import SamplerMachine

open OpenDP.SamplerMachine

def bernoulliThird : Sampler Bool :=
  Sampler.loop (fun (_ : Unit) => do
    let b ← Sampler.byte
    return if b.toNat < 85 then .inl true
           else if b.toNat < 255 then .inl false
           else .inr ()) ()

def main : IO Unit := do
  let p : Sampler (Bool × Bool) := do
    let x ← bernoulliThird
    let y ← bernoulliThird
    return (x, y)
  let ref ← IO.mkRef (0 : Nat)
  let refill : IO (List UInt8) := do
    let i ← ref.get
    ref.set (i+1)
    if i < 100 then return List.replicate 1000 255
    if i == 100 then return [84, 85]
    throw (IO.userError "unexpected entropy request")
  let result ← runIO p refill
  unless result == (true, false) && (← ref.get) == 101 do
    throw (IO.userError "incorrect composed sampling or refill")
  IO.println "Resumable sampler native tests passed"
