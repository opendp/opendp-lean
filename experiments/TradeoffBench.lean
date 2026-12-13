import OpenDP

open OpenDP

def report (label : String) (g : PrivacyGuarantee) (xs : Array Numerics.Binary64) : IO Unit := do
  let start ← IO.monoNanosNow
  let some p := g.profileTradeoffBatch xs
    | throw (IO.userError "profile reporting failed")
  let mid ← IO.monoNanosNow
  let some f := g.tradeoffBatch xs
    | throw (IO.userError "tradeoff reporting failed")
  let stop ← IO.monoNanosNow
  let ps := p.toArray.map Numerics.toFloat
  let fs := f.toArray.map Numerics.toFloat
  IO.println s!"{label}: n={xs.size} profile_ns={mid-start} combined_ns={stop-mid}"
  IO.println s!"  alpha={xs.map Numerics.toFloat}"
  IO.println s!"  profile={ps}"
  IO.println s!"  combined={fs}"

def main : IO Unit := do
  let some m := makeDiscreteGaussianFloat {} .unit 3
    | throw (IO.userError "Gaussian constructor failed")
  let g := m.map (3 : Nat)
  let xs := (#[0.001,0.01,0.1,0.5,0.9] : Array Float).map Numerics.ofFloat
  -- rho=1/2: the corresponding continuous Gaussian tradeoff at alpha=1/2
  -- is Phi(-1) = 0.1586552539. This is a utility reference, not a certificate.
  report "zCDP rho=1/2 adaptive" g xs
  let orders := (Array.range 64).map fun i =>
    Numerics.ofFloat (1+Float.exp2 (-8+20*Nat.toFloat i/63))
  -- Native zCDP is retained in the accountant without tabulation. Use its
  -- equivalent RDP curve to measure the fixed-grid reporting path.
  let rg := PrivacyGuarantee.symmetric { renyi := some ⟨linearRenyi 0 (1/2),0,none⟩ }
  report "equivalent RDP rho=1/2 tabulated" (rg.accountant orders).representation xs
  let laplace := makeDiscreteLaplace {} .unit 1 1 (by decide) (by decide)
  report "discrete Laplace shift=2 scale=1" (laplace.map (2 : Nat)) xs
