import OpenDP

open OpenDP
open FloatLib.Floats.Formats.BinaryInterchange

-- Synthetic nonlinear curve, for accounting cost and grid resolution only.
def nonlinear (n : Nat) : PrivacyGuarantee :=
  PrivacyGuarantee.symmetric { renyi := some ⟨fun xs =>
    some (Vector.ofFn fun i =>
      let a := (Model.toRat? xs[i.val]).getD 0
      Numerics.roundUp ((n : Rat)*a*a/1000000)),0,none⟩ }

def grid (k : Nat) : Array Numerics.Binary64 :=
  (Array.range k).map fun i =>
    Numerics.ofFloat (1 + Float.exp2 (-8 + 20 * Nat.toFloat i / Nat.toFloat (k-1)))

def report (label : String) (g : PrivacyGuarantee) : IO Unit := do
  let start ← IO.monoNanosNow
  let some ys := g.epsilonBatch (#[-5.0,-10.0,-20.0,-40.0].map Numerics.ofFloat)
    | throw (IO.userError "epsilon reporting failed")
  let stop ← IO.monoNanosNow
  IO.println s!"{label} report_ns={stop-start} eps={ys.toArray.map Numerics.toFloat}"

def bench (k : Nat) : IO Unit := do
  let orders := grid k
  let g := nonlinear 1
  let init := g.accountant orders
  let start ← IO.monoNanosNow
  let mut a := init
  for _ in [:1023] do
    a := a.add g
  let stop ← IO.monoNanosNow
  IO.println s!"k={k} append_ns={stop-start}"
  report s!"k={k} append" a.representation
  let start ← IO.monoNanosNow
  let mut b := init
  for _ in [:1023] do
    b := b.product init
  let stop ← IO.monoNanosNow
  IO.println s!"k={k} reuse_ns={stop-start}"
  report s!"k={k} reuse" b.representation
  let start ← IO.monoNanosNow
  let mut c := init
  for _ in [:10] do
    c := c.product c
  let stop ← IO.monoNanosNow
  IO.println s!"k={k} double_ns={stop-start}"
  report s!"k={k} double" c.representation

def main : IO Unit := do
  report "adaptive aggregate reference" (nonlinear 1024)
  for k in [32,64,128,256] do
    bench k
