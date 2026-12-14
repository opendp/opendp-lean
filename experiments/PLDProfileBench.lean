import OpenDP

open OpenDP OpenDP.PLD
open FloatLib.Floats.Formats.BinaryInterchange

def main (args : List String) : IO Unit := do
  let some n := args.head?.bind String.toNat?
    | throw (IO.userError "expected radius")
  -- Use a generic binary64 geometric base, not an unusually short dyadic.
  let some base := Model.toRat? (Numerics.ofFloat (Float.exp (4.0 / n.toFloat)))
    | throw (IO.userError "expected finite base")
  if h : 1 < base then
    let g : Grid := ⟨base,n,2^64,h,by decide⟩
    let m := makeDiscreteLaplace ({} : IntDomain Int) .unit 1 1 (by decide) (by decide)
    let guarantee := m.map (1 : Nat)
    let start ← IO.monoNanosNow
    let eps := g.epsilons
    let tg ← IO.monoNanosNow
    let some f := guarantee.forward.logDeltaBatch eps
      | throw (IO.userError "forward profile evaluation failed")
    let some r := guarantee.reverse.logDeltaBatch eps
      | throw (IO.userError "reverse profile evaluation failed")
    let tp ← IO.monoNanosNow
    let samples := g.samples f r
    let t1 ← IO.monoNanosNow
    let some a := State.ofSamples g samples
      | throw (IO.userError "hull failed")
    let t2 ← IO.monoNanosNow
    let valid := decide a.Valid
    let cert := a.checkKnots samples
    let t3 ← IO.monoNanosNow
    let b := a.compose a
    let t4 ← IO.monoNanosNow
    let d := b.deltaAt false 1
    let t5 ← IO.monoNanosNow
    IO.println s!"n={n} grid_ns={tg-start} profile_ns={tp-tg} samples_ns={t1-tp} hull_ns={t2-t1} cert_ns={t3-t2} convolution_ns={t4-t3} report_ns={t5-t4} valid={valid} cert={cert} delta={Numerics.toFloat (Numerics.roundUp d)}"
  else throw (IO.userError "base <= 1")
