import OpenDP

open OpenDP OpenDP.PLD
open FloatLib.Floats.Formats.BinaryInterchange

def main (args : List String) : IO Unit := do
  let some n := args.head?.bind String.toNat?
    | throw (IO.userError "expected radius")
  let some base := Model.toRat? (Numerics.ofFloat (1.0 + 4.0 / n.toFloat))
    | throw (IO.userError "expected finite base")
  if h : 1 < base then
    let g : Grid := ⟨base,n,2^64,h,by decide⟩
    let m := makeDiscreteLaplace ({} : IntDomain Int) .unit 1 1 (by decide) (by decide)
    let guarantee := m.map (1 : Nat)
    let start ← IO.monoNanosNow
    let some samples := g.sampleGuarantee guarantee
      | throw (IO.userError "profile evaluation failed")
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
    IO.println s!"n={n} sample_ns={t1-start} hull_ns={t2-t1} cert_ns={t3-t2} convolution_ns={t4-t3} report_ns={t5-t4} valid={valid} cert={cert} delta={Numerics.toFloat (Numerics.roundUp d)}"
  else throw (IO.userError "base <= 1")
