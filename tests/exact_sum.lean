import OpenDP.Transformations.BoundedRatSum
import OpenDP.Measurements.Continuous

open OpenDP

-- Catastrophic cancellation in ordinary binary64 addition must not
-- change the location at which the private release adds noise.
#eval show IO Unit from do
  let big : Rat := 2^53
  let t := makeBoundedRatSum (-big) big
  unless t.eval [big,1,-big] == 1 && t.eval [big,-big,1] == 1 do
    throw (IO.userError "exact sum lost a unit contribution")
  let small := makeBoundedRatSum (-2) 3
  let g := makeContinuousGaussian {} .unit 2 (by decide)
  match thenMeasurement small g with
  | none => throw (IO.userError "exact sum did not compose with continuous noise")
  | some _ =>
    unless small.map 2 == 6 do
      throw (IO.userError "exact sum sensitivity was not preserved")
