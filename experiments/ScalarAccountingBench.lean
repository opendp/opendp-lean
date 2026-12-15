import OpenDP.Accounting.Budget

open OpenDP

def chargeAll (charge : (Rat × Rat) → (Rat × Rat) → Option (Rat × Rat))
    (initial : Rat × Rat) (costs : Array (Rat × Rat)) : Option (Rat × Rat) := do
  let mut state := initial
  for cost in costs do
    let next ← charge state cost
    state := next
  return state

-- Store good mass directly, avoiding the complements of the accumulated
-- slack representation. This is an experimental benchmark, not a filter.
def goodMassCharge (minimum : Rat) (r c : Rat × Rat) : Option (Rat × Rat) :=
  let next := r.2 * (1-c.2)
  if 0 ≤ c.1 ∧ c.1 ≤ r.1 ∧ 0 ≤ c.2 ∧ minimum ≤ next then
    some (r.1-c.1,next)
  else none

def main : IO Unit := do
  let cap : Rat := 1/4
  for positiveSlack in [false,true] do
    for n in [64,256,1024] do
      let costs : Array (Rat × Rat) := (List.range n).toArray.map fun i =>
        (1/1024,if positiveSlack then ((1 + i % 7 : Nat) : Rat)/1048576 else 0)
      let mut residualTime := 0
      let mut accumulatedTime := 0
      let mut massTime := 0
      for _ in [:5] do
        let start ← IO.monoNanosNow
        let some residual := chargeAll scalarBudgetCharge (2,cap) costs
          | throw (IO.userError "unexpected residual rejection")
        let middle ← IO.monoNanosNow
        let some accumulated := chargeAll (scalarAccumulatedCharge cap) (2,0) costs
          | throw (IO.userError "unexpected accumulated rejection")
        let afterAccumulated ← IO.monoNanosNow
        let some mass := chargeAll (goodMassCharge (1-cap)) (2,1) costs
          | throw (IO.userError "unexpected mass rejection")
        let stop ← IO.monoNanosNow
        unless scalarAccumulatedRemaining cap accumulated == residual &&
            (mass.1,1-mass.2) == accumulated do
          throw (IO.userError "accounting coordinates disagree")
        residualTime := residualTime + (middle-start)
        accumulatedTime := accumulatedTime + (afterAccumulated-middle)
        massTime := massTime + (stop-afterAccumulated)
      IO.println s!"positiveSlack={positiveSlack} scalar charges={n} residual={residualTime/(5*n)} ns/charge accumulated={accumulatedTime/(5*n)} ns/charge mass={massTime/(5*n)} ns/charge"
