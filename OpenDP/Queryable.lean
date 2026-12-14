module

public import OpenDP.AdaptiveMeasurements
public import Std.Sync.Mutex

@[expose] public section

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

section
variable [Domain D] [Metric K] [MetricSpace D K] [DecidableEq D] [DecidableEq K]

/-- A stateful interface with a fixed input space, sensitivity and pure-DP
    budget. The returned closure owns a single shared remaining budget.
    Copying the closure does not copy its budget or expose the private input.
    Only compatible, authorized measurements can reach private evaluation. -/
def newPureDPQueryable (domain : D) (metric : K)
    (d : Metric.Distance K) (x : ValidInput domain) (budget : Rat) :
    IO (VerifiedMeasurement D K A → IO (Option A)) := do
  if budget < 0 then
    throw (IO.userError "negative privacy budget")
  let state ← Std.Mutex.new budget
  return fun m =>
    if hd : m.inputDomain = domain then
      if hm : m.inputMetric = metric then
        let q : CompatibleQuery domain metric A := ⟨m,hd,hm⟩
        state.atomically do
          let r ← get
          match pureDPCharge r (measurementFilterCost domain metric d q) with
          | none => return none
          | some next =>
            -- Commit before sampling: an IO failure cannot refund a charge.
            set next
            let h ← IO.FS.Handle.mk "/dev/urandom" .read
            let c : Compact.Cursor := ⟨ByteArray.empty,0,Nat.zero_le _⟩
            let (a,_) ← (m.eval x.val).runBuffered h c
            return some a
      else pure none
    else pure none

end

end OpenDP
