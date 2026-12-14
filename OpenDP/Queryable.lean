module

public import OpenDP.AdaptiveMeasurements
public import Std.Sync.Mutex

@[expose] public section

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

section
variable [Domain D] [Metric K] [MetricSpace D K] [DecidableEq D] [DecidableEq K]

/-- Shared stateful driver. The caller must establish the query contracts
    at construction and supply faithful execution of the two effects.
    The remaining budget belongs to the closure, not to its copies. -/
def newPureDPQueryableWith {F S : Type → Type} (domain : D) (metric : K)
    (d : Metric.Distance K) (x : ValidInput domain) (budget : Rat)
    (runMap : F PrivacyGuarantee → IO PrivacyGuarantee)
    (runRelease : S A → IO A) :
    IO (Measurement D K A F S → IO (Option A)) := do
  if budget < 0 then
    throw (IO.userError "negative privacy budget")
  let state ← Std.Mutex.new budget
  return fun m =>
    if m.inputDomain = domain ∧ m.inputMetric = metric then
      state.atomically do
        let r ← get
        let cost ← runMap (m.map d)
        match pureDPCharge r cost.finitePureCost with
        | none => return none
        | some next =>
          -- Commit before sampling: an IO failure cannot refund a charge.
          set next
          return some (← runRelease (m.eval x.val))
    else pure none

/-- The verified entry point establishes the contracts through its
    argument type. Its executable driver does not inspect proof status. -/
def newPureDPQueryable (domain : D) (metric : K)
    (d : Metric.Distance K) (x : ValidInput domain) (budget : Rat) :
    IO (VerifiedMeasurement D K A → IO (Option A)) := do
  let query ← newPureDPQueryableWith (F := Id) (S := Sampler)
    domain metric d x budget pure (fun p => do
      let h ← IO.FS.Handle.mk "/dev/urandom" .read
      let c : Compact.Cursor := ⟨ByteArray.empty,0,Nat.zero_le _⟩
      let (a,_) ← p.runBuffered h c
      return a)
  return fun m => query m.toMeasurement

end

end OpenDP
