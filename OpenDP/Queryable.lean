module

public import OpenDP.AdaptiveFixed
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
def newBudgetQueryableWith {F S : Type → Type} (domain : D) (metric : K)
    (d : Metric.Distance K) (x : ValidInput domain) (initial : R)
    (charge : R → PrivacyGuarantee → Option R)
    (runMap : F PrivacyGuarantee → IO PrivacyGuarantee)
    (runRelease : S A → IO A) :
    IO (Measurement D K A F S → IO (Option A)) := do
  let state ← Std.Mutex.new initial
  return fun m =>
    if m.inputDomain = domain ∧ m.inputMetric = metric then
      state.atomically do
        let r ← get
        let cost ← runMap (m.map d)
        match charge r cost with
        | none => return none
        | some next =>
          -- Commit before sampling: an IO failure cannot refund a charge.
          set next
          return some (← runRelease (m.eval x.val))
    else pure none

/-- A fully adaptive pure-DP filter. -/
def newPureDPQueryableWith {F S : Type → Type} (domain : D) (metric : K)
    (d : Metric.Distance K) (x : ValidInput domain) (budget : Rat)
    (runMap : F PrivacyGuarantee → IO PrivacyGuarantee)
    (runRelease : S A → IO A) :
    IO (Measurement D K A F S → IO (Option A)) := do
  if budget < 0 then throw (IO.userError "negative privacy budget")
  newBudgetQueryableWith domain metric d x budget
    (fun r g => pureDPCharge r g.finitePureCost) runMap runRelease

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

/-- Verified fixed-allocation driver. Each accounting rule supplies its
    public charge transition; execution and state ownership are shared. -/
def newFixedSlotQueryable (domain : D) (metric : K)
    (d : Metric.Distance K) (x : ValidInput domain) (slots : List R)
    (charge : List R → PrivacyGuarantee → Option (List R)) :
    IO (VerifiedMeasurement D K A → IO (Option A)) := do
  let query ← newBudgetQueryableWith (F := Id) (S := Sampler)
    domain metric d x slots charge
    pure (fun p => do
      let h ← IO.FS.Handle.mk "/dev/urandom" .read
      let c : Compact.Cursor := ⟨ByteArray.empty,0,Nat.zero_le _⟩
      let (a,_) ← p.runBuffered h c
      return a)
  return fun m => query m.toMeasurement

/-- Fixed pure-DP allocations do not transfer unused budget. -/
def newFixedBudgetQueryable (domain : D) (metric : K)
    (d : Metric.Distance K) (x : ValidInput domain) (slots : List Rat) :
    IO (VerifiedMeasurement D K A → IO (Option A)) := do
  if slots.any (fun e => e < 0) then throw (IO.userError "negative privacy allocation")
  newFixedSlotQueryable domain metric d x slots (fun r g => fixedBudgetCharge r g.finitePureCost)

end

end OpenDP
