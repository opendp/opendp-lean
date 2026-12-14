module

public import OpenDP.AdaptiveRenyi
public import Std.Sync.Mutex

@[expose] public section

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

section
variable [Domain D] [Metric K] [MetricSpace D K] [DecidableEq D] [DecidableEq K]

/-- Reserve a budget before executing a release. The returned finalizer
    restores the charged state, even if the release fails. A busy queryable
    rejects reentrant submissions without waiting for the active release. -/
def reserveBudgetQuery (state : Std.Mutex (Option R))
    (charge : R → PrivacyGuarantee → Option R)
    (g : PrivacyGuarantee) : BaseIO (Option (BaseIO Unit)) := do
  let authorized ← state.atomically (m := BaseIO) do
    let current : Option R ← get
    match current.bind (fun r => charge r g) with
    | none => return none
    | some next =>
      set (none : Option R)
      return some next
  return authorized.map fun next =>
    state.atomically (m := BaseIO) (set (some next))

/-- Execute only after successful public admission. The reservation
    closes over the accounting type; the execution effect need not know it. -/
def runBudgetQuery [Monad T] [MonadLiftT BaseIO T] [MonadFinally T]
    (reserve : PrivacyGuarantee → BaseIO (Option (BaseIO Unit)))
    (cost : T PrivacyGuarantee) (release : Unit → T A) : T (Option A) := do
  let g ← cost
  match ← reserve g with
  | none => return none
  | some finish =>
    try
      return some (← release ())
    finally
      let _ ← finish
      pure ()

/-- Shared stateful driver. The caller must establish the query contracts
    at construction and supply faithful execution of the two effects.
    The remaining budget belongs to the closure, not to its copies. -/
def newBudgetQueryableWith {F S : Type → Type} (domain : D) (metric : K)
    (d : Metric.Distance K) (x : ValidInput domain) (initial : R)
    (charge : R → PrivacyGuarantee → Option R)
    (runMap : F PrivacyGuarantee → IO PrivacyGuarantee)
    (runRelease : S A → IO A) :
    IO (Measurement D K A F S → IO (Option A)) := do
  let state ← Std.Mutex.new (some initial)
  return fun m =>
    if m.inputDomain = domain ∧ m.inputMetric = metric then
      runBudgetQuery (reserveBudgetQuery state charge) (runMap (m.map d)) (fun _ => runRelease (m.eval x.val))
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

/-- Exact-RDP filtering through the existing accountant and query driver.
    The cap grid is public and fixed before the first private invocation. -/
def newExactRDPQueryable (domain : D) (metric : K)
    (d : Metric.Distance K) (x : ValidInput domain)
    (orders : Array Numerics.Binary64) (caps : Vector Rat orders.size) :
    IO (VerifiedMeasurement D K A → IO (Option A)) := do
  if orders.isEmpty || !(orders.all fun a => match
      FloatLib.Floats.Formats.BinaryInterchange.Model.toRat? a with
      | some r => decide (1 < r)
      | none => false) then
    throw (IO.userError "invalid RDP order grid")
  let initial := MultiDPAccountant.exactRDPZero orders
  unless (initial.forward.renyi.any (·.fits caps)) &&
      (initial.reverse.renyi.any (·.fits caps)) do
    throw (IO.userError "invalid RDP cap")
  let query ← newBudgetQueryableWith (F := Id) (S := Sampler)
    domain metric d x initial (fun s g => s.addExactRDPWithin g caps)
    pure (fun p => do
      let h ← IO.FS.Handle.mk "/dev/urandom" .read
      let c : Compact.Cursor := ⟨ByteArray.empty,0,Nat.zero_le _⟩
      let (a,_) ← p.runBuffered h c
      return a)
  return fun m => query m.toMeasurement

end

end OpenDP
