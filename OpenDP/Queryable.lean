module

public import OpenDP.Core
public import OpenDP.Accounting.Budget
public import Std.Sync.Mutex

@[expose] public section

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

/-- The accounting state remains in its owner throughout a release.
    Generations distinguish finalizers even across successive admissions. -/
structure BudgetSlot (R : Type) where
  generation : Nat
  busy : Bool
  budget : R

def BudgetSlot.initial (r : R) : BudgetSlot R := ⟨0,false,r⟩

def BudgetSlot.ready (s : BudgetSlot R) : Option R :=
  if s.busy then none else some s.budget

/-- Commit a prepared charge only if its snapshot is still current. -/
def commitBudgetSlot (s : BudgetSlot R) (generation : Nat) (next : R) :
    BudgetSlot R × Option Nat :=
  if s.generation = generation ∧ s.busy = false then
    (⟨s.generation+1,true,next⟩,some (s.generation+1))
  else (s,none)

/-- The logical atomic admission transition. -/
def reserveBudgetSlot (charge : R → C → Option R) (s : BudgetSlot R) (g : C) :
    BudgetSlot R × Option Nat :=
  match s.ready.bind (charge · g) with
  | none => (s,none)
  | some next => commitBudgetSlot s s.generation next

/-- A finalizer cannot change the accounting state or unlock a later
    reservation. Repeating a finalizer is harmless. -/
def finishBudgetSlot (s : BudgetSlot R) (ticket : Nat) : BudgetSlot R :=
  if s.generation = ticket then { s with busy := false } else s

section
variable [Domain D] [Metric K] [MetricSpace D K] [DecidableEq D] [DecidableEq K]

/-- The same atomic transitions are used by the mutex runtime and the
    reference state interpreter. -/
def reserveBudgetQueryWith [Monad T]
    (read : T (BudgetSlot R))
    (atomic : {A : Type} → (BudgetSlot R → BudgetSlot R × A) → T A)
    (charge : R → C → Option R) (g : C) : T (Option (T Unit)) := do
  let snapshot ← read
  -- Public cost extraction can invoke a host callback. Evaluate it
  -- before taking the mutex again, then reject an outdated snapshot.
  match snapshot.ready.bind (charge · g) with
  | none => return none
  | some next =>
    let authorized ← atomic (fun slot => commitBudgetSlot slot snapshot.generation next)
    return authorized.map fun ticket => atomic (fun slot => (finishBudgetSlot slot ticket,()))

/-- A reservation that tells a busy slot apart from a budget denial. A
    commit rejected because the generation moved is also busy. -/
inductive BudgetReservation (F : Type) where
  | busy
  | denied
  | granted (finish : F)

def BudgetReservation.toOption : BudgetReservation F → Option F
  | .granted f => some f
  | _ => none

/-- The same sequence as `reserveBudgetQueryWith`, with the busy case kept. -/
def reserveBudgetQueryOutcome [Monad T]
    (read : T (BudgetSlot R))
    (atomic : {A : Type} → (BudgetSlot R → BudgetSlot R × A) → T A)
    (charge : R → C → Option R) (g : C) : T (BudgetReservation (T Unit)) := do
  let snapshot ← read
  match snapshot.ready.bind (charge · g) with
  | none => return if snapshot.busy then .busy else .denied
  | some next =>
    let authorized ← atomic (fun slot => commitBudgetSlot slot snapshot.generation next)
    return match authorized with
      | some ticket => .granted (atomic (fun slot => (finishBudgetSlot slot ticket,())))
      | none => .busy

/-- Forgetting the busy case gives back the shared driver exactly. -/
theorem reserveBudgetQueryWith_eq_outcome [Monad T] [LawfulMonad T]
    (read : T (BudgetSlot R))
    (atomic : {A : Type} → (BudgetSlot R → BudgetSlot R × A) → T A)
    (charge : R → C → Option R) (g : C) :
    reserveBudgetQueryWith read atomic charge g =
      BudgetReservation.toOption <$> reserveBudgetQueryOutcome read atomic charge g := by
  simp only [reserveBudgetQueryWith, reserveBudgetQueryOutcome, map_bind]
  congr 1
  funext snapshot
  split
  · split <;> simp [BudgetReservation.toOption]
  · simp only [map_bind, map_pure]
    congr 1
    funext authorized
    cases authorized <;> rfl

/-- Read a projection of the state under the mutex without writing it back. -/
@[inline] def mutexSnapshot (state : Std.Mutex S) (project : S → A) : BaseIO A :=
  state.atomically (m := BaseIO) do
    return project (← get)

/-- Run a pure state transition under the native mutex. -/
@[inline] def mutexTransition (state : Std.Mutex S) (f : S → S × A) : BaseIO A :=
  state.atomically (m := BaseIO) do
    let current ← get
    let (slot,result) := f current
    set slot
    return result

/-- Reserve a budget before executing a release. A busy queryable rejects
    reentrant submissions without waiting for the active release. -/
def reserveBudgetQuery (state : Std.Mutex (BudgetSlot R))
    (charge : R → C → Option R)
    (g : C) : BaseIO (Option (BaseIO Unit)) :=
  reserveBudgetQueryWith (mutexSnapshot state id) (mutexTransition state) charge g

/-- Execute only after successful public admission. The reservation
    closes over the accounting type; the execution effect need not know it. -/
def runReservedQuery [Monad T] [MonadFinally T]
    (reserve : T (Option F)) (finish : F → T Unit)
    (release : Unit → T A) : T (Option A) :=
  reserve >>= fun token =>
    token.elim (pure none) (fun t =>
      tryFinally' (release ()) (fun _ => finish t) >>= fun a => pure (some a.1))

def runBudgetQuery [Monad T] [MonadLiftT BaseIO T] [MonadFinally T]
    (reserve : PrivacyGuarantee → BaseIO (Option (BaseIO Unit)))
    (cost : T PrivacyGuarantee) (release : Unit → T A) : T (Option A) :=
  runReservedQuery (do
    let g ← cost
    reserve g) (fun finish => monadLift finish) release

/-- Shared stateful driver. The caller must establish the query contracts
    at construction and supply faithful execution of the two effects.
    The remaining budget belongs to the closure, not to its copies. -/
def newBudgetQueryableWith {F S : Type → Type} [MeasurementEffect F S] (domain : D) (metric : K)
    (d : Metric.Distance K) (x : ValidInput domain) (initial : R)
    (charge : R → PrivacyGuarantee → Option R)
    (runMap : F PrivacyGuarantee → IO PrivacyGuarantee)
    (runRelease : S A → IO A) :
    IO (Measurement D K A F S → IO (Option A)) := do
  let state ← Std.Mutex.new (BudgetSlot.initial initial)
  return fun m =>
    if m.inputDomain = domain ∧ m.inputMetric = metric then
      runBudgetQuery (reserveBudgetQuery state charge) (runMap (m.map d)) (fun _ => runRelease (m.eval x.val))
    else pure none

/-- A fully adaptive pure-DP filter. -/
def newPureDPQueryableWith {F S : Type → Type} [MeasurementEffect F S] (domain : D) (metric : K)
    (d : Metric.Distance K) (x : ValidInput domain) (budget : Rat)
    (runMap : F PrivacyGuarantee → IO PrivacyGuarantee)
    (runRelease : S A → IO A) :
    IO (Measurement D K A F S → IO (Option A)) := do
  if budget < 0 then throw (IO.userError "negative privacy budget")
  newBudgetQueryableWith domain metric d x budget
    (fun r g => pureDPCharge r g.finitePureCost) runMap runRelease

/-- The handle lives in Type even though verified queries live in Type 1.
    Only the typed invocation accepts a verified measurement. -/
structure VerifiedQueryable (D K A : Type) [Domain D] [Metric K] where
  private mk ::
  private execute : D → K → (Metric.Distance K → PrivacyGuarantee) →
    (Domain.Carrier D → IO A) → IO (Option A)

@[no_expose] def VerifiedQueryable.query (q : VerifiedQueryable D K A)
    (m : Measurement D K A Id Compact.Sampler) : IO (Option A) :=
  q.execute m.inputDomain m.inputMetric m.map (fun x => do
    let h ← IO.FS.Handle.mk "/dev/urandom" .read
    let c : Compact.Cursor := ⟨ByteArray.empty,0,Nat.zero_le _⟩
    let (a,_) ← (m.eval x).runBuffered h c
    return a)

instance : CoeFun (VerifiedQueryable D K A) (fun _ => Measurement D K A Id Compact.Sampler → IO (Option A)) :=
  ⟨VerifiedQueryable.query⟩

private def newVerifiedQueryable (domain : D) (metric : K)
    (d : Metric.Distance K) (x : ValidInput domain) (initial : R)
    (charge : R → PrivacyGuarantee → Option R) : IO (VerifiedQueryable D K A) := do
  let state ← Std.Mutex.new (BudgetSlot.initial initial)
  return ⟨fun dm km map release =>
    if dm = domain ∧ km = metric then
      runBudgetQuery (reserveBudgetQuery state charge) (pure (map d)) (fun _ => release x.val)
    else pure none⟩

/-- The verified entry point establishes the contracts through its query type. -/
@[no_expose] def newPureDPQueryable (domain : D) (metric : K)
    (d : Metric.Distance K) (x : ValidInput domain) (budget : Rat) :
    IO (VerifiedQueryable D K A) := do
  if budget < 0 then throw (IO.userError "negative privacy budget")
  newVerifiedQueryable domain metric d x budget (fun r g => pureDPCharge r g.finitePureCost)

/-- Verified fixed-allocation driver. -/
@[no_expose] def newFixedSlotQueryable (domain : D) (metric : K)
    (d : Metric.Distance K) (x : ValidInput domain) (slots : List R)
    (charge : List R → PrivacyGuarantee → Option (List R)) :
    IO (VerifiedQueryable D K A) :=
  newVerifiedQueryable domain metric d x slots charge

def newFixedBudgetQueryable (domain : D) (metric : K)
    (d : Metric.Distance K) (x : ValidInput domain) (slots : List Rat) :
    IO (VerifiedQueryable D K A) := do
  if slots.any (fun e => e < 0) then throw (IO.userError "negative privacy allocation")
  newFixedSlotQueryable domain metric d x slots (fun r g => fixedBudgetCharge r g.finitePureCost)


/-- Exact-RDP filtering through the existing accountant and query driver.
    The cap grid is public and fixed before the first private invocation. -/
@[no_expose] def newExactRDPQueryable (domain : D) (metric : K)
    (d : Metric.Distance K) (x : ValidInput domain)
    (orders : Array Numerics.Binary64) (caps : Vector Rat orders.size) :
    IO (VerifiedQueryable D K A) := do
  let some initial := exactRDPInitial orders caps
    | throw (IO.userError "invalid RDP order grid or cap")
  newVerifiedQueryable domain metric d x initial (fun s g => s.addRDPWithin g caps 0)


end

end OpenDP
