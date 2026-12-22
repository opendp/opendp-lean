module

public import OpenDP.PureCore.DP
public import OpenDP.Queryable

@[expose] public section

namespace OpenDP.PureCore.Runtime

open Compact (Cursor Sampler)

set_option warningAsError true

/-- Entropy is the shell's only external input to a sampler. `fill` returns
    fresh bytes for a buffer of the requested size (short reads are allowed). -/
abbrev Fill := ByteArray → IO ByteArray

/-- The platform provider owns the source; it is not part of machine state. -/
def systemFill (buffer : ByteArray) : IO ByteArray := do
  let source ← Entropy.openSource
  source.read (USize.ofNat buffer.size)

private def sampleLoop (fill : Fill) (p : Sampler A) (s : p.State) (c : Cursor) : IO A := do
  match p.step s c with
  | .inl (a,_) => return a
  | .inr (next,rest) =>
    let bytes ← fill ⟨Array.replicate 4096 0⟩
    if bytes.size == 0 then throw (IO.userError "entropy source exhausted")
    let buffer := rest.bytes.extract rest.pos rest.bytes.size ++ bytes
    sampleLoop fill p next ⟨buffer,0,Nat.zero_le _⟩
partial_fixpoint

private def sample (fill : Fill) (p : Sampler A) : IO A :=
  sampleLoop fill p p.initial ⟨ByteArray.empty,0,Nat.zero_le _⟩

/-- `busy` and `poisoned` are runtime states outside the observation
    model: a busy reply depends on timing, and a poisoned handle follows an
    infrastructure failure. Neither is a budget denial. -/
inductive Outcome (A : Type) where
  | released (value : A)
  | denied
  | busy
  | poisoned
  | infrastructureFailure
  deriving Repr

def Outcome.map (f : A → B) : Outcome A → Outcome B
  | .released a => .released (f a)
  | .denied => .denied
  | .busy => .busy
  | .poisoned => .poisoned
  | .infrastructureFailure => .infrastructureFailure

/-- A machine cell is idle with its state, held by a running step, or
    permanently poisoned after a failed step. -/
inductive Cell (S : Type) where
  | ready (state : S)
  | busy
  | poisoned

/-- An alias copies only the submission closure, not the state. -/
structure MachineHandle (Q A : Type) where
  submit : Q → IO (Outcome A)

/-- Each child owns its own cell. A parent stores neither the cell nor an
    index: disjoint cells realize the logical product registry under
    serialized submissions to each handle. This is a trusted boundary. -/
@[no_expose] def ownMachine (fill : Fill) (machine : Machine X Q A) (x : X) : IO (MachineHandle Q A) := do
  let state ← Std.Mutex.new (Cell.ready (← sample fill (machine.init x)))
  return ⟨fun q => do
    let taken ← mutexTransition state fun
      | .ready s => (.busy, Sum.inl s)
      | .busy => (.busy, Sum.inr Outcome.busy)
      | .poisoned => (.poisoned, Sum.inr Outcome.poisoned)
    match taken with
    | .inr outcome => return outcome
    | .inl before =>
      -- There is no rollback to an earlier private state.
      try
        let (next,out) ← sample fill (machine.step x before q)
        mutexTransition state (fun _ => (.ready next,()))
        return .released out
      catch _ =>
        mutexTransition state (fun _ => (.poisoned,()))
        return .infrastructureFailure⟩

structure BudgetHandle (I H T R : Type) where
  submit : I → IO (Outcome H)
  report : T → BaseIO (Option R)

/-- The shared driver commits the pure ledger before opening a child.
    It holds no accounting mutex during the open, including on failure.
    Reports use the verified `reportAt`, including its distance check. -/
def ownBudget (a : Accountant) (d : T) (covers : T → Bool) (map : I → Map T)
    (openChild : I → IO H) : BaseIO (BudgetHandle I H T a.Report) := do
  let cell ← Std.Mutex.new (BudgetSlot.initial (a.ledger T))
  return {
    submit := fun i => do
      match ← reserveBudgetQueryOutcome (T := BaseIO) (mutexSnapshot cell id) (mutexTransition cell)
          (a.admit d) (map i) with
      | .busy => return .busy
      | .denied => return .denied
      | .granted finish =>
        let result ← runReservedQuery (pure (some finish)) (fun f => monadLift f) fun () => do
          try return .released (← openChild i)
          catch _ => return .infrastructureFailure
        return result.getD .denied
    report := fun r => do
      let ledger ← mutexSnapshot cell BudgetSlot.budget
      return a.reportAt covers ledger r
  }

end OpenDP.PureCore.Runtime
