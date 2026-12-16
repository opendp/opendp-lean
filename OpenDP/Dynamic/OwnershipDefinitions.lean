module

public import OpenDP.Dynamic.StateDefinitions
public import OpenDP.Dynamic.RegistryRetirement
public import OpenDP.Protocols.PublicTurns

@[expose] public section

namespace OpenDP.Dynamic

set_option warningAsError true

/-- An ownership operation on an existing client token. Neither operation
    calls the queryable or changes its slot. -/
inductive ReferenceAction where
  | retain
  | release
  deriving DecidableEq

def ReferenceAction.remaining (action : ReferenceAction) (aliases : Nat) : Nat :=
  match action with
  | .retain => aliases + 2
  | .release => aliases

abbrev OwnershipRequest := List Nat × ReferenceAction
abbrev OwnershipQuery (Q : Type) := Q ⊕ OwnershipRequest
abbrev OwnershipAnswer (A : Type) := A ⊕ Unit
abbrev OwnershipHistory (Q A : Type) := History (OwnershipQuery Q) (OwnershipAnswer A)

/-- Only stateful requests are rewritten. For example a client policy
    may direct an unavailable target to the enclosing out-of-range
    denial. Ownership requests are logged unchanged. -/
def ownershipPolicy (route : OwnershipHistory Q A → Q → Q) (h : OwnershipHistory Q A) :
    OwnershipQuery Q → OwnershipQuery Q
  | .inl q => .inl (route h q)
  | .inr act => .inr act

/-- An acknowledgement records the end of an ownership turn. The
    analyst can replay its public counts to distinguish an operation
    from a no-op refusal; no physical reference count is returned. -/
noncomputable def ownershipClient (p : Protocol X Q A) (route : OwnershipHistory Q A → Q → Q) :
    Protocol X (OwnershipQuery Q) (OwnershipAnswer A) :=
  (p.withPublicTurns (fun _ _ => ())).rewriteQueries (ownershipPolicy route)

/-- Actual stateful requests, including client-side denials, in the
    order used by the underlying verified dispatcher. -/
def ownershipCalls (route : OwnershipHistory Q A → Q → Q) (h : OwnershipHistory Q A) : History Q A :=
  publicTurnCalls (canonicalClientQueries (ownershipPolicy route) h)

/-- Public token replay, without exposing either ABI name or return
    world in the view. An invalid ownership request is a client no-op. -/
def OwnershipBoundary.replayReference (action : ReferenceAction) : Option Nat → Option Nat
  | some (n+1) => some (action.remaining n)
  | count => count

abbrev ClientCounts := List Nat → Option Nat

/-- Replay a caller's public roster. The admission decoder uses only
    public replies on stateful turns. Ownership turns use the same
    count update as the modeled ABI boundary. -/
def ownershipReplay (initial : ClientCounts)
    (admission : OwnershipHistory Q A → ClientCounts → Q → A → ClientCounts) : OwnershipHistory Q A → ClientCounts
  | [] => initial
  | (.inl q,.inl a)::h => admission h (ownershipReplay initial admission h) q a
  | (.inr (path,action),.inr ())::h => fun target =>
    let counts := ownershipReplay initial admission h
    if target = path then OwnershipBoundary.replayReference action (counts target) else counts target
  | _::h => ownershipReplay initial admission h

end OpenDP.Dynamic
