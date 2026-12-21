import OpenDP.Dynamic.RecursiveMixedOwnership

open OpenDP OpenDP.Dynamic

private def seed : ClientCounts
  | [0] | [0,0] | [1] => some 1
  | _ => none

private def replay : OwnershipHistory (List Nat) Bool → ClientCounts := ownershipReplay seed (fun _ c _ _ => c)

private def choose (h : OwnershipHistory (List Nat) Bool) (path : List Nat) : List Nat :=
  if (replay h path).getD 0 = 0 then [2] else path

private def oneLeft : OwnershipHistory (List Nat) Bool :=
  [(.inr ([0],.release),.inr ()),(.inr ([0],.retain),.inr ())]

private def retired : OwnershipHistory (List Nat) Bool :=
  [(.inr ([0],.release),.inr ()),(.inl [0],.inl true)] ++ oneLeft

private def completed : OwnershipHistory (List Nat) Bool :=
  [(.inl [1],.inl true),(.inl [0,0],.inl true),(.inl [0],.inl false),(.inr ([0],.release),.inr ())] ++ retired

-- Releasing one of two tokens does not change the route. Releasing the
-- last token retires just that path, and a repeat is a public no-op.
example : choose oneLeft [0] = [0] ∧ replay retired [0] = some 0 ∧ replay completed [0] = some 0 := by decide

-- A retired root is not called, but a separately owned descendant and
-- a sibling still are. The reported raw history keeps only the actual
-- effective submissions, not the retain/free events.
example : ownershipCalls choose completed = [([1],true),([0,0],true),([2],false),([0],true)] := rfl

/-- info: 'OpenDP.Dynamic.RecursiveOwnershipRuntime.report_after_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RecursiveOwnershipRuntime.report_after_prefix

/-- info: 'OpenDP.Dynamic.RecursiveOwnershipRuntime.ownership_after_report_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RecursiveOwnershipRuntime.ownership_after_report_prefix

/-- info: 'OpenDP.Dynamic.RecursiveOwnershipRuntime.report_denied_after_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RecursiveOwnershipRuntime.report_denied_after_prefix

/-- info: 'OpenDP.Dynamic.RecursiveOwnershipRuntime.reportTurns_strongRenyiTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RecursiveOwnershipRuntime.reportTurns_strongRenyiTable

/-- info: 'OpenDP.Dynamic.RecursiveBranch.mixedOwnership_reportStable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RecursiveBranch.mixedOwnership_reportStable

/-- info: 'OpenDP.Dynamic.RecursiveBranch.mixedAdmissionReplay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RecursiveBranch.mixedAdmissionReplay

private abbrev MixedQ := RecursiveBranch.MixedQuery Unit Unit Bool
private abbrev MixedA := RecursiveBranch.MixedAnswer Unit
private def mixedRoute : OwnershipHistory MixedQ MixedA → MixedQ → MixedQ
  | _, .inr true => .inl (.inl ())
  | _, _ => .inr false

private def mixedCounts : OwnershipHistory MixedQ MixedA → ClientCounts :=
  ownershipReplay (fun _ => none) (RecursiveBranch.mixedCountAdvance mixedRoute
    (fun _ counts _ _ path => if path = [0] then some 1 else counts path))

-- Only the effective routed request can create a token. A request
-- rewritten to a direct submission cannot resurrect a released path.
private def mixedStart : OwnershipHistory MixedQ MixedA :=
  [(.inl (.inr true),.inl (.inl (some (.inl 0))))]
private def mixedReleased : OwnershipHistory MixedQ MixedA :=
  [(.inl (.inl (.inl ())),.inl (.inr none)),(.inr ([0],.release),.inr ())] ++ mixedStart

example : mixedCounts mixedStart [0] = some 1 ∧ mixedCounts mixedReleased [0] = some 0 := ⟨rfl,rfl⟩