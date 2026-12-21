import OpenDP.Dynamic.OwnershipReports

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