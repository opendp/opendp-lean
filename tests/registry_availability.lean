import OpenDP.Dynamic.RegistryAvailability

open OpenDP.Dynamic

private abbrev Leaves := RegistryLevel Nat (fun _ : Unit => Nat) (fun _ => Unit)
private abbrev Branches := RegistryLevel Nat (fun _ : Unit => Nat) (fun _ => Leaves)

private def tree (branch leaf : LiveBinding Nat Nat) (spent : Nat) : Branches :=
  [⟨(),⟨branch,(3,[⟨(),⟨leaf,(spent,()),1⟩⟩]),0⟩⟩]

-- The intermediate client token is gone. A descendant keeps a separate
-- token and its successor slot can change without observing the ancestor.
example (branch leaf : LiveBinding Nat Nat) (spent : Nat) (u : Void IO.RealWorld)
    (after : leaf.mutex.atState spent u) :
    (tree branch leaf spent).ownedAt
      (fun _ below => below.ownedAt (fun _ _ _ => True)) u := by
  have leaves : RegistryLevel.ownedAt ([⟨(),⟨leaf,(spent,()),1⟩⟩] : Leaves)
      (fun _ _ _ => True) u := by
    apply (RegistryLevel.ownedAt_index _ _ _).mpr
    intro k e hit
    cases k with
    | zero =>
      have eq : (⟨(),⟨leaf,(spent,()),1⟩⟩ : (i : Unit) × RegistryNode Nat Nat Unit) = e := Option.some.inj hit
      cases eq
      exact ⟨fun _ => after,trivial⟩
    | succ k => simp at hit
  apply (RegistryLevel.ownedAt_index _ _ _).mpr
  intro k e hit
  cases k with
  | zero =>
    have eq : (⟨(),⟨branch,(3,[⟨(),⟨leaf,(spent,()),1⟩⟩]),0⟩⟩ : (i : Unit) × RegistryNode Nat Nat Leaves) = e :=
      Option.some.inj hit
    cases eq
    exact ⟨fun dead => (dead rfl).elim,leaves⟩
  | succ k => simp [tree] at hit

-- The same intermediate slot still contributes its full projection.
example (branch leaf : LiveBinding Nat Nat) (spent : Nat) :
    (tree branch leaf spent).ownedSpine.project (fun _ v => v) = [⟨(),3⟩] := rfl
