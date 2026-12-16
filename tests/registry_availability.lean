import OpenDP.Dynamic.RegistryAvailability

open OpenDP.Dynamic

private abbrev Leaves := RegistryLevel Nat (fun _ : Unit => Nat) (fun _ => Unit)
private abbrev Branches := RegistryLevel Nat (fun _ : Unit => Nat) (fun _ => Leaves)

private def tree (branch leaf : LiveBinding Nat Nat) (spent : Nat) : Branches :=
  [⟨(),⟨branch,(3,[⟨(),⟨leaf,(spent,())⟩⟩])⟩⟩]

-- The intermediate client token is gone. A descendant keeps a separate
-- token and its successor slot can change without observing the ancestor.
example (branch leaf : LiveBinding Nat Nat) (spent : Nat) (u : Void IO.RealWorld)
    (after : leaf.mutex.atState spent u) :
    (tree branch leaf spent).availableAt (fun _ => 0)
      (fun _ below => below.availableAt (fun _ => 1) (fun _ _ _ => True)) u := by
  have leaves : RegistryLevel.availableAt ([⟨(),⟨leaf,(spent,())⟩⟩] : Leaves)
      (fun _ => 1) (fun _ _ _ => True) u := by
    apply (RegistryLevel.availableAt_index _ _ _ _).mpr
    intro k i e hit
    cases k with
    | zero =>
      have eq : (⟨(),⟨leaf,(spent,())⟩⟩ : (i : Unit) × RegistryNode Nat Nat Unit) = ⟨i,e⟩ := Option.some.inj hit
      cases eq
      exact ⟨fun _ => after,trivial⟩
    | succ k => simp at hit
  apply (RegistryLevel.availableAt_index _ _ _ _).mpr
  intro k i e hit
  cases k with
  | zero =>
    have eq : (⟨(),⟨branch,(3,[⟨(),⟨leaf,(spent,())⟩⟩])⟩⟩ : (i : Unit) × RegistryNode Nat Nat Leaves) = ⟨i,e⟩ :=
      Option.some.inj hit
    cases eq
    exact ⟨fun dead => (dead rfl).elim,leaves⟩
  | succ k => simp [tree] at hit

-- The same intermediate slot still contributes its full projection.
example (branch leaf : LiveBinding Nat Nat) (spent : Nat) :
    ((tree branch leaf spent).availableSpine (fun _ => 0)).project (fun _ v => v) = [⟨(),3⟩] := by
  rw [RegistryLevel.availableSpine_project]
  rfl
