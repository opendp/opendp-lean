module

public import OpenDP.Dynamic.ReferenceBoundaries

@[expose] public section

namespace OpenDP.Dynamic

set_option warningAsError true

variable {I H : Type} {Root Below : I → Type}

/-- A client roster masks dead bindings, not ghost slots. The ghost
    node's name and frozen slot are not a usable client reference.
    `tokens` is scoped by logical index and counts client-owned aliases. -/
def RegistryLevel.availableSpine (cs : RegistryLevel H Root Below) (tokens : Nat → Nat) : LiveRegistry H Root :=
  cs.mapIdx fun k e => ⟨e.1,⟨e.2.state.1,if tokens k = 0 then none else some e.2.binding⟩⟩

/-- Retirement of a node's own handle does not remove the observation
    of its separately owned descendants. -/
def RegistryLevel.availableAt (cs : RegistryLevel H Root Below) (tokens : Nat → Nat)
    (atBelow : ∀ i, Below i → Void IO.RealWorld → Prop) (w : Void IO.RealWorld) : Prop :=
  (cs.availableSpine tokens).atWorld w ∧ cs.belowAt atBelow w

private theorem RegistryLevel.get_availableSpine (cs : RegistryLevel H Root Below) (tokens : Nat → Nat)
    (k : Nat) (i : I) (e : RegistryNode H (Root i) (Below i)) (hit : cs[k]? = some ⟨i,e⟩) :
    (cs.availableSpine tokens)[k]? = some ⟨i,⟨e.state.1,if tokens k = 0 then none else some e.binding⟩⟩ := by
  simp only [RegistryLevel.availableSpine,List.getElem?_mapIdx,hit,Option.map_some]

/-- Projecting a mask changes no native slot, not even a retired one. -/
theorem RegistryLevel.availableSpine_project {S : I → Type} (cs : RegistryLevel H Root Below) (tokens : Nat → Nat)
    (f : ∀ i, Root i → S i) : (cs.availableSpine tokens).project f = cs.project (fun i s => f i s.1) := by
  apply List.ext_getElem?
  intro k
  simp only [LiveRegistry.project,RegistryLevel.availableSpine,RegistryLevel.project,List.getElem?_map,List.getElem?_mapIdx]
  cases cs[k]? <;> rfl

/-- Changing one positive token count either preserves availability or
    vacates exactly that spine entry. The descendants are not involved. -/
theorem RegistryLevel.availableSpine_update (cs : RegistryLevel H Root Below) (tokens : Nat → Nat) {k n : Nat}
    (live : tokens k ≠ 0) : cs.availableSpine (Function.update tokens k n) =
      if n = 0 then (cs.availableSpine tokens).forget k else cs.availableSpine tokens := by
  unfold LiveRegistry.forget
  by_cases last : n = 0
  · simp only [last,ite_true]
    apply List.ext_getElem?
    intro j
    by_cases same : j = k
    · subst j
      simp only [RegistryLevel.availableSpine,List.getElem?_mapIdx,Function.update_self,ite_true]
      cases h : cs[k]? <;> simp [h,live,List.getElem?_set_self',Function.const]
    · simp only [RegistryLevel.availableSpine,List.getElem?_mapIdx,Function.update_of_ne same]
      cases cs[k]? <;> simp only [Option.map_none,Option.map_some,List.getElem?_set_ne (Ne.symm same),List.getElem?_mapIdx]
  · simp only [last,ite_false]
    apply List.ext_getElem?
    intro j
    simp only [RegistryLevel.availableSpine,List.getElem?_mapIdx]
    by_cases same : j = k
    · subst j
      simp only [Function.update_self,last,live,ite_false]
    · rw [Function.update_of_ne same]

/-- Append a newly returned handle with its first client token. No
    existing name moves and a dead slot is not reused. -/
theorem RegistryLevel.availableSpine_append (cs : RegistryLevel H Root Below) (tokens : Nat → Nat) (i : I)
    (e : RegistryNode H (Root i) (Below i)) :
    RegistryLevel.availableSpine (cs ++ [⟨i,e⟩]) (Function.update tokens cs.length 1) =
      cs.availableSpine tokens ++ [⟨i,⟨e.state.1,some e.binding⟩⟩] := by
  unfold RegistryLevel.availableSpine
  rw [List.mapIdx_append]
  have old : cs.mapIdx (fun k e => (⟨e.1,⟨e.2.state.1,
        if Function.update tokens cs.length 1 k = 0 then none else some e.2.binding⟩⟩ : (i : I) × LiveEntry H (Root i))) =
      cs.mapIdx (fun k e => ⟨e.1,⟨e.2.state.1,if tokens k = 0 then none else some e.2.binding⟩⟩) := by
    apply List.ext_getElem?
    intro k
    simp only [List.getElem?_mapIdx]
    cases hit : cs[k]? with
    | none => rfl
    | some e =>
      have lt : k < cs.length := (List.getElem?_eq_some_iff.mp hit).1
      rw [Function.update_of_ne (Nat.ne_of_lt lt)]
  rw [old]
  simp

/-- Lend the selected subtree its own observation and the off-path
    observations. The selected root cell itself is required only when
    its handle is live. -/
theorem RegistryLevel.availableAt_index (cs : RegistryLevel H Root Below) (tokens : Nat → Nat)
    (atBelow : ∀ i, Below i → Void IO.RealWorld → Prop) (w : Void IO.RealWorld) :
    cs.availableAt tokens atBelow w ↔ ∀ k i (e : RegistryNode H (Root i) (Below i)),
      cs[k]? = some ⟨i,e⟩ → (tokens k ≠ 0 → e.binding.mutex.atState e.state.1 w) ∧ atBelow i e.state.2 w := by
  constructor
  · intro atWorld k i e hit
    refine ⟨fun live => ?_,atWorld.2 _ (List.mem_of_getElem? hit)⟩
    have spine := cs.get_availableSpine tokens k i e hit
    simp only [live,ite_false] at spine
    exact atWorld.1 _ (List.mem_of_getElem? spine) e.binding rfl
  · intro indices
    constructor
    · intro e mem b binding
      obtain ⟨k,hk⟩ := List.getElem?_of_mem mem
      rw [RegistryLevel.availableSpine,List.getElem?_mapIdx] at hk
      cases hit : cs[k]? with
      | none => simp [hit] at hk
      | some node =>
        have same := Option.some.inj (by simpa only [hit,Option.map_some] using hk)
        subst e
        by_cases live : tokens k = 0
        · simp [live] at binding
        · simp only [live,ite_false,Option.some.injEq] at binding
          cases binding
          exact (indices k node.1 node.2 hit).1 live
    · intro e mem
      obtain ⟨k,hk⟩ := List.getElem?_of_mem mem
      exact (indices k e.1 e.2 hk).2

/-- Reassemble a routed update even through a retired ancestor: off-path
    slots have the same mask, the selected subtree supplies its own
    frame, and the selected root is observed only if still addressable. -/
theorem RegistryLevel.availableAt_set (cs : RegistryLevel H Root Below) (tokens : Nat → Nat)
    (atBelow : ∀ i, Below i → Void IO.RealWorld → Prop) (k : Nat) (i : I) (e : RegistryNode H (Root i) (Below i))
    (w : Void IO.RealWorld) (here : tokens k ≠ 0 → e.binding.mutex.atState e.state.1 w)
    (below : atBelow i e.state.2 w) (others : ∀ j, j ≠ k → ∀ l (old : RegistryNode H (Root l) (Below l)),
      cs[j]? = some ⟨l,old⟩ → (tokens j ≠ 0 → old.binding.mutex.atState old.state.1 w) ∧ atBelow l old.state.2 w) :
    RegistryLevel.availableAt (cs.set k ⟨i,e⟩) tokens atBelow w := by
  apply (RegistryLevel.availableAt_index _ _ _ _).mpr
  intro j l old hit
  by_cases same : j = k
  · subst j
    rw [List.getElem?_set_self'] at hit
    cases prior : cs[k]? with
    | none => simp [prior] at hit
    | some prev =>
      have eq : (⟨i,e⟩ : (i : I) × RegistryNode H (Root i) (Below i)) = ⟨l,old⟩ := by
        simpa [prior,Function.const] using hit
      cases eq
      exact ⟨here,below⟩
  · rw [List.getElem?_set_ne (Ne.symm same)] at hit
    exact others j same l old hit

/-- A live route still names its exact captured closure. This requires
    the token at the final target, not a token for any ancestor. -/
theorem RegistryLevel.available_route [DecidableEq H] (cs : RegistryLevel H Root Below) (tokens : Nat → Nat)
    (valid : DistinctLiveHandles (cs.availableSpine tokens).names) (k : Nat) (i : I)
    (e : RegistryNode H (Root i) (Below i)) (hit : cs[k]? = some ⟨i,e⟩) (live : tokens k ≠ 0)
    (q : PackedMeasurement) :
    let spine := cs.availableSpine tokens
    spine.clientIndex k = k ∧
    ((resolveLogicalHandle spine.names e.binding.name).bind (fun j => spine[j]?.bind fun x =>
      x.2.binding.map (fun b => ffiQueryableEval (.queryable b.queryable) q))) =
    some (ffiQueryableEval (.queryable e.binding.queryable) q) := by
  dsimp only
  have selected := cs.get_availableSpine tokens k i e hit
  simp only [live,ite_false] at selected
  have named : (cs.availableSpine tokens).names[k]? = some (some e.binding.name) := by
    simp [LiveRegistry.names,List.getElem?_map,selected]
  exact ⟨by simp only [LiveRegistry.clientIndex,Dynamic.clientIndex,named],
    (cs.availableSpine tokens).route valid _ k i e.state.1 e.binding selected rfl q⟩

/-- An unavailable root is denied by the client without passing its
    pointer to the FFI. This does not say its descendants are unavailable. -/
theorem RegistryLevel.unavailable_index (cs : RegistryLevel H Root Below) (tokens : Nat → Nat)
    (k : Nat) (i : I) (e : RegistryNode H (Root i) (Below i))
    (hit : cs[k]? = some ⟨i,e⟩) (dead : tokens k = 0) : (cs.availableSpine tokens).clientIndex k = cs.length := by
  have selected := cs.get_availableSpine tokens k i e hit
  simp only [dead,ite_true] at selected
  have vacant : (cs.availableSpine tokens).names[k]? = some none := by
    simp [LiveRegistry.names,List.getElem?_map,selected]
  simp only [LiveRegistry.clientIndex,Dynamic.clientIndex,vacant]
  simp only [LiveRegistry.names,List.length_map,RegistryLevel.availableSpine,List.length_mapIdx]

/-- Retaining another alias stays on the same logical route and
    preserves the subtree observation. -/
theorem RegistryLevel.retain_available [DecidableEq H] (refs : NativeReferences H)
    (cs : RegistryLevel H Root Below) (tokens : Nat → Nat) (atBelow : ∀ i, Below i → Void IO.RealWorld → Prop)
    (valid : DistinctLiveHandles (cs.availableSpine tokens).names) (k : Nat) (i : I)
    (e : RegistryNode H (Root i) (Below i)) (hit : cs[k]? = some ⟨i,e⟩)
    (n : Nat) (count : tokens k = n+1) (w u : Void IO.RealWorld)
    (owned : refs.references e.binding.name (n+1) w) (actual : refs.retain e.binding.name w u)
    (frame : (cs.availableSpine tokens).bindingFrame (fun _ => False) u)
    (descendants : cs.belowAt atBelow u) :
    let next := Function.update tokens k (n+2)
    refs.references e.binding.name (n+2) u ∧ cs.availableAt next atBelow u ∧
      resolveLogicalHandle (cs.availableSpine next).names e.binding.name = some k := by
  have live : tokens k ≠ 0 := by simp [count]
  have selected := cs.get_availableSpine tokens k i e hit
  simp only [live,ite_false] at selected
  obtain ⟨refs',roots,resolve⟩ := (cs.availableSpine tokens).retain_boundary refs valid
    k i e.state.1 e.binding selected n w u owned actual frame
  simp only [RegistryLevel.availableAt,cs.availableSpine_update tokens live,Nat.succ_ne_zero,ite_false]
  exact ⟨refs',⟨roots,descendants⟩,resolve⟩

/-- Releasing one client token at this level preserves the frozen
    logical tree and all still-owned observations. On last release
    the old root cell is not part of the return-world frame, even
    though its descendant observation still is. -/
theorem RegistryLevel.release_available [DecidableEq H] (refs : NativeReferences H)
    (cs : RegistryLevel H Root Below) (tokens : Nat → Nat) (atBelow : ∀ i, Below i → Void IO.RealWorld → Prop)
    (valid : DistinctLiveHandles (cs.availableSpine tokens).names) (k : Nat) (i : I)
    (e : RegistryNode H (Root i) (Below i)) (hit : cs[k]? = some ⟨i,e⟩)
    (n : Nat) (count : tokens k = n+1) (w u : Void IO.RealWorld)
    (owned : refs.references e.binding.name (n+1) w) (actual : refs.release e.binding.name w u)
    (frame : (cs.availableSpine tokens).bindingFrame (fun j => n = 0 ∧ j = k) u)
    (descendants : cs.belowAt atBelow u) :
    let next := Function.update tokens k n
    refs.references e.binding.name n u ∧ cs.availableAt next atBelow u ∧
      DistinctLiveHandles (cs.availableSpine next).names ∧
      resolveLogicalHandle (cs.availableSpine next).names e.binding.name = if n = 0 then none else some k := by
  have live : tokens k ≠ 0 := by simp [count]
  have selected := cs.get_availableSpine tokens k i e hit
  simp only [live,ite_false] at selected
  obtain ⟨refs',roots,distinct,_,resolve⟩ := (cs.availableSpine tokens).release_boundary refs valid
    k i e.state.1 e.binding selected n w u owned actual frame (fun _ v => v)
  simp only [RegistryLevel.availableAt,cs.availableSpine_update tokens live]
  exact ⟨refs',⟨roots,descendants⟩,distinct,resolve⟩

/-- Availability stored in the raw registry rather than in an external
    mask. A zero-token node keeps its ghost slot and descendants. -/
def RegistryLevel.ownedSpine (cs : RegistryLevel H Root Below) : LiveRegistry H Root :=
  cs.map fun e => ⟨e.1,⟨e.2.state.1,if e.2.tokens = 0 then none else some e.2.binding⟩⟩

abbrev RegistryNode.IsLive (node : RegistryNode H S T) : Prop := node.tokens ≠ 0

theorem RegistryLevel.ownedSpine_eq (cs : RegistryLevel H Root Below) :
    cs.ownedSpine = cs.availableSpine (fun k => (cs[k]?.map fun e => e.2.tokens).getD 0) := by
  apply List.ext_getElem?
  intro k
  cases hit : cs[k]? <;> simp only [RegistryLevel.ownedSpine,RegistryLevel.availableSpine,List.getElem?_map,
    List.getElem?_mapIdx,hit,Option.map_none,Option.map_some,Option.getD_some]

def RegistryLevel.ownedAt (cs : RegistryLevel H Root Below)
    (atBelow : ∀ i, Below i → Void IO.RealWorld → Prop) (w : Void IO.RealWorld) : Prop :=
  cs.ownedSpine.atWorld w ∧ cs.belowAt atBelow w

def RegistryLevel.ownedOthersAt (cs : RegistryLevel H Root Below)
    (atBelow : ∀ i, Below i → Void IO.RealWorld → Prop) (k : Nat) (w : Void IO.RealWorld) : Prop :=
  ∀ j, j ≠ k → ∀ (e : (i : I) × RegistryNode H (Root i) (Below i)), cs[j]? = some e →
    (e.2.IsLive → e.2.binding.mutex.atState e.2.state.1 w) ∧ atBelow e.1 e.2.state.2 w

theorem RegistryLevel.ownedAt_index (cs : RegistryLevel H Root Below)
    (atBelow : ∀ i, Below i → Void IO.RealWorld → Prop) (w : Void IO.RealWorld) :
    cs.ownedAt atBelow w ↔ ∀ (k : Nat) (e : (i : I) × RegistryNode H (Root i) (Below i)), cs[k]? = some e →
      (e.2.IsLive → e.2.binding.mutex.atState e.2.state.1 w) ∧ atBelow e.1 e.2.state.2 w := by
  unfold RegistryLevel.ownedAt
  rw [cs.ownedSpine_eq,← RegistryLevel.availableAt,RegistryLevel.availableAt_index]
  constructor
  · intro each k e hit
    simpa [hit] using each k e.1 e.2 hit
  · intro each k i e hit
    simpa [hit] using each k ⟨i,e⟩ hit

theorem RegistryLevel.ownedAt_set (cs : RegistryLevel H Root Below)
    (atBelow : ∀ i, Below i → Void IO.RealWorld → Prop) (k : Nat) (i : I)
    (e : RegistryNode H (Root i) (Below i)) (w : Void IO.RealWorld)
    (frame : cs.ownedOthersAt atBelow k w) (here : e.IsLive → e.binding.mutex.atState e.state.1 w)
    (below : atBelow i e.state.2 w) : RegistryLevel.ownedAt (cs.set k ⟨i,e⟩) atBelow w := by
  apply (RegistryLevel.ownedAt_index _ _ _).mpr
  intro j node hit
  by_cases same : j = k
  · subst j
    rw [List.getElem?_set_self'] at hit
    cases prior : cs[k]? with
    | none => simp [prior] at hit
    | some old =>
      have eq : (⟨i,e⟩ : (i : I) × RegistryNode H (Root i) (Below i)) = node := by
        simpa [prior,Function.const] using hit
      cases eq
      exact ⟨here,below⟩
  · rw [List.getElem?_set_ne (Ne.symm same)] at hit
    exact frame j same node hit

theorem RegistryLevel.ownedAt_route (cs : RegistryLevel H Root Below)
    (atBelow : ∀ i, Below i → Void IO.RealWorld → Prop) (k : Nat) (i : I)
    (e : RegistryNode H (Root i) (Below i)) (hit : cs[k]? = some ⟨i,e⟩) (w : Void IO.RealWorld) :
    cs.ownedAt atBelow w ↔ (e.IsLive → e.binding.mutex.atState e.state.1 w) ∧
      atBelow i e.state.2 w ∧ cs.ownedOthersAt atBelow k w := by
  constructor
  · intro world
    have each := (cs.ownedAt_index atBelow w).mp world
    exact ⟨(each k _ hit).1,(each k _ hit).2,fun j _ v found => each j v found⟩
  · rintro ⟨here,below,frame⟩
    obtain ⟨valid,eq⟩ := List.getElem?_eq_some_iff.mp hit
    have unchanged : cs.set k ⟨i,e⟩ = cs := by
      rw [← eq]
      exact List.set_getElem_self valid
    rw [← unchanged]
    exact cs.ownedAt_set atBelow k i e w frame here below

theorem RegistryLevel.ownedAt_append (cs : RegistryLevel H Root Below)
    (atBelow : ∀ i, Below i → Void IO.RealWorld → Prop) (i : I) (e : RegistryNode H (Root i) (Below i))
    (w : Void IO.RealWorld) (live : e.IsLive)
    (roots : (cs.ownedSpine ++ [⟨i,⟨e.state.1,some e.binding⟩⟩] : LiveRegistry H Root).atWorld w)
    (prior : cs.belowAt atBelow w) (fresh : atBelow i e.state.2 w) :
    RegistryLevel.ownedAt (cs ++ [⟨i,e⟩]) atBelow w := by
  refine ⟨?_,?_⟩
  · simpa only [RegistryLevel.ownedSpine,List.map_append,List.map_cons,List.map_nil,live,ite_false] using roots
  · intro v mem
    rcases List.mem_append.mp mem with old | new
    · exact prior v old
    · obtain rfl := List.mem_singleton.mp new
      exact fresh

theorem RegistryLevel.ownedNames_set_state (cs : RegistryLevel H Root Below) (k : Nat) (i : I)
    (e : RegistryNode H (Root i) (Below i)) (hit : cs[k]? = some ⟨i,e⟩) (s : Root i × Below i) :
    (RegistryLevel.ownedSpine (cs.set k ⟨i,{e with state := s}⟩)).names = cs.ownedSpine.names := by
  apply List.ext_getElem?
  intro j
  by_cases eq : k = j
  · subst j
    simp [LiveRegistry.names,RegistryLevel.ownedSpine,List.getElem?_map,List.getElem?_set_self',hit,Function.const]
  · simp [LiveRegistry.names,RegistryLevel.ownedSpine,List.getElem?_map,List.getElem?_set_ne eq]

end OpenDP.Dynamic
