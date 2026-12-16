module

public import OpenDP.Dynamic.RegistryRetirement

@[expose] public section

namespace OpenDP.Dynamic

set_option warningAsError true

/-- External contract for the C ABI's `odp_value_retain` and
    `odp_value_free` at serial call boundaries. `references` counts
    client-owned live tokens, not Lean's physical reference count. Zero
    client tokens neither implies reclamation nor permits a stale call.
    The C generator calls `lean_inc`/`lean_dec`; this relation does not
    claim to verify their compiled implementation or scheduler. -/
structure NativeReferences (H : Type) where
  references : H → Nat → Void IO.RealWorld → Prop
  retain : H → Void IO.RealWorld → Void IO.RealWorld → Prop
  release : H → Void IO.RealWorld → Void IO.RealWorld → Prop
  retained : ∀ name n w u, references name (n+1) w → retain name w u → references name (n+2) u
  released : ∀ name n w u, references name (n+1) w → release name w u → references name n u

/-- Frame live bindings by their logical index. Declaring a slot vacant
    imposes no return-world condition on its old cell. -/
def LiveRegistry.bindingFrame {I H : Type} {Slot : I → Type} (cs : LiveRegistry H Slot)
    (affected : Nat → Prop) (u : Void IO.RealWorld) : Prop :=
  ∀ j e, cs[j]? = some e → ¬ affected j → ∀ b, e.2.binding = some b → b.mutex.atState e.2.slot u

/-- All observations survive an ownership operation that affects no
    slot, even if it changes the number of aliases to a handle. -/
theorem LiveRegistry.atWorld_of_bindingFrame {I H : Type} {Slot : I → Type} (cs : LiveRegistry H Slot)
    (u : Void IO.RealWorld) (frame : cs.bindingFrame (fun _ => False) u) : cs.atWorld u := by
  intro e mem b binding
  obtain ⟨j,hit⟩ := List.getElem?_of_mem mem
  exact frame j e hit not_false b binding

/-- Carry all still-live cells through an external last-release event.
    In particular this does not need the retired cell to be readable in
    the return world. -/
theorem LiveRegistry.forget_atWorld_of_bindingFrame {I H : Type} {Slot : I → Type} (cs : LiveRegistry H Slot)
    (k : Nat) (e : (i : I) × LiveEntry H (Slot i)) (hit : cs[k]? = some e) (u : Void IO.RealWorld)
    (frame : cs.bindingFrame (· = k) u) : (cs.forget k).atWorld u := by
  have cleared : cs.forget k = cs.set k ⟨e.1,⟨e.2.slot,none⟩⟩ := by
    simp [LiveRegistry.forget,hit]
  rw [cleared]
  intro entry mem b binding
  obtain ⟨j,hj⟩ := List.getElem?_of_mem mem
  by_cases same : j = k
  · subst j
    rw [List.getElem?_set_self',hit] at hj
    have eq : (⟨e.1,⟨e.2.slot,none⟩⟩ : (i : I) × LiveEntry H (Slot i)) = entry := by
      simpa [Function.const] using hj
    subst entry
    cases binding
  · rw [List.getElem?_set_ne (Ne.symm same)] at hj
    exact frame j entry hj same b binding

/-- Retaining an owned handle gives another alias of the same live
    binding, with no append, budget change or charge. The heap frame
    for the ABI action is external. -/
theorem LiveRegistry.retain_boundary {I H : Type} [DecidableEq H] {Slot : I → Type}
    (refs : NativeReferences H) (cs : LiveRegistry H Slot) (valid : DistinctLiveHandles cs.names)
    (k : Nat) (i : I) (s : Slot i) (b : LiveBinding H (Slot i)) (hit : cs[k]? = some ⟨i,⟨s,some b⟩⟩)
    (n : Nat) (w u : Void IO.RealWorld) (owned : refs.references b.name (n+1) w)
    (actual : refs.retain b.name w u) (frame : cs.bindingFrame (fun _ => False) u) :
    refs.references b.name (n+2) u ∧ cs.atWorld u ∧ resolveLogicalHandle cs.names b.name = some k := by
  have named : cs.names[k]? = some (some b.name) := by
    simp [LiveRegistry.names,List.getElem?_map,hit]
  exact ⟨refs.retained _ _ _ _ owned actual,cs.atWorld_of_bindingFrame u frame,
    (resolveLogicalHandle_eq _ valid _ _).2 named⟩

/-- A release with aliases remaining preserves the route; the last
    release retires the binding while keeping its logical slot and
    projected accounting. Surviving routes therefore remain valid.
    This theorem stops at the ABI ownership contract, not object
    reclamation or an arbitrary interleaving of native freeing. -/
theorem LiveRegistry.release_boundary {I H : Type} [DecidableEq H] {Slot S : I → Type}
    (refs : NativeReferences H) (cs : LiveRegistry H Slot) (valid : DistinctLiveHandles cs.names)
    (k : Nat) (i : I) (s : Slot i) (b : LiveBinding H (Slot i)) (hit : cs[k]? = some ⟨i,⟨s,some b⟩⟩)
    (n : Nat) (w u : Void IO.RealWorld) (owned : refs.references b.name (n+1) w)
    (actual : refs.release b.name w u) (frame : cs.bindingFrame (fun j => n = 0 ∧ j = k) u)
    (project : ∀ i, Slot i → S i) :
    let after := if n = 0 then cs.forget k else cs
    refs.references b.name n u ∧ after.atWorld u ∧ DistinctLiveHandles after.names ∧
    after.project project = cs.project project ∧
    resolveLogicalHandle after.names b.name = (if n = 0 then none else some k) := by
  have named : cs.names[k]? = some (some b.name) := by
    simp [LiveRegistry.names,List.getElem?_map,hit]
  have resolves := (resolveLogicalHandle_eq _ valid _ _).2 named
  refine ⟨refs.released _ _ _ _ owned actual,?_⟩
  by_cases last : n = 0
  · simp only [last,ite_true]
    refine ⟨cs.forget_atWorld_of_bindingFrame k _ hit u (fun j e h other b hb => frame j e h (fun h => other h.2) b hb),
      ?_,cs.forget_project k project,?_⟩
    · rw [cs.forget_names]
      exact distinctLiveHandles_drop _ valid k
    · simpa using cs.forget_resolve valid k k b.name resolves
  · simp only [last,ite_false]
    exact ⟨cs.atWorld_of_bindingFrame u (fun j e h _ b hb => frame j e h (fun h => last h.1) b hb),valid,trivial,resolves⟩

end OpenDP.Dynamic
