module

public import OpenDP.Queryable

@[expose] public section

namespace OpenDP.Dynamic

set_option warningAsError true

/-- External semantics of one owned accounting cell, at the boundaries of
    primitive operations. The caller supplies a relation to the runtime heap.
    For a serialized call there is no intervening writer to this cell between
    snapshot and commit. This contract contains no admission or release law. -/
structure SerialMutex (state : Std.Mutex S) where
  atState : S → Void IO.RealWorld → Prop
  snapshot : ∀ {A : Type} (f : S → A) s w, atState s w →
    ∃ u, mutexSnapshot state f w = .mk (f s) u ∧ atState s u
  transition : ∀ {A : Type} (f : S → S × A) s w, atState s w →
    ∃ u, mutexTransition state f w = .mk (f s).2 u ∧ atState (f s).1 u

/-- A serialized cell observed only at the transitions the application
    permits. Snapshot projections leave the represented state intact. -/
structure SerialMutexWithWrites (state : Std.Mutex S) (writes : S → S → Prop) where
  atState : S → Void IO.RealWorld → Prop
  snapshot : ∀ {A : Type} (f : S → A) s w, atState s w →
    ∃ u, mutexSnapshot state f w = .mk (f s) u ∧ atState s u
  transition : ∀ {A : Type} (f : S → S × A) s w, atState s w → writes s (f s).1 →
    ∃ u, mutexTransition state f w = .mk (f s).2 u ∧ atState (f s).1 u

def SerialMutex.restrictWrites {state : Std.Mutex S} (rt : SerialMutex state)
    (writes : S → S → Prop) : SerialMutexWithWrites state writes where
  atState := rt.atState
  snapshot := rt.snapshot
  transition f s w h _ := rt.transition f s w h

/-- External frame law for two live allocations: an atomic transition
    of `other` does not change the tracked cell. This is a condition
    on the logical schedule as well as on disjoint heap ownership;
    it does not follow just from different public names. -/
def SerialMutex.frames {state : Std.Mutex S} (rt : SerialMutex state) (other : Std.Mutex T) : Prop :=
  ∀ {A : Type} (f : T → T × A) {s w u a}, rt.atState s w →
    mutexTransition other f w = .mk a u → rt.atState s u

/-- A read-only snapshot preserves an ambient heap observation, e.g.
    a simultaneous observation of the other live cells. -/
def snapshotFrame (cell : Std.Mutex S) (ambient : Void IO.RealWorld → Prop) : Prop :=
  ∀ {A : Type} (f : S → A) {w u a}, ambient w → mutexSnapshot cell f w = .mk a u → ambient u

/-- An atomic transition on one cell preserves an ambient observation of
    untouched cells. Aliases of the transitioned cell cannot be treated
    as untouched allocations. -/
def transitionFrame (cell : Std.Mutex S) (ambient : Void IO.RealWorld → Prop) : Prop :=
  ∀ {A : Type} (f : S → S × A) {w u a}, ambient w → mutexTransition cell f w = .mk a u → ambient u

/-- The proof-side allocation contract for one child. The name is not a
    pointer observation in the protocol: it is the live handle identity
    supplied by the native representation. The contract does not specify
    the child constructor, its public map, or its logical admission. -/
structure ChildAllocation (S H : Type) [DecidableEq H]
    (before : List (Option H)) (initial : S) where
  name : Std.Mutex S → H
  mutex : (cell : Std.Mutex S) → SerialMutex cell
  initialized : ∀ (w u : Void IO.RealWorld) cell,
    Std.Mutex.new initial w = .mk cell u → (mutex cell).atState initial u
  fresh : ∀ (w u : Void IO.RealWorld) cell,
    Std.Mutex.new initial w = .mk cell u → ∀ k : Nat, before[k]? ≠ some (some (name cell))

/-- Allocation against a live heap observation. Freshness is required only
    when the prior registry is realized in the allocation's entry world. -/
structure FramedChildAllocation (S H : Type) [DecidableEq H]
    (before : List (Option H)) (initial : S) (ambient : Void IO.RealWorld → Prop) where
  name : Std.Mutex S → H
  mutex : (cell : Std.Mutex S) → SerialMutex cell
  initialized : ∀ (w u : Void IO.RealWorld) cell, ambient w →
    Std.Mutex.new initial w = .mk cell u → (mutex cell).atState initial u
  fresh : ∀ (w u : Void IO.RealWorld) cell, ambient w →
    Std.Mutex.new initial w = .mk cell u → ∀ k : Nat, before[k]? ≠ some (some (name cell))

/-- Use an allocation certificate in a stronger startup invariant. The
    actual reference name and observer are unchanged. -/
def FramedChildAllocation.restrict {S H : Type} [DecidableEq H] {before : List (Option H)}
    {ambient stronger : Void IO.RealWorld → Prop} {initial : S}
    (alloc : FramedChildAllocation S H before initial ambient) (implies : ∀ w, stronger w → ambient w) :
    FramedChildAllocation S H before initial stronger where
  name := alloc.name
  mutex := alloc.mutex
  initialized w u cell prior h := alloc.initialized w u cell (implies w prior) h
  fresh w u cell prior h := alloc.fresh w u cell (implies w prior) h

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

end OpenDP.Dynamic
