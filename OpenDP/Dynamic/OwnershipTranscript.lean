module

public import OpenDP.Dynamic.RecursiveOwnership
public import OpenDP.Dynamic.RegistryReplay
public import OpenDP.Protocols.PublicTurns
public import OpenDP.ConcurrentDP
public import OpenDP.ConcurrentAccounting

@[expose] public section

namespace OpenDP.Dynamic

set_option warningAsError true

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

/-- Select a checked operation on a live token or refuse a vacant or
    missing path without calling the FFI. A separate observation frames
    the pinned original root. -/
inductive OwnershipBoundary {node : RecursiveNode X Q A H} (owner : RecursiveOwnership node)
    (refs : NativeReferences H) (root : LiveBinding H node.Slot) (s : node.Slot × node.Below)
    (request : OwnershipRequest) : Type where
  | clientDenied (vacant : ((owner.handles s.2 request.1).map Prod.snd).getD 0 = 0)
      (world : Void IO.RealWorld) (observed : root.mutex.atState s.1 world ∧ node.belowAt s.2 world) : OwnershipBoundary owner refs root s request
  | physical (plan : owner.Plan refs s.2 request.1 request.2 (root.mutex.atState s.1)) : OwnershipBoundary owner refs root s request

namespace OwnershipBoundary

variable {node : RecursiveNode X Q A H} {owner : RecursiveOwnership node} {refs : NativeReferences H}
  {root : LiveBinding H node.Slot} {s : node.Slot × node.Below} {request : OwnershipRequest}

def next (turn : OwnershipBoundary owner refs root s request) : node.Slot × node.Below :=
  match turn with
  | .clientDenied _ _ _ => s
  | .physical plan => (s.1,(owner.step plan).next)

theorem project_eq (turn : OwnershipBoundary owner refs root s request) : node.project turn.next = node.project s := by
  cases turn with
  | clientDenied => rfl
  | physical plan => exact (owner.step plan).projects _

/-- Public token replay, without exposing either ABI name or return
    world in the view. An invalid ownership request is a client no-op. -/
def replayReference (action : ReferenceAction) : Option Nat → Option Nat
  | some (n+1) => some (action.remaining n)
  | count => count

theorem replay (turn : OwnershipBoundary owner refs root s request) (path : List Nat) :
    (owner.handles turn.next.2 path).map Prod.snd =
      if path = request.1 then replayReference request.2 ((owner.handles s.2 path).map Prod.snd)
      else (owner.handles s.2 path).map Prod.snd := by
  cases turn with
  | clientDenied vacant _ _ =>
    by_cases same : path = request.1
    · subst path
      simp only [next,ite_true]
      cases count : (owner.handles s.2 request.1).map Prod.snd with
      | none => rfl
      | some n =>
        have zero : n = 0 := by simpa [count] using vacant
        subst n
        rfl
    · simp [next,same]
  | physical plan =>
    change (owner.handles (owner.step plan).next path).map Prod.snd = _
    rw [(owner.step plan).changes path]
    by_cases same : path = request.1
    · subst path
      rw [(owner.step plan).selected]
      simp only [ite_true,Option.map_some,replayReference]
    · simp [same]

/-- Positive public selection reaches exactly the modeled owned token.
    A client denial is impossible for that path. -/
theorem event_at (turn : OwnershipBoundary owner refs root s request) {name : H} {n : Nat}
    (selected : owner.handles s.2 request.1 = some (name,n+1)) :
    ∃ event : ReferenceEvent refs request.2, event.name = name ∧ event.aliases = n ∧
      root.mutex.atState s.1 event.after ∧ node.belowAt turn.next.2 event.after ∧
      refs.references name (request.2.remaining n) event.after := by
  cases turn with
  | clientDenied vacant _ _ => simp [selected] at vacant
  | physical plan =>
    let result := owner.step plan
    have exactName := result.selected
    rw [selected] at exactName
    obtain ⟨nameEq,countEq⟩ := Prod.mk.inj (Option.some.inj exactName)
    have count : n = result.event.aliases := Nat.succ.inj countEq
    exact ⟨result.event,nameEq.symm,count.symm,result.after.2,result.after.1,by
      rw [nameEq,count]
      exact result.event.owns_after⟩

end OwnershipBoundary

/-- Conditional serial plans for a mixed adaptive execution. The route
    is deterministic and public. Only rewritten stateful requests need
    a native query plan; no plan is asked for at a stale address. The
    runtime supplies frame/continuation compatibility, not view laws. -/
structure RecursiveOwnershipRuntime {node : RecursiveNode X Q A H} (owner : RecursiveOwnership node)
    (refs : NativeReferences H) (route : OwnershipHistory Q A → Q → Q) where
  root : X → LiveBinding H node.Slot
  bound : ∀ x, (root x).queryable = node.bind x (root x).cell
  ready : X → OwnershipHistory Q A → node.Slot × node.Below → Prop
  afterRoot : ∀ x, ready x [] (node.initial,node.empty)
  query : ∀ x h s q, ready x h s → node.Plan x (root x) (bound x) True s (route h q) (fun _ => True)
  afterQuery : ∀ x h s q (entry : ready x h s) t a u,
    node.Returned (query x h s q entry) t a u → ready x ((.inl q,.inl a)::h) t
  ownership : ∀ x h s request, ready x h s → OwnershipBoundary owner refs (root x) s request
  afterOwnership : ∀ x h s request (entry : ready x h s),
    ready x ((.inr request,.inr ())::h) (ownership x h s request entry).next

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

namespace RecursiveOwnershipRuntime

variable {node : RecursiveNode X Q A H} {owner : RecursiveOwnership node} {refs : NativeReferences H}
  {route : OwnershipHistory Q A → Q → Q} (run : RecursiveOwnershipRuntime owner refs route)

/-- Keep the actual call or ownership boundary as the support witness. -/
def TurnReturned (x : X) (h : OwnershipHistory Q A) (s : node.Slot × node.Below) (ask : OwnershipQuery Q)
    (entry : run.ready x h s) (t : OwnershipHistory Q A × (node.Slot × node.Below)) (a : OwnershipAnswer A) : Prop :=
  t.1 = (ask,a)::h ∧ match ask,a with
    | .inl q,.inl reply => ∃ u, node.Returned (run.query x h s q entry) t.2 reply u
    | .inr request,.inr () => t.2 = (run.ownership x h s request entry).next
    | _,_ => False

/-- The joint law is observed before erasing client tokens. -/
noncomputable def observe (x : X) (h : OwnershipHistory Q A) (s : node.Slot × node.Below)
    (ask : OwnershipQuery Q) (entry : run.ready x h s) :
    RegistryObservation (fun t : OwnershipHistory Q A × (node.Slot × node.Below) =>
      (t.1,ownershipCalls route t.1,node.project t.2))
      ((ownershipClient node.spec route).step x (h,ownershipCalls route h,node.project s) ask)
      (run.TurnReturned x h s ask entry) := by
    cases ask with
    | inl q =>
      let localStep := node.observe (run.query x h s q entry)
      let record : (node.Slot × node.Below) × A → (OwnershipHistory Q A × (node.Slot × node.Below)) × OwnershipAnswer A :=
        fun (t,a) => (((.inl q,.inl a)::h,t),.inl a)
      refine ⟨localStep.law.push record,?_,?_⟩
      · simp only [Law.push_comp,ownershipClient,Protocol.rewriteQueries,Protocol.withPublicTurns,ownershipPolicy]
        let logReply : node.spec.State × A → (ownershipClient node.spec route).State × OwnershipAnswer A :=
          fun (t,a) => (((.inl q,.inl a)::h,(route h q,a)::ownershipCalls route h,t),.inl a)
        have pushed := congrArg (fun law : Law (node.spec.State × A) => law.push logReply) localStep.refines
        rw [Law.push_comp] at pushed
        exact pushed
      · intro t a nz
        obtain ⟨⟨next,reply⟩,same,atom⟩ := RegistryObservation.witness_of_push nz
        change record (next,reply) = (t,a) at same
        cases same
        exact ⟨rfl,localStep.support next reply atom⟩
    | inr request =>
      let turn := run.ownership x h s request entry
      refine RegistryObservation.deterministic _ _ _ (((.inr request,.inr ())::h),turn.next) (.inr ()) ?_
        ⟨rfl,rfl⟩
      simp only [ownershipClient,Protocol.rewriteQueries,ownershipPolicy,Protocol.withPublicTurns,Law.dirac_push,
        OwnershipBoundary.project_eq,ownershipCalls,canonicalClientQueries,publicTurnCalls]

/-- Iterate actual supported successor observations. The verified state
    forgets tokens and uses the canonical effective call history. -/
noncomputable def execution : RegistryExecution (ownershipClient node.spec route)
    (fun s : OwnershipHistory Q A × (node.Slot × node.Below) => (s.1,ownershipCalls route s.1,node.project s.2)) where
  seed _ := ([],node.initial,node.empty)
  init_eq x := by
    simp only [ownershipClient,Protocol.rewriteQueries,Protocol.withPublicTurns,node.init_eq,Law.dirac_push]
    rfl
  ready x h s := s.1 = h ∧ run.ready x h s.2
  init_ready x := ⟨rfl,run.afterRoot x⟩
  call x h raw ask ready := by
    obtain ⟨stored,s⟩ := raw
    obtain ⟨same,entry⟩ := ready
    change stored = h at same
    subst stored
    apply (run.observe x h s ask entry).weaken
    rintro t a ⟨logged,returned⟩
    refine ⟨logged,?_⟩
    cases ask <;> cases a
    · obtain ⟨u,actual⟩ := returned
      exact run.afterQuery x h s _ entry t.2 _ u actual
    · exact returned.elim
    · exact returned.elim
    · rename_i request ack
      cases ack
      change t.2 = (run.ownership x h s request entry).next at returned
      rw [returned]
      exact run.afterOwnership x h s request entry

/-- Ownership turnovers retain the exact masked successor and the
    original request in both observed history fields. -/
theorem ownership_step (fallback : A) (x : X) (h : OwnershipHistory Q A) (s : node.Slot × node.Below)
    (request : OwnershipRequest) (entry : run.ready x h s) :
    let log := (.inr request,.inr ())::h
    (run.execution.protocol (.inl fallback)).step x (h,h,s) (.inr request) =
      Law.dirac ((log,log,(run.ownership x h s request entry).next),.inr ()) := by
  classical
  dsimp only [RegistryExecution.protocol,execution]
  rw [dite_eq_left (show h = h ∧ run.ready x h s from ⟨rfl,entry⟩)]
  change (Law.dirac (((.inr request,.inr ())::h,(run.ownership x h s request entry).next),
    (.inr () : OwnershipAnswer A))).push _ = _
  rw [Law.dirac_push]

/-- The actual serial experiment refines the verified adaptive view
    with public routing and standalone ownership turns. -/
theorem view_eq (fallback : A) (x : X) (analyst : Analyst (OwnershipQuery Q) (OwnershipAnswer A)) (n : Nat) :
    (run.execution.protocol (.inl fallback)).view x analyst n = (ownershipClient node.spec route).view x analyst n :=
  run.execution.view_eq (.inl fallback) x analyst n

/-- Prove invariants using physical returns instead of raw probability
    expressions. Neither unsupported atoms nor fallback transitions
    can enter the induction. -/
theorem prefix_induction (fallback : A) (x : X) (inv : OwnershipHistory Q A → node.Slot × node.Below → Prop)
    (initial : inv [] (node.initial,node.empty))
    (query : ∀ h s q (entry : run.ready x h s) t a u,
      inv h s → node.Returned (run.query x h s q entry) t a u → inv ((.inl q,.inl a)::h) t)
    (ownership : ∀ h s req (entry : run.ready x h s), inv h s →
      inv ((.inr req,.inr ())::h) (run.ownership x h s req entry).next)
    (h stored recorded : OwnershipHistory Q A) (s : node.Slot × node.Below)
    (weight : (run.execution.protocol (.inl fallback)).prefixState x h (stored,recorded,s) ≠ 0) :
    recorded = h ∧ run.ready x h s ∧ inv h s := by
  have reachable := run.execution.prefix_induction (.inl fallback) x (fun h raw => inv h raw.2) initial ?_ h stored (recorded,s) weight
  · exact ⟨reachable.2.1.1,reachable.2.1.2,reachable.2.2⟩
  intro history raw ask entry t a prior nz
  obtain ⟨seen,old⟩ := raw
  have same : seen = history := entry.1
  subst seen
  have ready : run.ready x history old := entry.2
  have nz' : (run.observe x history old ask ready).law (t,a) ≠ 0 := nz
  have returned := ((run.observe x history old ask ready).support t a nz').2
  cases ask <;> cases a
  · obtain ⟨u,actual⟩ := returned
    exact query history old _ ready t.2 _ u prior actual
  · exact returned.elim
  · exact returned.elim
  · rename_i request ack
    cases ack
    change t.2 = (run.ownership x history old request ready).next at returned
    change inv ((.inr request,.inr ())::history) t.2
    rw [returned]
    exact ownership history old request ready prior

/-- At supported prefixes the public count replay is exact. The only
    catalogue-specific obligation is that its public admission decoder
    matches the raw post-state of a checked query. The retain, release,
    and vacant cases are derived from the framed ownership transitions. -/
theorem prefix_counts (fallback : A) (x : X) (initial : ClientCounts)
    (admission : OwnershipHistory Q A → ClientCounts → Q → A → ClientCounts)
    (seed : ∀ path, (owner.handles node.empty path).map Prod.snd = initial path)
    (allocation : ∀ h s q (entry : run.ready x h s) t a u,
      (∀ path, (owner.handles s.2 path).map Prod.snd = ownershipReplay initial admission h path) →
      node.Returned (run.query x h s q entry) t a u →
      ∀ path, (owner.handles t.2 path).map Prod.snd = admission h (ownershipReplay initial admission h) q a path)
    (h stored recorded : OwnershipHistory Q A) (s : node.Slot × node.Below)
    (weight : (run.execution.protocol (.inl fallback)).prefixState x h (stored,recorded,s) ≠ 0) :
    ∀ path, (owner.handles s.2 path).map Prod.snd = ownershipReplay initial admission h path := by
  apply (run.prefix_induction fallback x (fun h s => ∀ path,
    (owner.handles s.2 path).map Prod.snd = ownershipReplay initial admission h path) seed allocation ?_
    h stored recorded s weight).2.2
  intro h s request ready prior path
  rw [(run.ownership x h s request ready).replay path]
  simp only [ownershipReplay,prior]

/-- At any supported mixed prefix, a retain/release aimed at a live
    path has a witnessed ABI event on the exact selected handle. -/
theorem ownership_after_prefix (fallback : A) (x : X) (h stored recorded : OwnershipHistory Q A) (s : node.Slot × node.Below)
    (weight : (run.execution.protocol (.inl fallback)).prefixState x h (stored,recorded,s) ≠ 0) (request : OwnershipRequest)
    {name : H} {n : Nat} (selected : owner.handles s.2 request.1 = some (name,n+1)) :
    ∃ (entry : run.ready x h s) (event : ReferenceEvent refs request.2), event.name = name ∧ event.aliases = n ∧
      (run.root x).mutex.atState s.1 event.after ∧ node.belowAt (run.ownership x h s request entry).next.2 event.after ∧
      refs.references name (request.2.remaining n) event.after := by
  obtain ⟨_,entry,_⟩ := run.prefix_induction fallback x (fun _ _ => True) trivial
    (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) h stored recorded s weight
  exact ⟨entry,(run.ownership x h s request entry).event_at selected⟩

/-- Ownership turns and routing are deterministic postprocessing of
    one underlying finite adaptive view, not fresh privacy spending. -/
theorem transcriptPrivate (fallback : A) (x y : X) (g : PrivacyGuarantee) (h : node.spec.TranscriptPrivate x y g) :
    (run.execution.protocol (.inl fallback)).TranscriptPrivate x y g := by
  have base := node.spec.withPublicTurns_private (R := OwnershipRequest) (fun _ _ => ()) x y g h
  have verified := ((node.spec.withPublicTurns (fun _ _ => ())).rewriteQueries_private (ownershipPolicy route) x y g base)
  intro analyst n
  rw [run.view_eq fallback x analyst n,run.view_eq fallback y analyst n]
  exact verified analyst n

/-- A common directional witness survives both public changes of the
    view. It is chosen once, before the analyst and horizon. -/
theorem strongMixture (fallback : A) (x y : X) (h : node.spec.StrongMixture x y delta core)
    {mixedCore : Law (OwnershipHistory Q A) → Law (OwnershipHistory Q A) → Prop}
    (publicClosed : ∀ a b (f : History Q A → OwnershipHistory Q A), a.IsProbability → b.IsProbability →
      core a b → mixedCore (a.push f) (b.push f))
    (routeClosed : ∀ a b (f : OwnershipHistory Q A → OwnershipHistory Q A), a.IsProbability → b.IsProbability →
      mixedCore a b → mixedCore (a.push f) (b.push f)) :
    (run.execution.protocol (.inl fallback)).StrongMixture x y delta mixedCore :=
  run.execution.strongMixture (.inl fallback) x y
    ((node.spec.withPublicTurns (fun _ _ => ())).rewriteQueries_strongMixture (ownershipPolicy route) x y
      (node.spec.withPublicTurns_strongMixture (fun _ _ => ()) x y h publicClosed) routeClosed)

/-- Retain, free, and retirement routing preserve the symmetric witness
    at the given approximate-DP cap. -/
theorem strongApproxDP (fallback : A) (x y : X) (b : Rat × Rat) (h : node.spec.StrongApproxDP x y b) :
    (run.execution.protocol (.inl fallback)).StrongApproxDP x y b := by
  have closed : ∀ {S T : Type} (p q : Law S) (f : S → T), p.IsProbability → q.IsProbability →
      PureRatioBound (ENNReal.ofReal (Real.exp (b.1 : ℝ))) p q →
      PureRatioBound (ENNReal.ofReal (Real.exp (b.1 : ℝ))) (p.push f) (q.push f) :=
    fun p q f _ _ h => PureRatioBound.push _ p q h f
  exact ⟨run.strongMixture fallback x y h.1 closed closed,run.strongMixture fallback y x h.2 closed closed⟩

/-- Retain, free, and retirement routing preserve the common zCDP
    witness at every order, separately in both directions. -/
theorem strongApproxZCDP (fallback : A) (x y : X) (b : Rat × Rat) (h : node.spec.StrongApproxZCDP x y b) :
    (run.execution.protocol (.inl fallback)).StrongApproxZCDP x y b := by
  have closed {S T : Type} (p q : Law S) (f : S → T) (hp : p.IsProbability) (hq : q.IsProbability)
      (h : ZCDP.Holds b.1 p q) : ZCDP.Holds b.1 (p.push f) (q.push f) := ZCDP.push _ p q hp hq f h
  exact ⟨run.strongMixture fallback x y h.1 closed closed,run.strongMixture fallback y x h.2 closed closed⟩

/-- The advertised grid and its common witness are unchanged. -/
theorem strongRenyiTable (fallback : A) (x y : X) {orders : Array Numerics.Binary64} (t : RenyiTable orders)
    (h : node.spec.StrongRenyiTable x y t) : (run.execution.protocol (.inl fallback)).StrongRenyiTable x y t := by
  have closed {S T : Type} (p q : Law S) (f : S → T) (hp : p.IsProbability) (hq : q.IsProbability)
      (hc : GridRenyiBound orders (fun j => FloatLib.Floats.Formats.BinaryInterchange.Model.toReal t.values[j.val]) p q) :
      GridRenyiBound orders (fun j => FloatLib.Floats.Formats.BinaryInterchange.Model.toReal t.values[j.val]) (p.push f) (q.push f) := by
    apply IndexedRenyiBound.push _ _ _ _ p q hp hq hc f
    intro j
    exact_mod_cast j.property.2
  exact run.strongMixture fallback x y h closed closed

end RecursiveOwnershipRuntime

end OpenDP.Dynamic
