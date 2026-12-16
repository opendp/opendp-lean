module

public import OpenDP.Queryable
public import OpenDP.Adaptive
public import OpenDP.ConcurrentOdometer
public import OpenDP.InteractiveLeaves

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- A busy slot cannot issue another finalizer. -/
theorem reserveBudgetStep_busy (charge : R → C → Option R) (g : C) :
    reserveBudgetStep charge none g = (none,none) := rfl

/-- Rejection preserves the ready state and does not authorize execution. -/
theorem reserveBudgetStep_reject (charge : R → C → Option R) (r : R) (g : C)
    (h : charge r g = none) :
    reserveBudgetStep charge (some r) g = (some r,none) := by
  simp [reserveBudgetStep,h]

/-- Admission transfers the entire charged state to the finalizer.
    Restoring this token, on success or failure, cannot refund the charge. -/
theorem reserveBudgetStep_accept (charge : R → C → Option R) (r next : R) (g : C)
    (h : charge r g = some next) :
    reserveBudgetStep charge (some r) g = (none,some next) := by
  simp [reserveBudgetStep,h]

/-- A successful executable admission records the charged state before
    release execution and allocates a fresh generation. -/
theorem reserveBudgetSlot_accept (charge : R → C → Option R)
    (n : Nat) (r next : R) (g : C) (h : charge r g = some next) :
    reserveBudgetSlot charge ⟨n,false,r⟩ g = (⟨n+1,true,next⟩,some (n+1)) := by
  simp [reserveBudgetSlot,commitBudgetSlot,BudgetSlot.ready,reserveBudgetStep,h]

theorem reserveBudgetSlot_busy (charge : R → C → Option R)
    (n : Nat) (r : R) (g : C) :
    reserveBudgetSlot charge ⟨n,true,r⟩ g = (⟨n,true,r⟩,none) := by
  simp [reserveBudgetSlot,BudgetSlot.ready,reserveBudgetStep]

theorem reserveBudgetSlot_reject (charge : R → C → Option R)
    (n : Nat) (r : R) (g : C) (h : charge r g = none) :
    reserveBudgetSlot charge ⟨n,false,r⟩ g = (⟨n,false,r⟩,none) := by
  simp [reserveBudgetSlot,BudgetSlot.ready,reserveBudgetStep,h]

/-- Even an arbitrary finalization cannot restore or duplicate a charge. -/
theorem finishBudgetSlot_budget (s : BudgetSlot R) (ticket : Nat) :
    (finishBudgetSlot s ticket).budget = s.budget := by
  by_cases h : s.generation = ticket <;> simp [finishBudgetSlot,h]

theorem finishBudgetSlot_stale (s : BudgetSlot R) (ticket : Nat)
    (h : s.generation ≠ ticket) : finishBudgetSlot s ticket = s := by
  simp [finishBudgetSlot,h]

theorem finishBudgetSlot_idempotent (s : BudgetSlot R) (ticket : Nat) :
    finishBudgetSlot (finishBudgetSlot s ticket) ticket = finishBudgetSlot s ticket := by
  by_cases h : s.generation = ticket <;> simp [finishBudgetSlot,h]

/-- Replay only the admitted requests, including those whose release failed.
    Prepared costs must agree with the public admission map. -/
theorem recordBudgetCharge_replay (charge : R → C → Option R)
    (prepare : I → Option C) (initial : R) (s next : R × List I)
    (c : C) (i : I)
    (hprepare : prepare i = some c)
    (hledger : replayBudget (fun r j => (prepare j).bind (charge r)) initial
      (s.2.map fun j => (j,some ())) = some s.1)
    (hcharge : recordBudgetCharge charge s (c,i) = some next) :
    replayBudget (fun r j => (prepare j).bind (charge r)) initial
      (next.2.map fun j => (j,some ())) = some next.1 := by
  cases hc : charge s.1 c with
  | none => simp [recordBudgetCharge,hc] at hcharge
  | some r =>
    have hn : (r,i::s.2) = next := by
      simpa [recordBudgetCharge,hc] using hcharge
    subst next
    simp [replayBudget,hledger,hprepare,hc]

/-- On a ready parent, the same admission transition determines successful
    child creation in the public concurrent replay. This lemma concerns
    admission and handle allocation, not the law of the private initializer. -/
theorem reserveBudgetStep_spawn (admit : R → I → Option R)
    (s : ConcurrentReplayState I Q A R) (i : I) (next : R)
    (h : reserveBudgetStep admit (some s.1) i = (none,some next)) :
    concurrentReplayStep admit s (.inl i) (some (.inl s.2.length)) =
      some (next,s.2 ++ [(i,[])]) := by
  cases ha : admit s.1 i with
  | none => simp [reserveBudgetStep,ha] at h
  | some r =>
    have hr : r = next := by simpa [reserveBudgetStep,ha] using h
    subst next
    simp [concurrentReplayStep,ha]

/-- A rejected ready-parent reservation is a rejected protocol creation. -/
theorem reserveBudgetStep_spawn_reject (admit : R → I → Option R)
    (s : ConcurrentReplayState I Q A R) (i : I)
    (h : reserveBudgetStep admit (some s.1) i = (some s.1,none)) :
    concurrentReplayStep admit s (.inl i) none = some s := by
  cases ha : admit s.1 i with
  | none => simp [concurrentReplayStep,ha]
  | some r => simp [reserveBudgetStep,ha] at h

/-- A pure state-and-exception interpretation of the shared driver.
    The distinct wrapper prevents overlap with other monad instances. -/
structure BudgetModel (E R A : Type) where
  run : BudgetSlot R → Except E A × BudgetSlot R

namespace BudgetModel

instance : Monad (BudgetModel E R) where
  pure a := ⟨fun s => (.ok a,s)⟩
  bind p f := ⟨fun s =>
    match p.run s with
    | (.ok a,t) => (f a).run t
    | (.error e,t) => (.error e,t)⟩

instance : MonadFinally (BudgetModel E R) where
  tryFinally' p f := ⟨fun s =>
    match p.run s with
    | (.ok a,t) =>
      match (f (some a)).run t with
      | (.ok b,u) => (.ok (a,b),u)
      | (.error e,u) => (.error e,u)
    | (.error e,t) =>
      match (f none).run t with
      | (.ok _,u) => (.error e,u)
      | (.error e',u) => (.error e',u)⟩

def atomic (f : BudgetSlot R → BudgetSlot R × A) : BudgetModel E R A :=
  ⟨fun s => (.ok (f s).2,(f s).1)⟩

theorem bind_run (p : BudgetModel E R A) (f : A → BudgetModel E R B) (s : BudgetSlot R) :
    (p >>= f).run s =
      match p.run s with
      | (.ok a,t) => (f a).run t
      | (.error e,t) => (.error e,t) := rfl

theorem finally_run (p : BudgetModel E R A) (f : Option A → BudgetModel E R B)
    (s : BudgetSlot R) :
    (tryFinally' p f).run s =
      match p.run s with
      | (.ok a,t) =>
        match (f (some a)).run t with
        | (.ok b,u) => (.ok (a,b),u)
        | (.error e,u) => (.error e,u)
      | (.error e,t) =>
        match (f none).run t with
        | (.ok _,u) => (.error e,u)
        | (.error e',u) => (.error e',u) := rfl

end BudgetModel

private theorem reserveBudgetQueryWith_model (E : Type) (charge : R → C → Option R)
    (g : C) (current : BudgetSlot R) :
    (reserveBudgetQueryWith (T := BudgetModel E R) BudgetModel.atomic charge g).run current =
      (.ok ((reserveBudgetSlot charge current g).2.map fun ticket =>
        (⟨fun s => (.ok (),finishBudgetSlot s ticket)⟩ : BudgetModel E R Unit)),
        (reserveBudgetSlot charge current g).1) := by
  unfold reserveBudgetQueryWith
  rw [BudgetModel.bind_run]
  simp only [BudgetModel.atomic]
  cases h : (reserveBudgetStep charge current.ready g).2 <;>
    simp only [reserveBudgetSlot,h] <;> rfl

/-- The shared driver, interpreted with atomic state and exceptions,
    does not execute an unauthorized release. Finalization changes only
    the busy flag of the matching generation, even on an exception. -/
theorem runReservedQuery_model (charge : R → C → Option R) (g : C)
    (release : Unit → BudgetModel E R A) (current : BudgetSlot R) :
    (runReservedQuery (T := BudgetModel E R)
      (reserveBudgetQueryWith BudgetModel.atomic charge g) id release).run current =
      let (slot,token) := reserveBudgetSlot charge current g
      match token with
      | none => (.ok none,slot)
      | some ticket =>
        match (release ()).run slot with
        | (.ok a,t) => (.ok (some a),finishBudgetSlot t ticket)
        | (.error e,t) => (.error e,finishBudgetSlot t ticket) := by
  unfold runReservedQuery
  rw [BudgetModel.bind_run,reserveBudgetQueryWith_model]
  cases reserveBudgetSlot charge current g with
  | mk slot token =>
    cases token with
    | none => rfl
    | some ticket =>
      change ((tryFinally' (release ())
        (fun _ => (⟨fun s => (.ok (),finishBudgetSlot s ticket)⟩ : BudgetModel E R Unit))) >>=
          fun a => pure (some a.1)).run slot = _
      rw [BudgetModel.bind_run,BudgetModel.finally_run]
      cases he : (release ()).run slot with
      | mk result t =>
        cases result <;> simp [he]
        rfl

/-- A ready-state invocation has the deterministic outcome of the budget
    protocol, including an admitted release that throws an exception. -/
theorem runReservedQuery_model_ready (admit : R → Q → Option R)
    (n : Nat) (r : R) (q : Q) (outcome : Except E A) :
    (runReservedQuery (T := BudgetModel E R)
      (reserveBudgetQueryWith BudgetModel.atomic admit q) id
      (fun _ => ⟨fun slot => (outcome,slot)⟩)).run ⟨n,false,r⟩ =
      match admit r q with
      | none => (.ok none,⟨n,false,r⟩)
      | some next => (outcome.map some,⟨n+1,false,next⟩) := by
  rw [runReservedQuery_model]
  cases hc : admit r q with
  | none => simp [reserveBudgetSlot,BudgetSlot.ready,reserveBudgetStep,hc]
  | some next =>
    cases outcome <;> simp [reserveBudgetSlot,commitBudgetSlot,BudgetSlot.ready,reserveBudgetStep,hc,
      finishBudgetSlot,Except.map]

/-- Atomic histories use the actual executable slot transitions.
    Finalization may occur repeatedly or with a stale generation. -/
inductive ReservationTrace (charge : R → C → Option R) (initial : BudgetSlot R) :
    BudgetSlot R → Prop where
  | start : ReservationTrace charge initial initial
  | reserve {s} : ReservationTrace charge initial s → (g : C) →
      ReservationTrace charge initial (reserveBudgetSlot charge s g).1
  | finish {s} : ReservationTrace charge initial s → (ticket : Nat) →
      ReservationTrace charge initial (finishBudgetSlot s ticket)

private theorem reserveBudgetSlot_preserves (charge : R → C → Option R)
    (P : R → Prop) (hcharge : ∀ r g next, P r → charge r g = some next → P next)
    (s : BudgetSlot R) (g : C) (hs : P s.budget) :
    P (reserveBudgetSlot charge s g).1.budget := by
  cases s with
  | mk n busy r =>
    cases busy
    · cases hc : charge r g with
      | none => simpa [reserveBudgetSlot_reject charge n r g hc] using hs
      | some next =>
        simpa [reserveBudgetSlot_accept charge n r next g hc] using hcharge r g next hs hc
    · simpa [reserveBudgetSlot_busy] using hs

/-- Public accounting invariants hold throughout all reserve/finalize
    interleavings, without a single-use assumption on finalizers. -/
theorem ReservationTrace.invariant (charge : R → C → Option R) (initial : BudgetSlot R)
    (P : R → Prop) (hinit : P initial.budget)
    (hcharge : ∀ r g next, P r → charge r g = some next → P next)
    {s : BudgetSlot R} (h : ReservationTrace charge initial s) :
    P s.budget := by
  induction h with
  | start => exact hinit
  | reserve _ g ih => exact reserveBudgetSlot_preserves charge P hcharge _ g ih
  | finish _ ticket ih => simpa only [finishBudgetSlot_budget] using ih

/-- A generation cannot move backwards, and accounting cannot change
    without advancing it. -/
theorem ReservationTrace.epoch (charge : R → C → Option R)
    (initial : BudgetSlot R) {s : BudgetSlot R}
    (h : ReservationTrace charge initial s) :
    initial.generation ≤ s.generation ∧
      (s.generation = initial.generation → s.budget = initial.budget) := by
  induction h with
  | start => exact ⟨le_rfl,fun _ => rfl⟩
  | @reserve s _ g ih =>
    cases s with
    | mk n busy r =>
      cases busy
      · cases hc : charge r g with
        | none => simpa only [reserveBudgetSlot_reject charge n r g hc] using ih
        | some next =>
          rw [reserveBudgetSlot_accept charge n r next g hc]
          refine ⟨Nat.le_trans ih.1 (Nat.le_succ n),?_⟩
          intro he
          have hle := ih.1
          change initial.generation ≤ n at hle
          change n + 1 = initial.generation at he
          omega
      · simpa only [reserveBudgetSlot_busy] using ih
  | @finish s _ ticket ih =>
    by_cases ht : s.generation = ticket <;> simpa [finishBudgetSlot,ht] using ih

/-- A commit after any interleaving either rejects without changing
    accounting or performs exactly the verified admission transition. -/
theorem ReservationTrace.commit (charge : R → C → Option R)
    (snapshot current : BudgetSlot R) (g : C) (next : R)
    (h : ReservationTrace charge snapshot current)
    (hc : charge snapshot.budget g = some next) :
    commitBudgetSlot current snapshot.generation next = (current,none) ∨
      commitBudgetSlot current snapshot.generation next = reserveBudgetSlot charge current g := by
  by_cases hm : current.generation = snapshot.generation ∧ current.busy = false
  · right
    have hb := (ReservationTrace.epoch charge snapshot h).2 hm.1
    simp [commitBudgetSlot,reserveBudgetSlot,BudgetSlot.ready,reserveBudgetStep,hm.1,hm.2,hb,hc]
  · left
    simp [commitBudgetSlot,hm]

/-- The concrete odometer prepares its public cost before reserving.
    A failed preparation issues no reservation, so the same policy
    can be used in replay without retaining a separate cost ledger. -/
def preparedBudgetCharge (charge : R → C → Option R)
    (prepare : I → Option C) (s : R × List I) (i : I) :
    Option (R × List I) :=
  (prepare i).bind fun c => recordBudgetCharge charge s (c,i)

/-- The actual charged ledger refines budget replay even while busy or
    after a failed release. -/
theorem ReservationTrace.ledger (charge : R → C → Option R)
    (prepare : I → Option C) (initial : R)
    {s : BudgetSlot (R × List I)}
    (h : ReservationTrace (preparedBudgetCharge charge prepare) (BudgetSlot.initial (initial,[])) s) :
    replayBudget (fun r i => (prepare i).bind (charge r)) initial
      (s.budget.2.map fun i => (i,some ())) = some s.budget.1 := by
  apply ReservationTrace.invariant _ _ (fun a =>
    replayBudget (fun r i => (prepare i).bind (charge r)) initial
      (a.2.map fun i => (i,some ())) = some a.1) rfl ?_ h
  intro a i next ha hn
  cases hp : prepare i with
  | none => simp [preparedBudgetCharge,hp] at hn
  | some c =>
    exact recordBudgetCharge_replay charge prepare initial a next c i hp ha
      (by simpa [preparedBudgetCharge,hp] using hn)

/-- Replay of a successfully routed abstract transcript induces a concrete
    sequence of reservations and finalizations on the parent. Child queries
    never re-charge the parent. The registry determines the admitted ledger
    in newest-first order, as in the native odometer. -/
theorem concurrentReplay_reservationTrace (admit : R → I → Option R)
    (initial : R) (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A))
    (r : R) (hs : List (I × History Q A))
    (hr : concurrentReplay admit initial h = some (r,hs)) :
    ReservationTrace (fun s i => recordBudgetCharge admit s (i,i)) (BudgetSlot.initial (initial,[]))
      ⟨(hs.map Prod.fst).length,false,(r,(hs.map Prod.fst).reverse)⟩ := by
  apply concurrentReplay_invariant admit initial (fun r ids =>
    ReservationTrace (fun s i => recordBudgetCharge admit s (i,i)) (BudgetSlot.initial (initial,[]))
      ⟨ids.length,false,(r,ids.reverse)⟩) ?_ ?_ h r hs hr
  · exact ReservationTrace.start
  intro r ids i next htrace hadmit
  have hbusy : ReservationTrace (fun s i => recordBudgetCharge admit s (i,i))
      (BudgetSlot.initial (initial,[])) ⟨ids.length+1,true,(next,i::ids.reverse)⟩ := by
    simpa [reserveBudgetSlot,commitBudgetSlot,BudgetSlot.ready,reserveBudgetStep,recordBudgetCharge,hadmit] using
      (ReservationTrace.reserve htrace i)
  simpa [finishBudgetSlot,List.reverse_append] using
    (ReservationTrace.finish hbusy (ids.length+1))

/-- Conversely, an admitted-only routing transcript is compatible with
    the capped protocol if it matches the actual reservation ledger.
    Failed private initializers can be represented by hidden child
    handles; this lemma does not identify the probability law of failure.
    The routing hypothesis must be established at the handle boundary. -/
theorem ReservationTrace.concurrentReplay (admit : R → I → Option R)
    (initial r : R) (ledger : List I) (n : Nat)
    (htrace : ReservationTrace (preparedBudgetCharge admit some)
      (BudgetSlot.initial (initial,[])) ⟨n,false,(r,ledger)⟩)
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A))
    (hs : List (I × History Q A))
    (hu : OpenDP.concurrentReplay (fun (_ : Unit) (_ : I) => some ()) () h =
      some ((),hs))
    (hledger : concurrentSpawnHistory h = ledger.map fun i => (i,some ())) :
    OpenDP.concurrentReplay admit initial h = some (r,hs) := by
  apply concurrentReplay_of_spawnReplay admit initial h hs r hu
  rw [hledger]
  simpa using (ReservationTrace.ledger admit some initial htrace)

/-- Executable interpretation of logical child handles. The registry is
    a proof model: native children own their state in independent handles.
    Each child operation must implement the corresponding protocol law. -/
def concurrentSamplerStep (child : I → Protocol X Q A)
    (init : (i : I) → X → Compact.Sampler (child i).State)
    (step : (i : I) → X → (child i).State → Q → Compact.Sampler ((child i).State × A))
    (admit : R → I → Option R) (x : X)
    (s : ConcurrentState child R) (query : ConcurrentQuery I Q) :
    Compact.Sampler (ConcurrentState child R × ConcurrentAnswer A) :=
  concurrentStep (F := Compact.Sampler) child (fun a => Compact.Sampler.pure a)
    (fun p f => Compact.Sampler.map f p) init step admit x s query

/-- Encode a completed logical budget step as the native driver's
    state-and-exception outcome. An error is not an unadmitted request. -/
def budgetDriverOutcome (a : R × Option (Except E A)) :
    Except E (Option A) × Option R :=
  match a.2 with
  | none => (.ok none,some a.1)
  | some result => (result.map some,some a.1)

/-- The reference interpretation of the actual driver with a private
    sampler. Rejection makes no private draw. -/
def budgetDriverSampler (reply : X → Q → Compact.Sampler (Except E A))
    (admit : R → Q → Option R) (x : X) (r : R) (q : Q) :
    Compact.Sampler (Except E (Option A) × Option R) :=
  match admit r q with
  | none => Compact.Sampler.pure (.ok none,some r)
  | some _ => (reply x q).map fun result =>
      let out := (runReservedQuery (T := BudgetModel E R)
        (reserveBudgetQueryWith BudgetModel.atomic admit q) id
        (fun _ => ⟨fun slot => (result,slot)⟩)).run (BudgetSlot.initial r)
      (out.1,out.2.ready)

/-- The driver reference interpretation has exactly the logical budget
    step law, including exceptions, after deterministic outcome encoding.
    The native runtime supplies the faithful sampler and atomic effects. -/
theorem budgetDriverSampler_law (reply : X → Q → Compact.Sampler (Except E A))
    (hn : ∀ x q, (reply x q).Normalized) (admit : R → Q → Option R)
    (initial : R) (x : X) (r : R) (q : Q) :
    (budgetDriverSampler reply admit x r q).law =
      Law.push ((budgetProtocol (fun x q => (reply x q).law) hn admit initial).step x r q)
        budgetDriverOutcome := by
  change (budgetDriverSampler reply admit x r q).law =
    Law.push (match admit r q with
      | some next => Law.push (reply x q).law (fun a => (next,some a))
      | none => Law.dirac (r,none)) budgetDriverOutcome
  cases h : admit r q with
  | none => simp [budgetDriverSampler,h,Compact.Sampler.pure_law_dirac,Law.dirac_push,budgetDriverOutcome]
  | some next =>
    simp only [budgetDriverSampler,h,Compact.Sampler.map_law_push,Law.push_comp]
    apply congrArg (Law.push (reply x q).law)
    funext result
    simp only [Function.comp_def,budgetDriverOutcome,BudgetSlot.initial]
    rw [runReservedQuery_model_ready,h]
    rfl

/-- Logical handle operations have the concurrent protocol law whenever
    the private child initializers and transitions have their stated laws. -/
theorem concurrentSamplerStep_law (child : I → Protocol X Q A)
    (init : (i : I) → X → Compact.Sampler (child i).State)
    (step : (i : I) → X → (child i).State → Q → Compact.Sampler ((child i).State × A))
    (hi : ∀ i x, (init i x).law = (child i).init x)
    (hs : ∀ i x s q, (step i x s q).law = (child i).step x s q)
    (admit : R → I → Option R) (initial : R) (x : X)
    (s : ConcurrentState child R) (q : ConcurrentQuery I Q) :
    (concurrentSamplerStep child init step admit x s q).law =
      (concurrentProtocol child admit initial).step x s q := by
  cases q with
  | inl i =>
    cases h : admit s.1 i with
    | none =>
      simp [concurrentSamplerStep,concurrentProtocol,concurrentStep,h,Compact.Sampler.pure_law_dirac]
    | some next =>
      simp [concurrentSamplerStep,concurrentProtocol,concurrentStep,h,
        Compact.Sampler.map_law_push,hi]
  | inr kq =>
    obtain ⟨k,q⟩ := kq
    cases h : s.2[k]? with
    | none => simp [concurrentSamplerStep,concurrentProtocol,concurrentStep,h,Compact.Sampler.pure_law_dirac]
    | some entry =>
      obtain ⟨i,t⟩ := entry
      simp [concurrentSamplerStep,concurrentProtocol,concurrentStep,h,Compact.Sampler.map_law_push,hs]

/-- Finite adaptive transcripts have the proved concurrent protocol law,
    conditional on faithful execution of the private child operations. -/
theorem concurrentSamplerView_law (child : I → Protocol X Q A)
    (init : (i : I) → X → Compact.Sampler (child i).State)
    (step : (i : I) → X → (child i).State → Q → Compact.Sampler ((child i).State × A))
    (hi : ∀ i x, (init i x).law = (child i).init x)
    (hs : ∀ i x s q, (step i x s q).law = (child i).step x s q)
    (admit : R → I → Option R) (initial : R) (x : X)
    (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    (viewSamplerProtocol (Compact.Sampler.pure (initial,[]))
      (concurrentSamplerStep child init step admit x) analyst n).law =
      (concurrentProtocol child admit initial).view x analyst n :=
  viewSamplerProtocol_law (concurrentProtocol child admit initial) x
    (Compact.Sampler.pure (initial,[])) (concurrentSamplerStep child init step admit x)
    (Compact.Sampler.pure_law_dirac (initial,[]))
    (concurrentSamplerStep_law child init step hi hs admit initial x) analyst n

/-- A lifted verified leaf is initialized by the original sampler; subsequent
    queries return the stored release without another draw. -/
theorem VerifiedMeasurement.reveal_samplerStep_law [Domain D] [Metric K] [MetricSpace D K]
    (m : VerifiedMeasurement D K A) (x : ValidInput m.inputDomain)
    (Q : Type) (a : A) (q : Q) :
    (Compact.Sampler.pure (a,a)).law = (m.reveal Q).protocol.step x a q :=
  Compact.Sampler.pure_law_dirac (a,a)

/-- The executable sampler interpretation of a lifted leaf has the same
    law as its typed interactive measurement, at every finite horizon. -/
theorem VerifiedMeasurement.reveal_samplerView_law [Domain D] [Metric K] [MetricSpace D K]
    (m : VerifiedMeasurement D K A) (x : ValidInput m.inputDomain)
    (analyst : Analyst Q A) (n : Nat) :
    (viewSamplerProtocol (m.eval x.val) (fun a (_ : Q) => Compact.Sampler.pure (a,a))
      analyst n).law = (m.reveal Q).protocol.view x analyst n :=
  viewSamplerProtocol_law (m.reveal Q).protocol x (m.eval x.val)
    (fun a _ => Compact.Sampler.pure (a,a)) rfl
    (m.reveal_samplerStep_law x Q) analyst n

/-- The same leaf sampler can be used by a concurrent interpreter.
    In particular, a new admission draws once, while later queries to its
    handle use only the cached sample. -/
theorem concurrentRevealSamplerView_law (reply : I → X → Compact.Sampler A)
    (hn : ∀ i x, (reply i x).Normalized)
    (admit : R → I → Option R) (initial : R) (x : X)
    (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    let child := fun i => revealProtocol Q (fun z => (reply i z).law) (hn i)
    (viewSamplerProtocol (Compact.Sampler.pure (initial,[]))
      (concurrentSamplerStep child reply (fun _ _ a _ => Compact.Sampler.pure (a,a)) admit x)
      analyst n).law = (concurrentProtocol child admit initial).view x analyst n := by
  dsimp only
  apply concurrentSamplerView_law
  · intro i z
    rfl
  · intro i z a q
    exact Compact.Sampler.pure_law_dirac (a,a)

end OpenDP
