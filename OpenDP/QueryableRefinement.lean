module

public import OpenDP.Queryable
public import OpenDP.Adaptive
public import OpenDP.ConcurrentOdometer
public import OpenDP.InteractiveLeaves

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- A successful executable admission records the charged state before
    release execution and allocates a fresh generation. -/
theorem reserveBudgetSlot_accept (charge : R → C → Option R)
    (n : Nat) (r next : R) (g : C) (h : charge r g = some next) :
    reserveBudgetSlot charge ⟨n,false,r⟩ g = (⟨n+1,true,next⟩,some (n+1)) := by
  simp [reserveBudgetSlot,commitBudgetSlot,BudgetSlot.ready,h]

theorem reserveBudgetSlot_busy (charge : R → C → Option R)
    (n : Nat) (r : R) (g : C) :
    reserveBudgetSlot charge ⟨n,true,r⟩ g = (⟨n,true,r⟩,none) := by
  simp [reserveBudgetSlot,BudgetSlot.ready]

theorem reserveBudgetSlot_reject (charge : R → C → Option R)
    (n : Nat) (r : R) (g : C) (h : charge r g = none) :
    reserveBudgetSlot charge ⟨n,false,r⟩ g = (⟨n,false,r⟩,none) := by
  simp [reserveBudgetSlot,BudgetSlot.ready,h]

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

/-- Interpret the same reservation driver with the standard pure state
    monad that preserves updates on exceptions. -/
abbrev BudgetModel (E R : Type) := EStateM E (BudgetSlot R)

def reserveModel (charge : R → C → Option R) (g : C) :
    BudgetModel E R (Option (BudgetModel E R Unit)) :=
  reserveBudgetQueryWith get (fun f s => let (t,a) := f s; .ok a t) charge g

private theorem reserveModel_apply (E : Type) (charge : R → C → Option R)
    (g : C) (current : BudgetSlot R) :
    (reserveModel (E := E) charge g) current =
      .ok ((reserveBudgetSlot charge current g).2.map fun ticket s =>
        .ok () (finishBudgetSlot s ticket)) (reserveBudgetSlot charge current g).1 := by
  unfold reserveModel reserveBudgetQueryWith
  change (show BudgetModel E R (Option (BudgetModel E R Unit)) from
    match current.ready.bind (charge · g) with
    | none => pure none
    | some next => _) current = _
  cases h : current.ready.bind (charge · g) <;>
    simp only [reserveBudgetSlot,h] <;> rfl

/-- The shared driver, interpreted with atomic state and exceptions,
    does not execute an unauthorized release. Finalization changes only
    the busy flag of the matching generation, even on an exception. -/
theorem runReservedQuery_model (charge : R → C → Option R) (g : C)
    (release : Unit → BudgetModel E R A) (current : BudgetSlot R) :
    runReservedQuery (reserveModel charge g) id release current =
      let (slot,token) := reserveBudgetSlot charge current g
      match token with
      | none => .ok none slot
      | some ticket =>
        match release () slot with
        | .ok a t => .ok (some a) (finishBudgetSlot t ticket)
        | .error e t => .error e (finishBudgetSlot t ticket) := by
  unfold runReservedQuery
  change EStateM.bind (reserveModel charge g) _ current = _
  unfold EStateM.bind
  rw [reserveModel_apply]
  obtain ⟨slot,_ | ticket⟩ := reserveBudgetSlot charge current g
  · rfl
  · change EStateM.bind (tryFinally' (release ())
        (fun _ s => EStateM.Result.ok () (finishBudgetSlot s ticket)))
          (fun a => pure (some a.1)) slot = _
    unfold EStateM.bind
    simp only [MonadFinally.tryFinally']
    cases release () slot <;> rfl

def BudgetModel.outcome (result : Except E A) : BudgetModel E R A :=
  fun slot => match result with | .ok a => .ok a slot | .error e => .error e slot

/-- A ready-state invocation has the deterministic outcome of the budget
    protocol, including an admitted release that throws an exception. -/
theorem runReservedQuery_model_ready (admit : R → Q → Option R)
    (n : Nat) (r : R) (q : Q) (outcome : Except E A) :
    runReservedQuery (reserveModel admit q) id (fun _ => BudgetModel.outcome outcome)
      ⟨n,false,r⟩ =
      match admit r q with
      | none => .ok none ⟨n,false,r⟩
      | some next => match outcome with
        | .ok a => .ok (some a) ⟨n+1,false,next⟩
        | .error e => .error e ⟨n+1,false,next⟩ := by
  rw [runReservedQuery_model]
  cases hc : admit r q with
  | none => rw [reserveBudgetSlot_reject admit n r q hc]
  | some next =>
    rw [reserveBudgetSlot_accept admit n r next q hc]
    cases outcome <;> simp [BudgetModel.outcome,finishBudgetSlot]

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
    {initial snapshot current : BudgetSlot R} {g : C} {next : R}
    (hcurrent : ReservationTrace charge initial current)
    (hinterval : ReservationTrace charge snapshot current)
    (hc : charge snapshot.budget g = some next) :
    ReservationTrace charge initial (commitBudgetSlot current snapshot.generation next).1 := by
  by_cases hm : current.generation = snapshot.generation ∧ current.busy = false
  · have hb := (ReservationTrace.epoch charge snapshot hinterval).2 hm.1
    simpa [commitBudgetSlot,reserveBudgetSlot,BudgetSlot.ready,hm.1,hm.2,hb,hc] using
      (ReservationTrace.reserve hcurrent g)
  · simpa [commitBudgetSlot,hm] using hcurrent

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
    simpa [reserveBudgetSlot,commitBudgetSlot,BudgetSlot.ready,recordBudgetCharge,hadmit] using
      (ReservationTrace.reserve htrace i)
  simpa [finishBudgetSlot,List.reverse_append] using
    (ReservationTrace.finish hbusy (ids.length+1))

/-- Conversely, an admitted-only routing transcript is compatible with
    the capped protocol if it matches the actual reservation ledger.
    Failed private initializers can be represented by hidden child
    handles; this lemma does not identify the probability law of failure.
    The routing hypothesis must be established at the handle boundary. -/
theorem ReservationTrace.concurrentReplay (charge : R → C → Option R)
    (prepare : I → Option C) (initial : R) {slot : BudgetSlot (R × List I)}
    (htrace : ReservationTrace (preparedBudgetCharge charge prepare)
      (BudgetSlot.initial (initial,[])) slot)
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A))
    (hs : List (I × History Q A))
    (hu : OpenDP.concurrentReplay (fun (_ : Unit) (_ : I) => some ()) () h =
      some ((),hs))
    (hledger : concurrentSpawnHistory h = slot.budget.2.map fun i => (i,some ())) :
    OpenDP.concurrentReplay (fun r i => (prepare i).bind (charge r)) initial h =
      some (slot.budget.1,hs) := by
  apply concurrentReplay_of_spawnReplay _ initial h hs slot.budget.1 hu
  rw [hledger]
  exact ReservationTrace.ledger charge prepare initial htrace

/-- Executable interpretation of logical child handles. The registry is
    a proof model: native children own their state in independent handles.
    Each child operation must implement the corresponding protocol law. -/
def concurrentSamplerStep (child : I → Protocol X Q A)
    (init : (i : I) → X → Compact.Sampler (child i).State)
    (step : (i : I) → X → (child i).State → Q → Compact.Sampler ((child i).State × A))
    (admit : R → I → Option R) (x : X)
    (s : ConcurrentState child R) (query : ConcurrentQuery I Q) :
    Compact.Sampler (ConcurrentState child R × ConcurrentAnswer A) :=
  match query with
  | .inl i =>
    match admit s.1 i with
    | none => Compact.Sampler.pure (s,none)
    | some next => (init i x).map fun t =>
      ((next,s.2 ++ [⟨i,t⟩]),some (.inl s.2.length))
  | .inr (k,q) =>
    match s.2[k]? with
    | none => Compact.Sampler.pure (s,none)
    | some ⟨i,t⟩ => (step i x t q).map fun (u,a) =>
      ((s.1,s.2.set k ⟨i,u⟩),some (.inr a))

/-- Encode a completed logical budget step as the native driver's
    state-and-exception outcome. An error is not an unadmitted request. -/
def budgetDriverOutcome (a : R × Option (Except E A)) :
    Except E (Option A) × R :=
  match a.2 with
  | none => (.ok none,a.1)
  | some result => (result.map some,a.1)

/-- The reference interpretation of the actual driver with a private
    sampler. Rejection makes no private draw. -/
def budgetDriverSampler (reply : X → Q → Compact.Sampler (Except E A))
    (admit : R → Q → Option R) (x : X) (r : R) (q : Q) :
    Compact.Sampler (Except E (Option A) × R) :=
  match admit r q with
  | none => Compact.Sampler.pure (.ok none,r)
  | some _ => (reply x q).map fun result =>
      match runReservedQuery (reserveModel admit q) id
        (fun _ => BudgetModel.outcome result) (BudgetSlot.initial r) with
      | .ok a s => (.ok a,s.budget)
      | .error e s => (.error e,s.budget)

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
    cases result <;> rfl

private abbrev BudgetCursorModel (E R : Type) :=
  EStateM (Option E) (BudgetSlot R × Compact.Cursor)

private def withBudgetCursor (action : BudgetModel (Option E) R A) :
    BudgetCursorModel E R A := fun (slot,cursor) =>
  match action slot with
  | .ok a next => .ok a (next,cursor)
  | .error e next => .error e (next,cursor)

/-- Run the reservation driver on a finite byte buffer. The release reads
    the cursor only after admission. Exhausting the buffer (`none`) differs
    from a completed release that raises a modeled exception (`some (.error …)`). -/
@[no_expose] def runBudgetCursor (charge : R → C → Option R) (g : C)
    (release : Compact.Sampler (Except E A)) (slot : BudgetSlot R) (cursor : Compact.Cursor) :
    Option ((Except E (Option A) × BudgetSlot R) × Compact.Cursor) :=
  let run := runReservedQuery
    (withBudgetCursor ((reserveModel charge g).map (Option.map withBudgetCursor))) id
    (fun _ (current,c) => match release.run c with
      | none => .error none (current,c)
      | some (.ok a,d) => .ok a (current,d)
      | some (.error e,d) => .error (some e) (current,d))
  match run (slot,cursor) with
  | .ok a (next,d) => some ((.ok a,next),d)
  | .error (some e) (next,d) => some ((.error e,next),d)
  | .error none _ => none

/-- The direct serial transition preserves the exact cursor and finalized
    slot of the shared driver, including after a completed exception. -/
theorem runBudgetCursor_eq (charge : R → C → Option R) (g : C)
    (release : Compact.Sampler (Except E A)) (slot : BudgetSlot R) (cursor : Compact.Cursor) :
    runBudgetCursor charge g release slot cursor =
      let (current,ticket) := reserveBudgetSlot charge slot g
      match ticket with
      | none => some ((.ok none,current),cursor)
      | some t => (release.run cursor).map fun (result,next) =>
          ((result.map some,finishBudgetSlot current t),next) := by
  unfold runBudgetCursor runReservedQuery
  simp only [Bind.bind,EStateM.bind,withBudgetCursor,EStateM.map,reserveModel_apply]
  obtain ⟨current,_ | ticket⟩ := reserveBudgetSlot charge slot g
  · rfl
  · dsimp only [Option.map,Option.elim,Function.comp_apply,MonadFinally.tryFinally',
      EStateM.bind,Prod.fst,Prod.snd]
    cases h : release.run cursor with
    | none => rfl
    | some pair =>
      obtain ⟨result,next⟩ := pair
      cases result <;> rfl

/-- The existing sampler law applies to actual finite executions of the
    shared driver. The equality retains the exact residual cursor. -/
theorem budgetDriverSampler_run (reply : X → Q → Compact.Sampler (Except E A))
    (admit : R → Q → Option R) (x : X) (r : R) (q : Q) (c : Compact.Cursor) :
    (budgetDriverSampler reply admit x r q).run c =
      (runBudgetCursor admit q (reply x q) (BudgetSlot.initial r) c).map
        (fun ((result,slot),d) => ((result,slot.budget),d)) := by
  rw [runBudgetCursor_eq]
  cases h : admit r q with
  | none =>
    simp [budgetDriverSampler,h,reserveBudgetSlot_reject admit 0 r q h,BudgetSlot.initial]
  | some next =>
    simp only [budgetDriverSampler,h,Compact.Sampler.map,Compact.Sampler.run_bind,
      Compact.Sampler.run_pure,BudgetSlot.initial,reserveBudgetSlot_accept admit 0 r next q h]
    cases hr : (reply x q).run c with
    | none => rfl
    | some pair =>
      obtain ⟨result,d⟩ := pair
      simp only [Option.map_some]
      dsimp only [Bind.bind, Option.bind]
      rw [runReservedQuery_model_ready,h]
      cases result <;> rfl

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
theorem Measurement.reveal_samplerStep_law [Domain D] [Metric K] [MetricSpace D K]
    (m : Measurement D K A Id Compact.Sampler) (x : ValidInput m.inputDomain)
    (Q : Type) (a : A) (q : Q) :
    (Compact.Sampler.pure (a,a)).law = (m.reveal Q).protocol.step x a q :=
  Compact.Sampler.pure_law_dirac (a,a)

/-- The executable sampler interpretation of a lifted leaf has the same
    law as its typed interactive measurement, at every finite horizon. -/
theorem Measurement.reveal_samplerView_law [Domain D] [Metric K] [MetricSpace D K]
    (m : Measurement D K A Id Compact.Sampler) (x : ValidInput m.inputDomain)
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
