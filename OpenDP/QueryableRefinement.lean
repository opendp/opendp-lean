module

public import OpenDP.Queryable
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
  run : Option R → Except E A × Option R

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

def atomic (f : Option R → Option R × A) : BudgetModel E R A :=
  ⟨fun s => (.ok (f s).2,(f s).1)⟩

theorem bind_run (p : BudgetModel E R A) (f : A → BudgetModel E R B) (s : Option R) :
    (p >>= f).run s =
      match p.run s with
      | (.ok a,t) => (f a).run t
      | (.error e,t) => (.error e,t) := rfl

theorem finally_run (p : BudgetModel E R A) (f : Option A → BudgetModel E R B)
    (s : Option R) :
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
    (g : C) (current : Option R) :
    (reserveBudgetQueryWith (T := BudgetModel E R) BudgetModel.atomic charge g).run current =
      (.ok ((reserveBudgetStep charge current g).2.map fun next =>
        (⟨fun _ => (.ok (),some next)⟩ : BudgetModel E R Unit)),
        (reserveBudgetStep charge current g).1) := rfl

/-- The actual shared driver, interpreted with atomic state and exceptions,
    does not execute an unauthorized release and restores the charged state
    on successful and exceptional completion. -/
theorem runReservedQuery_model (charge : R → C → Option R) (g : C)
    (release : Unit → BudgetModel E R A) (current : Option R) :
    (runReservedQuery (T := BudgetModel E R)
      (reserveBudgetQueryWith BudgetModel.atomic charge g) id release).run current =
      let (slot,token) := reserveBudgetStep charge current g
      match token with
      | none => (.ok none,slot)
      | some next =>
        match (release ()).run slot with
        | (.ok a,_) => (.ok (some a),some next)
        | (.error e,_) => (.error e,some next) := by
  unfold runReservedQuery
  rw [BudgetModel.bind_run,reserveBudgetQueryWith_model]
  cases reserveBudgetStep charge current g with
  | mk slot token =>
    cases token with
    | none => rfl
    | some next =>
      change ((tryFinally' (release ())
        (fun _ => (⟨fun _ => (.ok (),some next)⟩ : BudgetModel E R Unit))) >>=
          fun a => pure (some a.1)).run slot = _
      rw [BudgetModel.bind_run,BudgetModel.finally_run]
      cases he : (release ()).run slot with
      | mk result t =>
        cases result <;> simp [he]
        rfl

/-- A ready-state invocation has the deterministic outcome of the budget
    protocol, including an admitted release that throws an exception. -/
theorem runReservedQuery_model_ready (admit : R → Q → Option R)
    (r : R) (q : Q) (outcome : Except E A) :
    (runReservedQuery (T := BudgetModel E R)
      (reserveBudgetQueryWith BudgetModel.atomic admit q) id
      (fun _ => ⟨fun slot => (outcome,slot)⟩)).run (some r) =
      match admit r q with
      | none => (.ok none,some r)
      | some next => (outcome.map some,some next) := by
  rw [runReservedQuery_model]
  cases hc : admit r q with
  | none => simp [reserveBudgetStep,hc]
  | some next => cases outcome <;> simp [reserveBudgetStep,hc,Except.map]

/-- The first component is the mutex slot; the second is the outstanding
    finalizer's token. A rejected reserve preserves an existing token. -/
def reservationAfterReserve (charge : R → C → Option R)
    (s : Option R × Option R) (g : C) : Option R × Option R :=
  let (slot,token) := reserveBudgetStep charge s.1 g
  (slot,match token with | none => s.2 | some r => some r)

/-- Abstract atomic execution histories of a single queryable.
    Finalization is independent of the private result, including an error.
    This model assumes atomic mutex operations and single-use finalizers;
    it does not assert that Lean's IO implementation satisfies those axioms. -/
inductive ReservationTrace (charge : R → C → Option R) (initial : R) :
    Option R × Option R → Prop where
  | start : ReservationTrace charge initial (some initial,none)
  | reserve {s} : ReservationTrace charge initial s → (g : C) →
      ReservationTrace charge initial (reservationAfterReserve charge s g)
  | finish {r} : ReservationTrace charge initial (none,some r) →
      ReservationTrace charge initial (some r,none)

/-- Every reachable state has exactly one owner of the accounting state,
    and any invariant of public charge transitions is preserved by all
    reserve/finalize interleavings, including busy and rejected requests. -/
theorem ReservationTrace.invariant (charge : R → C → Option R) (initial : R)
    (P : R → Prop) (hinit : P initial)
    (hcharge : ∀ r g next, P r → charge r g = some next → P next)
    {s : Option R × Option R} (h : ReservationTrace charge initial s) :
    ∃ r, P r ∧ (s = (some r,none) ∨ s = (none,some r)) := by
  induction h with
  | start => exact ⟨initial,hinit,Or.inl rfl⟩
  | reserve _ g ih =>
    obtain ⟨r,hr,hready | hbusy⟩ := ih
    · rw [hready]
      cases hc : charge r g with
      | none =>
        exact ⟨r,hr,Or.inl (by simp [reservationAfterReserve,reserveBudgetStep,hc])⟩
      | some next =>
        exact ⟨next,hcharge r g next hr hc,
          Or.inr (by simp [reservationAfterReserve,reserveBudgetStep,hc])⟩
    · rw [hbusy]
      exact ⟨r,hr,Or.inr rfl⟩
  | finish _ ih =>
    obtain ⟨r,hr,he | he⟩ := ih
    · simp at he
    · simp at he
      cases he
      exact ⟨_,hr,Or.inl rfl⟩

/-- The concrete odometer prepares its public cost before reserving.
    A failed preparation issues no reservation, so the same policy
    can be used in replay without retaining a separate cost ledger. -/
def preparedBudgetCharge (charge : R → C → Option R)
    (prepare : I → Option C) (s : R × List I) (i : I) :
    Option (R × List I) :=
  (prepare i).bind fun c => recordBudgetCharge charge s (c,i)

/-- The complete admitted ledger refines the mathematical budget replay
    at every ready or busy state, including private failures. -/
theorem ReservationTrace.ledger (charge : R → C → Option R)
    (prepare : I → Option C) (initial : R)
    {s : Option (R × List I) × Option (R × List I)}
    (h : ReservationTrace (preparedBudgetCharge charge prepare) (initial,[]) s) :
    ∃ a : R × List I,
      replayBudget (fun r i => (prepare i).bind (charge r)) initial
        (a.2.map fun i => (i,some ())) = some a.1 ∧
      (s = (some a,none) ∨ s = (none,some a)) := by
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
    ReservationTrace (fun s i => recordBudgetCharge admit s (i,i)) (initial,[])
      (some (r,(hs.map Prod.fst).reverse),none) := by
  apply concurrentReplay_invariant admit initial (fun r ids =>
    ReservationTrace (fun s i => recordBudgetCharge admit s (i,i)) (initial,[])
      (some (r,ids.reverse),none)) ?_ ?_ h r hs hr
  · exact ReservationTrace.start
  intro r ids i next htrace hadmit
  have hbusy : ReservationTrace (fun s i => recordBudgetCharge admit s (i,i))
      (initial,[]) (none,some (next,i::ids.reverse)) := by
    simpa [reservationAfterReserve,reserveBudgetStep,recordBudgetCharge,hadmit] using
      (ReservationTrace.reserve htrace i)
  simpa [List.reverse_append] using (ReservationTrace.finish hbusy)

/-- Conversely, an admitted-only routing transcript is compatible with
    the capped protocol if it matches the actual reservation ledger.
    Failed private initializers can be represented by hidden child
    handles; this lemma does not identify the probability law of failure.
    The routing hypothesis must be established at the handle boundary. -/
theorem ReservationTrace.concurrentReplay (admit : R → I → Option R)
    (initial r : R) (ledger : List I)
    (htrace : ReservationTrace (preparedBudgetCharge admit some)
      (initial,[]) (some (r,ledger),none))
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A))
    (hs : List (I × History Q A))
    (hu : OpenDP.concurrentReplay (fun (_ : Unit) (_ : I) => some ()) () h =
      some ((),hs))
    (hledger : concurrentSpawnHistory h = ledger.map fun i => (i,some ())) :
    OpenDP.concurrentReplay admit initial h = some (r,hs) := by
  apply concurrentReplay_of_spawnReplay admit initial h hs r hu
  rw [hledger]
  obtain ⟨a,ha,he | he⟩ := ReservationTrace.ledger admit some initial htrace
  · have hn : (r,ledger) = a := Option.some.inj (congrArg Prod.fst he)
    subst a
    simpa using ha
  · simp at he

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
    match (reserveBudgetStep admit (some s.1) i).2 with
    | none => Compact.Sampler.pure (s,none)
    | some next => (init i x).map fun t =>
        ((next,s.2 ++ [⟨i,t⟩]),some (.inl s.2.length))
  | .inr (k,q) =>
    match s.2[k]? with
    | none => Compact.Sampler.pure (s,none)
    | some ⟨i,t⟩ => (step i x t q).map fun (u,a) =>
        ((s.1,s.2.set k ⟨i,u⟩),some (.inr a))

private theorem samplerPureLaw (a : A) : (Compact.Sampler.pure a).law = Law.dirac a := by
  classical
  funext b
  rw [Compact.Sampler.law_pure]
  by_cases h : b = a <;> simp [Law.dirac,h]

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
      (runReservedQuery (T := BudgetModel E R)
        (reserveBudgetQueryWith BudgetModel.atomic admit q) id
        (fun _ => ⟨fun slot => (result,slot)⟩)).run (some r)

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
  | none => simp [budgetDriverSampler,h,samplerPureLaw,Law.dirac_push,budgetDriverOutcome]
  | some next =>
    simp only [budgetDriverSampler,h,Compact.Sampler.map_law_push,Law.push_comp]
    apply congrArg (Law.push (reply x q).law)
    funext result
    simpa [Function.comp_def,budgetDriverOutcome,h] using
      (runReservedQuery_model_ready admit r q result)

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
      simp [concurrentSamplerStep,reserveBudgetStep,concurrentProtocol,h,samplerPureLaw]
    | some next =>
      simp [concurrentSamplerStep,reserveBudgetStep,concurrentProtocol,h,
        Compact.Sampler.map_law_push,hi]
  | inr kq =>
    obtain ⟨k,q⟩ := kq
    cases h : s.2[k]? with
    | none => simp [concurrentSamplerStep,concurrentProtocol,h,samplerPureLaw]
    | some entry =>
      obtain ⟨i,t⟩ := entry
      simp [concurrentSamplerStep,concurrentProtocol,h,Compact.Sampler.map_law_push,hs]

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
    (samplerPureLaw (initial,[]))
    (concurrentSamplerStep_law child init step hi hs admit initial x) analyst n

/-- A lifted verified leaf is initialized by the original sampler; subsequent
    queries return the stored release without another draw. -/
theorem VerifiedMeasurement.reveal_samplerStep_law [Domain D] [Metric K] [MetricSpace D K]
    (m : VerifiedMeasurement D K A) (x : ValidInput m.inputDomain)
    (Q : Type) (a : A) (q : Q) :
    (Compact.Sampler.pure (a,a)).law = (m.reveal Q).protocol.step x a q :=
  samplerPureLaw (a,a)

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
    exact samplerPureLaw (a,a)

end OpenDP
