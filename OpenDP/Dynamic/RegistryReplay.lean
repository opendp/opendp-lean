module

public import OpenDP.Dynamic.SerialRegistry
public import OpenDP.Dynamic.FilterRosterReports

@[expose] public section

namespace OpenDP.Dynamic

set_option warningAsError true

local instance registryReplayDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance registryReplayMetric (k : SpaceKey) : Metric k.M := k.metricInst

/-- Induct over positive-weight raw prefixes. The packet kept in state
    is the actual prior request/answer history, and only ready successor
    boundaries can be reached. -/
theorem RegistryExecution.prefix_induction {p : Protocol X Q A} {project : N → p.State}
    (run : RegistryExecution p project) (unreachableReply : A) (x : X)
    (invariant : History Q A → N → Prop) (seed : invariant [] (run.seed x))
    (next : ∀ h s q (entry : run.ready x h s) t a, invariant h s →
      (run.call x h s q entry).law (t,a) ≠ 0 → invariant ((q,a)::h) t)
    (h stored : History Q A) (s : N) (weight : (run.protocol unreachableReply).prefixState x h (stored,s) ≠ 0) :
    stored = h ∧ run.ready x h s ∧ invariant h s := by
  classical
  induction h generalizing stored s with
  | nil =>
    change Law.dirac (([] : History Q A),run.seed x) (stored,s) ≠ 0 at weight
    have same : (stored,s) = ([],run.seed x) := by
      by_contra hn
      exact weight (by simp [Law.dirac,hn])
    cases same
    exact ⟨rfl,run.init_ready x,seed⟩
  | cons qa h ih =>
    obtain ⟨q,a⟩ := qa
    rw [Protocol.prefixState] at weight
    have has : ∃ u : (run.protocol unreachableReply).State,
        (run.protocol unreachableReply).prefixState x h u ≠ 0 ∧
        (run.protocol unreachableReply).step x u q ((stored,s),a) ≠ 0 := by
      by_contra none
      apply weight
      rw [tsum_eq_zero_iff]
      intro u
      by_cases zero : (run.protocol unreachableReply).prefixState x h u = 0
      · simp only [zero,zero_mul]
      · have stepZero : (run.protocol unreachableReply).step x u q ((stored,s),a) = 0 := by
          by_contra hz
          exact none ⟨u,zero,hz⟩
        rw [stepZero,mul_zero]
    obtain ⟨⟨prior,t⟩,priorWeight,step⟩ := has
    obtain ⟨rfl,ready,inv⟩ := ih prior t priorWeight
    change (dite (run.ready x prior t) _ _ : Law ((History Q A × N) × A)) ((stored,s),a) ≠ 0 at step
    rw [dite_eq_left ready] at step
    obtain ⟨⟨u,b⟩,same,nz⟩ := RegistryObservation.witness_of_push step
    change (((q,b)::prior,u),b) = ((stored,s),a) at same
    cases same
    exact ⟨rfl,(run.call x prior t q ready).support _ _ nz,next prior t q ready _ _ inv nz⟩

/-- Replay only the root's admitted public starts, newest first. Each
    child submission, including its denial, leaves this ledger alone. -/
def SerialRegistryConfig.rootLedger {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (cfg : SerialRegistryConfig o d I Q R C) : History (ConcurrentQuery I Q) (ConcurrentAnswer (Option Value)) → List o.ChildMap
  | [] => []
  | (.inl i,some (.inl _))::h => (cfg.start i).publicMap :: cfg.rootLedger h
  | _::h => cfg.rootLedger h

/-- These fields are reconstructed from the observed logical trace.
    In particular an admitted start consumes exactly one generation and
    logical index, while queries and public denials consume neither. -/
def SerialRegistryConfig.ReplayedRoot {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (cfg : SerialRegistryConfig o d I Q R C) {H : Type}
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer (Option Value))) (s : cfg.Snapshot H) : Prop :=
  s.1.busy = false ∧ s.1.budget.2 = cfg.rootLedger h ∧ s.1.generation = (cfg.rootLedger h).length ∧
  s.2.length = (cfg.rootLedger h).length

/-- The native root ledger and registry length agree with public replay
    at every supported prefix of the growing execution. -/
theorem SerialRegistryRuntime.prefix_replayedRoot {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : SerialRegistryConfig o d I Q R C} [DecidableEq H] (run : SerialRegistryRuntime cfg H)
    (x : ValidInput o.input.domain) (h stored : History (ConcurrentQuery I Q) (ConcurrentAnswer (Option Value)))
    (s : cfg.Snapshot H) (weight : (run.execution.protocol none).prefixState x h (stored,s) ≠ 0) :
    cfg.ReplayedRoot h s := by
  apply (run.execution.prefix_induction none x cfg.ReplayedRoot ?_ ?_ h stored s weight).2.2
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · intro hist prior ask ready out a inv nz
    obtain ⟨idle,ledger,generation,count⟩ := inv
    cases ask with
    | inl i =>
      have returned := (RegistrySnapshot.observeStart cfg.modes cfg.request cfg.prepare cfg.charge cfg.cost cfg.initial
        x prior (run.root x) (run.mutex x) i (cfg.start i) (cfg.startsInitialized i) (cfg.startsPrepared i)
        (run.start x hist prior i ready)).support out a nz
      rcases returned with ⟨_,rfl,rfl,_⟩ | ⟨cell,u,next,_,rfl,slot,extended,_⟩
      · exact ⟨idle,ledger,generation,count⟩
      · simp [SerialRegistryConfig.ReplayedRoot, SerialRegistryConfig.rootLedger, slot, extended, ledger, generation, count]
    | inr kq =>
      obtain ⟨k,q⟩ := kq
      by_cases hit : prior.2[k]? = none
      · have eq : (out,a) = (prior,none) := by
          by_contra ne
          apply nz
          simp [SerialRegistryRuntime.execution,hit,RegistryObservation.weaken,RegistrySnapshot.observeMissing,
            RegistryObservation.deterministic,Law.dirac,ne]
        cases eq
        exact ⟨idle,ledger,generation,count⟩
      · let plan := run.query x hist prior k q ready hit
        have localNz : (RegistrySnapshot.observeQuery cfg.modes cfg.request (fun r i => cfg.charge r (cfg.cost i))
          cfg.initial x prior (run.root x) (run.mutex x) plan.mode k plan.slot q plan.run plan.hit plan.frame).law (out,a) ≠ 0 := by
          dsimp only [SerialRegistryRuntime.execution] at nz
          erw [dite_eq_right hit] at nz
          exact nz
        obtain ⟨v,reply,ω,u,update,rfl,root,rest⟩ :=
          (RegistrySnapshot.observeQuery cfg.modes cfg.request (fun r i => cfg.charge r (cfg.cost i))
            cfg.initial x prior (run.root x) (run.mutex x) plan.mode k plan.slot q plan.run plan.hit plan.frame).support out a localNz
        exact ⟨root ▸ idle,root ▸ ledger,root ▸ generation,by simpa only [update,List.length_set,SerialRegistryConfig.rootLedger] using count⟩

/-- The exported root report at a reachable boundary uses exactly the
    accepted start maps, even after arbitrarily interleaved child calls.
    A covered snapshot also preserves all live children under the stated
    read frame. Public map errors remain public map errors. -/
theorem SerialRegistryRuntime.rootReport_after_prefix {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : SerialRegistryConfig o d I Q R C} [DecidableEq H] (run : SerialRegistryRuntime cfg H)
    (x : ValidInput o.input.domain) (h stored : History (ConcurrentQuery I Q) (ConcurrentAnswer (Option Value)))
    (s : cfg.Snapshot H) (weight : (run.execution.protocol none).prefixState x h (stored,s) ≠ 0)
    (distance : Value) (raw : o.input.kind.distance.denote)
    (hd : distance.readDistance o.input.kind = .ok raw)
    (covered : o.covers (cast o.input.kind.distance_eq.symm raw) = true)
    (w : Void IO.RealWorld) (parent : (run.mutex x).atState s.1 w) (live : s.2.atWorld w)
    (frame : snapshotFrame (run.root x) s.2.atWorld) :
    let v := Value.queryable (o.bindState x.val x.property cfg.prepare cfg.charge (run.root x))
    ∃ u, ffiOdometerPrivacyLoss v distance w = EIO.ofExcept
      (((reportBudgetLedger (cfg.rootLedger h) (· (cast o.input.kind.distance_eq.symm raw))).map
        Value.realizedLoss).mapError Error.code) u ∧ (run.mutex x).atState s.1 u ∧ s.2.atWorld u := by
  obtain ⟨_,ledger,_,_⟩ := run.prefix_replayedRoot x h stored s weight
  obtain ⟨u,read,hu⟩ := (run.mutex x).snapshot (fun slot => slot.budget.2) s.1 w parent
  refine ⟨u,?_,hu,frame _ live read⟩
  rw [o.ffiReport_snapshot x.val x.property cfg.prepare cfg.charge (run.root x) distance raw hd covered w,read]
  change EIO.ofExcept (((reportBudgetLedger s.1.budget.2 _).map Value.realizedLoss).mapError Error.code) u = _
  rw [ledger]

/-- Analysts may adapt to deterministic replay annotations of covered
    root reports at supported call boundaries. This is not arbitrary
    report scheduling or a theorem about physical report timing. -/
theorem SerialRegistryRuntime.rootReportView_private {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    {cfg : SerialRegistryConfig o d I Q R C} [DecidableEq H] (run : SerialRegistryRuntime cfg H)
    (x y : ValidInput o.input.domain) (g : PrivacyGuarantee) (bound : cfg.spec.TranscriptPrivate x y g)
    (distance : History (ConcurrentQuery I Q) (ConcurrentAnswer (Option Value)) → Metric.Distance o.input.kind.M)
    (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer (Option Value) × Except Error RealizedPrivacyLoss)) (n : Nat) :
    let annotate := annotateRosterHistory (fun h => reportBudgetLedger (cfg.rootLedger h) (· (distance h)))
    let drive := fun h => analyst (annotate h)
    g.Holds (((run.execution.protocol none).view x drive n).push annotate)
      (((run.execution.protocol none).view y drive n).push annotate) := by
  dsimp only
  apply g.push_sound _ _ _
  · exact run.transcriptPrivate x y g bound _ _
  · exact (run.execution.protocol none).view_probability x _ _
  · exact (run.execution.protocol none).view_probability y _ _

end OpenDP.Dynamic
