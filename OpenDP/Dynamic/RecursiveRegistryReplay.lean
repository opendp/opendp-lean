module

public import OpenDP.Dynamic.RecursiveRegistry

@[expose] public section

namespace OpenDP.Dynamic

set_option warningAsError true

local instance recursiveReplayDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance recursiveReplayMetric (k : SpaceKey) : Metric k.M := k.metricInst

/-- Replay the public charges of the selected branch root, independent of
    how deeply any routed call descends beneath it. -/
def RecursiveBranch.rootLedger {o : PackedOdometer} (cfg : RecursiveBranch o I Q A H R) :
    History (ConcurrentQuery I Q) (ConcurrentAnswer A) → List o.ChildMap
  | [] => []
  | (.inl i,some (.inl _))::h => (cfg.start i).publicMap :: cfg.rootLedger h
  | _::h => cfg.rootLedger h

def RecursiveBranch.ReplayedRoot {o : PackedOdometer} (cfg : RecursiveBranch o I Q A H R)
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) (t : cfg.Snapshot) : Prop :=
  t.1.busy = false ∧ t.1.budget.2 = cfg.rootLedger h ∧ t.1.generation = (cfg.rootLedger h).length ∧
    t.2.length = (cfg.rootLedger h).length

theorem RecursiveBranch.Context.Plan.replay_root {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R} [DecidableEq H]
    {ctx : cfg.Context} {q : ConcurrentQuery I Q} (plan : ctx.Plan q)
    {h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)} {t : cfg.Snapshot} {a : ConcurrentAnswer A} {u : Void IO.RealWorld}
    (prior : cfg.ReplayedRoot h ctx.state) (post : plan.Returned t a u) : cfg.ReplayedRoot ((q,a)::h) t := by
  obtain ⟨idle,ledger,generation,count⟩ := prior
  cases plan with
  | start i call =>
    rcases post.2 with ⟨_,rfl,rfl,_⟩ | ⟨cell,next,_,rfl,slot,tree,_⟩
    · exact ⟨idle,ledger,generation,count⟩
    · simp [RecursiveBranch.ReplayedRoot,RecursiveBranch.rootLedger,slot,tree,ledger,generation,count]
  | routed k q i node hit valid bound call =>
    obtain ⟨next,reply,rfl,rfl,_⟩ := post
    exact ⟨idle,ledger,generation,by simpa only [List.length_set,RecursiveBranch.rootLedger] using count⟩
  | missing k q absent w still =>
    obtain ⟨rfl,rfl,_⟩ := post
    exact ⟨idle,ledger,generation,count⟩

/-- The recursive root's generation, ledger and registry length are
    reconstructed at every positive-weight adaptive prefix. -/
theorem RecursiveRegistryRuntime.prefix_replayedRoot {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R} [DecidableEq H]
    (run : RecursiveRegistryRuntime cfg.node) (x : ValidInput o.input.domain)
    (h stored : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) (s : cfg.Snapshot)
    (weight : (run.execution.protocol none).prefixState x h (stored,s) ≠ 0) : cfg.ReplayedRoot h s := by
  apply (run.execution.prefix_induction none x cfg.ReplayedRoot ?_ ?_ h stored s weight).2.2
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · intro hist prior q entry out a inv nz
    let plan := run.call x hist prior q entry
    obtain ⟨u,post⟩ := (cfg.node.observe plan).support out a nz
    exact RecursiveBranch.Context.Plan.replay_root plan inv post

/-- A covered snapshot of a bound filter at any recursive layer uses its
    actual mutex and preserves its whole subtree and enclosing frame.
    This is an operation-level theorem; it does not choose report times. -/
theorem RecursiveBranch.Context.ffiReport_snapshot {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R}
    (ctx : cfg.Context) (live : ctx.live) (distance : Value) (raw : o.input.kind.distance.denote)
    (hd : distance.readDistance o.input.kind = .ok raw)
    (covered : o.input.covers (cast o.input.kind.distance_eq.symm raw) cfg.radius = true)
    (w : Void IO.RealWorld) (entry : ctx.atWorld ctx.state w)
    (frame : snapshotFrame ctx.owner.cell (fun u => cfg.belowAt ctx.state.2 u ∧ ctx.ambient u)) :
    ∃ u, ffiOdometerPrivacyLoss (.queryable ctx.owner.queryable) distance w = EIO.ofExcept
      (((reportBudgetLedger ctx.state.1.budget.2 (· (cast o.input.kind.distance_eq.symm raw))).map
        Value.realizedLoss).mapError Error.code) u ∧ ctx.atWorld ctx.state u := by
  obtain ⟨u,read,here⟩ := ctx.owner.mutex.snapshot (fun s => s.budget.2) ctx.state.1 w (entry.1 live)
  refine ⟨u,?_,?_⟩
  · rw [ctx.bound,o.ffiFilterReport_snapshot cfg.radius ctx.x.val ctx.x.property cfg.charge ctx.owner.cell distance raw hd covered w,read]
  · exact ⟨fun _ => here,frame _ entry.2 read⟩

/-- At a reachable recursive boundary, the exported root report replays
    just the publicly admitted start maps at the covered distance. -/
theorem RecursiveRegistryRuntime.rootReport_after_prefix {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R} [DecidableEq H]
    (run : RecursiveRegistryRuntime cfg.node) (x : ValidInput o.input.domain)
    (h stored : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) (s : cfg.Snapshot)
    (weight : (run.execution.protocol none).prefixState x h (stored,s) ≠ 0)
    (distance : Value) (raw : o.input.kind.distance.denote) (hd : distance.readDistance o.input.kind = .ok raw)
    (covered : o.input.covers (cast o.input.kind.distance_eq.symm raw) cfg.radius = true)
    (w : Void IO.RealWorld) (here : (run.root x).mutex.atState s.1 w) (live : cfg.belowAt s.2 w)
    (frame : snapshotFrame (run.root x).cell (cfg.belowAt s.2)) :
    ∃ u, ffiOdometerPrivacyLoss (.queryable (run.root x).queryable) distance w = EIO.ofExcept
      (((reportBudgetLedger (cfg.rootLedger h) (· (cast o.input.kind.distance_eq.symm raw))).map Value.realizedLoss).mapError
        Error.code) u ∧ (run.root x).mutex.atState s.1 u ∧ cfg.belowAt s.2 u := by
  have ledger := (run.prefix_replayedRoot x h stored s weight).2.1
  let ctx : cfg.Context := ⟨x,run.root x,run.bound x,s,(fun _ => True),True⟩
  obtain ⟨u,report,root,tree,_⟩ := ctx.ffiReport_snapshot trivial distance raw hd covered w ⟨fun _ => here,live,trivial⟩
    (by intro _ f w u a h eq; exact ⟨frame f h.1 eq,trivial⟩)
  change ffiOdometerPrivacyLoss (.queryable (run.root x).queryable) distance w = EIO.ofExcept
    (((reportBudgetLedger s.1.budget.2 (· (cast o.input.kind.distance_eq.symm raw))).map Value.realizedLoss).mapError
      Error.code) u at report
  rw [ledger] at report
  exact ⟨u,report,root trivial,tree⟩

/-- Deterministic covered root reports may guide subsequent requests
    anywhere in the recursive tree without increasing a verified bound.
    This is public replay postprocessing, not extra native scheduling. -/
theorem RecursiveRegistryRuntime.rootReportView_private {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R} [DecidableEq H]
    (run : RecursiveRegistryRuntime cfg.node) (x y : ValidInput o.input.domain)
    (g : PrivacyGuarantee) (bound : cfg.spec.TranscriptPrivate x y g)
    (distance : History (ConcurrentQuery I Q) (ConcurrentAnswer A) → Metric.Distance o.input.kind.M)
    (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A × Except Error RealizedPrivacyLoss)) (n : Nat) :
    let annotate := annotateRosterHistory (fun h => reportBudgetLedger (cfg.rootLedger h) (· (distance h)))
    let drive := fun h => analyst (annotate h)
    g.Holds (((run.execution.protocol none).view x drive n).push annotate)
      (((run.execution.protocol none).view y drive n).push annotate) := by
  dsimp only
  apply g.push_sound _ _ _
  · exact run.transcriptPrivate none x y g bound _ _
  · exact (run.execution.protocol none).view_probability x _ _
  · exact (run.execution.protocol none).view_probability y _ _

end OpenDP.Dynamic
