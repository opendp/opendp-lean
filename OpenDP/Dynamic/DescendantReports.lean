module

public import OpenDP.Dynamic.RecursiveRegistryReplay
public import Mathlib.Data.List.Forall2

@[expose] public section

namespace OpenDP.Dynamic

set_option warningAsError true

local instance descendantReportDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance descendantReportMetric (k : SpaceKey) : Metric k.M := k.metricInst

/-- The radius and ledger are public once the addressed path and its
    prefix are known. `none` is absence of a report in this catalogue,
    not an error from an attempted native call. -/
abbrev ReportDescriptor (o : PackedOdometer) := Metric.Distance o.input.kind.M × List o.ChildMap

/-- Decode the raw ABI argument before replaying the public ledger. -/
def ReportDescriptor.reply {o : PackedOdometer} (desc : ReportDescriptor o) (distance : Value) :
    Except Error RealizedPrivacyLoss := do
  let d ← o.filterReportDistance desc.1 distance
  reportBudgetLedger desc.2 (· d)

/-- A raw report on the actual selected handle, preserving the whole
    incoming heap observation. No scheduler law is built into the port. -/
structure RecursiveReportPort (o : PackedOdometer) (target : Option (ReportDescriptor o))
    (observe : Void IO.RealWorld → Prop) where
  descriptor : ReportDescriptor o
  located : target = some descriptor
  handle : PackedQueryable
  report : ∀ distance w, observe w → ∃ u,
    ffiOdometerPrivacyLoss (.queryable handle) distance w =
      EIO.ofExcept (((ReportDescriptor.reply (o := o) descriptor distance).map Value.realizedLoss).mapError Error.code) u ∧
    observe u ∧ ((o.filterReportDistance descriptor.1 distance).isOk = false → u = w)

theorem RecursiveReportPort.snapshot {o : PackedOdometer} {target : Option (ReportDescriptor o)} {observe}
    (port : RecursiveReportPort o target observe) (distance : Value) (raw : o.input.kind.distance.denote)
    (hd : distance.readDistance o.input.kind = .ok raw)
    (covered : o.input.covers (cast o.input.kind.distance_eq.symm raw) port.descriptor.1 = true)
    (w : Void IO.RealWorld) (entry : observe w) :
    ∃ u, ffiOdometerPrivacyLoss (.queryable port.handle) distance w = EIO.ofExcept
      (((reportBudgetLedger port.descriptor.2 (· (cast o.input.kind.distance_eq.symm raw))).map
        Value.realizedLoss).mapError Error.code) u ∧ observe u := by
  obtain ⟨u,call,after,_⟩ := port.report distance w entry
  refine ⟨u,?_,after⟩
  simpa only [ReportDescriptor.reply,PackedOdometer.filterReportDistance,hd,Bind.bind,Except.bind,covered,ite_true] using call

/-- The report interface is a separate proof-side capability. It neither
    changes the node's sampler nor puts private state into the report
    request. The path is a list of scoped logical child indices. -/
structure RecursiveReports (o : PackedOdometer) {Q A H : Type}
    (node : RecursiveNode (ValidInput o.input.domain) Q A H) where
  stored : node.Slot × node.Below → List Nat → Option (ReportDescriptor o)
  replay : History Q A → List Nat → Option (ReportDescriptor o)
  consistent : History Q A → node.Slot × node.Below → Prop
  agree : ∀ {h s}, consistent h s → stored s = replay h
  initial : consistent [] (node.initial,node.empty)
  preserves : ∀ {x b bound live s q frame} (call : node.Plan x b bound live s q frame) {h t a u},
    consistent h s → node.Returned call t a u → consistent ((q,a)::h) t
  Access : ∀ (x : ValidInput o.input.domain) (b : LiveBinding H node.Slot), b.queryable = node.bind x b.cell →
    Prop → (node.Slot × node.Below) → (Void IO.RealWorld → Prop) → List Nat → Type
  port : ∀ {x b bound live s frame path}, Access x b bound live s frame path →
    RecursiveReportPort o (stored s path) (fun u => (live → b.mutex.atState s.1 u) ∧ node.belowAt s.2 u ∧ frame u)

/-- Do not expose a report at a leaf unless a report proof has been
    supplied. This includes fixed-budget leaves, which have no ledger. -/
def RecursiveReports.unavailable (o : PackedOdometer) (node : RecursiveNode (ValidInput o.input.domain) Q A H) :
    RecursiveReports o node where
  stored _ _ := none
  replay _ _ := none
  consistent _ _ := True
  agree _ := rfl
  initial := trivial
  preserves := by intros; trivial
  Access _ _ _ _ _ _ _ := Empty
  port a := a.elim

private theorem related_get {Rel : S → T → Prop} {xs : List S} {ys : List T} (aligned : List.Forall₂ Rel xs ys)
    {k : Nat} {x : S} (hit : xs[k]? = some x) : ∃ y, ys[k]? = some y ∧ Rel x y := by
  induction aligned generalizing k with
  | nil => simp at hit
  | cons first rest ih =>
    cases k with
    | zero => cases hit; exact ⟨_,rfl,first⟩
    | succ k => exact ih hit

private theorem related_set {Rel : S → T → Prop} {xs : List S} {ys : List T} (aligned : List.Forall₂ Rel xs ys)
    (k : Nat) {x : S} {y : T} (good : Rel x y) : List.Forall₂ Rel (xs.set k x) (ys.set k y) := by
  induction aligned generalizing k with
  | nil => cases k <;> exact .nil
  | cons first rest ih =>
    cases k with
    | zero => exact .cons good rest
    | succ _ => exact .cons first (ih _)

/-- Local histories are exactly the ones from the verified dispatcher.
    In particular neither public rejection nor a sibling request is
    replayed as a call to the selected child. -/
def RecursiveBranch.ReportAligned {o : PackedOdometer} (cfg : RecursiveBranch o I Q A H R)
    (below : ∀ i, RecursiveReports o (cfg.child i)) (s : cfg.Level) (hs : List (I × History Q A)) : Prop :=
  List.Forall₂ (fun e entry => e.1 = entry.1 ∧ (below e.1).consistent entry.2 e.2.state) s hs

theorem RecursiveBranch.ReportAligned.lookup {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R}
    {below : ∀ i, RecursiveReports o (cfg.child i)} {s : cfg.Level} {hs : List (I × History Q A)}
    (aligned : cfg.ReportAligned below s hs) {k : Nat} {i : I} {e : RegistryNode H (cfg.child i).Slot (cfg.child i).Below}
    (hit : s[k]? = some ⟨i,e⟩) : ∃ h, hs[k]? = some (i,h) ∧ (below i).consistent h e.state := by
  obtain ⟨⟨j,h⟩,found,eq,localAgree⟩ := related_get aligned hit
  change i = j at eq
  subst j
  exact ⟨h,found,localAgree⟩

theorem RecursiveBranch.ReportAligned.append_start {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R}
    {below : ∀ i, RecursiveReports o (cfg.child i)} {s : cfg.Level} {hs : List (I × History Q A)}
    (aligned : cfg.ReportAligned below s hs) {i : I} {e : RegistryNode H (cfg.child i).Slot (cfg.child i).Below}
    (initial : (below i).consistent [] e.state) : cfg.ReportAligned below (s ++ [⟨i,e⟩]) (hs ++ [(i,[])]) :=
  List.rel_append aligned (.cons ⟨rfl,initial⟩ .nil)

theorem RecursiveBranch.ReportAligned.set {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R}
    {below : ∀ i, RecursiveReports o (cfg.child i)} {s : cfg.Level} {hs : List (I × History Q A)}
    (aligned : cfg.ReportAligned below s hs) (k : Nat) {i : I} {e : RegistryNode H (cfg.child i).Slot (cfg.child i).Below}
    {h : History Q A} (ok : (below i).consistent h e.state) :
    cfg.ReportAligned below (s.set k ⟨i,e⟩) (hs.set k (i,h)) :=
  related_set aligned k ⟨rfl,ok⟩

def RecursiveBranch.ReportConsistent {o : PackedOdometer} (cfg : RecursiveBranch o I Q A H R)
    (below : ∀ i, RecursiveReports o (cfg.child i)) (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A))
    (s : cfg.Snapshot) : Prop :=
  cfg.ReplayedRoot h s ∧ ∃ hs, concurrentReplay (fun r i => cfg.charge r (cfg.cost i)) cfg.initial h =
    some (s.1.budget.1,hs) ∧ cfg.ReportAligned below s.2 hs

/-- Each actual recursive action extends exactly the local history
    selected by the common public replay. A child denial is recorded as
    that child's `none` reply, not as an outer route rejection. -/
theorem RecursiveBranch.Context.Plan.report_consistent {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R}
    [DecidableEq H] (below : ∀ i, RecursiveReports o (cfg.child i))
    {ctx : cfg.Context} {q : ConcurrentQuery I Q} (plan : ctx.Plan q)
    {h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)} {t : cfg.Snapshot} {a : ConcurrentAnswer A} {u : Void IO.RealWorld}
    (prior : cfg.ReportConsistent below h ctx.state) (post : plan.Returned t a u) :
    cfg.ReportConsistent below ((q,a)::h) t := by
  obtain ⟨root,hs,replay,aligned⟩ := prior
  unfold RecursiveBranch.ReportAligned at aligned
  refine ⟨plan.replay_root root post,?_⟩
  cases plan with
  | start i call =>
    rcases post.2 with ⟨denied,rfl,rfl,_⟩ | ⟨cell,next,admitted,rfl,slot,tree,_⟩
    · exact ⟨hs,by simp [concurrentReplay,replay,concurrentReplayStep,denied],aligned⟩
    · refine ⟨hs ++ [(i,[])],?_,?_⟩
      · simp [concurrentReplay,replay,concurrentReplayStep,admitted,slot,aligned.length_eq]
      · rw [tree]
        have initial : (below i).consistent [] ((cfg.start i).initial,(cfg.child i).empty) := by
          rw [cfg.initialized]
          exact (below i).initial
        unfold RecursiveBranch.ReportAligned
        exact List.rel_append aligned (.cons ⟨rfl,initial⟩ .nil)
  | routed k q i node hit valid bound call =>
    obtain ⟨next,reply,rfl,rfl,actual⟩ := post
    obtain ⟨⟨j,hj⟩,look,eq,matching⟩ := related_get aligned hit
    dsimp only at eq
    subst j
    refine ⟨hs.set k (i,(q,reply)::hj),?_,?_⟩
    · simp [concurrentReplay,replay,concurrentReplayStep,look]
    · unfold RecursiveBranch.ReportAligned
      exact related_set aligned k ⟨rfl,(below i).preserves call matching actual⟩
  | missing k q absent w still =>
    obtain ⟨rfl,rfl,_⟩ := post
    have missing : hs[k]? = none := by
      apply List.getElem?_eq_none_iff.mpr
      rw [← aligned.length_eq]
      exact List.getElem?_eq_none_iff.mp absent
    exact ⟨hs,by simp [concurrentReplay,replay,concurrentReplayStep,missing],aligned⟩

/-- An operation outside the stateful call history may change a child
    observation while keeping the enclosing root and the child's local
    report prefix unchanged. -/
theorem RecursiveBranch.ReportConsistent.set_child {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R}
    {below : ∀ i, RecursiveReports o (cfg.child i)} {h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)}
    {s : cfg.Snapshot} {k : Nat} {i : I} {e : RegistryNode H (cfg.child i).Slot (cfg.child i).Below}
    (hit : s.2[k]? = some ⟨i,e⟩) (next : RegistryNode H (cfg.child i).Slot (cfg.child i).Below)
    (localFrame : ∀ hist, (below i).consistent hist e.state → (below i).consistent hist next.state)
    (prior : cfg.ReportConsistent below h s) : cfg.ReportConsistent below h (s.1,s.2.set k ⟨i,next⟩) := by
  obtain ⟨⟨idle,ledger,generation,count⟩,hs,replay,aligned⟩ := prior
  refine ⟨⟨idle,ledger,generation,by simpa only [List.length_set] using count⟩,hs,replay,?_⟩
  obtain ⟨⟨j,hist⟩,found,eq,localAgree⟩ := related_get aligned hit
  change i = j at eq
  subst j
  have same : hs.set k (i,hist) = hs := by
    obtain ⟨valid,atIndex⟩ := List.getElem?_eq_some_iff.mp found
    rw [← atIndex,List.set_getElem_self]
  rw [← same]
  exact related_set aligned k ⟨rfl,localFrame hist localAgree⟩

/-- Select a branch's own ledger or descend into its live registry. -/
def RecursiveBranch.reportStored {o : PackedOdometer} (cfg : RecursiveBranch o I Q A H R)
    (below : ∀ i, RecursiveReports o (cfg.child i)) (s : cfg.Snapshot) : List Nat → Option (ReportDescriptor o)
  | [] => some (cfg.radius,s.1.budget.2)
  | k::path => s.2[k]?.bind fun e => (below e.1).stored e.2.state path

/-- Read only public histories, including nested histories recovered by
    the already verified logical replay. -/
def RecursiveBranch.reportReplay {o : PackedOdometer} (cfg : RecursiveBranch o I Q A H R)
    (below : ∀ i, RecursiveReports o (cfg.child i)) (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) :
    List Nat → Option (ReportDescriptor o)
  | [] => some (cfg.radius,cfg.rootLedger h)
  | k::path => (concurrentReplay (fun r i => cfg.charge r (cfg.cost i)) cfg.initial h).bind fun out =>
      out.2[k]?.bind fun e => (below e.1).replay e.2 path

theorem RecursiveBranch.report_agree {o : PackedOdometer} (cfg : RecursiveBranch o I Q A H R)
    (below : ∀ i, RecursiveReports o (cfg.child i)) {h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)}
    {s : cfg.Snapshot} (ok : cfg.ReportConsistent below h s) : cfg.reportStored below s = cfg.reportReplay below h := by
  obtain ⟨root,hs,replay,aligned⟩ := ok
  unfold RecursiveBranch.ReportAligned at aligned
  funext path
  cases path with
  | nil => simp only [RecursiveBranch.reportStored,RecursiveBranch.reportReplay,root.2.1]
  | cons k path =>
    cases hit : s.2[k]? with
    | none =>
      have miss : hs[k]? = none := List.getElem?_eq_none_iff.mpr (aligned.length_eq ▸ List.getElem?_eq_none_iff.mp hit)
      simp [RecursiveBranch.reportStored,RecursiveBranch.reportReplay,hit,replay,miss]
    | some e =>
      obtain ⟨⟨j,history⟩,look,eq,agree⟩ := related_get aligned hit
      dsimp only at eq
      subst j
      simp [RecursiveBranch.reportStored,RecursiveBranch.reportReplay,hit,replay,look,(below e.1).agree agree]

/-- A report can snapshot the current root or delegate to the addressed
    child. In the latter case the child's frame includes the ancestors
    and every off-path subtree. This proof-side path is not an executable
    native query interpreter. -/
inductive RecursiveBranch.Context.ReportPlan {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R}
    (ctx : cfg.Context) (below : ∀ i, RecursiveReports o (cfg.child i)) : List Nat → Type where
  | here (live : ctx.live) (frame : snapshotFrame ctx.owner.cell (fun u => cfg.belowAt ctx.state.2 u ∧ ctx.ambient u)) : ReportPlan ctx below []
  | down (k : Nat) (path : List Nat) (i : I) (child : RegistryNode H (cfg.child i).Slot (cfg.child i).Below)
      (hit : ctx.state.2[k]? = some ⟨i,child⟩) (bound : child.binding.queryable = (cfg.child i).bind ctx.x child.binding.cell)
      (access : (below i).Access ctx.x child.binding bound child.IsLive child.state (ctx.routedFrame k) path) : ReportPlan ctx below (k::path)

/-- The child port receives exactly the frame supplied by the outer
    registry. After the read, reassemble the same whole tree in the
    actual return world. -/
def RecursiveBranch.Context.ReportPlan.port {o : PackedOdometer} {cfg : RecursiveBranch o I Q A H R}
    {ctx : cfg.Context} {below : ∀ i, RecursiveReports o (cfg.child i)} {path : List Nat}
    (plan : ctx.ReportPlan below path) : RecursiveReportPort o (cfg.reportStored below ctx.state path) (ctx.atWorld ctx.state) := by
  cases plan with
  | here live frame =>
    refine ⟨(cfg.radius,ctx.state.1.budget.2),rfl,ctx.owner.queryable,?_⟩
    intro distance w entry
    have call := o.ffiFilterReport_apply cfg.radius ctx.x.val ctx.x.property cfg.charge ctx.owner.cell distance w
    rw [← ctx.bound] at call
    cases checked : o.filterReportDistance cfg.radius distance with
    | error e =>
      exact ⟨w,by simpa only [ReportDescriptor.reply,checked,Bind.bind,Except.bind,Except.map,Except.mapError] using call,
        entry,fun _ => rfl⟩
    | ok d =>
      obtain ⟨u,read,here⟩ := ctx.owner.mutex.snapshot (fun s => s.budget.2) ctx.state.1 w (entry.1 live)
      refine ⟨u,?_,⟨fun _ => here,frame _ entry.2 read⟩,?_⟩
      · rw [call,checked,read]
        simp only [ReportDescriptor.reply,checked,Bind.bind,Except.bind]
      · intro impossible
        cases impossible
  | down k path i child hit bound access =>
    let childPort := (below i).port access
    refine ⟨childPort.descriptor,?_,childPort.handle,?_⟩
    · simpa only [RecursiveBranch.reportStored,hit,Option.bind_some] using childPort.located
    · intro distance w entry
      have split := (ctx.state.2.ownedAt_route (fun j => (cfg.child j).belowAt) k i child hit w).mp entry.2.1
      obtain ⟨u,read,⟨childAt,childBelow,root,others,ambient⟩,unchanged⟩ :=
        childPort.report distance w ⟨split.1,split.2.1,entry.1,split.2.2,entry.2.2⟩
      refine ⟨u,read,⟨root,?_,ambient⟩,unchanged⟩
      exact (ctx.state.2.ownedAt_route (fun j => (cfg.child j).belowAt) k i child hit u).mpr ⟨childAt,childBelow,others⟩

/-- Add covered root and descendant reports to a recursively configured
    branch. The report proof closes under exactly the same nesting rule
    as the native execution proof. -/
def RecursiveBranch.reports {o : PackedOdometer} (cfg : RecursiveBranch o I Q A H R) [DecidableEq H]
    (below : ∀ i, RecursiveReports o (cfg.child i)) : RecursiveReports o cfg.node where
  stored := cfg.reportStored below
  replay := cfg.reportReplay below
  consistent := cfg.ReportConsistent below
  agree := cfg.report_agree below
  initial := ⟨⟨rfl,rfl,rfl,rfl⟩,[],rfl,.nil⟩
  preserves := by
    intro x b bound live s q frame call h t a u prior post
    exact RecursiveBranch.Context.Plan.report_consistent below call prior post
  Access x b bound live s frame path := (⟨x,b,bound,s,frame,live⟩ : cfg.Context).ReportPlan below path
  port := by
    intro x b bound live s frame path plan
    exact RecursiveBranch.Context.ReportPlan.port plan

/-- Every admissible report path agrees with replay at any nonzero-weight
    global prefix, not just a separately observed local transcript. -/
theorem RecursiveRegistryRuntime.prefix_reports {o : PackedOdometer}
    {node : RecursiveNode (ValidInput o.input.domain) Q A H} (run : RecursiveRegistryRuntime node)
    (reports : RecursiveReports o node) (fallback : A) (x : ValidInput o.input.domain) (h stored : History Q A)
    (s : node.Slot × node.Below) (nz : (run.execution.protocol fallback).prefixState x h (stored,s) ≠ 0) :
    reports.stored s = reports.replay h := by
  apply reports.agree
  apply (run.execution.prefix_induction fallback x reports.consistent reports.initial ?_ h stored s nz).2.2
  intro hist prior q entry out a ok nonzero
  let plan := run.call x hist prior q entry
  obtain ⟨u,post⟩ := (node.observe plan).support out a nonzero
  exact reports.preserves plan ok post

/-- A covered report taken through the actual native handle agrees with
    the replayed descriptor for the selected path and preserves the tree.
    The only read frame needed is the one at the final addressed cell. -/
theorem RecursiveRegistryRuntime.descendantReport_after_prefix {o : PackedOdometer}
    {node : RecursiveNode (ValidInput o.input.domain) Q A H} (run : RecursiveRegistryRuntime node)
    (reports : RecursiveReports o node) (fallback : A) (x : ValidInput o.input.domain) (h stored : History Q A)
    (s : node.Slot × node.Below) (nz : (run.execution.protocol fallback).prefixState x h (stored,s) ≠ 0)
    (path : List Nat) (access : reports.Access x (run.root x) (run.bound x) True s (fun _ => True) path)
    (distance : Value) (raw : o.input.kind.distance.denote) (hd : distance.readDistance o.input.kind = .ok raw)
    (covered : o.input.covers (cast o.input.kind.distance_eq.symm raw) (reports.port access).descriptor.1 = true)
    (w : Void IO.RealWorld) (entry : (run.root x).mutex.atState s.1 w ∧ node.belowAt s.2 w) :
    let port := reports.port access
    reports.replay h path = some port.descriptor ∧ ∃ u,
      ffiOdometerPrivacyLoss (.queryable port.handle) distance w = EIO.ofExcept
        (((reportBudgetLedger port.descriptor.2 (· (cast o.input.kind.distance_eq.symm raw))).map
          Value.realizedLoss).mapError Error.code) u ∧ (run.root x).mutex.atState s.1 u ∧ node.belowAt s.2 u := by
  let port := reports.port access
  have agree := congrFun (run.prefix_reports reports fallback x h stored s nz) path
  obtain ⟨u,report,root,descendants,_⟩ := port.snapshot distance raw hd covered w ⟨fun _ => entry.1,entry.2,trivial⟩
  exact ⟨agree.symm.trans port.located,u,report,root trivial,descendants⟩

/-- Choose a covered report from the public prefix. An unavailable path
    or uncovered request yields no annotation; it does not schedule an
    extra or invalid native call. -/
def RecursiveReports.annotation {o : PackedOdometer} {node : RecursiveNode (ValidInput o.input.domain) Q A H}
    (reports : RecursiveReports o node) (request : History Q A → List Nat × Metric.Distance o.input.kind.M)
    (h : History Q A) : Option (Except Error RealizedPrivacyLoss) :=
  let (path,distance) := request h
  (reports.replay h path).bind fun desc =>
    if o.input.covers distance desc.1 then some (reportBudgetLedger desc.2 (· distance)) else none

/-- The analyst may adapt to covered descendant report annotations at
    serial call boundaries. This is a deterministic enhancement of the
    verified view, not unrestricted scheduling of report operations. -/
theorem RecursiveRegistryRuntime.descendantReportView_private {o : PackedOdometer}
    {node : RecursiveNode (ValidInput o.input.domain) Q A H} (run : RecursiveRegistryRuntime node)
    (reports : RecursiveReports o node) (fallback : A) (x y : ValidInput o.input.domain)
    (g : PrivacyGuarantee) (bound : node.spec.TranscriptPrivate x y g)
    (request : History Q A → List Nat × Metric.Distance o.input.kind.M)
    (analyst : Analyst Q (A × Option (Except Error RealizedPrivacyLoss))) (n : Nat) :
    let annotate := annotateRosterHistory (reports.annotation request)
    let drive := fun h => analyst (annotate h)
    g.Holds (((run.execution.protocol fallback).view x drive n).push annotate)
      (((run.execution.protocol fallback).view y drive n).push annotate) := by
  dsimp only
  apply g.push_sound _ _ _
  · exact run.transcriptPrivate fallback x y g bound _ _
  · exact (run.execution.protocol fallback).view_probability x _ _
  · exact (run.execution.protocol fallback).view_probability y _ _

end OpenDP.Dynamic
