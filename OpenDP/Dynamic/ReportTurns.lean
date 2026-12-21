module

public import OpenDP.Dynamic.DescendantReports
public import OpenDP.Protocols.PublicTurns
public import OpenDP.ConcurrentDP
public import OpenDP.ConcurrentAccounting

@[expose] public section

namespace OpenDP.Dynamic

set_option warningAsError true

local instance reportTurnsDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance reportTurnsMetric (k : SpaceKey) : Metric k.M := k.metricInst

abbrev ReportRequest (o : PackedOdometer) := List Nat × Metric.Distance o.input.kind.M
abbrev ReportReply := Option (Except Error RealizedPrivacyLoss)

/-- The public reply uses only the replay of prior stateful calls and
    the requested path and distance. `none` asks no native operation. -/
def RecursiveReports.turnReply {o : PackedOdometer}
    {node : RecursiveNode (ValidInput o.input.domain) Q A H} (reports : RecursiveReports o node)
    (h : History Q A) (request : ReportRequest o) : ReportReply :=
  reports.annotation (fun _ => request) h

/-- Allow report-only turns at covered serial boundaries, including at
    initialization and between identical reads. No private step or
    entropy session is taken for a report, and each turn is logged. -/
noncomputable def RecursiveRegistryRuntime.reportTurns {o : PackedOdometer}
    {node : RecursiveNode (ValidInput o.input.domain) Q A H} (run : RecursiveRegistryRuntime node)
    (reports : RecursiveReports o node) (fallback : A) :=
  (run.execution.protocol fallback).withPublicTurns reports.turnReply

/-- One covered turn in the mixed transcript is witnessed by the actual
    native snapshot in its return world. Earlier report turns need not
    be replayed as native submissions to recover the addressed ledger.
    The access plan and read frame are still required at this boundary. -/
theorem RecursiveRegistryRuntime.reportTurn_after_prefix {o : PackedOdometer}
    {node : RecursiveNode (ValidInput o.input.domain) Q A H} (run : RecursiveRegistryRuntime node)
    (reports : RecursiveReports o node) (fallback : A) (x : ValidInput o.input.domain)
    (log : History (Q ⊕ ReportRequest o) (A ⊕ ReportReply)) (seen stored : History Q A)
    (s : node.Slot × node.Below) (nz : (run.reportTurns reports fallback).prefixState x log (seen,stored,s) ≠ 0)
    (path : List Nat) (access : reports.Access x (run.root x) (run.bound x) True s (fun _ => True) path)
    (distance : Value) (raw : o.input.kind.distance.denote) (hd : distance.readDistance o.input.kind = .ok raw)
    (covered : o.input.covers (cast o.input.kind.distance_eq.symm raw) (reports.port access).descriptor.1 = true)
    (w : Void IO.RealWorld) (entry : (run.root x).mutex.atState s.1 w ∧ node.belowAt s.2 w) :
    let request : ReportRequest o := (path,cast o.input.kind.distance_eq.symm raw)
    let port := reports.port access
    ∃ reply u, reports.turnReply seen request = some reply ∧
      (run.reportTurns reports fallback).step x (seen,stored,s) (.inr request) =
        Law.dirac ((seen,stored,s),.inr (some reply)) ∧
      ffiOdometerPrivacyLoss (.queryable port.handle) distance w =
        EIO.ofExcept ((reply.map Value.realizedLoss).mapError Error.code) u ∧
      (run.root x).mutex.atState s.1 u ∧ node.belowAt s.2 u := by
  obtain ⟨_,base⟩ := (run.execution.protocol fallback).withPublicTurns_prefix reports.turnReply x log seen (stored,s) nz
  obtain ⟨located,u,call,tree⟩ := run.descendantReport_after_prefix reports fallback x seen stored s base
    path access distance raw hd covered w entry
  let reply := reportBudgetLedger (reports.port access).descriptor.2 (· (cast o.input.kind.distance_eq.symm raw))
  have replyEq : reports.turnReply seen (path,cast o.input.kind.distance_eq.symm raw) = some reply := by
    simp only [RecursiveReports.turnReply,RecursiveReports.annotation,located,Option.bind_some,covered,ite_true,reply]
  refine ⟨reply,u,replyEq,?_,call,tree⟩
  change Law.dirac ((seen,stored,s),Sum.inr (reports.turnReply seen (path,cast o.input.kind.distance_eq.symm raw))) = _
  rw [replyEq]

/-- Mixed finite adaptive schedules have the same view as adding the
    same public report turns to the verified protocol. -/
theorem RecursiveRegistryRuntime.reportTurns_view_eq {o : PackedOdometer}
    {node : RecursiveNode (ValidInput o.input.domain) Q A H} (run : RecursiveRegistryRuntime node)
    (reports : RecursiveReports o node) (fallback : A) (x : ValidInput o.input.domain)
    (analyst : Analyst (Q ⊕ ReportRequest o) (A ⊕ ReportReply)) (n : Nat) :
    (run.reportTurns reports fallback).view x analyst n = (node.spec.withPublicTurns reports.turnReply).view x analyst n := by
  rw [RecursiveRegistryRuntime.reportTurns,Protocol.withPublicTurns_view,Protocol.withPublicTurns_view,run.view_eq]

/-- Covered public report turns preserve ordinary transcript privacy. -/
theorem RecursiveRegistryRuntime.reportTurns_private {o : PackedOdometer}
    {node : RecursiveNode (ValidInput o.input.domain) Q A H} (run : RecursiveRegistryRuntime node)
    (reports : RecursiveReports o node) (fallback : A) (x y : ValidInput o.input.domain)
    (g : PrivacyGuarantee) (h : node.spec.TranscriptPrivate x y g) :
    (run.reportTurns reports fallback).TranscriptPrivate x y g :=
  (run.execution.protocol fallback).withPublicTurns_private _ x y g (run.transcriptPrivate fallback x y g h)

/-- The same common good protocol works for all mixed schedules. -/
theorem RecursiveRegistryRuntime.reportTurns_strongMixture {o : PackedOdometer}
    {node : RecursiveNode (ValidInput o.input.domain) Q A H} (run : RecursiveRegistryRuntime node)
    (reports : RecursiveReports o node) (fallback : A) (x y : ValidInput o.input.domain)
    (h : node.spec.StrongMixture x y delta core)
    {mixedCore : Law (History (Q ⊕ ReportRequest o) (A ⊕ ReportReply)) →
      Law (History (Q ⊕ ReportRequest o) (A ⊕ ReportReply)) → Prop}
    (closed : ∀ a b (f : History Q A → History (Q ⊕ ReportRequest o) (A ⊕ ReportReply)),
      a.IsProbability → b.IsProbability → core a b → mixedCore (a.push f) (b.push f)) :
    (run.reportTurns reports fallback).StrongMixture x y delta mixedCore :=
  (run.execution.protocol fallback).withPublicTurns_strongMixture _ x y (run.strongMixture fallback x y h) closed

/-- Report-only turns retain both directional approximate-DP witnesses. -/
theorem RecursiveRegistryRuntime.reportTurns_strongApproxDP {o : PackedOdometer}
    {node : RecursiveNode (ValidInput o.input.domain) Q A H} (run : RecursiveRegistryRuntime node)
    (reports : RecursiveReports o node) (fallback : A) (x y : ValidInput o.input.domain)
    (b : Rat × Rat) (h : node.spec.StrongApproxDP x y b) : (run.reportTurns reports fallback).StrongApproxDP x y b :=
  ⟨run.reportTurns_strongMixture reports fallback x y h.1 (fun p q f _ _ h => PureRatioBound.push _ p q h f),
   run.reportTurns_strongMixture reports fallback y x h.2 (fun p q f _ _ h => PureRatioBound.push _ p q h f)⟩

/-- Report-only turns retain both common all-order zCDP witnesses. -/
theorem RecursiveRegistryRuntime.reportTurns_strongApproxZCDP {o : PackedOdometer}
    {node : RecursiveNode (ValidInput o.input.domain) Q A H} (run : RecursiveRegistryRuntime node)
    (reports : RecursiveReports o node) (fallback : A) (x y : ValidInput o.input.domain)
    (b : Rat × Rat) (h : node.spec.StrongApproxZCDP x y b) : (run.reportTurns reports fallback).StrongApproxZCDP x y b :=
  ⟨run.reportTurns_strongMixture reports fallback x y h.1 (fun p q f hp hq h => ZCDP.push _ p q hp hq f h),
   run.reportTurns_strongMixture reports fallback y x h.2 (fun p q f hp hq h => ZCDP.push _ p q hp hq f h)⟩

/-- Report-only turns retain the shared witness at the advertised orders. -/
theorem RecursiveRegistryRuntime.reportTurns_strongRenyiTable {o : PackedOdometer}
    {node : RecursiveNode (ValidInput o.input.domain) Q A H} (run : RecursiveRegistryRuntime node)
    (reports : RecursiveReports o node) (fallback : A) (x y : ValidInput o.input.domain)
    {orders : Array Numerics.Binary64} (t : RenyiTable orders) (h : node.spec.StrongRenyiTable x y t) :
    (run.reportTurns reports fallback).StrongRenyiTable x y t := by
  apply run.reportTurns_strongMixture reports fallback x y h
  intro p q f hp hq h
  apply IndexedRenyiBound.push _ _ _ _ p q hp hq h f
  intro j
  exact_mod_cast j.property.2

/-- A raw argument is replayed only for a path in the report catalogue.
    `none` means no operation on a handle, not an ABI error. -/
def RecursiveReports.rawTurnReply {o : PackedOdometer}
    {node : RecursiveNode (ValidInput o.input.domain) Q A H} (reports : RecursiveReports o node)
    (h : History Q A) (request : List Nat × Value) : ReportReply :=
  (reports.replay h request.1).map fun desc => ReportDescriptor.reply (o := o) desc request.2

/-- Raw reports are public turns, including malformed and out-of-radius
    arguments on represented paths. They can precede any submission. -/
noncomputable def RecursiveRegistryRuntime.rawReportTurns {o : PackedOdometer}
    {node : RecursiveNode (ValidInput o.input.domain) Q A H} (run : RecursiveRegistryRuntime node)
    (reports : RecursiveReports o node) (fallback : A) :=
  (run.execution.protocol fallback).withPublicTurns reports.rawTurnReply

/-- At a represented boundary a raw report agrees with the actual selected
    native handle. An argument error leaves even the full world unchanged;
    a successful argument check preserves the logical tree and frame. -/
theorem RecursiveRegistryRuntime.rawReportTurn_after_prefix {o : PackedOdometer}
    {node : RecursiveNode (ValidInput o.input.domain) Q A H} (run : RecursiveRegistryRuntime node)
    (reports : RecursiveReports o node) (fallback : A) (x : ValidInput o.input.domain)
    (log : History (Q ⊕ (List Nat × Value)) (A ⊕ ReportReply)) (seen stored : History Q A)
    (s : node.Slot × node.Below) (nz : (run.rawReportTurns reports fallback).prefixState x log (seen,stored,s) ≠ 0)
    (path : List Nat) (access : reports.Access x (run.root x) (run.bound x) True s (fun _ => True) path)
    (distance : Value) (w : Void IO.RealWorld) (entry : (run.root x).mutex.atState s.1 w ∧ node.belowAt s.2 w) :
    let port := reports.port access
    let reply := ReportDescriptor.reply (o := o) port.descriptor distance
    reports.rawTurnReply (publicTurnCalls log) (path,distance) = some reply ∧
    ∃ u, ffiOdometerPrivacyLoss (.queryable port.handle) distance w =
      EIO.ofExcept ((reply.map Value.realizedLoss).mapError Error.code) u ∧
      ((run.root x).mutex.atState s.1 u ∧ node.belowAt s.2 u) ∧
      ((o.filterReportDistance port.descriptor.1 distance).isOk = false → u = w) := by
  obtain ⟨eq,base⟩ := (run.execution.protocol fallback).withPublicTurns_prefix reports.rawTurnReply x log seen (stored,s) nz
  let port := reports.port access
  have agree := congrFun (run.prefix_reports reports fallback x seen stored s base) path
  have located := agree.symm.trans port.located
  obtain ⟨u,call,⟨root,below,_⟩,unchanged⟩ := port.report distance w ⟨fun _ => entry.1,entry.2,trivial⟩
  refine ⟨?_,u,call,⟨root trivial,below⟩,unchanged⟩
  simp only [← eq,RecursiveReports.rawTurnReply,located,Option.map_some,port]

/-- Finite adaptive schedules of raw public reports preserve the proven
    transcript bound; this does not assert arbitrary native scheduling. -/
theorem RecursiveRegistryRuntime.rawReportTurns_private {o : PackedOdometer}
    {node : RecursiveNode (ValidInput o.input.domain) Q A H} (run : RecursiveRegistryRuntime node)
    (reports : RecursiveReports o node) (fallback : A) (x y : ValidInput o.input.domain)
    (g : PrivacyGuarantee) (h : node.spec.TranscriptPrivate x y g) :
    (run.rawReportTurns reports fallback).TranscriptPrivate x y g :=
  (run.execution.protocol fallback).withPublicTurns_private _ x y g (run.transcriptPrivate fallback x y g h)

/-- Adding raw reports does not choose a new good protocol for each
    schedule or report argument. The same witness is publicly extended. -/
theorem RecursiveRegistryRuntime.rawReportTurns_strongMixture {o : PackedOdometer}
    {node : RecursiveNode (ValidInput o.input.domain) Q A H} (run : RecursiveRegistryRuntime node)
    (reports : RecursiveReports o node) (fallback : A) (x y : ValidInput o.input.domain)
    (h : node.spec.StrongMixture x y delta core)
    {mixedCore : Law (History (Q ⊕ (List Nat × Value)) (A ⊕ ReportReply)) →
      Law (History (Q ⊕ (List Nat × Value)) (A ⊕ ReportReply)) → Prop}
    (closed : ∀ a b (f : History Q A → History (Q ⊕ (List Nat × Value)) (A ⊕ ReportReply)),
      a.IsProbability → b.IsProbability → core a b → mixedCore (a.push f) (b.push f)) :
    (run.rawReportTurns reports fallback).StrongMixture x y delta mixedCore :=
  (run.execution.protocol fallback).withPublicTurns_strongMixture _ x y (run.strongMixture fallback x y h) closed

end OpenDP.Dynamic
