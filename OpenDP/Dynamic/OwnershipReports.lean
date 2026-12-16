module

public import OpenDP.Dynamic.OwnershipTranscript
public import OpenDP.Dynamic.ReportTurns

@[expose] public section

namespace OpenDP.Dynamic

set_option warningAsError true

local instance ownershipReportsDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance ownershipReportsMetric (k : SpaceKey) : Metric k.M := k.metricInst

/-- Ownership events leave the catalogued report replay consistent.
    This is proved for recursive compositions; it is not true by fiat
    of arbitrary user-supplied `RecursiveReports` structures. -/
def RecursiveOwnership.ReportStable {o : PackedOdometer}
    {node : RecursiveNode (ValidInput o.input.domain) Q A H} (owner : RecursiveOwnership node)
    (reports : RecursiveReports o node) : Prop :=
  ∀ {refs s path action ambient} (plan : owner.Plan refs s path action ambient) (slot : node.Slot) (h : History Q A),
    reports.consistent h (slot,s) → reports.consistent h (slot,(owner.step plan).next)

theorem RecursiveOwnership.leaf_reportStable {o : PackedOdometer}
    {node : RecursiveNode (ValidInput o.input.domain) Q A H} (reports : RecursiveReports o node) :
    (RecursiveOwnership.leaf node).ReportStable reports := by
  intro refs s path action ambient plan
  exact plan.elim

/-- A token update is not an admission and does not extend any local
    report history, including the history of the addressed branch. -/
theorem RecursiveBranch.ownership_reportStable {o : PackedOdometer} (cfg : RecursiveBranch o I Q A H R) [DecidableEq H]
    (owners : ∀ i, RecursiveOwnership (cfg.child i)) (reports : ∀ i, RecursiveReports o (cfg.child i))
    (stable : ∀ i, (owners i).ReportStable (reports i)) :
    (cfg.ownership owners).ReportStable (cfg.reports reports) := by
  intro refs s path action ambient plan slot h prior
  change cfg.OwnershipPlan owners refs s action ambient path at plan
  cases plan with
  | child k i e hit event named count entry root descendants others =>
    exact RecursiveBranch.ReportConsistent.set_child (s := (slot,s)) hit {e with tokens := action.remaining event.aliases}
      (fun _ same => same) prior
  | down k j tail i e hit plan =>
    let localStep := (owners i).step plan
    exact RecursiveBranch.ReportConsistent.set_child (s := (slot,s)) hit {e with state := (e.state.1,localStep.next)}
      (fun hist here => stable i plan e.state.1 hist here) prior

namespace RecursiveOwnershipRuntime

variable {o : PackedOdometer} {node : RecursiveNode (ValidInput o.input.domain) Q A H}
  {owner : RecursiveOwnership node} {refs : NativeReferences H} {route : OwnershipHistory Q A → Q → Q}
  (run : RecursiveOwnershipRuntime owner refs route)

/-- A catalogue-specific public decoder for allocation receipts. Its
    proof concerns only individual checked query returns. Ownership and
    report steps require no extra admission decoder. -/
structure AdmissionReplay where
  initial : ClientCounts
  advance : OwnershipHistory Q A → ClientCounts → Q → A → ClientCounts
  seed : ∀ path, (owner.handles node.empty path).map Prod.snd = initial path
  checked : ∀ x h s q (entry : run.ready x h s) t a u,
    (∀ path, (owner.handles s.2 path).map Prod.snd = ownershipReplay initial advance h path) →
    node.Returned (run.query x h s q entry) t a u →
    ∀ path, (owner.handles t.2 path).map Prod.snd = advance h (ownershipReplay initial advance h) q a path

/-- The requested root is pinned. Any other path must have a live
    token according to the public replay. No address is returned. -/
def AdmissionReplay.addressable (decoder : run.AdmissionReplay) (h : OwnershipHistory Q A) (path : List Nat) : Prop :=
  path = [] ∨ (ownershipReplay decoder.initial decoder.advance h path).getD 0 ≠ 0

instance (decoder : run.AdmissionReplay) (h : OwnershipHistory Q A) (path : List Nat) :
    Decidable (AdmissionReplay.addressable run decoder h path) := by
  unfold AdmissionReplay.addressable
  infer_instance

/-- Reconstruct the admission ledger from the effective stateful calls,
    not from public retain/release replies or the original stale route. -/
theorem prefix_report_consistent (reports : RecursiveReports o node) (stable : owner.ReportStable reports)
    (fallback : A) (x : ValidInput o.input.domain) (h stored recorded : OwnershipHistory Q A)
    (s : node.Slot × node.Below)
    (weight : (run.execution.protocol (.inl fallback)).prefixState x h (stored,recorded,s) ≠ 0) :
    reports.consistent (ownershipCalls route h) s := by
  apply (run.prefix_induction fallback x (fun h s => reports.consistent (ownershipCalls route h) s) reports.initial ?_ ?_
    h stored recorded s weight).2.2
  · intro hist prior q ready out a u consistent returned
    exact reports.preserves (run.query x hist prior q ready) consistent returned
  · intro hist prior request ready consistent
    change reports.consistent (ownershipCalls route hist) (run.ownership x hist prior request ready).next
    generalize eq : run.ownership x hist prior request ready = turn
    cases turn with
    | clientDenied => exact consistent
    | physical plan => exact stable plan prior.1 _ consistent

/-- The public report reply uses the covered ledger, gated by the same
    client liveness rule as the native report plan. A vacant path is
    refused without a report call. -/
def ownedReportReply (decoder : run.AdmissionReplay) (reports : RecursiveReports o node)
    (h : OwnershipHistory Q A) (request : ReportRequest o) : ReportReply :=
  if AdmissionReplay.addressable run decoder h request.1 then reports.turnReply (ownershipCalls route h) request else none

abbrev OwnedReportQuery (o : PackedOdometer) (Q : Type) := OwnershipQuery Q ⊕ ReportRequest o
abbrev OwnedReportAnswer (A : Type) := OwnershipAnswer A ⊕ ReportReply

/-- The same adaptive transcript can contain ownership turns, checked
    stateful requests, and covered standalone reports. -/
noncomputable def reportTurns (decoder : run.AdmissionReplay) (reports : RecursiveReports o node) (fallback : A) :=
  (run.execution.protocol (.inl fallback)).withPublicTurns (run.ownedReportReply decoder reports)

/-- Equality to the verified mixed view, not just a bound on each
    individual reply. -/
theorem reportTurns_view_eq (decoder : run.AdmissionReplay) (reports : RecursiveReports o node) (fallback : A)
    (x : ValidInput o.input.domain) (analyst : Analyst (OwnedReportQuery o Q) (OwnedReportAnswer A)) (n : Nat) :
    (run.reportTurns decoder reports fallback).view x analyst n =
      ((ownershipClient node.spec route).withPublicTurns (run.ownedReportReply decoder reports)).view x analyst n := by
  rw [reportTurns,Protocol.withPublicTurns_view,Protocol.withPublicTurns_view,run.view_eq]

/-- An ownership turn in the combined log uses the same concrete ABI
    event and return world even if the analyst first asked for reports.
    The supported successor retains the reported call boundary and
    updates only the underlying ownership state. -/
theorem ownership_after_report_prefix (decoder : run.AdmissionReplay) (reports : RecursiveReports o node)
    (fallback : A) (x : ValidInput o.input.domain)
    (log : History (OwnedReportQuery o Q) (OwnedReportAnswer A)) (h stored recorded : OwnershipHistory Q A)
    (s : node.Slot × node.Below)
    (weight : (run.reportTurns decoder reports fallback).prefixState x log (h,stored,recorded,s) ≠ 0)
    (request : OwnershipRequest) {name : H} {n : Nat} (selected : owner.handles s.2 request.1 = some (name,n+1)) :
    ∃ (entry : run.ready x h s) (event : ReferenceEvent refs request.2),
      let log' : OwnershipHistory Q A := (.inr request,.inr ())::h
      let next := (run.ownership x h s request entry).next
      event.name = name ∧ event.aliases = n ∧
      (run.reportTurns decoder reports fallback).step x (h,stored,recorded,s) (.inl (.inr request)) =
        Law.dirac ((log',log',log',next),.inl (.inr ())) ∧
      (run.root x).mutex.atState s.1 event.after ∧ node.belowAt next.2 event.after ∧
      refs.references name (request.2.remaining n) event.after := by
  obtain ⟨_,base⟩ := (run.execution.protocol (.inl fallback)).withPublicTurns_prefix
    (run.ownedReportReply decoder reports) x log h (stored,recorded,s) weight
  obtain ⟨entry,event,named,count,root,descendants,owned⟩ :=
    run.ownership_after_prefix fallback x h stored recorded s base request selected
  have pref := run.execution.prefix_induction (.inl fallback) x (fun _ _ => True) trivial
    (fun _ _ _ _ _ _ _ _ => trivial) h stored (recorded,s) base
  obtain ⟨saved,⟨same,_⟩,_⟩ := pref
  change recorded = h at same
  subst stored recorded
  refine ⟨entry,event,named,count,?_,root,descendants,owned⟩
  change ((run.execution.protocol (.inl fallback)).step x (h,h,s) (.inr request)).push _ = _
  rw [run.ownership_step fallback x h s request entry]
  erw [Law.dirac_push]
  rfl

/-- Connect a covered report in the combined transcript to the actual
    framed snapshot. The public roster agrees with the masked raw tree
    at this positive-weight prefix; the handle's queryability is still
    supplied by the checked access plan for its final target. -/
theorem report_after_prefix (decoder : run.AdmissionReplay) (reports : RecursiveReports o node)
    (stable : owner.ReportStable reports) (fallback : A) (x : ValidInput o.input.domain)
    (log : History (OwnedReportQuery o Q) (OwnedReportAnswer A)) (h stored recorded : OwnershipHistory Q A)
    (s : node.Slot × node.Below)
    (weight : (run.reportTurns decoder reports fallback).prefixState x log (h,stored,recorded,s) ≠ 0)
    (path : List Nat) (live : path = [] ∨ ((owner.handles s.2 path).map Prod.snd).getD 0 ≠ 0)
    (ambient : Void IO.RealWorld → Prop)
    (access : reports.Access x (run.root x) (run.bound x) True s ambient path)
    (distance : Value) (raw : o.input.kind.distance.denote) (hd : distance.readDistance o.input.kind = .ok raw)
    (covered : o.input.covers (cast o.input.kind.distance_eq.symm raw) (reports.port access).descriptor.1 = true)
    (w : Void IO.RealWorld) (entry : (run.root x).mutex.atState s.1 w ∧ node.belowAt s.2 w ∧ ambient w) :
    let request : ReportRequest o := (path,cast o.input.kind.distance_eq.symm raw)
    let port := reports.port access
    ∃ reply u, run.ownedReportReply decoder reports h request = some reply ∧
      (run.reportTurns decoder reports fallback).step x (h,stored,recorded,s) (.inr request) =
        Law.dirac ((h,stored,recorded,s),.inr (some reply)) ∧
      ffiOdometerPrivacyLoss (.queryable port.handle) distance w =
        EIO.ofExcept ((reply.map Value.realizedLoss).mapError Error.code) u ∧
      (run.root x).mutex.atState s.1 u ∧ node.belowAt s.2 u ∧ ambient u := by
  obtain ⟨_,base⟩ := (run.execution.protocol (.inl fallback)).withPublicTurns_prefix
    (run.ownedReportReply decoder reports) x log h (stored,recorded,s) weight
  have consistent := run.prefix_report_consistent reports stable fallback x h stored recorded s base
  have located : reports.replay (ownershipCalls route h) path = some (reports.port access).descriptor :=
    (congrFun (reports.agree consistent) path).symm.trans (reports.port access).located
  have count := run.prefix_counts fallback x decoder.initial decoder.advance decoder.seed (decoder.checked x)
    h stored recorded s base path
  have allowed : AdmissionReplay.addressable run decoder h path := by
    unfold AdmissionReplay.addressable
    rw [← count]
    exact live
  obtain ⟨u,call,root,descendants,around⟩ := (reports.port access).snapshot distance raw hd covered w
    ⟨fun _ => entry.1,entry.2.1,entry.2.2⟩
  let reply := reportBudgetLedger (reports.port access).descriptor.2 (· (cast o.input.kind.distance_eq.symm raw))
  have replyEq : run.ownedReportReply decoder reports h (path,cast o.input.kind.distance_eq.symm raw) = some reply := by
    simp only [ownedReportReply,allowed,ite_true,RecursiveReports.turnReply,RecursiveReports.annotation,
      located,Option.bind_some,covered,reply]
  refine ⟨reply,u,replyEq,?_,call,root trivial,descendants,around⟩
  change Law.dirac ((h,stored,recorded,s),Sum.inr (run.ownedReportReply decoder reports h (path,cast o.input.kind.distance_eq.symm raw))) = _
  rw [replyEq]

/-- A vacant descendant receives a public refusal, with no snapshot
    and no changes to either the stateful history or the masked tree. -/
theorem report_denied_after_prefix (decoder : run.AdmissionReplay) (reports : RecursiveReports o node)
    (fallback : A) (x : ValidInput o.input.domain)
    (log : History (OwnedReportQuery o Q) (OwnedReportAnswer A)) (h stored recorded : OwnershipHistory Q A)
    (s : node.Slot × node.Below)
    (weight : (run.reportTurns decoder reports fallback).prefixState x log (h,stored,recorded,s) ≠ 0)
    (request : ReportRequest o) (descendant : request.1 ≠ [])
    (dead : ((owner.handles s.2 request.1).map Prod.snd).getD 0 = 0) :
    (run.reportTurns decoder reports fallback).step x (h,stored,recorded,s) (.inr request) =
      Law.dirac ((h,stored,recorded,s),.inr none) := by
  obtain ⟨_,base⟩ := (run.execution.protocol (.inl fallback)).withPublicTurns_prefix
    (run.ownedReportReply decoder reports) x log h (stored,recorded,s) weight
  have count := run.prefix_counts fallback x decoder.initial decoder.advance decoder.seed (decoder.checked x)
    h stored recorded s base request.1
  have denied : ¬ AdmissionReplay.addressable run decoder h request.1 := by
    unfold AdmissionReplay.addressable
    rw [← count]
    exact fun alt => alt.elim descendant (fun live => live dead)
  change Law.dirac ((h,stored,recorded,s),Sum.inr (run.ownedReportReply decoder reports h request)) = _
  simp only [ownedReportReply,denied,ite_false]

/-- Ordinary privacy of the complete mixed view. Reports add only
    deterministic public postprocessing, including report-only turns. -/
theorem reportTurns_private (decoder : run.AdmissionReplay) (reports : RecursiveReports o node) (fallback : A)
    (x y : ValidInput o.input.domain) (g : PrivacyGuarantee) (h : node.spec.TranscriptPrivate x y g) :
    (run.reportTurns decoder reports fallback).TranscriptPrivate x y g :=
  (run.execution.protocol (.inl fallback)).withPublicTurns_private _ x y g (run.transcriptPrivate fallback x y g h)

/-- Transport the same good protocol through lifecycle and report turns.
    The closure conditions allow all three public changes of view. -/
theorem reportTurns_strongMixture (decoder : run.AdmissionReplay) (reports : RecursiveReports o node) (fallback : A)
    (x y : ValidInput o.input.domain) (h : node.spec.StrongMixture x y delta core)
    {mixedCore : Law (OwnershipHistory Q A) → Law (OwnershipHistory Q A) → Prop}
    {finalCore : Law (History (OwnedReportQuery o Q) (OwnedReportAnswer A)) →
      Law (History (OwnedReportQuery o Q) (OwnedReportAnswer A)) → Prop}
    (ownershipClosed : ∀ a b (f : History Q A → OwnershipHistory Q A), a.IsProbability → b.IsProbability →
      core a b → mixedCore (a.push f) (b.push f))
    (routeClosed : ∀ a b (f : OwnershipHistory Q A → OwnershipHistory Q A), a.IsProbability → b.IsProbability →
      mixedCore a b → mixedCore (a.push f) (b.push f))
    (reportClosed : ∀ a b (f : OwnershipHistory Q A → History (OwnedReportQuery o Q) (OwnedReportAnswer A)),
      a.IsProbability → b.IsProbability → mixedCore a b → finalCore (a.push f) (b.push f)) :
    (run.reportTurns decoder reports fallback).StrongMixture x y delta finalCore :=
  (run.execution.protocol (.inl fallback)).withPublicTurns_strongMixture _ x y
    (run.strongMixture fallback x y h ownershipClosed routeClosed) reportClosed

theorem reportTurns_strongApproxDP (decoder : run.AdmissionReplay) (reports : RecursiveReports o node) (fallback : A)
    (x y : ValidInput o.input.domain) (b : Rat × Rat) (h : node.spec.StrongApproxDP x y b) :
    (run.reportTurns decoder reports fallback).StrongApproxDP x y b := by
  have both := run.strongApproxDP fallback x y b h
  exact ⟨(run.execution.protocol (.inl fallback)).withPublicTurns_strongMixture _ x y both.1
          (fun p q f _ _ h => PureRatioBound.push _ p q h f),
    (run.execution.protocol (.inl fallback)).withPublicTurns_strongMixture _ y x both.2
          (fun p q f _ _ h => PureRatioBound.push _ p q h f)⟩

theorem reportTurns_strongApproxZCDP (decoder : run.AdmissionReplay) (reports : RecursiveReports o node) (fallback : A)
    (x y : ValidInput o.input.domain) (b : Rat × Rat) (h : node.spec.StrongApproxZCDP x y b) :
    (run.reportTurns decoder reports fallback).StrongApproxZCDP x y b := by
  have both := run.strongApproxZCDP fallback x y b h
  exact ⟨(run.execution.protocol (.inl fallback)).withPublicTurns_strongMixture _ x y both.1
          (fun p q f hp hq h => ZCDP.push _ p q hp hq f h),
    (run.execution.protocol (.inl fallback)).withPublicTurns_strongMixture _ y x both.2
          (fun p q f hp hq h => ZCDP.push _ p q hp hq f h)⟩

theorem reportTurns_strongRenyiTable (decoder : run.AdmissionReplay) (reports : RecursiveReports o node) (fallback : A)
    (x y : ValidInput o.input.domain) {orders : Array Numerics.Binary64} (t : RenyiTable orders)
    (h : node.spec.StrongRenyiTable x y t) : (run.reportTurns decoder reports fallback).StrongRenyiTable x y t := by
  apply (run.execution.protocol (.inl fallback)).withPublicTurns_strongMixture _ x y (run.strongRenyiTable fallback x y t h)
  intro p q f hp hq h
  apply IndexedRenyiBound.push _ _ _ _ p q hp hq h f
  intro j
  exact_mod_cast j.property.2

end RecursiveOwnershipRuntime

end OpenDP.Dynamic
