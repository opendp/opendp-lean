module

public import OpenDP.Dynamic.DescendantReports
public import OpenDP.ConcurrentDP
public import OpenDP.ConcurrentAccounting
public import OpenDP.Probability.Push

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- Add a deterministic annotation chosen from each public prefix. The
    original joint step is unchanged and the next request may use every
    annotated answer. This is an observational protocol, not a new
    native report scheduler. -/
noncomputable def Protocol.annotateReplies (p : Protocol X Q A) (report : History Q A → B) : Protocol X Q (A × B) where
  State := History Q A × p.State
  init x := (p.init x).push (fun s => ([],s))
  step x s q := (p.step x s.2 q).push fun (t,a) =>
    let h := (q,a)::s.1
    ((h,t),(a,report h))
  init_probability x := (p.init x).push_probability (p.init_probability x) _
  step_probability x s q := (p.step x s.2 q).push_probability (p.step_probability x s.2 q) _

/-- For every adaptive analyst, the annotated view is a deterministic
    pushforward of the original view. -/
theorem Protocol.annotateReplies_view (p : Protocol X Q A) (report : History Q A → B)
    (x : X) (analyst : Analyst Q (A × B)) (n : Nat) :
    let annotate := Dynamic.annotateRosterHistory report
    let drive := fun h => analyst (annotate h)
    (p.annotateReplies report).view x analyst n = (p.view x drive n).push annotate := by
  let annotate := Dynamic.annotateRosterHistory report
  let drive := fun h => analyst (annotate h)
  have run (h : History Q A) (s : p.State) :
      (p.annotateReplies report).run x analyst n (h,s) (annotate h) = (p.run x drive n s h).push annotate := by
    induction n generalizing h s with
    | zero => simp only [Protocol.run,Law.dirac_push]
    | succ n ih =>
      simp only [Protocol.run]
      cases pick : analyst (annotate h) with
      | none => simp only [drive,pick,Law.dirac_push]
      | some q =>
        simp only [drive,pick,Protocol.annotateReplies,Law.push_bind,Law.push_bind_right]
        congr 1
        funext z
        obtain ⟨t,a⟩ := z
        exact ih ((q,a)::h) t
  dsimp only
  rw [Protocol.view,Protocol.view,Law.push_bind_right]
  change ((p.init x).push (fun s => ([],s))).bind _ = _
  erw [Law.push_bind]
  congr 1
  funext s
  exact run [] s

/-- The witness is the same chosen good protocol with the same public
    annotations added, not an analyst-specific mixture witness. The
    target core may live on the larger transcript type. -/
theorem Protocol.annotateReplies_strongMixture (p : Protocol X Q A) (report : History Q A → B)
    (x y : X) (h : p.StrongMixture x y delta core)
    (closed : ∀ a b (f : History Q A → History Q (A × B)), a.IsProbability → b.IsProbability →
      core a b → annotatedCore (a.push f) (b.push f)) :
    (p.annotateReplies report).StrongMixture x y delta annotatedCore := by
  obtain ⟨hn,hp,good,hgood⟩ := h
  refine ⟨hn,hp,good.annotateReplies report,fun analyst n => ?_⟩
  rw [good.annotateReplies_view,good.annotateReplies_view,p.annotateReplies_view,p.annotateReplies_view]
  let annotate := Dynamic.annotateRosterHistory report
  let drive := fun h => analyst (annotate h)
  obtain ⟨hx,hy,hcore⟩ := hgood drive n
  exact ⟨Law.weighted_push_le _ _ _ _ hx,Law.weighted_push_le _ _ _ _ hy,
    closed _ _ annotate (good.view_probability false drive n) (good.view_probability true drive n) hcore⟩

end OpenDP

namespace OpenDP.Dynamic

local instance reportTranscriptDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance reportTranscriptMetric (k : SpaceKey) : Metric k.M := k.metricInst

/-- The proof-side protocol for covered descendant report annotations. -/
noncomputable def RecursiveRegistryRuntime.reportProtocol {o : PackedOdometer}
    {node : RecursiveNode (ValidInput o.input.domain) Q A H} (run : RecursiveRegistryRuntime node)
    (reports : RecursiveReports o node) (fallback : A)
    (request : History Q A → List Nat × Metric.Distance o.input.kind.M) :=
  (run.execution.protocol fallback).annotateReplies (reports.annotation request)

/-- Covered report annotations preserve a common good protocol, provided
    its core is closed under the public change of transcript type. -/
theorem RecursiveRegistryRuntime.reportProtocol_strongMixture {o : PackedOdometer}
    {node : RecursiveNode (ValidInput o.input.domain) Q A H} (run : RecursiveRegistryRuntime node)
    (reports : RecursiveReports o node) (fallback : A) (x y : ValidInput o.input.domain)
    (request : History Q A → List Nat × Metric.Distance o.input.kind.M) (h : node.spec.StrongMixture x y delta core)
    (closed : ∀ a b (f : History Q A → History Q (A × Option (Except Error RealizedPrivacyLoss))),
      a.IsProbability → b.IsProbability → core a b → annotatedCore (a.push f) (b.push f)) :
    (run.reportProtocol reports fallback request).StrongMixture x y delta annotatedCore :=
  (run.execution.protocol fallback).annotateReplies_strongMixture _ x y (run.strongMixture fallback x y h) closed

/-- The symmetric approximate-DP witness survives covered reports. -/
theorem RecursiveRegistryRuntime.reportProtocol_strongApproxDP {o : PackedOdometer}
    {node : RecursiveNode (ValidInput o.input.domain) Q A H} (run : RecursiveRegistryRuntime node)
    (reports : RecursiveReports o node) (fallback : A) (x y : ValidInput o.input.domain)
    (request : History Q A → List Nat × Metric.Distance o.input.kind.M) (b : Rat × Rat)
    (h : node.spec.StrongApproxDP x y b) : (run.reportProtocol reports fallback request).StrongApproxDP x y b :=
  ⟨run.reportProtocol_strongMixture reports fallback x y request h.1 (fun p q f _ _ h => PureRatioBound.push _ p q h f),
   run.reportProtocol_strongMixture reports fallback y x request h.2 (fun p q f _ _ h => PureRatioBound.push _ p q h f)⟩

/-- The common all-order zCDP witnesses survive covered reports. -/
theorem RecursiveRegistryRuntime.reportProtocol_strongApproxZCDP {o : PackedOdometer}
    {node : RecursiveNode (ValidInput o.input.domain) Q A H} (run : RecursiveRegistryRuntime node)
    (reports : RecursiveReports o node) (fallback : A) (x y : ValidInput o.input.domain)
    (request : History Q A → List Nat × Metric.Distance o.input.kind.M) (b : Rat × Rat)
    (h : node.spec.StrongApproxZCDP x y b) : (run.reportProtocol reports fallback request).StrongApproxZCDP x y b :=
  ⟨run.reportProtocol_strongMixture reports fallback x y request h.1 (fun p q f hp hq h => ZCDP.push _ p q hp hq f h),
   run.reportProtocol_strongMixture reports fallback y x request h.2 (fun p q f hp hq h => ZCDP.push _ p q hp hq f h)⟩

/-- The same witness survives on every coordinate of the advertised
    finite Rényi table, without manufacturing or changing any order. -/
theorem RecursiveRegistryRuntime.reportProtocol_strongRenyiTable {o : PackedOdometer}
    {node : RecursiveNode (ValidInput o.input.domain) Q A H} (run : RecursiveRegistryRuntime node)
    (reports : RecursiveReports o node) (fallback : A) (x y : ValidInput o.input.domain)
    (request : History Q A → List Nat × Metric.Distance o.input.kind.M)
    {orders : Array Numerics.Binary64} (t : RenyiTable orders) (h : node.spec.StrongRenyiTable x y t) :
    (run.reportProtocol reports fallback request).StrongRenyiTable x y t := by
  apply run.reportProtocol_strongMixture reports fallback x y request h
  intro p q f hp hq h
  apply IndexedRenyiBound.push _ _ _ _ p q hp hq h f
  intro j
  exact_mod_cast j.property.2

end OpenDP.Dynamic
