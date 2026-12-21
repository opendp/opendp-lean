module

public import OpenDP.Dynamic.RecursiveMixedReports
public import OpenDP.Dynamic.OwnershipReports

@[expose] public section

namespace OpenDP.Dynamic.RecursiveBranch

open MeasureTheory

set_option warningAsError true

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {o : PackedOdometer} (cfg : RecursiveBranch o I Q A H R) [DecidableEq H]

/-- The mixed node has the same registry, root slot and state projection.
    Reuse the actual token event and its frames; a direct release adds
    neither a token nor a new ownership operation. -/
def mixedOwnership (catalogue : P → MixedDirectRequest o cfg.radius)
    (owners : ∀ i, RecursiveOwnership (cfg.child i)) : RecursiveOwnership (cfg.mixedNode μ catalogue) where
  handles := cfg.handles owners
  Plan refs s path action ambient := cfg.OwnershipPlan owners refs s action ambient path
  step plan :=
    let step := OwnershipPlan.step cfg plan
    ⟨step.event,step.next,step.selected,step.before,step.after,step.changes,step.projects,step.aligned⟩

omit [DecidableEq H] in
private theorem MixedReportConsistent.set_child {cfg : RecursiveBranch o I Q A H R}
    {catalogue : P → MixedDirectRequest o cfg.radius}
    {below : ∀ i, RecursiveReports o (cfg.child i)} {h : History (MixedQuery I Q P) (MixedAnswer A)}
    {s : cfg.Snapshot} {k : Nat} {i : I} {e : cfg.ChildEntry i}
    (hit : s.2[k]? = some ⟨i,e⟩) (next : cfg.ChildEntry i)
    (keep : ∀ hist, (below i).consistent hist e.state → (below i).consistent hist next.state)
    (prior : cfg.MixedReportConsistent catalogue below h s) :
    cfg.MixedReportConsistent catalogue below h (s.1,s.2.set k ⟨i,next⟩) := by
  obtain ⟨⟨idle,ledger,generation,count⟩,aligned⟩ := prior
  refine ⟨⟨idle,ledger,generation,by simpa only [List.length_set] using count⟩,?_⟩
  obtain ⟨hist,found,good⟩ := aligned.lookup hit
  have same : (mixedChildHistories h).set k (i,hist) = mixedChildHistories h := by
    obtain ⟨valid,atIndex⟩ := List.getElem?_eq_some_iff.mp found
    rw [← atIndex,List.set_getElem_self]
  simpa only [same] using aligned.set k (keep hist good)

/-- Token updates leave both the direct-root ledger and the routed
    histories unchanged. The premise concerns only the delegated update
    of a descendant capability, not a new native execution or draw. -/
theorem mixedOwnership_reportStable (catalogue : P → MixedDirectRequest o cfg.radius)
    (owners : ∀ i, RecursiveOwnership (cfg.child i)) (below : ∀ i, RecursiveReports o (cfg.child i))
    (stable : ∀ i, (owners i).ReportStable (below i)) :
    (cfg.mixedOwnership (μ := μ) catalogue owners).ReportStable (cfg.mixedReports (μ := μ) catalogue below) := by
  intro refs s path action ambient plan slot h prior
  change cfg.OwnershipPlan owners refs s action ambient path at plan
  cases plan with
  | child k i e hit event named count entry root descendants others =>
    exact MixedReportConsistent.set_child (s := (slot,s)) hit {e with tokens := action.remaining event.aliases}
      (fun _ same => same) prior
  | down k j tail i e hit plan =>
    let localStep := (owners i).step plan
    exact MixedReportConsistent.set_child (s := (slot,s)) hit {e with state := (e.state.1,localStep.next)}
      (fun hist good => stable i plan e.state.1 hist good) prior

private theorem mixed_direct_keeps_registry (catalogue : P → MixedDirectRequest o cfg.radius)
    {ctx : cfg.Context} {q : MixedQuery I Q P}
    (plan : (cfg.mixedNode μ catalogue).Plan ctx.x ctx.owner ctx.bound ctx.live ctx.state q ctx.ambient)
    {t a u} (ret : (cfg.mixedNode μ catalogue).Returned plan t a u)
    (direct : ∃ p, q = .inr p) : t.2 = ctx.state.2 := by
  obtain ⟨p,rfl⟩ := direct
  obtain ⟨reply,_,tree,_⟩ := ret
  exact tree

/-- Advance token counts only on a routed request, after rewriting the
    client's original request to the one actually dispatched. -/
def mixedCountAdvance {I Q P A : Type}
    (route : OwnershipHistory (MixedQuery I Q P) (MixedAnswer A) → MixedQuery I Q P → MixedQuery I Q P)
    (advance : OwnershipHistory (MixedQuery I Q P) (MixedAnswer A) → ClientCounts → ConcurrentQuery I Q →
      MixedAnswer A → ClientCounts)
    (h : OwnershipHistory (MixedQuery I Q P) (MixedAnswer A)) (counts : ClientCounts)
    (q : MixedQuery I Q P) (a : MixedAnswer A) : ClientCounts :=
  match route h q with
  | .inl r => advance h counts r a
  | .inr _ => counts

/-- Only routed calls need an admission decoder. For a direct call the
    actual finalized return has the same registry, on both admission and
    denial. Classify the effective request, after the client's rewrite. -/
def mixedAdmissionReplay (catalogue : P → MixedDirectRequest o cfg.radius)
    (owners : ∀ i, RecursiveOwnership (cfg.child i)) {refs : NativeReferences H}
    {route : OwnershipHistory (MixedQuery I Q P) (MixedAnswer A) → MixedQuery I Q P → MixedQuery I Q P}
    (run : RecursiveOwnershipRuntime (cfg.mixedOwnership (μ := μ) catalogue owners) refs route)
    (advance : OwnershipHistory (MixedQuery I Q P) (MixedAnswer A) → ClientCounts → ConcurrentQuery I Q →
      MixedAnswer A → ClientCounts)
    (checked : ∀ x h s q (entry : run.ready x h s) t a u routed, route h q = .inl routed →
      (∀ path, (cfg.handles owners s.2 path).map Prod.snd =
        ownershipReplay (fun _ => none) (mixedCountAdvance route advance) h path) →
      (cfg.mixedNode μ catalogue).Returned (run.query x h s q entry) t a u →
      ∀ path, (cfg.handles owners t.2 path).map Prod.snd = advance h (ownershipReplay (fun _ => none)
        (mixedCountAdvance route advance) h) routed a path) : run.AdmissionReplay where
  initial _ := none
  advance := mixedCountAdvance route advance
  seed path := by cases path <;> rfl
  checked := by
    intro x h s q entry t a u prior ret path
    unfold mixedCountAdvance
    cases effective : route h q with
    | inl routed => exact checked x h s q entry t a u routed effective prior ret path
    | inr p =>
      have tree := cfg.mixed_direct_keeps_registry catalogue
        (ctx := ⟨x,run.root x,run.bound x,s,fun _ => True,True⟩) (run.query x h s q entry) ret ⟨p,effective⟩
      change (cfg.handles owners t.2 path).map Prod.snd = _
      rw [tree]
      exact prior path

end OpenDP.Dynamic.RecursiveBranch
