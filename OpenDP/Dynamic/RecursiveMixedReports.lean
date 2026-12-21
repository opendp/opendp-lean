module

public import OpenDP.Dynamic.RecursiveMixed
public import OpenDP.Dynamic.ReportTurns

@[expose] public section

namespace OpenDP.Dynamic.RecursiveBranch

open MeasureTheory

set_option warningAsError true

local instance (k : SpaceKey) : Domain k.D := k.domainInst

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {o : PackedOdometer} (cfg : RecursiveBranch o I Q A H R) [DecidableEq H]

/-- Recover each child's public call history from the mixed log. A direct
    root submission spends budget but never allocates or calls a child.
    This decoder is used on supported prefixes, not to validate admission. -/
def mixedChildHistories : History (MixedQuery I Q P) (MixedAnswer A) → List (I × History Q A)
  | [] => []
  | (.inl (.inl i),.inl (some (.inl _)))::h => mixedChildHistories h ++ [(i,[])]
  | (.inl (.inr (k,q)),.inl (some (.inr a)))::h =>
    let children := mixedChildHistories h
    match children[k]? with
    | none => children
    | some (i,localHistory) => children.set k (i,(q,a)::localHistory)
  | _::h => mixedChildHistories h

/-- The mixed ledger includes direct charges at the root, while the
    descendant ledgers see only their routed calls. -/
def MixedReportConsistent (catalogue : P → MixedDirectRequest o cfg.radius)
    (below : ∀ i, RecursiveReports o (cfg.child i)) (h : History (MixedQuery I Q P) (MixedAnswer A))
    (s : cfg.Snapshot) : Prop :=
  cfg.MixedRootReplayed catalogue h s ∧ cfg.ReportAligned below s.2 (mixedChildHistories h)

theorem mixed_report_consistent (catalogue : P → MixedDirectRequest o cfg.radius)
    (below : ∀ i, RecursiveReports o (cfg.child i)) {ctx : cfg.Context} {q : MixedQuery I Q P}
    (plan : (cfg.mixedNode μ catalogue).Plan ctx.x ctx.owner ctx.bound ctx.live ctx.state q ctx.ambient)
    {t : cfg.Snapshot} {a : MixedAnswer A} {u : Void IO.RealWorld}
    {h : History (MixedQuery I Q P) (MixedAnswer A)} (prior : cfg.MixedReportConsistent catalogue below h ctx.state)
    (post : (cfg.mixedNode μ catalogue).Returned plan t a u) :
    cfg.MixedReportConsistent catalogue below ((q,a)::h) t := by
  refine ⟨cfg.mixed_root_replay_step catalogue plan prior.1 post,?_⟩
  have aligned := prior.2
  cases q with
  | inl q =>
    obtain ⟨b,rfl,ret⟩ := post
    change ctx.Plan q at plan
    change plan.Returned t b u at ret
    cases plan with
    | start i call =>
      rcases ret.2 with ⟨_,rfl,rfl,_⟩ | ⟨cell,next,_,rfl,slot,tree,_⟩
      · exact aligned
      · rw [tree]
        apply aligned.append_start
        change (below i).consistent [] ((cfg.start i).initial,(cfg.child i).empty)
        rw [cfg.initialized]
        exact (below i).initial
    | routed k q i e hit valid bound call =>
      obtain ⟨next,reply,rfl,rfl,returned⟩ := ret
      obtain ⟨hist,look,localAgree⟩ := aligned.lookup hit
      simpa only [mixedChildHistories,look] using aligned.set k ((below i).preserves call localAgree returned)
    | missing k q absent w still =>
      obtain ⟨rfl,rfl,_⟩ := ret
      exact aligned
  | inr q =>
    obtain ⟨b,rfl,tree,_,_,_,_⟩ := post
    rw [tree]
    exact aligned

/-- Reports use the same native root/descendant port as routed-only
    execution. Only the public replay is different. -/
def mixedReports (catalogue : P → MixedDirectRequest o cfg.radius)
    (below : ∀ i, RecursiveReports o (cfg.child i)) : RecursiveReports o (cfg.mixedNode μ catalogue) where
  stored := cfg.reportStored below
  replay h
    | [] => some (cfg.radius,cfg.mixedRootLedger catalogue h)
    | k::path => (mixedChildHistories h)[k]?.bind fun e => (below e.1).replay e.2 path
  consistent := cfg.MixedReportConsistent catalogue below
  agree := by
    intro h s ok
    change cfg.Snapshot at s
    funext path
    cases path with
    | nil => simp only [reportStored,ok.1.2.1]
    | cons k path =>
      cases hit : s.2[k]? with
      | none =>
        have lengthEq : s.2.length = (mixedChildHistories h).length := List.Forall₂.length_eq ok.2
        have miss := List.getElem?_eq_none_iff.mpr (lengthEq ▸ List.getElem?_eq_none_iff.mp hit)
        simp [reportStored,hit,miss]
      | some e =>
        obtain ⟨i,e⟩ := e
        obtain ⟨hist,look,localAgree⟩ := ok.2.lookup hit
        simp [reportStored,hit,look,(below i).agree localAgree]
  initial := ⟨⟨rfl,rfl,rfl,rfl⟩,.nil⟩
  preserves := by
    intro x b bound live s q frame call h t a u prior post
    exact cfg.mixed_report_consistent catalogue (ctx := ⟨x,b,bound,s,frame,live⟩) below call prior post
  Access x b bound live s frame path := (⟨x,b,bound,s,frame,live⟩ : cfg.Context).ReportPlan below path
  port := by
    intro x b bound live s frame path plan
    exact Context.ReportPlan.port plan

end OpenDP.Dynamic.RecursiveBranch
