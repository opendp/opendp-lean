module

public import OpenDP.Dynamic.FilterRoster

@[expose] public section

namespace OpenDP.Dynamic

set_option warningAsError true

local instance rosterReportDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance rosterReportMetric (k : SpaceKey) : Metric k.M := k.metricInst

/-- Replay the accepted maps of exactly one roster member. Neither the
    private reply nor an unadmitted map is retained by the ledger. -/
def rosterLedger {I : Type} [DecidableEq I] {o : PackedOdometer} {d : Metric.Distance o.input.kind.M}
    (j : I) : History (I × SerialRequest o (· d)) (Option Value) → List o.ChildMap
  | [] => []
  | ((i,q),a)::h =>
    if j = i then (a.map (fun _ => q.publicMap :: rosterLedger j h)).getD (rosterLedger j h)
    else rosterLedger j h

/-- The ledger of each live filter is determined by the global prefix,
    including when sibling calls have been interleaved arbitrarily. -/
theorem FilterRosterRuntime.prefix_badLedger {I : Type} [DecidableEq I] {o : PackedOdometer}
    {d : Metric.Distance o.input.kind.M} {charge : R → PrivacyGuarantee → Option R}
    (run : FilterRosterRuntime I o d charge) (initial : I → R) (x : ValidInput o.input.domain) (j : I)
    (h : History (I × SerialRequest o (· d)) (Option Value)) (s : (run.protocol initial).State)
    (bad : (s.2 j).2.2 ≠ rosterLedger j h) : (run.protocol initial).prefixState x h s = 0 := by
  classical
  induction h generalizing s with
  | nil =>
    change Law.dirac ([],fun i => (0,initial i,[])) s = 0
    unfold Law.dirac
    split
    · rename_i he
      exact (bad (congrArg (fun z : (run.protocol initial).State => (z.2 j).2.2) he)).elim
    · rfl
  | cons step h ih =>
    obtain ⟨⟨i,q⟩,a⟩ := step
    rw [Protocol.prefixState,tsum_eq_zero_iff]
    rintro ⟨priorHist,prior⟩
    by_cases hp : (prior j).2.2 = rosterLedger j h
    · suffices zero : (run.protocol initial).step x (priorHist,prior) (i,q) (s,a) = 0 by
        rw [zero,mul_zero]
      change (Law.push (filterRosterStep (run.runs priorHist prior) x prior i q)
        (fun (next,b) => (((((i,q.packed),b)::priorHist),next),b))) (s,a) = 0
      rw [routedFilter_step _ _ _ _ _ (run.frame priorHist prior x i q)]
      cases hc : charge (prior i).2.1 q.cost with
      | none =>
        let record : ((I → SerialBudgetState o R) × Option Value) → (run.protocol initial).State × Option Value :=
          fun (next,b) => ((((i,q.packed),b)::priorHist,next),b)
        have hne : (s,a) ≠ record (prior,none) := by
          intro he
          have hb : a = none := congrArg Prod.snd he
          have hs : (s.2 j).2.2 = (prior j).2.2 := congrArg (fun z => (z.1.2 j).2.2) he
          subst a
          exact bad (by simpa [rosterLedger,hp] using hs)
        exact (congrFun (Law.dirac_push (prior,none) record) (s,a)).trans (by simp [Law.dirac,hne])
      | some next =>
        erw [Law.push_comp]
        simp only [Law.push,tsum_eq_zero_iff]
        intro b
        apply ite_eq_right
        intro he
        have hb : some b = a := congrArg Prod.snd he
        have hs : (Function.update prior i ((prior i).1+1,next,q.publicMap::(prior i).2.2) j).2.2 =
            (s.2 j).2.2 := congrArg (fun z => (z.1.2 j).2.2) he
        subst a
        apply bad
        by_cases eq : j = i
        · subst j
          simpa [rosterLedger,hp] using hs.symm
        · simpa [rosterLedger,eq,hp] using hs.symm
    · erw [ih (priorHist,prior) hp,zero_mul]

/-- An exported report at a reachable roster boundary returns the
    public replay for the addressed filter, including a public map error.
    The snapshot also preserves the other live cells under their frame. -/
theorem FilterRosterRuntime.ffiReport_after_prefix {I : Type} [DecidableEq I] {o : PackedOdometer}
    {d : Metric.Distance o.input.kind.M} {charge : R → PrivacyGuarantee → Option R}
    (run : FilterRosterRuntime I o d charge) (initial : I → R) (x : ValidInput o.input.domain)
    (h : History (I × SerialRequest o (· d)) (Option Value)) (s : (run.protocol initial).State)
    (reachable : (run.protocol initial).prefixState x h s ≠ 0) (j : I)
    (distance : Value) (raw : o.input.kind.distance.denote) (hd : distance.readDistance o.input.kind = .ok raw)
    (covered : o.input.covers (cast o.input.kind.distance_eq.symm raw) d = true)
    (w : Void IO.RealWorld) (ambient : Void IO.RealWorld → Prop) (entryFrame : ambient w)
    (frame : snapshotFrame (((run.runs s.1 s.2) j).cell x) ambient)
    (entry : (((run.runs s.1 s.2) j).mutex x).atState (serialSlot (s.2 j)) w) :
    let member := (run.runs s.1 s.2) j
    let v := Value.queryable (o.bindFilterState d x.val x.property charge (member.cell x))
    ∃ u, ffiOdometerPrivacyLoss v distance w =
      EIO.ofExcept (((reportBudgetLedger (rosterLedger j h) (· (cast o.input.kind.distance_eq.symm raw))).map
        Value.realizedLoss).mapError Error.code) u ∧
      (member.mutex x).atState (serialSlot (s.2 j)) u ∧ ambient u := by
  have ledger : (s.2 j).2.2 = rosterLedger j h := by
    by_contra bad
    exact reachable (run.prefix_badLedger initial x j h s bad)
  let member := (run.runs s.1 s.2) j
  obtain ⟨u,snap,hu⟩ := (member.mutex x).snapshot (fun slot => slot.budget.2) (serialSlot (s.2 j)) w entry
  refine ⟨u,?_,hu,frame _ entryFrame snap⟩
  rw [o.ffiFilterReport_snapshot d x.val x.property charge (member.cell x) distance raw hd covered w,snap]
  change EIO.ofExcept (((reportBudgetLedger (s.2 j).2.2 _).map Value.realizedLoss).mapError Error.code) u = _
  rw [ledger]

/-- Attach deterministic public reports to a transcript. The next
    analyst request can depend on every annotation already received. -/
def annotateRosterHistory (report : History Q A → B) : History Q A → History Q (A × B)
  | [] => []
  | qa::h => (qa.1,qa.2,report (qa::h)) :: annotateRosterHistory report h

/-- Reports chosen deterministically from each prefix are public
    postprocessing when the report replay theorem applies. This allows
    adaptation to annotated replies, not extra unmodeled report calls. -/
theorem FilterRosterRuntime.reportView_private {I : Type} [DecidableEq I] {o : PackedOdometer}
    {d : Metric.Distance o.input.kind.M} {charge : R → PrivacyGuarantee → Option R}
    (run : FilterRosterRuntime I o d charge) (initial : I → R) (x y : ValidInput o.input.domain)
    (g : PrivacyGuarantee) (privateView : (run.protocol initial).TranscriptPrivate x y g)
    (request : History (I × SerialRequest o (· d)) (Option Value) → I × Metric.Distance o.input.kind.M)
    (analyst : Analyst (I × SerialRequest o (· d)) (Option Value × Except Error RealizedPrivacyLoss)) (n : Nat) :
    let report := fun h => reportBudgetLedger (rosterLedger (request h).1 h) (· (request h).2)
    let annotate := annotateRosterHistory report
    let drive := fun h => analyst (annotate h)
    g.Holds (((run.protocol initial).view x drive n).push annotate)
      (((run.protocol initial).view y drive n).push annotate) := by
  dsimp only
  apply g.push_sound _ _ _
  · exact privateView _ _
  · exact (run.protocol initial).view_probability x _ _
  · exact (run.protocol initial).view_probability y _ _

end OpenDP.Dynamic
