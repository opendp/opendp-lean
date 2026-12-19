module

public import OpenDP.Dynamic.FilterRoster
public import OpenDP.AdaptiveStrong

@[expose] public section

open scoped BigOperators

namespace OpenDP.Dynamic

set_option warningAsError true

local instance filterRosterCapsDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance filterRosterCapsMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance filterRosterCapsSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

private def liveMass (minimum : Rat) (s : I → Rat × Rat) : Prop :=
  ∀ i, 0 ≤ (s i).1 ∧ 0 < minimum ∧ minimum ≤ (s i).2 ∧ (s i).2 ≤ 1

private def remaining [Fintype I] (minimum : Rat) (s : I → Rat × Rat) : Rat × Rat :=
  (∑ j, (s j).1, 1 - ∏ j, minimum / (s j).2)

private theorem remaining_valid [Fintype I] (minimum : Rat) (s : I → Rat × Rat)
    (valid : liveMass minimum s) :
    0 ≤ (remaining minimum s).1 ∧ 0 ≤ (remaining minimum s).2 ∧ (remaining minimum s).2 ≤ 1 := by
  have hn i : 0 ≤ minimum / (s i).2 := div_nonneg (valid i).2.1.le
    (le_trans (valid i).2.1.le (valid i).2.2.1)
  refine ⟨Finset.sum_nonneg (fun i _ => (valid i).1),sub_nonneg.mpr ?_,sub_le_self _ (Finset.prod_nonneg fun i _ => hn i)⟩
  exact Finset.prod_le_one₀ (fun i _ => hn i)
    (fun i _ => (div_le_one (lt_of_lt_of_le (valid i).2.1 (valid i).2.2.1)).mpr (valid i).2.2.1)

/-- Updating one residual scalar budget conserves the aggregate additive
    cost and aggregate good weight. The per-cell conservation used here
    is the existing refinement of the native mass accountant. -/
private theorem remaining_update [Fintype I] [DecidableEq I] (minimum : Rat)
    (s : I → Rat × Rat) (i : I) (cost next : Rat × Rat) (valid : liveMass minimum s)
    (charged : scalarMassCharge minimum (s i) cost = some next) :
    let t := Function.update s i next
    liveMass minimum t ∧ cost.1 + (remaining minimum t).1 = (remaining minimum s).1 ∧
      productSlack cost.2 (remaining minimum t).2 = (remaining minimum s).2 := by
  have hvalid := scalarMassCharge_valid minimum (s i) cost next (valid i).2 charged
  have h := scalarMassCharge_refines minimum (s i) cost (valid i).2
  rw [charged,Option.map_some] at h
  have conserved := scalarBudgetCharge_sound _ cost _ h.symm
  have hcost : cost.1 + next.1 = (s i).1 := conserved.2.1
  have hgood : (1-cost.2)*(minimum/next.2) = minimum/(s i).2 := by
    have eq := conserved.2.2
    change 1-(1-cost.2)*(1-(1-minimum/next.2)) = 1-minimum/(s i).2 at eq
    rw [sub_sub_cancel] at eq
    linarith
  refine ⟨?_,?_,?_⟩
  · intro j
    by_cases eq : j = i
    · subst j
      rw [Function.update_self]
      exact ⟨conserved.1.1,hvalid⟩
    · rw [Function.update_of_ne eq]
      exact valid j
  · change cost.1 + ∑ j, (Function.update s i next j).1 = ∑ j, (s j).1
    change cost.1 + Finset.univ.sum (Prod.fst ∘ Function.update s i next) = ∑ j, (s j).1
    rw [Function.comp_update,Finset.sum_update_of_mem (Finset.mem_univ i),Finset.sdiff_singleton_eq_erase,
      ← Finset.add_sum_erase _ (fun j => (s j).1) (Finset.mem_univ i)]
    change cost.1 + (next.1 + ∑ j ∈ Finset.univ.erase i, (s j).1) = _
    rw [← add_assoc,hcost]
  · change productSlack cost.2 (1-Finset.univ.prod ((fun r : Rat × Rat => minimum / r.2) ∘ Function.update s i next)) = _
    rw [Function.comp_update,Finset.prod_update_of_mem (Finset.mem_univ i),Finset.sdiff_singleton_eq_erase]
    change 1-(1-cost.2)*(1-(1-((minimum/next.2)*∏ j ∈ Finset.univ.erase i, minimum/(s j).2))) =
      1-∏ j, minimum/(s j).2
    rw [sub_sub_cancel,← mul_assoc,hgood,Finset.mul_prod_erase _ (fun j => minimum/(s j).2) (Finset.mem_univ i)]

private theorem rosterCharge_sound {I : Type} [Fintype I] [DecidableEq I] {o : PackedOdometer}
    {d : Metric.Distance o.input.kind.M} (minimum : Rat) (cost : PrivacyGuarantee → Option (Rat × Rat))
    (s next : I → Rat × Rat) (iq : I × SerialRequest o (· d)) (valid : liveMass minimum s)
    (charged : filterRosterCharge (fun r g => (cost g).bind (scalarMassCharge minimum r)) s iq = some next) :
    ∃ c, cost iq.2.cost = some c ∧ liveMass minimum next ∧
      c.1 + (remaining minimum next).1 = (remaining minimum s).1 ∧
      productSlack c.2 (remaining minimum next).2 = (remaining minimum s).2 := by
  unfold filterRosterCharge at charged
  cases hc : cost iq.2.cost with
  | none => simp [hc] at charged
  | some c =>
    cases ht : scalarMassCharge minimum (s iq.1) c with
    | none => simp [hc,ht] at charged
    | some t =>
      have eq : Function.update s iq.1 t = next := by simpa [hc,ht] using charged
      subst next
      exact ⟨c,rfl,remaining_update minimum s iq.1 c t valid ht⟩

/-- A roster of already-live approximate-DP filters has the sum of their
    additive caps and the product of their good weights. The result is
    for the actual routed transcript, not just each member's marginal. -/
theorem FilterRosterRuntime.approxDP {I : Type} [Fintype I] [DecidableEq I] {o : PackedOdometer}
    {d : Metric.Distance o.input.kind.M} (delta : Rat) (validDelta : 0 ≤ delta ∧ delta < 1)
    (run : FilterRosterRuntime I o d (fun r g => g.approxDPCost.bind (scalarMassCharge (1-delta) r)))
    (eps : I → Rat) (validEps : ∀ i, 0 ≤ eps i)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d)
    (analyst : Analyst (I × SerialRequest o (· d)) (Option Value)) (n : Nat) :
    let g := PrivacyGuarantee.symmetric {approxDP := some ⟨Numerics.roundUp (∑ i, eps i),1-∏ _ : I, (1-delta)⟩}
    g.Holds ((run.protocol (fun i => (eps i,1))).view x analyst n)
      ((run.protocol (fun i => (eps i,1))).view y analyst n) := by
  rw [run.view_eq,run.view_eq]
  let initial := fun i => (eps i,(1 : Rat))
  let minimum := 1-delta
  let admit := filterRosterCharge (I := I) (d := d) (fun r g => g.approxDPCost.bind (scalarMassCharge minimum r))
  let reply := fun (x : ValidInput o.input.domain) (iq : I × SerialRequest o (· d)) => (iq.2.sampler x).law
  have valid : liveMass minimum initial := fun i => ⟨validEps i,sub_pos.mpr validDelta.2,
    sub_le_self _ validDelta.1,le_rfl⟩
  have step (s : I → Rat × Rat) (iq : I × SerialRequest o (· d)) (next : I → Rat × Rat)
      (hs : liveMass minimum s) (h : admit s iq = some next) :=
    rosterCharge_sound minimum PrivacyGuarantee.approxDPCost s next iq hs h
  have hcost (iq : I × SerialRequest o (· d)) (c) (hc : iq.2.cost.approxDPCost = some c) :=
    iq.2.cost.approxDPCost_sound _ _ (iq.2.map_holds d x y close) c hc
  have hf := budgetProtocol_run_approxDP reply (fun x iq => iq.2.normalized x) admit initial
    (fun s => (remaining minimum s).1) (fun s => (remaining minimum s).2) (liveMass minimum)
    (remaining_valid minimum) x y (by
      intro s iq next hs ha
      obtain ⟨c,hc,hn,he,hd⟩ := step s iq next hs ha
      have hg := hcost iq c hc
      exact ⟨c.1,c.2,hn,hg.1.2.1,hg.1.2.2,hg.2.1,he.le,hd.le⟩) analyst n initial valid []
  have hr := budgetProtocol_run_approxDP reply (fun x iq => iq.2.normalized x) admit initial
    (fun s => (remaining minimum s).1) (fun s => (remaining minimum s).2) (liveMass minimum)
    (remaining_valid minimum) y x (by
      intro s iq next hs ha
      obtain ⟨c,hc,hn,he,hd⟩ := step s iq next hs ha
      have hg := hcost iq c hc
      exact ⟨c.1,c.2,hn,hg.1.2.1,hg.1.2.2,hg.2.2,he.le,hd.le⟩) analyst n initial valid []
  have hb := remaining_valid minimum initial valid
  simpa [filterRosterProtocol,Protocol.view,budgetProtocol,Law.dirac_bind,PrivacyGuarantee.Holds,
    PrivacyGuarantee.symmetric,DirectionalGuarantee.Holds,OptionalHolds,remaining,initial,minimum,reply,admit]
    using And.intro (ApproxDPBound.roundUp _ _ _ _ hb.1 hb.2.1 hb.2.2 hf)
      (ApproxDPBound.roundUp _ _ _ _ hb.1 hb.2.1 hb.2.2 hr)

/-- The same pathwise invariant gives the zCDP cap without converting
    an ordinary transcript bound into a strong mixture certificate. -/
theorem FilterRosterRuntime.approxZCDP {I : Type} [Fintype I] [DecidableEq I] {o : PackedOdometer}
    {d : Metric.Distance o.input.kind.M} (delta : Rat) (validDelta : 0 ≤ delta ∧ delta < 1)
    (run : FilterRosterRuntime I o d (fun r g => g.approxZCDPScalarCost.bind (scalarMassCharge (1-delta) r)))
    (rho : I → Rat) (validRho : ∀ i, 0 ≤ rho i)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d)
    (analyst : Analyst (I × SerialRequest o (· d)) (Option Value)) (n : Nat) :
    let g := PrivacyGuarantee.symmetric {zcdp := some ⟨∑ i, rho i,1-∏ _ : I, (1-delta)⟩}
    g.Holds ((run.protocol (fun i => (rho i,1))).view x analyst n)
      ((run.protocol (fun i => (rho i,1))).view y analyst n) := by
  rw [run.view_eq,run.view_eq]
  let initial := fun i => (rho i,(1 : Rat))
  let minimum := 1-delta
  let admit := filterRosterCharge (I := I) (d := d) (fun r g => g.approxZCDPScalarCost.bind (scalarMassCharge minimum r))
  let reply := fun (x : ValidInput o.input.domain) (iq : I × SerialRequest o (· d)) => (iq.2.sampler x).law
  let cap := fun s : I → Rat × Rat => ZCDPRepresentation.mk (remaining minimum s).1 (remaining minimum s).2
  have valid : liveMass minimum initial := fun i => ⟨validRho i,sub_pos.mpr validDelta.2,
    sub_le_self _ validDelta.1,le_rfl⟩
  have step (s : I → Rat × Rat) (iq : I × SerialRequest o (· d)) (next : I → Rat × Rat)
      (hs : liveMass minimum s) (h : admit s iq = some next) :=
    rosterCharge_sound minimum PrivacyGuarantee.approxZCDPScalarCost s next iq hs h
  have hcost (iq : I × SerialRequest o (· d)) (c) (hc : iq.2.cost.approxZCDPScalarCost = some c) :=
    iq.2.cost.approxZCDPScalarCost_sound _ _ (iq.2.map_holds d x y close) (iq.2.normalized x) (iq.2.normalized y) c hc
  have hf := budgetProtocol_run_approxZCDP reply (fun x iq => iq.2.normalized x) admit initial cap
    (liveMass minimum) (remaining_valid minimum) x y (by
      intro s iq next hs ha
      obtain ⟨c,hc,hn,he,hd⟩ := step s iq next hs ha
      exact ⟨⟨c.1,c.2⟩,hn,(hcost iq c hc).1,he.le,hd.le⟩) analyst n initial valid []
  have hr := budgetProtocol_run_approxZCDP reply (fun x iq => iq.2.normalized x) admit initial cap
    (liveMass minimum) (remaining_valid minimum) y x (by
      intro s iq next hs ha
      obtain ⟨c,hc,hn,he,hd⟩ := step s iq next hs ha
      exact ⟨⟨c.1,c.2⟩,hn,(hcost iq c hc).2,he.le,hd.le⟩) analyst n initial valid []
  simpa [filterRosterProtocol,Protocol.view,budgetProtocol,Law.dirac_bind,PrivacyGuarantee.Holds,
    PrivacyGuarantee.symmetric,DirectionalGuarantee.Holds,OptionalHolds,remaining,initial,minimum,reply,admit,cap]
    using And.intro hf hr

/-- The checked roster itself is reusable as a child: one good protocol
    works across all supported queries, even at positive slack. -/
theorem filterRosterProtocol_strongZCDP {I : Type} [Fintype I] [DecidableEq I] {o : PackedOdometer}
    {d : Metric.Distance o.input.kind.M} (delta : Rat) (validDelta : 0 ≤ delta ∧ delta < 1)
    (rho : I → Rat) (validRho : ∀ i, 0 ≤ rho i)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d) :
    let p := filterRosterProtocol (I := I) (d := d)
      (fun r g => g.approxZCDPScalarCost.bind (scalarMassCharge (1-delta) r)) (fun i => (rho i,1))
    p.StrongMixture x y (1-∏ _ : I, (1-delta)) (ZCDP.Holds (∑ i, rho i)) ∧
    p.StrongMixture y x (1-∏ _ : I, (1-delta)) (ZCDP.Holds (∑ i, rho i)) := by
  let initial := fun i => (rho i,(1 : Rat))
  let minimum := 1-delta
  let admit := filterRosterCharge (I := I) (d := d) (fun r g => g.approxZCDPScalarCost.bind (scalarMassCharge minimum r))
  let reply := fun (z : ValidInput o.input.domain) (iq : I × SerialRequest o (· d)) => (iq.2.sampler z).law
  let cap := fun s : I → Rat × Rat => ZCDPRepresentation.mk (remaining minimum s).1 (remaining minimum s).2
  let cost := fun (iq : I × SerialRequest o (· d)) =>
    (iq.2.cost.approxZCDPScalarCost.map fun c => ZCDPRepresentation.mk c.1 c.2).getD ⟨0,0⟩
  have valid : liveMass minimum initial := fun i => ⟨validRho i,sub_pos.mpr validDelta.2,
    sub_le_self _ validDelta.1,le_rfl⟩
  have caps (s : I → Rat × Rat) (hs : liveMass minimum s) :
      0 ≤ (cap s).rho ∧ 0 ≤ (cap s).delta ∧ (cap s).delta < 1 := by
    have h := remaining_valid minimum s hs
    exact ⟨h.1,h.2.1,sub_lt_self _ (Finset.prod_pos fun i _ =>
      div_pos (hs i).2.1 ((hs i).2.1.trans_le (hs i).2.2.1))⟩
  have accounting (s : I → Rat × Rat) (iq : I × SerialRequest o (· d)) (next : I → Rat × Rat)
      (hs : liveMass minimum s) (h : admit s iq = some next) :
      liveMass minimum next ∧ (cost iq).rho + (cap next).rho ≤ (cap s).rho ∧
        productSlack (cost iq).delta (cap next).delta ≤ (cap s).delta := by
    obtain ⟨c,hc,hn,he,hd⟩ := rosterCharge_sound minimum PrivacyGuarantee.approxZCDPScalarCost s next iq hs h
    simpa [cost,hc,cap] using And.intro hn (And.intro he.le hd.le)
  have kernels (iq : I × SerialRequest o (· d)) (h : ∃ s next, liveMass minimum s ∧ admit s iq = some next) :
      (cost iq).delta < 1 ∧ (cost iq).Holds (reply x iq) (reply y iq) ∧
        (cost iq).Holds (reply y iq) (reply x iq) := by
    obtain ⟨s,next,hs,ha⟩ := h
    obtain ⟨c,hc,_,_,_⟩ := rosterCharge_sound minimum PrivacyGuarantee.approxZCDPScalarCost s next iq hs ha
    have good := iq.2.cost.approxZCDPScalarCost_sound _ _ (iq.2.map_holds d x y close)
      (iq.2.normalized x) (iq.2.normalized y) c hc
    have le : (cost iq).delta ≤ 1 := by simpa [cost,hc] using good.1.2.2.1
    have strict : (cost iq).delta < 1 := lt_of_le_of_ne le (by
      intro eq
      have h := (accounting s iq next hs ha).2.2
      rw [eq] at h
      simp [productSlack] at h
      exact (not_lt_of_ge h) (caps s hs).2.2)
    exact ⟨strict,by simpa [cost,hc,reply] using good⟩
  have f := budgetProtocol_strongZCDP reply (fun z iq => iq.2.normalized z) admit initial
    cap cost (liveMass minimum) caps x y (fun iq h => ⟨(kernels iq h).1,(kernels iq h).2.1⟩) accounting valid
  have r := budgetProtocol_strongZCDP reply (fun z iq => iq.2.normalized z) admit initial
    cap cost (liveMass minimum) caps y x (fun iq h => ⟨(kernels iq h).1,(kernels iq h).2.2⟩) accounting valid
  simpa [filterRosterProtocol,cap,remaining,initial,minimum,reply,admit] using And.intro f r

/-- Transfer the same common-good protocol through the native roster's
    state refinement, without selecting new witnesses per view. -/
theorem FilterRosterRuntime.strongZCDP {I : Type} [Fintype I] [DecidableEq I] {o : PackedOdometer}
    {d : Metric.Distance o.input.kind.M} (delta : Rat) (validDelta : 0 ≤ delta ∧ delta < 1)
    (run : FilterRosterRuntime I o d (fun r g => g.approxZCDPScalarCost.bind (scalarMassCharge (1-delta) r)))
    (rho : I → Rat) (validRho : ∀ i, 0 ≤ rho i)
    (x y : ValidInput o.input.domain) (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d) :
    let p := run.protocol (fun i => (rho i,1))
    p.StrongMixture x y (1-∏ _ : I, (1-delta)) (ZCDP.Holds (∑ i, rho i)) ∧
    p.StrongMixture y x (1-∏ _ : I, (1-delta)) (ZCDP.Holds (∑ i, rho i)) := by
  obtain ⟨f,r⟩ := filterRosterProtocol_strongZCDP (I := I) delta validDelta rho validRho x y close
  have fx := run.refinement (fun i => (rho i,1)) x
  have fy := run.refinement (fun i => (rho i,1)) y
  exact ⟨fx.strongMixture fy f,fy.strongMixture fx r⟩

end OpenDP.Dynamic
