module

public import OpenDP.ConcurrentOdometer
public import OpenDP.InteractiveMeasurement

public import OpenDP.InteractiveMeasurement.Admission

@[expose] public section

open scoped ENNReal

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

theorem Protocol.StrongApproxDP.weakenEpsilon (p : Protocol X Q A) (x y : X)
    (b : Rat × Rat) (e : Rat) (h : p.StrongApproxDP x y b) (he : b.1 ≤ e) :
    p.StrongApproxDP x y (e,b.2) := by
  have hfactor : ENNReal.ofReal (Real.exp (b.1 : ℝ)) ≤
      ENNReal.ofReal (Real.exp (e : ℝ)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by exact_mod_cast he))
  have weaken (u v : Law (History Q A))
      (h : PureRatioBound (ENNReal.ofReal (Real.exp (b.1 : ℝ))) u v) :
      PureRatioBound (ENNReal.ofReal (Real.exp (e : ℝ))) u v :=
    fun a => (h a).trans (mul_le_mul' hfactor le_rfl)
  exact ⟨Protocol.StrongMixture.imp p x y b.2 _ _ h.1 (fun u v _ _ h => weaken u v h),
    Protocol.StrongMixture.imp p y x b.2 _ _ h.2 (fun u v _ _ h => weaken u v h)⟩

theorem Protocol.StrongApproxDP.transcriptPrivate (p : Protocol X Q A) (x y : X)
    (b : Rat × Rat) (he : 0 ≤ b.1) (h : p.StrongApproxDP x y b) :
    p.TranscriptPrivate x y (.symmetric {approxDP := some ⟨Numerics.roundUp b.1,b.2⟩}) := by
  intro analyst n
  have hf := WithMixture.approxDP_of_pureRatio b.1 b.2 _ _
    (Protocol.StrongMixture.view p x y b.2 _ h.1 analyst n) h.1.2.1
  have hr := WithMixture.approxDP_of_pureRatio b.1 b.2 _ _
    (Protocol.StrongMixture.view p y x b.2 _ h.2 analyst n) h.2.2.1
  have hF := ApproxDPBound.roundUp _ _ _ _ he h.1.1 h.1.2.1.le hf
  have hR := ApproxDPBound.roundUp _ _ _ _ he h.2.1 h.2.2.1.le hr
  simpa [PrivacyGuarantee.Holds,PrivacyGuarantee.symmetric,DirectionalGuarantee.Holds,
    OptionalHolds] using And.intro hF hR

theorem concurrent_optionalScalarDPFilter_strong (child : I → Protocol X Q A)
    (x y : X) (cost : I → Option (Rat × Rat)) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (hcost : ∀ i c, cost i = some c → c.2 < 1 → (child i).StrongApproxDP x y c) :
    (concurrentProtocol child (fun r i => (cost i).bind (scalarBudgetCharge r)) budget).StrongApproxDP
      x y budget :=
  ⟨concurrent_optionalScalarDPFilter child x y cost budget hb
    (fun i c hc hd => (hcost i c hc hd).1),
   concurrent_optionalScalarDPFilter child y x cost budget hb
    (fun i c hc hd => (hcost i c hc hd).2)⟩

/-- Fixed scalar slots require a witness only for admitted costs. -/
theorem concurrent_optionalFixedDP_strong (child : I → Protocol X Q A)
    (x y : X) (cost : I → Option (Rat × Rat)) (slots : List (Rat × Rat))
    (hv : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (hcost : ∀ i c, cost i = some c → c.2 < 1 → (child i).StrongApproxDP x y c) :
    (concurrentProtocol child
      (fixedSlotCharge fun b i => fixedScalarSlotAllows b (cost i)) slots).StrongApproxDP
      x y (scalarMixtureTotal slots) := by
  let admit := fun b i => fixedScalarSlotAllows b (cost i)
  have hvalid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1 :=
    fun b hb => ⟨(hv b hb).1,(hv b hb).2.1,(hv b hb).2.2.le⟩
  have hD := scalarMixtureTotal_lt_one slots (fun b hb => (hv b hb).2.2)
  have hfit (b : Rat × Rat) (i : I) (h : admit b i = true) :
      ((cost i).getD (0,0)).1 ≤ b.1 ∧ ((cost i).getD (0,0)).2 ≤ b.2 := by
    obtain ⟨c,hc,hf,hd,_⟩ := fixedScalarSlotAllows_sound b (cost i) h
    simpa [hc] using And.intro hf hd
  have witness (i : I) (hi : CanAdmit (fixedSlotCharge admit) i) :
      (child i).StrongApproxDP x y ((cost i).getD (0,0)) := by
    obtain ⟨s,next,h⟩ := hi
    obtain ⟨b,_,hb⟩ := fixedSlotCharge_sound admit s next i h
    obtain ⟨c,hc,_,_,hd⟩ := fixedScalarSlotAllows_sound b (cost i) hb
    simpa [hc] using hcost i c hc hd
  exact ⟨concurrent_fixedDP child x y (fun i => (cost i).getD (0,0)) slots
    admit hvalid hD hfit (fun i hi => (witness i hi).1),
    concurrent_fixedDP child y x (fun i => (cost i).getD (0,0)) slots
    admit hvalid hD hfit (fun i hi => (witness i hi).2)⟩

/-- Select the rounded epsilon of the public map, keeping the same
    pair of good protocols. If epsilon overflows the finite selector
    returns no charge and this implication cannot be used to admit. -/
theorem Protocol.StrongApproxDP.ofRoundedCost (p : Protocol X Q A) (x y : X)
    (budget c : Rat × Rat) (strong : p.StrongApproxDP x y budget)
    (selected : (PrivacyGuarantee.symmetric
      {approxDP := some ⟨Numerics.roundUp budget.1,budget.2⟩}).approxDPCost = some c) :
    p.StrongApproxDP x y c := by
  cases hr : Model.toRat? (Numerics.roundUp budget.1) with
  | none =>
    simp [PrivacyGuarantee.approxDPCost,DirectionalGuarantee.approxDPCost,
      PrivacyGuarantee.symmetric,hr] at selected
  | some e =>
    have eq : (e,budget.2) = c := by
      simpa [PrivacyGuarantee.approxDPCost,DirectionalGuarantee.approxDPCost,
        PrivacyGuarantee.symmetric,hr] using selected
    subst c
    have round := Numerics.roundUp_sound budget.1
    rw [decode_epsilon _ _ hr] at round
    exact Protocol.StrongApproxDP.weakenEpsilon p x y budget e strong (by exact_mod_cast round)

section
variable [Domain D] [Metric K] [MetricSpace D K]

/-- A concurrent filter is an interactive measurement on the same typed
    input space. The optional costs are the public admission coordinates;
    only admitted children need privacy witnesses. -/
noncomputable def certifyApproxDPProtocol (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (p : Protocol (ValidInput domain) Q A) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1)
    (hstrong : ∀ x y : ValidInput domain, MetricSpace.close domain metric x.val y.val dIn →
      p.StrongApproxDP x y budget) :
    {m : InteractiveMeasurement D K Q A // m.StrongApproxDPCost} := by
  let m := InteractiveMeasurement.atRadius domain metric hc dIn covers hcover
    p
    (.symmetric {approxDP := some ⟨Numerics.roundUp budget.1,budget.2⟩})
    (approxDPBudgetMap covers budget) (fun _ => rfl) (by
      intro x y hxy
      exact Protocol.StrongApproxDP.transcriptPrivate _ x y budget hb (hstrong x y hxy))
  refine ⟨m, ?_⟩
  intro x y d g c hxy hg hc' _
  change approxDPBudgetMap covers budget d = some g at hg
  by_cases hd : covers d = true
  · have he : PrivacyGuarantee.symmetric {approxDP := some ⟨Numerics.roundUp budget.1,budget.2⟩} = g := by
      simpa [approxDPBudgetMap,hd] using hg
    subst g
    exact Protocol.StrongApproxDP.ofRoundedCost _ x y budget c
      (hstrong x y (hcover d x.val y.val hd hxy)) hc'
  · simp [approxDPBudgetMap,hd] at hg


noncomputable def makeConcurrentApproxDPPrivacyFilter (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (child : I → Protocol (ValidInput domain) Q A)
    (cost : I → Option (Rat × Rat)) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (hcost : ∀ x y : ValidInput domain, MetricSpace.close domain metric x.val y.val dIn →
      ∀ i c, cost i = some c → c.2 < 1 → (child i).StrongApproxDP x y c) :
    {m : InteractiveMeasurement D K (ConcurrentQuery I Q) (ConcurrentAnswer A) //
      m.StrongApproxDPCost} :=
  certifyApproxDPProtocol domain metric hc dIn covers hcover
    (concurrentProtocol child (fun r i => (cost i).bind (scalarBudgetCharge r)) budget)
    budget hb.1 (fun x y hxy => concurrent_optionalScalarDPFilter_strong child x y cost budget hb
      (hcost x y hxy))

noncomputable def makeConcurrentFixedApproxDP (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (child : I → Protocol (ValidInput domain) Q A)
    (cost : I → Option (Rat × Rat)) (slots : List (Rat × Rat))
    (hv : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (hcost : ∀ x y : ValidInput domain, MetricSpace.close domain metric x.val y.val dIn →
      ∀ i c, cost i = some c → c.2 < 1 → (child i).StrongApproxDP x y c) :
    {m : InteractiveMeasurement D K (ConcurrentQuery I Q) (ConcurrentAnswer A) //
      m.StrongApproxDPCost} :=
  certifyApproxDPProtocol domain metric hc dIn covers hcover
    (concurrentProtocol child (fixedSlotCharge fun b i => fixedScalarSlotAllows b (cost i)) slots)
    (scalarMixtureTotal slots)
    (scalarMixtureTotal_valid slots (fun b hb => ⟨(hv b hb).1,(hv b hb).2.1,(hv b hb).2.2.le⟩)).1
    (fun x y hxy => concurrent_optionalFixedDP_strong child x y cost slots hv (hcost x y hxy))
end

theorem Protocol.StrongApproxZCDP.transcriptPrivate (p : Protocol X Q A) (x y : X)
    (b : Rat × Rat) (he : 0 ≤ b.1) (h : p.StrongApproxZCDP x y b) :
    p.TranscriptPrivate x y (.symmetric {zcdp := some ⟨b.1,b.2⟩}) := by
  intro analyst n
  have hf : (⟨b.1,b.2⟩ : ZCDPRepresentation).Holds (p.view x analyst n) (p.view y analyst n) :=
    ⟨he,Protocol.StrongMixture.view p x y b.2 _ h.1 analyst n⟩
  have hr : (⟨b.1,b.2⟩ : ZCDPRepresentation).Holds (p.view y analyst n) (p.view x analyst n) :=
    ⟨he,Protocol.StrongMixture.view p y x b.2 _ h.2 analyst n⟩
  simpa [PrivacyGuarantee.Holds,PrivacyGuarantee.symmetric,DirectionalGuarantee.Holds,
    OptionalHolds] using And.intro hf hr

theorem concurrent_optionalScalarZCDPFilter_direction (child : I → Protocol X Q A)
    (x y : X) (cost : I → Option (Rat × Rat)) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (hcost : ∀ i c, cost i = some c → c.2 < 1 →
      (child i).StrongMixture x y c.2 (ZCDP.Holds c.1)) :
    (concurrentProtocol child (fun r i => (cost i).bind (scalarBudgetCharge r)) budget).StrongMixture
      x y budget.2 (ZCDP.Holds budget.1) := by
  let order := fun a : {a : ℝ // 1 < a} => a.val
  let reverse := fun _ : {a : ℝ // 1 < a} => false
  let weight := fun a : {a : ℝ // 1 < a} => a.val*(a.val-1)
  have ha : ∀ a, 1 < order a := fun a => a.property
  have hw : ∀ a, 0 ≤ weight a := fun a =>
    mul_nonneg (by linarith [a.property]) (by linarith [a.property])
  have h := concurrent_optionalScalarRenyiFilter child x y order reverse weight ha hw
    cost budget hb (fun i c hi hd =>
      Protocol.StrongMixture.imp (child i) x y c.2 _ _ (hcost i c hi hd)
        (fun p q _ _ hh => by
          simpa only [reverse,weight,mul_assoc] using ZCDP.indexedRenyiBound c.1 p q hh order ha))
  refine Protocol.StrongMixture.imp _ x y budget.2 _ _ h ?_
  intro p q hp hq hm
  refine ⟨hb.1,fun a => ⟨p.point_ne_top hp a,q.point_ne_top hq a⟩,?_⟩
  intro a ha'
  simpa only [order,reverse,weight,Bool.false_eq_true,ite_false,mul_assoc] using hm ⟨a,ha'⟩

theorem concurrent_optionalScalarZCDPFilter_strong (child : I → Protocol X Q A)
    (x y : X) (cost : I → Option (Rat × Rat)) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (hcost : ∀ i c, cost i = some c → c.2 < 1 → (child i).StrongApproxZCDP x y c) :
    (concurrentProtocol child (fun r i => (cost i).bind (scalarBudgetCharge r)) budget).StrongApproxZCDP
      x y budget :=
  ⟨concurrent_optionalScalarZCDPFilter_direction child x y cost budget hb
    (fun i c hc hd => (hcost i c hc hd).1),
   concurrent_optionalScalarZCDPFilter_direction child y x cost budget hb
    (fun i c hc hd => (hcost i c hc hd).2)⟩

/-- Fixed zCDP slots reuse the scalar Rényi composition proof at every
    real order, with one common witness per direction. -/
theorem concurrent_optionalFixedZCDP_strong (child : I → Protocol X Q A)
    (x y : X) (cost : I → Option (Rat × Rat)) (slots : List (Rat × Rat))
    (hv : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (hcost : ∀ i c, cost i = some c → c.2 < 1 → (child i).StrongApproxZCDP x y c) :
    (concurrentProtocol child
      (fixedSlotCharge fun b i => fixedScalarSlotAllows b (cost i)) slots).StrongApproxZCDP
      x y (scalarMixtureTotal slots) := by
  let admit := fun b i => fixedScalarSlotAllows b (cost i)
  let order := fun a : {a : ℝ // 1 < a} => a.val
  let reverse := fun _ : {a : ℝ // 1 < a} => false
  let weight := fun a : {a : ℝ // 1 < a} => a.val*(a.val-1)
  have ha : ∀ a, 1 < order a := fun a => a.property
  have hw : ∀ a, 0 ≤ weight a := fun a =>
    mul_nonneg (by linarith [a.property]) (by linarith [a.property])
  have hvalid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1 :=
    fun b hb => ⟨(hv b hb).1,(hv b hb).2.1,(hv b hb).2.2.le⟩
  have hD := scalarMixtureTotal_lt_one slots (fun b hb => (hv b hb).2.2)
  have hfit (b : Rat × Rat) (i : I) (h : admit b i = true) :
      ((cost i).getD (0,0)).1 ≤ b.1 ∧ ((cost i).getD (0,0)).2 ≤ b.2 := by
    obtain ⟨c,hc,hf,hd,_⟩ := fixedScalarSlotAllows_sound b (cost i) h
    simpa [hc] using And.intro hf hd
  have direction (u v : X) (witness : ∀ i c, cost i = some c → c.2 < 1 →
      (child i).StrongMixture u v c.2 (ZCDP.Holds c.1)) :
      (concurrentProtocol child (fixedSlotCharge admit) slots).StrongMixture u v
        (scalarMixtureTotal slots).2 (ZCDP.Holds (scalarMixtureTotal slots).1) := by
    have h := concurrent_fixedScalarRenyi child u v order reverse weight ha hw
      (fun i => (cost i).getD (0,0)) slots admit hvalid hD hfit (by
        rintro i ⟨s,next,hs⟩
        obtain ⟨b,_,hb⟩ := fixedSlotCharge_sound admit s next i hs
        obtain ⟨c,hc,_,_,hd⟩ := fixedScalarSlotAllows_sound b (cost i) hb
        simpa [hc] using Protocol.StrongMixture.imp (child i) u v c.2 _ _
          (witness i c hc hd) (fun p q _ _ hh => by
            simpa only [reverse,weight,mul_assoc] using ZCDP.indexedRenyiBound c.1 p q hh order ha))
    refine Protocol.StrongMixture.imp _ u v _ _ _ h ?_
    intro p q hp hq hm
    refine ⟨(scalarMixtureTotal_valid slots hvalid).1,
      fun a => ⟨p.point_ne_top hp a,q.point_ne_top hq a⟩,?_⟩
    intro a ha'
    simpa only [order,reverse,weight,Bool.false_eq_true,ite_false,mul_assoc] using hm ⟨a,ha'⟩
  exact ⟨direction x y (fun i c hc hd => (hcost i c hc hd).1),
    direction y x (fun i c hc hd => (hcost i c hc hd).2)⟩

section
variable [Domain D] [Metric K] [MetricSpace D K]

/-- Concurrent approximate-zCDP composition retains the same exact
    rational scalar admission coordinates and the native privacy map. -/
noncomputable def certifyApproxZCDPProtocol (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (p : Protocol (ValidInput domain) Q A) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1)
    (hstrong : ∀ x y : ValidInput domain, MetricSpace.close domain metric x.val y.val dIn →
      p.StrongApproxZCDP x y budget) :
    {m : InteractiveMeasurement D K Q A // m.StrongApproxZCDPCost} := by
  let m := InteractiveMeasurement.atRadius domain metric hc dIn covers hcover
    p
    (.symmetric {zcdp := some ⟨budget.1,budget.2⟩})
    (approxZCDPBudgetMap covers budget)
    (fun _ => rfl) (by
      intro x y hxy
      exact Protocol.StrongApproxZCDP.transcriptPrivate _ x y budget hb (hstrong x y hxy))
  refine ⟨m, ?_⟩
  intro x y d g c hxy hg hc' _
  change (if covers d then some (PrivacyGuarantee.symmetric
    {zcdp := some ⟨budget.1,budget.2⟩}) else none) = some g at hg
  by_cases hd : covers d = true
  · have he : PrivacyGuarantee.symmetric {zcdp := some ⟨budget.1,budget.2⟩} = g := by
      simpa [hd] using hg
    subst g
    have hcoord : (⟨budget.1,budget.2⟩ : ZCDPRepresentation) = c := by
      simpa [PrivacyGuarantee.approxZCDPCost,PrivacyGuarantee.withPureZCDP,
        DirectionalGuarantee.pureBound,PrivacyGuarantee.symmetric] using hc'
    subst c
    exact hstrong x y (hcover d x.val y.val hd hxy)
  · simp [hd] at hg


noncomputable def makeConcurrentZCDPPrivacyFilter (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (child : I → Protocol (ValidInput domain) Q A)
    (cost : I → Option (Rat × Rat)) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (hcost : ∀ x y : ValidInput domain, MetricSpace.close domain metric x.val y.val dIn →
      ∀ i c, cost i = some c → c.2 < 1 → (child i).StrongApproxZCDP x y c) :
    {m : InteractiveMeasurement D K (ConcurrentQuery I Q) (ConcurrentAnswer A) //
      m.StrongApproxZCDPCost} :=
  certifyApproxZCDPProtocol domain metric hc dIn covers hcover
    (concurrentProtocol child (fun r i => (cost i).bind (scalarBudgetCharge r)) budget)
    budget hb.1 (fun x y hxy => concurrent_optionalScalarZCDPFilter_strong child x y cost budget hb
      (hcost x y hxy))

noncomputable def makeConcurrentFixedZCDP (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (child : I → Protocol (ValidInput domain) Q A)
    (cost : I → Option (Rat × Rat)) (slots : List (Rat × Rat))
    (hv : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1)
    (hcost : ∀ x y : ValidInput domain, MetricSpace.close domain metric x.val y.val dIn →
      ∀ i c, cost i = some c → c.2 < 1 → (child i).StrongApproxZCDP x y c) :
    {m : InteractiveMeasurement D K (ConcurrentQuery I Q) (ConcurrentAnswer A) //
      m.StrongApproxZCDPCost} :=
  certifyApproxZCDPProtocol domain metric hc dIn covers hcover
    (concurrentProtocol child (fixedSlotCharge fun b i => fixedScalarSlotAllows b (cost i)) slots)
    (scalarMixtureTotal slots)
    (scalarMixtureTotal_valid slots (fun b hb => ⟨(hv b hb).1,(hv b hb).2.1,(hv b hb).2.2.le⟩)).1
    (fun x y hxy => concurrent_optionalFixedZCDP_strong child x y cost slots hv (hcost x y hxy))
end

section
variable [Domain D] [Metric K] [MetricSpace D K]

/-- Transport an interactive measurement to a common input domain.
    This only changes its type, not its transitions or observations. -/
def InteractiveMeasurement.protocolOn (m : InteractiveMeasurement D K Q A)
    (domain : D) (hd : m.inputDomain = domain) : Protocol (ValidInput domain) Q A :=
  hd ▸ m.protocol

/-- Indexed typed children can have different hidden state types. Their
    admission cost is extracted from their actual public map. -/
theorem InteractiveMeasurement.strongApproxDP_on (m : InteractiveMeasurement D K Q A)
    (hs : m.StrongApproxDPCost) (domain : D) (metric : K)
    (hd : m.inputDomain = domain) (hm : m.inputMetric = metric)
    (d : Metric.Distance K) (x y : ValidInput domain)
    (hxy : MetricSpace.close domain metric x.val y.val d)
    (c : Rat × Rat) (hcost : (m.map d).bind PrivacyGuarantee.approxDPCost = some c)
    (hdelta : c.2 < 1) :
    (m.protocolOn domain hd).StrongApproxDP x y c := by
  subst domain
  subst metric
  cases hg : m.map d with
  | none => simp [hg] at hcost
  | some g =>
    exact hs x y d g c hxy hg (by simpa [hg] using hcost) hdelta

theorem InteractiveMeasurement.strongApproxZCDP_on (m : InteractiveMeasurement D K Q A)
    (hs : m.StrongApproxZCDPCost) (domain : D) (metric : K)
    (hd : m.inputDomain = domain) (hm : m.inputMetric = metric)
    (d : Metric.Distance K) (x y : ValidInput domain)
    (hxy : MetricSpace.close domain metric x.val y.val d)
    (c : Rat × Rat)
    (hcost : (m.map d).bind PrivacyGuarantee.approxZCDPScalarCost = some c)
    (hdelta : c.2 < 1) :
    (m.protocolOn domain hd).StrongApproxZCDP x y c := by
  subst domain
  subst metric
  cases hg : m.map d with
  | none => simp [hg] at hcost
  | some g =>
    cases hz : g.approxZCDPCost with
    | none => simp [PrivacyGuarantee.approxZCDPScalarCost,hg,hz] at hcost
    | some z =>
      have he : (z.rho,z.delta) = c := by simpa [PrivacyGuarantee.approxZCDPScalarCost,hg,hz] using hcost
      subst c
      exact hs x y d g z hxy hg hz hdelta

/-- The typed family supplies both the protocols and the public costs to
    the existing concurrent constructor, with no separately asserted costs. -/
noncomputable def makeConcurrentApproxDPFamilyFilter (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (family : I → {m : InteractiveMeasurement D K Q A // m.StrongApproxDPCost})
    (hspace : ∀ i, (family i).val.inputDomain = domain ∧ (family i).val.inputMetric = metric)
    (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1) :
    {m : InteractiveMeasurement D K (ConcurrentQuery I Q) (ConcurrentAnswer A) //
      m.StrongApproxDPCost} :=
  makeConcurrentApproxDPPrivacyFilter domain metric hc dIn covers hcover
    (fun i => (family i).val.protocolOn domain (hspace i).1)
    (fun i => ((family i).val.map dIn).bind PrivacyGuarantee.approxDPCost) budget hb
    (fun x y hxy i c hcost hd =>
      (family i).val.strongApproxDP_on (family i).property domain metric (hspace i).1 (hspace i).2
        dIn x y hxy c hcost hd)

noncomputable def makeConcurrentZCDPFamilyFilter (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (family : I → {m : InteractiveMeasurement D K Q A // m.StrongApproxZCDPCost})
    (hspace : ∀ i, (family i).val.inputDomain = domain ∧ (family i).val.inputMetric = metric)
    (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1) :
    {m : InteractiveMeasurement D K (ConcurrentQuery I Q) (ConcurrentAnswer A) //
      m.StrongApproxZCDPCost} :=
  makeConcurrentZCDPPrivacyFilter domain metric hc dIn covers hcover
    (fun i => (family i).val.protocolOn domain (hspace i).1)
    (fun i => ((family i).val.map dIn).bind PrivacyGuarantee.approxZCDPScalarCost) budget hb
    (fun x y hxy i c hcost hd =>
      (family i).val.strongApproxZCDP_on (family i).property domain metric (hspace i).1 (hspace i).2
        dIn x y hxy c hcost hd)


end

theorem InteractiveMeasurement.strongExactDP [Domain D] [Metric K] [MetricSpace D K]
    (m : InteractiveMeasurement D K Q A)
    (x y : ValidInput m.inputDomain) (d : Metric.Distance K)
    (g : PrivacyGuarantee) (c : Rat × Rat)
    (hxy : MetricSpace.close m.inputDomain m.inputMetric x.val y.val d)
    (hg : m.map d = some g) (hc : g.approxDPCost = some c) (hd : c.2 = 0) :
    m.protocol.StrongApproxDP x y c := by
  have h := m.private' x y d g hxy hg
  unfold Protocol.StrongApproxDP
  rw [hd]
  constructor
  · apply Protocol.strongMixture_exact
    intro analyst n
    have hb := g.approxDPCost_sound _ _ (h analyst n) c hc
    exact Law.point_le_mul _ _ _ (fun event => by simpa [hd,slack] using hb.2.1 event)
  · apply Protocol.strongMixture_exact
    intro analyst n
    have hb := g.approxDPCost_sound _ _ (h analyst n) c hc
    exact Law.point_le_mul _ _ _ (fun event => by simpa [hd,slack] using hb.2.2 event)

theorem InteractiveMeasurement.strongExactZCDP [Domain D] [Metric K] [MetricSpace D K]
    (m : InteractiveMeasurement D K Q A)
    (x y : ValidInput m.inputDomain) (d : Metric.Distance K)
    (g : PrivacyGuarantee) (c : ZCDPRepresentation)
    (hxy : MetricSpace.close m.inputDomain m.inputMetric x.val y.val d)
    (hg : m.map d = some g) (hc : g.approxZCDPCost = some c) (hd : c.delta = 0) :
    m.protocol.StrongApproxZCDP x y (c.rho,c.delta) := by
  have h := m.private' x y d g hxy hg
  unfold Protocol.StrongApproxZCDP
  dsimp only
  rw [hd]
  constructor
  · apply Protocol.strongMixture_exact
    intro analyst n
    have hb := g.approxZCDPCost_sound _ _ (h analyst n)
      (m.protocol.view_probability x analyst n) (m.protocol.view_probability y analyst n) c hc
    simpa [WithMixture,hd] using hb.1.2.2.2
  · apply Protocol.strongMixture_exact
    intro analyst n
    have hb := g.approxZCDPCost_sound _ _ (h analyst n)
      (m.protocol.view_probability x analyst n) (m.protocol.view_probability y analyst n) c hc
    simpa [WithMixture,hd] using hb.2.2.2.2

end OpenDP
