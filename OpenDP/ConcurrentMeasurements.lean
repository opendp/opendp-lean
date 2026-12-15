module

public import OpenDP.ConcurrentOdometer

@[expose] public section

open scoped ENNReal

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- Both ordered privacy guarantees have mechanism-level witnesses. The
    directional witnesses need not be the same pair of protocols. -/
def Protocol.StrongApproxDP (p : Protocol X Q A) (x y : X) (b : Rat × Rat) : Prop :=
  p.StrongMixture x y b.2 (PureRatioBound (ENNReal.ofReal (Real.exp (b.1 : ℝ)))) ∧
  p.StrongMixture y x b.2 (PureRatioBound (ENNReal.ofReal (Real.exp (b.1 : ℝ))))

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

/-- A finite approximate-DP map can certify nesting only when its
    extracted cost has a mechanism-level witness, not just a private
    view for each analyst separately. -/
def InteractiveMeasurement.StrongApproxDPCost [Domain D] [Metric K] [MetricSpace D K]
    (m : InteractiveMeasurement D K Q A) : Prop :=
  ∀ x y d g c, MetricSpace.close m.inputDomain m.inputMetric x.val y.val d →
    m.map d = some g → g.approxDPCost = some c → c.2 < 1 →
    m.protocol.StrongApproxDP x y c

theorem concurrent_optionalScalarDPFilter_strong (child : I → Protocol X Q A)
    (x y : X) (fallback : A) (cost : I → Option (Rat × Rat)) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (hcost : ∀ i c, cost i = some c → c.2 < 1 → (child i).StrongApproxDP x y c) :
    (concurrentProtocol child (fun r i => (cost i).bind (scalarBudgetCharge r)) budget).StrongApproxDP
      x y budget :=
  ⟨concurrent_optionalScalarDPFilter child x y fallback cost budget hb
    (fun i c hc hd => (hcost i c hc hd).1),
   concurrent_optionalScalarDPFilter child y x fallback cost budget hb
    (fun i c hc hd => (hcost i c hc hd).2)⟩

section
variable [Domain D] [Metric K] [MetricSpace D K]

/-- A concurrent filter is an interactive measurement on the same typed
    input space. The optional costs are the public admission coordinates;
    only admitted children need privacy witnesses. -/
noncomputable def makeConcurrentApproxDPPrivacyFilter (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (child : I → Protocol (ValidInput domain) Q A) (fallback : A)
    (cost : I → Option (Rat × Rat)) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (hcost : ∀ x y : ValidInput domain, MetricSpace.close domain metric x.val y.val dIn →
      ∀ i c, cost i = some c → c.2 < 1 → (child i).StrongApproxDP x y c) :
    InteractiveMeasurement D K (ConcurrentQuery I Q) (ConcurrentAnswer A) where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := hc
  protocol := concurrentProtocol child (fun r i => (cost i).bind (scalarBudgetCharge r)) budget
  map := approxDPBudgetMap covers budget
  private' x y d g hxy hg := by
    by_cases hd : covers d = true
    · have he : PrivacyGuarantee.symmetric {approxDP := some ⟨Numerics.roundUp budget.1,budget.2⟩} = g := by
        simpa [approxDPBudgetMap,hd] using hg
      subst g
      exact Protocol.StrongApproxDP.transcriptPrivate _ x y budget hb.1
        (concurrent_optionalScalarDPFilter_strong child x y fallback cost budget hb
          (hcost x y (hcover d x.val y.val hd hxy)))
    · simp [approxDPBudgetMap,hd] at hg

/-- The typed output can itself be submitted as a child. The parent
    charges the rounded map, not the unrounded internal budget. -/
theorem makeConcurrentApproxDPPrivacyFilter_strong (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (child : I → Protocol (ValidInput domain) Q A) (fallback : A)
    (cost : I → Option (Rat × Rat)) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (hcost : ∀ x y : ValidInput domain, MetricSpace.close domain metric x.val y.val dIn →
      ∀ i c, cost i = some c → c.2 < 1 → (child i).StrongApproxDP x y c) :
    (makeConcurrentApproxDPPrivacyFilter domain metric hc dIn covers hcover child fallback
      cost budget hb hcost).StrongApproxDPCost := by
  intro x y d g c hxy hg hc' _
  change approxDPBudgetMap covers budget d = some g at hg
  by_cases hd : covers d = true
  · have he : PrivacyGuarantee.symmetric {approxDP := some ⟨Numerics.roundUp budget.1,budget.2⟩} = g := by
      simpa [approxDPBudgetMap,hd] using hg
    subst g
    cases hr : Model.toRat? (Numerics.roundUp budget.1) with
    | none =>
      simp [PrivacyGuarantee.approxDPCost,DirectionalGuarantee.approxDPCost,
        PrivacyGuarantee.symmetric,hr] at hc'
    | some e =>
      have hcoord : (e,budget.2) = c := by
        simpa [PrivacyGuarantee.approxDPCost,DirectionalGuarantee.approxDPCost,
          PrivacyGuarantee.symmetric,hr] using hc'
      subst c
      have hround := Numerics.roundUp_sound budget.1
      rw [decode_epsilon _ _ hr] at hround
      exact Protocol.StrongApproxDP.weakenEpsilon _ x y budget e
        (concurrent_optionalScalarDPFilter_strong child x y fallback cost budget hb
          (hcost x y (hcover d x.val y.val hd hxy))) (by exact_mod_cast hround)
  · simp [approxDPBudgetMap,hd] at hg

end

/-- A common good protocol at all real Rényi orders, separately for
    each direction. This is the strong approximate-zCDP contract. -/
def Protocol.StrongApproxZCDP (p : Protocol X Q A) (x y : X) (b : Rat × Rat) : Prop :=
  p.StrongMixture x y b.2 (ZCDP.Holds b.1) ∧
  p.StrongMixture y x b.2 (ZCDP.Holds b.1)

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

def InteractiveMeasurement.StrongApproxZCDPCost [Domain D] [Metric K] [MetricSpace D K]
    (m : InteractiveMeasurement D K Q A) : Prop :=
  ∀ x y d g c, MetricSpace.close m.inputDomain m.inputMetric x.val y.val d →
    m.map d = some g → g.approxZCDPCost = some c → c.delta < 1 →
    m.protocol.StrongApproxZCDP x y (c.rho,c.delta)

theorem concurrent_optionalScalarZCDPFilter_direction (child : I → Protocol X Q A)
    (x y : X) (fallback : A) (cost : I → Option (Rat × Rat)) (budget : Rat × Rat)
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
  have h := concurrent_optionalScalarRenyiFilter child x y fallback order reverse weight ha hw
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
    (x y : X) (fallback : A) (cost : I → Option (Rat × Rat)) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (hcost : ∀ i c, cost i = some c → c.2 < 1 → (child i).StrongApproxZCDP x y c) :
    (concurrentProtocol child (fun r i => (cost i).bind (scalarBudgetCharge r)) budget).StrongApproxZCDP
      x y budget :=
  ⟨concurrent_optionalScalarZCDPFilter_direction child x y fallback cost budget hb
    (fun i c hc hd => (hcost i c hc hd).1),
   concurrent_optionalScalarZCDPFilter_direction child y x fallback cost budget hb
    (fun i c hc hd => (hcost i c hc hd).2)⟩

section
variable [Domain D] [Metric K] [MetricSpace D K]

/-- Concurrent approximate-zCDP composition retains the same exact
    rational scalar admission coordinates and the native privacy map. -/
noncomputable def makeConcurrentZCDPPrivacyFilter (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (child : I → Protocol (ValidInput domain) Q A) (fallback : A)
    (cost : I → Option (Rat × Rat)) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (hcost : ∀ x y : ValidInput domain, MetricSpace.close domain metric x.val y.val dIn →
      ∀ i c, cost i = some c → c.2 < 1 → (child i).StrongApproxZCDP x y c) :
    InteractiveMeasurement D K (ConcurrentQuery I Q) (ConcurrentAnswer A) where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := hc
  protocol := concurrentProtocol child (fun r i => (cost i).bind (scalarBudgetCharge r)) budget
  map := fun d => if covers d then some (.symmetric {zcdp := some ⟨budget.1,budget.2⟩}) else none
  private' x y d g hxy hg := by
    by_cases hd : covers d = true
    · have he : PrivacyGuarantee.symmetric {zcdp := some ⟨budget.1,budget.2⟩} = g := by
        simpa [hd] using hg
      subst g
      exact Protocol.StrongApproxZCDP.transcriptPrivate _ x y budget hb.1
        (concurrent_optionalScalarZCDPFilter_strong child x y fallback cost budget hb
          (hcost x y (hcover d x.val y.val hd hxy)))
    · simp [hd] at hg

/-- Nested concentrated-DP composition charges precisely the declared
    rational coordinates, without an additional conversion or rounding. -/
theorem makeConcurrentZCDPPrivacyFilter_strong (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (child : I → Protocol (ValidInput domain) Q A) (fallback : A)
    (cost : I → Option (Rat × Rat)) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (hcost : ∀ x y : ValidInput domain, MetricSpace.close domain metric x.val y.val dIn →
      ∀ i c, cost i = some c → c.2 < 1 → (child i).StrongApproxZCDP x y c) :
    (makeConcurrentZCDPPrivacyFilter domain metric hc dIn covers hcover child fallback
      cost budget hb hcost).StrongApproxZCDPCost := by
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
    exact concurrent_optionalScalarZCDPFilter_strong child x y fallback cost budget hb
      (hcost x y (hcover d x.val y.val hd hxy))
  · simp [hd] at hg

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
    (hcost : ((m.map d).bind PrivacyGuarantee.approxZCDPCost).map
      (fun z => (z.rho,z.delta)) = some c)
    (hdelta : c.2 < 1) :
    (m.protocolOn domain hd).StrongApproxZCDP x y c := by
  subst domain
  subst metric
  cases hg : m.map d with
  | none => simp [hg] at hcost
  | some g =>
    cases hz : g.approxZCDPCost with
    | none => simp [hg,hz] at hcost
    | some z =>
      have he : (z.rho,z.delta) = c := by simpa [hg,hz] using hcost
      subst c
      exact hs x y d g z hxy hg hz hdelta

/-- The typed family supplies both the protocols and the public costs to
    the existing concurrent constructor, with no separately asserted costs. -/
noncomputable def makeConcurrentApproxDPFamilyFilter (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (family : I → InteractiveMeasurement D K Q A)
    (hspace : ∀ i, (family i).inputDomain = domain ∧ (family i).inputMetric = metric)
    (hstrong : ∀ i, (family i).StrongApproxDPCost)
    (fallback : A) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1) :
    InteractiveMeasurement D K (ConcurrentQuery I Q) (ConcurrentAnswer A) :=
  makeConcurrentApproxDPPrivacyFilter domain metric hc dIn covers hcover
    (fun i => (family i).protocolOn domain (hspace i).1) fallback
    (fun i => ((family i).map dIn).bind PrivacyGuarantee.approxDPCost) budget hb
    (fun x y hxy i c hcost hd =>
      (family i).strongApproxDP_on (hstrong i) domain metric (hspace i).1 (hspace i).2
        dIn x y hxy c hcost hd)

noncomputable def makeConcurrentZCDPFamilyFilter (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (family : I → InteractiveMeasurement D K Q A)
    (hspace : ∀ i, (family i).inputDomain = domain ∧ (family i).inputMetric = metric)
    (hstrong : ∀ i, (family i).StrongApproxZCDPCost)
    (fallback : A) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1) :
    InteractiveMeasurement D K (ConcurrentQuery I Q) (ConcurrentAnswer A) :=
  makeConcurrentZCDPPrivacyFilter domain metric hc dIn covers hcover
    (fun i => (family i).protocolOn domain (hspace i).1) fallback
    (fun i => (((family i).map dIn).bind PrivacyGuarantee.approxZCDPCost).map
      (fun z => (z.rho,z.delta))) budget hb
    (fun x y hxy i c hcost hd =>
      (family i).strongApproxZCDP_on (hstrong i) domain metric (hspace i).1 (hspace i).2
        dIn x y hxy c hcost hd)

theorem makeConcurrentApproxDPFamilyFilter_strong (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (family : I → InteractiveMeasurement D K Q A)
    (hspace : ∀ i, (family i).inputDomain = domain ∧ (family i).inputMetric = metric)
    (hstrong : ∀ i, (family i).StrongApproxDPCost)
    (fallback : A) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1) :
    (makeConcurrentApproxDPFamilyFilter domain metric hc dIn covers hcover family hspace hstrong fallback budget hb).StrongApproxDPCost := by
  unfold makeConcurrentApproxDPFamilyFilter
  exact makeConcurrentApproxDPPrivacyFilter_strong domain metric hc dIn covers hcover _ _ _ _ _ _

theorem makeConcurrentZCDPFamilyFilter_strong (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (family : I → InteractiveMeasurement D K Q A)
    (hspace : ∀ i, (family i).inputDomain = domain ∧ (family i).inputMetric = metric)
    (hstrong : ∀ i, (family i).StrongApproxZCDPCost)
    (fallback : A) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1) :
    (makeConcurrentZCDPFamilyFilter domain metric hc dIn covers hcover family hspace hstrong fallback budget hb).StrongApproxZCDPCost := by
  unfold makeConcurrentZCDPFamilyFilter
  exact makeConcurrentZCDPPrivacyFilter_strong domain metric hc dIn covers hcover _ _ _ _ _ _

end

/-- For an exact certificate, the good protocol is just the original
    protocol restricted to the two inputs. Existing exact interactive
    measurements therefore need no new decomposition proof. -/
theorem Protocol.strongMixture_exact (p : Protocol X Q A) (x y : X)
    (core : Law (History Q A) → Law (History Q A) → Prop)
    (h : ∀ analyst n, core (p.view x analyst n) (p.view y analyst n)) :
    p.StrongMixture x y 0 core := by
  let select (b : Bool) := if b then y else x
  let v : Protocol Bool Q A := {
    State := p.State
    init := fun b => p.init (select b)
    step := fun b => p.step (select b)
    init_probability := fun b => p.init_probability (select b)
    step_probability := fun b => p.step_probability (select b) }
  have hrun (b : Bool) (analyst : Analyst Q A) (n : Nat) (s : p.State)
      (history : History Q A) :
      v.run b analyst n s history = p.run (select b) analyst n s history := by
    induction n generalizing s history with
    | zero => rfl
    | succ n ih =>
      rw [Protocol.run,Protocol.run]
      split
      · rfl
      next q _ =>
        change (p.step (select b) s q).bind (fun z => v.run b analyst n z.1 ((q,z.2)::history)) =
          (p.step (select b) s q).bind (fun z => p.run (select b) analyst n z.1 ((q,z.2)::history))
        congr 1
        funext z
        exact ih z.1 _
  have hv (b : Bool) (analyst : Analyst Q A) (n : Nat) :
      v.view b analyst n = p.view (select b) analyst n := by
    change (p.init (select b)).bind (fun s => v.run b analyst n s []) =
      (p.init (select b)).bind (fun s => p.run (select b) analyst n s [])
    congr 1
    funext s
    exact hrun b analyst n s []
  refine ⟨le_rfl,by decide,v,v,fun analyst n => ?_⟩
  have hf : v.view false analyst n = p.view x analyst n := hv false analyst n
  have ht : v.view true analyst n = p.view y analyst n := hv true analyst n
  refine ⟨?_,?_,?_⟩
  · rw [hf]
    funext a
    simp [Law.mixture,slack]
  · rw [ht]
    funext a
    simp [Law.mixture,slack]
  · rw [hf,ht]
    exact h analyst n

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
