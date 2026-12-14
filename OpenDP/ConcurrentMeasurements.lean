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

end OpenDP
