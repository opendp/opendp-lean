module

public import OpenDP.AdaptiveMeasurements

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

noncomputable def fixedSlotProtocol (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (admit : R → Q → Bool) (slots : List R) : Protocol X Q (Option A) :=
  budgetProtocol reply hreply (fixedSlotCharge admit) slots

noncomputable def fixedBudgetProtocol (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (cost : Q → Option Rat) (slots : List Rat) : Protocol X Q (Option A) :=
  budgetProtocol reply hreply (fun r q => fixedBudgetCharge r (cost q)) slots

theorem sum_nonneg_slots (slots : List Rat)
    (h : ∀ e ∈ slots, 0 ≤ e) : 0 ≤ slots.sum := by
  induction slots with
  | nil => simp
  | cons e rest ih =>
    exact add_nonneg (h e (by simp)) (ih (fun c hc => h c (by simp [hc])))

theorem fixedBudget_run_bound (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (cost : Q → Option Rat) (slots : List Rat) (x y : X)
    (hcost : ∀ q c, cost q = some c → ∀ a,
      reply x q a ≤ ENNReal.ofReal (Real.exp (c : ℝ)) * reply y q a)
    (analyst : Analyst Q (Option A)) (n : Nat)
    (s : List Rat) (hs : ∀ e ∈ s, 0 ≤ e)
    (history out : History Q (Option A)) :
    (fixedBudgetProtocol reply hreply cost slots).run x analyst n s history out ≤
      ENNReal.ofReal (Real.exp (s.sum : ℝ)) *
        (fixedBudgetProtocol reply hreply cost slots).run y analyst n s history out := by
  apply budgetProtocol_run_pureDP reply hreply (fun r q => fixedBudgetCharge r (cost q))
    slots List.sum (fun s => ∀ e ∈ s, 0 ≤ e) sum_nonneg_slots
    x y _ analyst n s hs history out
  intro s q next hs h
  cases s with
  | nil => simp [fixedBudgetCharge] at h
  | cons e rest =>
    cases hc : cost q with
    | none => simp [fixedBudgetCharge,hc] at h
    | some c =>
      by_cases ha : 0 ≤ c ∧ c ≤ e
      · have hn : rest = next := by simpa [fixedBudgetCharge,hc,ha] using h
        subst next
        exact ⟨c,fun z hz => hs z (by simp [hz]),hcost q c hc,
          by simpa only [List.sum_cons] using add_le_add_left ha.2 rest.sum⟩
      · simp [fixedBudgetCharge,hc,ha] at h

theorem fixedBudget_view_bound (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (cost : Q → Option Rat) (slots : List Rat) (hs : ∀ e ∈ slots, 0 ≤ e) (x y : X)
    (hcost : ∀ q c, cost q = some c → ∀ a,
      reply x q a ≤ ENNReal.ofReal (Real.exp (c : ℝ)) * reply y q a)
    (analyst : Analyst Q (Option A)) (n : Nat) (event : History Q (Option A) → Bool) :
    ((fixedBudgetProtocol reply hreply cost slots).view x analyst n).mass event ≤
      ENNReal.ofReal (Real.exp (slots.sum : ℝ)) *
        ((fixedBudgetProtocol reply hreply cost slots).view y analyst n).mass event := by
  apply Law.mass_le_mul
  intro out
  change ((Law.dirac slots).bind fun s =>
    (fixedBudgetProtocol reply hreply cost slots).run x analyst n s []) out ≤
    ENNReal.ofReal (Real.exp (slots.sum : ℝ)) *
      ((Law.dirac slots).bind fun s =>
        (fixedBudgetProtocol reply hreply cost slots).run y analyst n s []) out
  simp only [Law.dirac_bind]
  exact fixedBudget_run_bound reply hreply cost slots x y hcost analyst n slots hs [] out

section
variable [Domain D] [Metric K] [MetricSpace D K]

/-- A proof-carrying interactive measurement has a transcript privacy map.
    Its release is an interaction, not a law on stateful closure identities.
    The protocol is a mathematical specification; a native driver must
    separately refine its transitions. -/
structure InteractiveMeasurement (D K : Type) [Domain D] [Metric K] [MetricSpace D K]
    (Q : Type u) (A : Type) where
  inputDomain : D
  inputMetric : K
  inputCompatible : MetricSpace.compatible inputDomain inputMetric
  protocol : Protocol (ValidInput inputDomain) Q A
  map : Metric.Distance K → Option PrivacyGuarantee
  private' : ∀ x y d g, MetricSpace.close inputDomain inputMetric x.val y.val d →
    map d = some g → protocol.TranscriptPrivate x y g

/-- Fixed allocations define the privacy map at all distances covered by
    the constructor's public input radius. The order test is accompanied by
    its metric-specific weakening proof, not trusted as a numeric predicate. -/
noncomputable def makeAdaptiveComposition (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (slots : List Rat) (hs : ∀ e ∈ slots, 0 ≤ e) :
    InteractiveMeasurement D K (CompatibleQuery domain metric A) (Option A) where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := hc
  protocol := fixedBudgetProtocol (fun x q => (q.val.eval x.val).law)
    (measurementFilter_normalized domain metric) (measurementFilterCost domain metric dIn) slots
  map := fixedBudgetMap covers slots
  private' x y d g hxy hg := by
    by_cases hd : covers d = true
    · have he : PrivacyGuarantee.pureDP (Numerics.roundUp slots.sum) = g := by
        simpa [fixedBudgetMap,hd] using hg
      subst g
      have hcost (q : CompatibleQuery domain metric A) (e : Rat)
          (he : measurementFilterCost domain metric dIn q = some e) :
          (∀ a, (q.val.eval x.val).law a ≤ ENNReal.ofReal (Real.exp (e : ℝ)) *
            (q.val.eval y.val).law a) ∧
          (∀ a, (q.val.eval y.val).law a ≤ ENNReal.ofReal (Real.exp (e : ℝ)) *
            (q.val.eval x.val).law a) := by
        have hclose : MetricSpace.close q.val.inputDomain q.val.inputMetric x.val y.val dIn := by
          rw [q.property.1,q.property.2]
          exact hcover d x.val y.val hd hxy
        have hp := q.val.private' x.val y.val dIn
          (q.property.1.symm ▸ x.property) (q.property.1.symm ▸ y.property) hclose
        exact ((q.val.map dIn).finitePureCost_sound _ _ hp e he).2
      intro analyst n
      apply PrivacyGuarantee.pureDP_sound
      · apply MaxDivergence.of_exp_bound slots.sum (sum_nonneg_slots slots hs)
        exact fixedBudget_view_bound _ (measurementFilter_normalized domain metric)
          (measurementFilterCost domain metric dIn) slots hs x y
          (fun q e he => (hcost q e he).1) analyst n
      · apply MaxDivergence.of_exp_bound slots.sum (sum_nonneg_slots slots hs)
        exact fixedBudget_view_bound _ (measurementFilter_normalized domain metric)
          (measurementFilterCost domain metric dIn) slots hs y x
          (fun q e he => (hcost q e he).2) analyst n
    · simp [fixedBudgetMap,hd] at hg


/-- Fully adaptive pure-DP filtering with a single public total cap. -/
noncomputable def makePureDPPrivacyFilter (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (budget : Rat) (hb : 0 ≤ budget) :
    InteractiveMeasurement D K (CompatibleQuery domain metric A) (Option A) where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := hc
  protocol := pureDPFilter (fun x q => (q.val.eval x.val).law)
    (measurementFilter_normalized domain metric) (measurementFilterCost domain metric dIn) budget
  map := fixedBudgetMap covers [budget]
  private' x y d g hxy hg := by
    by_cases hd : covers d = true
    · have he : PrivacyGuarantee.pureDP (Numerics.roundUp budget) = g := by
        simpa [fixedBudgetMap,hd] using hg
      subst g
      have hcost (q : CompatibleQuery domain metric A) (e : Rat)
          (he : measurementFilterCost domain metric dIn q = some e) :
          (∀ a, (q.val.eval x.val).law a ≤ ENNReal.ofReal (Real.exp (e : ℝ)) *
            (q.val.eval y.val).law a) ∧
          (∀ a, (q.val.eval y.val).law a ≤ ENNReal.ofReal (Real.exp (e : ℝ)) *
            (q.val.eval x.val).law a) := by
        have hclose : MetricSpace.close q.val.inputDomain q.val.inputMetric x.val y.val dIn := by
          rw [q.property.1,q.property.2]
          exact hcover d x.val y.val hd hxy
        have hp := q.val.private' x.val y.val dIn
          (q.property.1.symm ▸ x.property) (q.property.1.symm ▸ y.property) hclose
        exact ((q.val.map dIn).finitePureCost_sound _ _ hp e he).2
      intro analyst n
      apply PrivacyGuarantee.pureDP_sound
      · apply MaxDivergence.of_exp_bound budget hb
        exact pureDPFilter_view_bound _ (measurementFilter_normalized domain metric)
          (measurementFilterCost domain metric dIn) budget hb x y
          (fun q e he => (hcost q e he).1) analyst n
      · apply MaxDivergence.of_exp_bound budget hb
        exact pureDPFilter_view_bound _ (measurementFilter_normalized domain metric)
          (measurementFilterCost domain metric dIn) budget hb y x
          (fun q e he => (hcost q e he).2) analyst n
    · simp [fixedBudgetMap,hd] at hg

end

end OpenDP
