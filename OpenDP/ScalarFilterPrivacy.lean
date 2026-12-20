module

public import OpenDP.AdaptiveRenyi

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- The native retained-mass and mathematical residual-slack policies
    give the same public transcript. -/
theorem serialScalarFilter_view_eq (reply : X → Q → Law A) (normalized : ∀ x q, (reply x q).IsProbability)
    (cost : Q → Option (Rat × Rat)) (budget : Rat × Rat) (hb : 0 ≤ budget.2 ∧ budget.2 < 1)
    (x : X) (analyst : Analyst Q (Option A)) (n : Nat) :
    (budgetProtocol reply normalized
      (fun r q => (cost q).bind (scalarMassCharge (1-budget.2) r)) (budget.1,1)).view x analyst n =
    (budgetProtocol reply normalized
      (fun r q => (cost q).bind (scalarBudgetCharge r)) budget).view x analyst n := by
  simpa only [Protocol.view,budgetProtocol,Law.dirac_bind] using
    scalarMassFilter_run reply normalized cost budget hb x analyst n

/-- The approximate DP cap for the actual scalar retained-mass admission rule. -/
theorem serialScalarFilter_approxDP (reply : X → Q → Law A) (normalized : ∀ x q, (reply x q).IsProbability)
    (cost : Q → PrivacyGuarantee) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1) (x y : X)
    (private' : ∀ q, (cost q).Holds (reply x q) (reply y q))
    (analyst : Analyst Q (Option A)) (n : Nat) :
    let p := budgetProtocol reply normalized
      (fun r q => (cost q).approxDPCost.bind (scalarMassCharge (1-budget.2) r)) (budget.1,1)
    (PrivacyGuarantee.symmetric {approxDP := some ⟨Numerics.roundUp budget.1,budget.2⟩}).Holds (p.view x analyst n) (p.view y analyst n) := by
  dsimp only
  rw [serialScalarFilter_view_eq reply normalized (fun q => (cost q).approxDPCost) budget hb.2 x analyst n,
    serialScalarFilter_view_eq reply normalized (fun q => (cost q).approxDPCost) budget hb.2 y analyst n]
  have costs (q : Q) (c : Rat × Rat) (hc : (cost q).approxDPCost = some c) :=
    (cost q).approxDPCost_sound _ _ (private' q) c hc
  have hb' : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 ≤ 1 := ⟨hb.1,hb.2.1,hb.2.2.le⟩
  have h := approxDPFilter_run reply normalized (fun q => (cost q).approxDPCost) budget x y
    (fun q c hc => ⟨(costs q c hc).1.2,(costs q c hc).2.1⟩) analyst n budget hb' []
  have hr := approxDPFilter_run reply normalized (fun q => (cost q).approxDPCost) budget y x
    (fun q c hc => ⟨(costs q c hc).1.2,(costs q c hc).2.2⟩) analyst n budget hb' []
  simpa [Protocol.view,budgetProtocol,Law.dirac_bind,PrivacyGuarantee.symmetric,
    PrivacyGuarantee.Holds,DirectionalGuarantee.Holds,OptionalHolds] using
      And.intro (ApproxDPBound.roundUp _ _ _ _ hb.1 hb.2.1 hb.2.2.le h)
        (ApproxDPBound.roundUp _ _ _ _ hb.1 hb.2.1 hb.2.2.le hr)

/-- The approximate zCDP cap for the actual scalar retained-mass admission rule. -/
theorem serialScalarFilter_approxZCDP (reply : X → Q → Law A) (normalized : ∀ x q, (reply x q).IsProbability)
    (cost : Q → PrivacyGuarantee) (budget : Rat × Rat)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1) (x y : X)
    (private' : ∀ q, (cost q).Holds (reply x q) (reply y q))
    (analyst : Analyst Q (Option A)) (n : Nat) :
    let p := budgetProtocol reply normalized
      (fun r q => (cost q).approxZCDPScalarCost.bind (scalarMassCharge (1-budget.2) r)) (budget.1,1)
    (PrivacyGuarantee.symmetric {zcdp := some ⟨budget.1,budget.2⟩}).Holds (p.view x analyst n) (p.view y analyst n) := by
  dsimp only
  rw [serialScalarFilter_view_eq reply normalized (fun q => (cost q).approxZCDPScalarCost) budget hb.2 x analyst n,
    serialScalarFilter_view_eq reply normalized (fun q => (cost q).approxZCDPScalarCost) budget hb.2 y analyst n]
  have costs (q : Q) (c : Rat × Rat) (hc : (cost q).approxZCDPScalarCost = some c) :=
    (cost q).approxZCDPScalarCost_sound _ _ (private' q) (normalized x q) (normalized y q) c hc
  have hb' : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 ≤ 1 := ⟨hb.1,hb.2.1,hb.2.2.le⟩
  have h := approxZCDPFilter_run reply normalized (fun q => (cost q).approxZCDPScalarCost) budget x y
    (fun q c hc => (costs q c hc).1) analyst n budget hb' []
  have hr := approxZCDPFilter_run reply normalized (fun q => (cost q).approxZCDPScalarCost) budget y x
    (fun q c hc => (costs q c hc).2) analyst n budget hb' []
  simpa [Protocol.view,budgetProtocol,Law.dirac_bind,PrivacyGuarantee.symmetric,
    PrivacyGuarantee.Holds,DirectionalGuarantee.Holds,OptionalHolds] using And.intro h hr

/-- On reachable fixed-slot states the stricter native scalar guard is
    equivalent to the mathematical slot check. Both checks retain the
    list on rejection and remove its head on admission. -/
theorem fixedScalarBudget_view_eq (reply : X → Q → Law A) (normalized : ∀ x q, (reply x q).IsProbability)
    (cost : Q → Option (Rat × Rat)) (slots : List (Rat × Rat))
    (valid : ∀ b ∈ slots, b.2 < 1) (x : X) (analyst : Analyst Q (Option A)) (n : Nat) :
    (budgetProtocol reply normalized (fixedSlotCharge fun b q => fixedScalarSlotAllows b (cost q)) slots).view x analyst n =
      (fixedSlotProtocol reply normalized (fun b q => scalarSlotAllows b (cost q)) slots).view x analyst n := by
  simp only [Protocol.view, fixedSlotProtocol, budgetProtocol, Law.dirac_bind]
  apply budgetProtocol_run_refines reply normalized _ _ id
    (fun rest : List (Rat × Rat) => ∀ b ∈ rest, b.2 < 1) _ _ slots x analyst n slots valid []
  · intro rest q next hvalid hnext
    obtain ⟨b,rfl,_⟩ := fixedSlotCharge_sound _ rest next q hnext
    exact fun c hc => hvalid c (List.mem_cons_of_mem _ hc)
  · intro rest q hvalid
    cases rest with
    | nil => rfl
    | cons b tail =>
      simp only [id_eq,fixedSlotCharge,fixedScalarSlotAllows_eq _ _ (hvalid b (List.mem_cons_self ..))]
      split <;> rfl

/-- The rounded approximate-DP cap for the actual scalar slot guard. -/
theorem fixedScalarBudget_approxDP (reply : X → Q → Law A) (normalized : ∀ x q, (reply x q).IsProbability)
    (cost : Q → PrivacyGuarantee) (slots : List (Rat × Rat))
    (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1) (x y : X)
    (private' : ∀ q, (cost q).Holds (reply x q) (reply y q))
    (analyst : Analyst Q (Option A)) (n : Nat) :
    let p := budgetProtocol reply normalized
      (fixedSlotCharge fun b q => fixedScalarSlotAllows b (cost q).approxDPCost) slots
    let total := scalarMixtureTotal slots
    (PrivacyGuarantee.symmetric {approxDP := some ⟨Numerics.roundUp total.1,total.2⟩}).Holds (p.view x analyst n) (p.view y analyst n) := by
  dsimp only
  have hv b h := (valid b h).2.2
  rw [fixedScalarBudget_view_eq reply normalized _ slots hv x analyst n,
    fixedScalarBudget_view_eq reply normalized _ slots hv y analyst n]
  have hs (b : Rat × Rat) (h : b ∈ slots) : 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1 :=
    ⟨(valid b h).1,(valid b h).2.1,(valid b h).2.2.le⟩
  have costs (q : Q) (c : Rat × Rat) (hc : (cost q).approxDPCost = some c) :=
    (cost q).approxDPCost_sound _ _ (private' q) c hc
  have h := fixedApproxDP_run reply normalized (fun q => (cost q).approxDPCost) slots x y
    (fun q c hc => (costs q c hc).2.1) analyst n slots hs []
  have hr := fixedApproxDP_run reply normalized (fun q => (cost q).approxDPCost) slots y x
    (fun q c hc => (costs q c hc).2.2) analyst n slots hs []
  have hb := scalarMixtureTotal_valid slots hs
  simpa [Protocol.view,fixedSlotProtocol,budgetProtocol,Law.dirac_bind,PrivacyGuarantee.Holds,
    PrivacyGuarantee.symmetric,DirectionalGuarantee.Holds,OptionalHolds] using
      And.intro (ApproxDPBound.roundUp _ _ _ _ hb.1 hb.2.1 hb.2.2 h)
        (ApproxDPBound.roundUp _ _ _ _ hb.1 hb.2.1 hb.2.2 hr)

/-- The approximate zCDP cap for the actual scalar slot guard. -/
theorem fixedScalarBudget_approxZCDP (reply : X → Q → Law A) (normalized : ∀ x q, (reply x q).IsProbability)
    (cost : Q → PrivacyGuarantee) (slots : List (Rat × Rat))
    (valid : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1) (x y : X)
    (private' : ∀ q, (cost q).Holds (reply x q) (reply y q))
    (analyst : Analyst Q (Option A)) (n : Nat) :
    let p := budgetProtocol reply normalized
      (fixedSlotCharge fun b q => fixedScalarSlotAllows b (cost q).approxZCDPScalarCost) slots
    let total := scalarMixtureTotal slots
    (PrivacyGuarantee.symmetric {zcdp := some ⟨total.1,total.2⟩}).Holds (p.view x analyst n) (p.view y analyst n) := by
  dsimp only
  have hv b h := (valid b h).2.2
  rw [fixedScalarBudget_view_eq reply normalized _ slots hv x analyst n,
    fixedScalarBudget_view_eq reply normalized _ slots hv y analyst n]
  have hs (b : Rat × Rat) (h : b ∈ slots) : 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1 :=
    ⟨(valid b h).1,(valid b h).2.1,(valid b h).2.2.le⟩
  have costs (q : Q) (c : Rat × Rat) (hc : (cost q).approxZCDPScalarCost = some c) :=
    (cost q).approxZCDPScalarCost_sound _ _ (private' q) (normalized x q) (normalized y q) c hc
  have h := fixedApproxZCDP_run reply normalized (fun q => (cost q).approxZCDPScalarCost) slots x y
    (fun q c hc => (costs q c hc).1) analyst n slots hs []
  have hr := fixedApproxZCDP_run reply normalized (fun q => (cost q).approxZCDPScalarCost) slots y x
    (fun q c hc => (costs q c hc).2) analyst n slots hs []
  simpa [Protocol.view,fixedSlotProtocol,budgetProtocol,Law.dirac_bind,PrivacyGuarantee.Holds,
    PrivacyGuarantee.symmetric,DirectionalGuarantee.Holds,OptionalHolds] using And.intro h hr

end OpenDP
