module

public import OpenDP.AdaptiveFixed
public import OpenDP.PLD.Profiles
public import OpenDP.PLD.Reporting

@[expose] public section

open scoped ENNReal

namespace OpenDP.PLD

set_option warningAsError true

/-- An allocation list is public and fixed before interaction. -/
def composeSlots (g : Grid) : List (State g) → State g
  | [] => State.identity g
  | a::rest => a.compose (composeSlots g rest)

theorem composeSlots_valid (g : Grid) (slots : List (State g))
    (h : ∀ a ∈ slots, a.Valid) : (composeSlots g slots).Valid := by
  induction slots with
  | nil => exact State.identity_valid g
  | cons a rest ih =>
    exact a.compose_valid _ (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

/-- A deterministic output is dominated by any pair of probability laws. -/
theorem dirac_domination (a : A) (u v : Law B)
    (hu : u.IsProbability) (hv : v.IsProbability) :
    Law.HockeyStickLE (Law.dirac a) (Law.dirac a) u v := by
  classical
  intro c hc
  rw [hockeyStick_eq_overlap _ _ (Law.dirac_probability a),hockeyStick_eq_overlap _ _ hu]
  apply tsub_le_tsub_left
  have hsum : (∑' x, min (Law.dirac a x) (c*Law.dirac a x)) = min 1 c := by
    rw [tsum_eq_single a]
    · simp [Law.dirac]
    · intro b hb
      simp [Law.dirac,hb]
  rw [hsum]
  apply le_min
  · exact overlap_le_one u v hu c
  · calc
      _ ≤ ∑' x,c*v x := tsum_le_tsum (fun _ => min_le_right _ _)
      _ = c := by rw [ENNReal.tsum_mul_left,hv,mul_one]

/-- With no slots, the protocol is deterministic and the identity PLD
    has identical forward and reverse laws. -/
theorem identity_domination (g : Grid) (a : A) :
    Law.HockeyStickLE (Law.dirac a) (Law.dirac a)
      ((State.identity g).law false) ((State.identity g).law true) :=
  dirac_domination a _ _ ((State.identity g).law_probability (State.identity_valid g) false)
    ((State.identity g).law_probability (State.identity_valid g) true)

/-- Predetermined PLD allocations bound every finite adaptive transcript.
    Rejection and stopping reveal no private information and consume no slot. -/
theorem fixedSlots_run_bound (g : Grid) (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (admit : State g → Q → Bool) (slots : List (State g)) (x y : X)
    (hcost : ∀ a q, admit a q = true →
      Law.HockeyStickLE (reply x q) (reply y q) (a.law false) (a.law true))
    (analyst : Analyst Q (Option A)) (n : Nat)
    (s : List (State g)) (hs : ∀ a ∈ s, a.Valid)
    (history : History Q (Option A)) :
    Law.HockeyStickLE
      ((fixedSlotProtocol reply hreply admit slots).run x analyst n s history)
      ((fixedSlotProtocol reply hreply admit slots).run y analyst n s history)
      ((composeSlots g s).law false) ((composeSlots g s).law true) := by
  let p := fixedSlotProtocol reply hreply admit slots
  have stop (s : List (State g)) (hs : ∀ a ∈ s, a.Valid) (h : History Q (Option A)) :
      Law.HockeyStickLE (Law.dirac h) (Law.dirac h)
        ((composeSlots g s).law false) ((composeSlots g s).law true) :=
    dirac_domination h _ _ ((composeSlots g s).law_probability (composeSlots_valid g s hs) false)
      ((composeSlots g s).law_probability (composeSlots_valid g s hs) true)
  induction n generalizing s history with
  | zero => exact stop s hs history
  | succ n ih =>
    change Law.HockeyStickLE
      (match analyst history with
        | none => Law.dirac history
        | some q => (p.step x s q).bind fun (next,a) =>
            p.run x analyst n next ((q,a)::history))
      (match analyst history with
        | none => Law.dirac history
        | some q => (p.step y s q).bind fun (next,a) =>
            p.run y analyst n next ((q,a)::history))
      _ _
    cases hq : analyst history with
    | none => exact stop s hs history
    | some q =>
      cases s with
      | nil =>
        simp only [p,fixedSlotProtocol,budgetProtocol,fixedSlotCharge,Law.dirac_bind]
        exact ih [] hs ((q,none)::history)
      | cons a rest =>
        cases ha : admit a q with
        | false =>
          simp only [p,fixedSlotProtocol,budgetProtocol,fixedSlotCharge,ha,Bool.false_eq_true,ite_false,Law.dirac_bind]
          exact ih (a::rest) hs ((q,none)::history)
        | true =>
          simp only [p,fixedSlotProtocol,budgetProtocol,fixedSlotCharge,ha,ite_true,Law.push_bind]
          have hrest : ∀ b ∈ rest, b.Valid := fun b hb => hs b (by simp [hb])
          let b := composeSlots g rest
          have hb := composeSlots_valid g rest hrest
          have hv := hs a (by simp)
          have h := Law.HockeyStickLE.bind (reply x q) (reply y q)
            (a.law false) (a.law true)
            (fun z => p.run x analyst n rest ((q,some z)::history))
            (fun z => p.run y analyst n rest ((q,some z)::history))
            (b.law false) (b.law true) (hreply x q) (hreply y q)
            (b.law_probability hb false) (b.law_probability hb true)
            (hcost a q ha) (fun z => ih rest hrest ((q,some z)::history))
          intro c hc
          exact (h c hc).trans (a.compose_sound b hv hb c hc)

theorem fixedSlots_view_bound (g : Grid) (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (admit : State g → Q → Bool) (slots : List (State g))
    (hs : ∀ a ∈ slots, a.Valid) (x y : X)
    (hcost : ∀ a q, admit a q = true →
      Law.HockeyStickLE (reply x q) (reply y q) (a.law false) (a.law true))
    (analyst : Analyst Q (Option A)) (n : Nat) :
    Law.HockeyStickLE
      ((fixedSlotProtocol reply hreply admit slots).view x analyst n)
      ((fixedSlotProtocol reply hreply admit slots).view y analyst n)
      ((composeSlots g slots).law false) ((composeSlots g slots).law true) := by
  simp only [Protocol.view,fixedSlotProtocol,budgetProtocol,Law.dirac_bind]
  exact fixedSlots_run_bound g reply hreply admit slots x y hcost analyst n slots hs []

section
variable [Domain D] [Metric K] [MetricSpace D K]

/-- The allocation check uses the actual verified query map, not a
    claimed cost supplied by the analyst. -/
def slotAdmits (domain : D) (metric : K) (d : Metric.Distance K) {g : Grid}
    (a : State g) (q : CompatibleQuery domain metric A) : Bool :=
  a.dominatesGuarantee (q.val.map d)

/-- Internal constructor for the PLD accounting case of fixed adaptive
    composition. The public map exposes only a privacy profile. -/
noncomputable def fixedSlotsMeasurement (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (g : Grid) (slots : List (State g)) (hs : ∀ a ∈ slots, a.Valid) :
    InteractiveMeasurement D K (CompatibleQuery domain metric A) (Option A) :=
  let total := composeSlots g slots
  let guarantee : PrivacyGuarantee :=
    ⟨{profile := some (total.profile false)},{profile := some (total.profile true)}⟩
  { inputDomain := domain
    inputMetric := metric
    inputCompatible := hc
    protocol := fixedSlotProtocol (fun x q => (q.val.eval x.val).law)
      (measurementFilter_normalized domain metric) (slotAdmits domain metric dIn) slots
    map := fun d => if covers d then some guarantee else none
    private' := by
      intro x y d budget hxy hbudget
      by_cases hd : covers d = true
      · have he : guarantee = budget := by simpa [hd] using hbudget
        subst budget
        have hcost (a : State g) (q : CompatibleQuery domain metric A)
            (ha : slotAdmits domain metric dIn a q = true) :
            Law.HockeyStickLE (q.val.eval x.val).law (q.val.eval y.val).law
              (a.law false) (a.law true) := by
          have hclose : MetricSpace.close q.val.inputDomain q.val.inputMetric x.val y.val dIn := by
            rw [q.property.1,q.property.2]
            exact hcover d x.val y.val hd hxy
          exact (a.dominatesGuarantee_sound (q.val.map dIn) _ _
            (measurementFilter_normalized domain metric x q)
            (measurementFilter_normalized domain metric y q)
            (q.val.private' x.val y.val dIn
              (q.property.1.symm ▸ x.property) (q.property.1.symm ▸ y.property) hclose) ha).2
        intro analyst n
        let p := fixedSlotProtocol (fun (x : ValidInput domain) (q : CompatibleQuery domain metric A) =>
          (q.val.eval x.val).law) (measurementFilter_normalized domain metric) (slotAdmits domain metric dIn) slots
        have hbound := fixedSlots_view_bound g _ (measurementFilter_normalized domain metric)
          (slotAdmits domain metric dIn) slots hs x y hcost analyst n
        have hprofile := total.profile_sound (composeSlots_valid g slots hs)
          (p.view x analyst n) (p.view y analyst n)
          (p.view_probability x analyst n) (p.view_probability y analyst n) hbound
        simpa [guarantee,PrivacyGuarantee.Holds,DirectionalGuarantee.Holds,OptionalHolds] using hprofile
      · simp [hd] at hbudget }

end

end OpenDP.PLD
