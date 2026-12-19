module

public import OpenDP.AdaptiveRenyi
public import OpenDP.ConcurrentDP

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

/-- Compare two budget protocols with the same public admission policy.
    A per-charge lower bound on retained mass gives one comparison
    protocol for all analysts and horizons, not a family of view witnesses. -/
theorem budgetProtocol_run_dominates (reply : X → Q → Law A) (good : Y → Q → Law A)
    (hp : ∀ x q, (reply x q).IsProbability) (hg : ∀ y q, (good y q).IsProbability)
    (admit : R → Q → Option R) (initial : R) (x : X) (y : Y)
    (weight : R → ℝ≥0∞) (valid : R → Prop)
    (bounded : ∀ r, valid r → weight r ≤ 1)
    (charge : ∀ r q next, valid r → admit r q = some next → valid next ∧
      ∃ w : ℝ≥0∞, weight r ≤ w * weight next ∧ ∀ a, w * good y q a ≤ reply x q a)
    (analyst : Analyst Q (Option A)) (n : Nat) (r : R) (hr : valid r)
    (history : History Q (Option A)) (out : History Q (Option A)) :
    weight r * (budgetProtocol good hg admit initial).run y analyst n r history out ≤
      (budgetProtocol reply hp admit initial).run x analyst n r history out := by
  let p := budgetProtocol reply hp admit initial
  let g := budgetProtocol good hg admit initial
  have stop (r : R) (hr : valid r) (h : History Q (Option A)) :
      weight r * Law.dirac h out ≤ Law.dirac h out := by
    simpa only [one_mul] using mul_le_mul' (bounded r hr) (le_refl (Law.dirac h out))
  induction n generalizing r history with
  | zero => exact stop r hr history
  | succ n ih =>
    change weight r * (match analyst history with
      | none => Law.dirac history
      | some q => (g.step y r q).bind (fun (s,a) => g.run y analyst n s ((q,a)::history))) out ≤
      (match analyst history with
      | none => Law.dirac history
      | some q => (p.step x r q).bind (fun (s,a) => p.run x analyst n s ((q,a)::history))) out
    dsimp only [g,p]
    cases hq : analyst history with
    | none => exact stop r hr history
    | some q =>
      cases hc : admit r q with
      | none =>
        simp only [budgetProtocol,hc,Law.dirac_bind]
        exact ih r hr ((q,none)::history)
      | some next =>
        simp only [budgetProtocol,hc,Law.push_bind]
        obtain ⟨hn,w,hw,localDom⟩ := charge r q next hr hc
        change weight r * (∑' a, good y q a * g.run y analyst n next ((q,some a)::history) out) ≤
          ∑' a, reply x q a * p.run x analyst n next ((q,some a)::history) out
        rw [← ENNReal.tsum_mul_left]
        apply tsum_le_tsum
        intro a
        refine (mul_le_mul' hw le_rfl).trans ?_
        calc
          _ = (w * good y q a) * (weight next * g.run y analyst n next ((q,some a)::history) out) := by ac_rfl
          _ ≤ _ := mul_le_mul' (localDom a) (ih next hn ((q,some a)::history))

/-- Shared lift from fixed per-query good kernels to one good serial
    protocol. The retained mass is charged along the actual public
    transitions; the privacy core is checked on the good protocol. -/
theorem budgetProtocol_strongOfGood (reply : X → Q → Law A) (good : Bool → Q → Law A)
    (hp : ∀ x q, (reply x q).IsProbability) (hg : ∀ b q, (good b q).IsProbability)
    (admit : R → Q → Option R) (initial : R) (x y : X)
    (delta : R → Rat) (valid : R → Prop) (hi : valid initial)
    (hs : 0 ≤ delta initial ∧ delta initial < 1)
    (dom : ∀ r q next, valid r → admit r q = some next → valid next ∧
      ∃ w : ℝ≥0∞, 1 - slack (delta r) ≤ w * (1 - slack (delta next)) ∧
        (∀ a, w * good false q a ≤ reply x q a) ∧ (∀ a, w * good true q a ≤ reply y q a))
    (core : Law (History Q (Option A)) → Law (History Q (Option A)) → Prop)
    (sound : ∀ h n, core ((budgetProtocol good hg admit initial).run false h n initial [])
      ((budgetProtocol good hg admit initial).run true h n initial [])) :
    (budgetProtocol reply hp admit initial).StrongMixture x y (delta initial) core := by
  let g := budgetProtocol good hg admit initial
  refine ⟨hs.1,hs.2,g,fun h n => ⟨?_,?_,?_⟩⟩
  · simp only [g,Protocol.view,budgetProtocol,Law.dirac_bind]
    exact budgetProtocol_run_dominates reply good hp hg admit initial x false (fun r => 1-slack (delta r)) valid
      (fun _ _ => tsub_le_self) (by
        intro r q t hr ch
        obtain ⟨ht,w,weight,left,_⟩ := dom r q t hr ch
        exact ⟨ht,w,weight,left⟩) h n initial hi []
  · simp only [g,Protocol.view,budgetProtocol,Law.dirac_bind]
    exact budgetProtocol_run_dominates reply good hp hg admit initial y true (fun r => 1-slack (delta r)) valid
      (fun _ _ => tsub_le_self) (by
        intro r q t hr ch
        obtain ⟨ht,w,weight,_,right⟩ := dom r q t hr ch
        exact ⟨ht,w,weight,right⟩) h n initial hi []
  · simpa only [g,Protocol.view,budgetProtocol,Law.dirac_bind] using sound h n

/-- A bounded adaptive approximate-DP budget has one common good
    protocol at the declared slack. Only queries that can be admitted
    need local DP evidence; the good kernels are selected before any
    analyst, horizon, or realized admission trace. -/
theorem budgetProtocol_strongDP (reply : X → Q → Law A)
    (hp : ∀ x q, (reply x q).IsProbability) (admit : R → Q → Option R) (initial : R)
    (eps delta : R → Rat) (cost : Q → Rat × Rat) (valid : R → Prop)
    (hv : ∀ r, valid r → 0 ≤ eps r ∧ 0 ≤ delta r ∧ delta r < 1)
    (x y : X)
    (localCost : ∀ q, (∃ r next, valid r ∧ admit r q = some next) →
      0 ≤ (cost q).1 ∧ 0 ≤ (cost q).2 ∧ (cost q).2 < 1 ∧
        ApproxDPBound (cost q).1 (cost q).2 (reply x q) (reply y q))
    (charge : ∀ r q next, valid r → admit r q = some next → valid next ∧
      (cost q).1+eps next ≤ eps r ∧ productSlack (cost q).2 (delta next) ≤ delta r)
    (hi : valid initial) :
    (budgetProtocol reply hp admit initial).StrongMixture x y (delta initial)
      (PureRatioBound (ENNReal.ofReal (Real.exp (eps initial : ℝ)))) := by
  classical
  have kernels (q : Q) : ∃ u v : Law A, u.IsProbability ∧ v.IsProbability ∧
      ((∃ r next, valid r ∧ admit r q = some next) →
        PureRatioBound (ENNReal.ofReal (Real.exp ((cost q).1 : ℝ))) u v ∧
        (∀ a, (1-slack (cost q).2)*u a ≤ reply x q a) ∧
        (∀ a, (1-slack (cost q).2)*v a ≤ reply y q a)) := by
    by_cases h : ∃ r next, valid r ∧ admit r q = some next
    · obtain ⟨he,hd,strict,dp⟩ := localCost q h
      have mix := WithMixture.of_approxDP _ _ _ _ he hd strict (hp x q) (hp y q) dp
      obtain ⟨u,v,hu,hv,core,du,dv⟩ := WithMixture.good _ _ _ _ mix (hp x q) (hp y q) strict
      exact ⟨u,v,hu,hv,fun _ => ⟨core,du,dv⟩⟩
    · exact ⟨reply x q,reply y q,hp x q,hp y q,fun a => (h a).elim⟩
  choose u v hu hv' hk using kernels
  let good : Bool → Q → Law A := fun b q => if b then v q else u q
  have hg (b : Bool) (q : Q) : (good b q).IsProbability := by cases b <;> first | exact hu q | exact hv' q
  apply budgetProtocol_strongOfGood reply good hp hg admit initial x y delta valid hi (hv _ hi).2
  · intro r q next hr ch
    obtain ⟨hn,_,hs⟩ := charge r q next hr ch
    have h : ∃ r next, valid r ∧ admit r q = some next := ⟨r,next,hr,ch⟩
    obtain ⟨_,hd,strict,_⟩ := localCost q h
    refine ⟨hn,1-slack (cost q).2,?_,(hk q h).2.1,(hk q h).2.2⟩
    rw [← productSlack_weight _ _ hd strict.le (hv _ hn).2.1 (hv _ hn).2.2.le]
    exact tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (by exact_mod_cast hs)) _
  · intro h n a
    exact budgetProtocol_run_pureDP good hg admit initial eps valid (fun r hr => (hv r hr).1) false true
      (fun r q next hr ch =>
        let ⟨hn,he,_⟩ := charge r q next hr ch
        ⟨(cost q).1,hn,(hk q ⟨r,next,hr,ch⟩).1,he⟩) h n initial hi [] a

/-- A bounded adaptive zCDP filter has a single good protocol obtained
    by picking one good kernel per supported query. The budget state
    and all rejection decisions are unchanged. Queries not admitted by
    any valid state need no mixture evidence. -/
theorem budgetProtocol_strongZCDP (reply : X → Q → Law A)
    (hp : ∀ x q, (reply x q).IsProbability) (admit : R → Q → Option R) (initial : R)
    (remaining : R → ZCDPRepresentation) (cost : Q → ZCDPRepresentation) (valid : R → Prop)
    (hv : ∀ r, valid r → 0 ≤ (remaining r).rho ∧
      0 ≤ (remaining r).delta ∧ (remaining r).delta < 1)
    (x y : X)
    (localCost : ∀ q, (∃ r next, valid r ∧ admit r q = some next) →
      (cost q).delta < 1 ∧ (cost q).Holds (reply x q) (reply y q))
    (charge : ∀ r q next, valid r → admit r q = some next → valid next ∧
      (cost q).rho+(remaining next).rho ≤ (remaining r).rho ∧
      productSlack (cost q).delta (remaining next).delta ≤ (remaining r).delta)
    (hi : valid initial) :
    (budgetProtocol reply hp admit initial).StrongMixture x y (remaining initial).delta
      (ZCDP.Holds (remaining initial).rho) := by
  classical
  have kernels (q : Q) : ∃ u v : Law A, u.IsProbability ∧ v.IsProbability ∧
      ((∃ r next, valid r ∧ admit r q = some next) →
        ZCDP.Holds (cost q).rho u v ∧
        (∀ a, (1-slack (cost q).delta)*u a ≤ reply x q a) ∧
        (∀ a, (1-slack (cost q).delta)*v a ≤ reply y q a)) := by
    by_cases h : ∃ r next, valid r ∧ admit r q = some next
    · obtain ⟨strict,law⟩ := localCost q h
      obtain ⟨u,v,hu,hv,core,du,dv⟩ := WithMixture.good _ _ _ _ law.2 (hp x q) (hp y q) strict
      exact ⟨u,v,hu,hv,fun _ => ⟨core,du,dv⟩⟩
    · exact ⟨reply x q,reply y q,hp x q,hp y q,fun a => (h a).elim⟩
  choose u v hu hv' hk using kernels
  let good : Bool → Q → Law A := fun b q => if b then v q else u q
  have hg (b : Bool) (q : Q) : (good b q).IsProbability := by cases b <;> first | exact hu q | exact hv' q
  apply budgetProtocol_strongOfGood reply good hp hg admit initial x y (fun r => (remaining r).delta) valid hi (hv _ hi).2
  · intro r q next hr hc
    obtain ⟨hn,_,hs⟩ := charge r q next hr hc
    have h : ∃ r next, valid r ∧ admit r q = some next := ⟨r,next,hr,hc⟩
    have hm := (localCost q h).2.2
    refine ⟨hn,1-slack (cost q).delta,?_,(hk q h).2.1,(hk q h).2.2⟩
    rw [← productSlack_weight _ _ hm.1 hm.2.1 (hv next hn).2.1 (hv next hn).2.2.le]
    exact tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (by exact_mod_cast hs)) _
  · intro analyst n
    have h := budgetProtocol_run_approxZCDP good hg admit initial
      (fun r => ⟨(remaining r).rho,0⟩) valid
      (fun r hr => ⟨(hv r hr).1,le_rfl,by change (0 : Rat) ≤ 1; decide⟩) false true (by
        intro r q next hr hc
        obtain ⟨hn,he,_⟩ := charge r q next hr hc
        have core := (hk q ⟨r,next,hr,hc⟩).1
        refine ⟨⟨(cost q).rho,0⟩,hn,⟨core.1,le_rfl,by change (0 : Rat) ≤ 1; decide,?_⟩,he,?_⟩
        · simpa only [ite_true,good,Bool.false_eq_true,ite_false] using core
        · simp [productSlack]) analyst n initial hi []
    simpa only [ZCDPRepresentation.Holds,WithMixture,ite_true,true_and] using h.2.2.2

end OpenDP
