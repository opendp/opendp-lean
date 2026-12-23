module

public import OpenDP.ConcurrentProduct

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

/-- Run one protocol at either of two fixed inputs. -/
def Protocol.pairAt (p : Protocol X Q A) (x y : X) : Protocol Bool Q A where
  State := p.State
  init b := p.init (bif b then y else x)
  step b := p.step (bif b then y else x)
  init_probability _ := p.init_probability _
  step_probability _ := p.step_probability _

theorem Protocol.pairAt_run (p : Protocol X Q A) (x y : X) (b : Bool)
    (analyst : Analyst Q A) : ∀ n s history,
    (p.pairAt x y).run b analyst n s history = p.run (bif b then y else x) analyst n s history
  | 0, _, _ => rfl
  | n+1, s, history => by
    simp only [Protocol.run]
    cases analyst history with
    | none => rfl
    | some q =>
      simp only [Protocol.pairAt_run p x y b analyst n]
      rfl

theorem Protocol.pairAt_view (p : Protocol X Q A) (x y : X) (b : Bool)
    (analyst : Analyst Q A) (n : Nat) :
    (p.pairAt x y).view b analyst n = p.view (bif b then y else x) analyst n := by
  simp only [Protocol.view, Protocol.pairAt_run]
  rfl

/-- Zero slack needs no new good protocol: the protocol itself is one. -/
theorem Protocol.StrongMixture.ofViews (p : Protocol X Q A) (x y : X)
    (core : Law (History Q A) → Law (History Q A) → Prop)
    (h : ∀ analyst n, core (p.view x analyst n) (p.view y analyst n)) :
    p.StrongMixture x y 0 core := by
  refine ⟨le_rfl, by norm_num, p.pairAt x y, fun analyst n => ⟨?_,?_,?_⟩⟩
  · intro out
    simp [Protocol.pairAt_view, slack]
  · intro out
    simp [Protocol.pairAt_view, slack]
  · simpa [Protocol.pairAt_view] using h analyst n

/-- A leaf's scalar approximate-zCDP cost has a mechanism-level witness in
    each direction. Zero-slack fields use the protocol itself; positive
    slack uses the leaf's own mixture witness. -/
theorem RosterLeafPrivacy.strongZCDP {X A : Type} {Q : Type u} {p : Protocol X Q A} {x y : X} {g : PrivacyGuarantee}
    (leaf : RosterLeafPrivacy p x y g) (c : Rat × Rat)
    (hc : g.approxZCDPScalarCost = some c) (lt : c.2 < 1) (rev : Bool) :
    p.StrongMixture (if rev then y else x) (if rev then x else y) c.2 (ZCDP.Holds c.1) := by
  cases hf : g.withPureZCDP.forward.zcdp with
  | none => simp [PrivacyGuarantee.approxZCDPScalarCost, PrivacyGuarantee.approxZCDPCost, hf] at hc
  | some f =>
  cases hr : g.withPureZCDP.reverse.zcdp with
  | none => simp [PrivacyGuarantee.approxZCDPScalarCost, PrivacyGuarantee.approxZCDPCost, hf, hr] at hc
  | some r =>
  have hce : c = (max f.rho r.rho, max f.delta r.delta) := by
    simp [PrivacyGuarantee.approxZCDPScalarCost, PrivacyGuarantee.approxZCDPCost, hf, hr] at hc
    exact hc.symm
  subst c
  let b := if rev then r else f
  have hb : (renyiOperand g rev).zcdp = some b := by
    cases rev <;> simp [renyiOperand, b, hf, hr]
  have hrho : b.rho ≤ max f.rho r.rho := by
    cases rev <;> simp [b]
  have hdelta : b.delta ≤ max f.delta r.delta := by
    cases rev <;> simp [b]
  -- Every view satisfies the directional field.
  have field (analyst : Analyst Q A) (n : Nat) :
      b.Holds (p.view (if rev then y else x) analyst n) (p.view (if rev then x else y) analyst n) := by
    have h := g.withPureZCDP_sound _ _ (leaf.views analyst n)
      (p.view_probability x analyst n) (p.view_probability y analyst n)
    cases rev
    · exact h.1.2.2.2.1 f hf
    · exact h.2.2.2.2.1 r hr
  have nonneg : 0 ≤ b.delta := (field (fun _ => none) 0).2.1
  by_cases pos : 0 < b.delta
  · have strong := leaf.zcdp rev b hb pos (lt_of_le_of_lt hdelta lt)
    exact (Protocol.StrongMixture.imp _ _ _ _ _ _ strong
      (fun u v _ _ h => ZCDP.weaken _ _ _ _ h hrho)).weakenSlack _ _ _ _ _ _ hdelta lt
  · have zero : b.delta = 0 := le_antisymm (not_lt.mp pos) nonneg
    have exact := Protocol.StrongMixture.ofViews p (if rev then y else x) (if rev then x else y)
      (ZCDP.Holds (max f.rho r.rho)) (fun analyst n => by
        have h := (field analyst n).2
        simp only [WithMixture, zero, ite_true] at h
        exact ZCDP.weaken _ _ _ _ h.2.2 hrho)
    exact exact.weakenSlack _ _ _ _ _ _ (zero ▸ hdelta) lt

/-- A symmetric zCDP cap exposes the same good protocol for all orders
    in each direction. Pure promotion cannot replace the existing field. -/
theorem rosterLeaf_of_scalarZCDP {X A : Type} {Q : Type u} (p : Protocol X Q A)
    (x y : X) (budget : Rat × Rat) (nonneg : 0 ≤ budget.1)
    (forward : p.StrongMixture x y budget.2 (ZCDP.Holds budget.1))
    (reverse : p.StrongMixture y x budget.2 (ZCDP.Holds budget.1)) :
    RosterLeafPrivacy p x y (.symmetric {zcdp := some ⟨budget.1,budget.2⟩}) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro analyst n
    simpa [PrivacyGuarantee.Holds,PrivacyGuarantee.symmetric,DirectionalGuarantee.Holds,OptionalHolds,
      ZCDPRepresentation.Holds] using
      And.intro (And.intro nonneg (Protocol.StrongMixture.view _ _ _ _ _ forward analyst n))
        (And.intro nonneg (Protocol.StrongMixture.view _ _ _ _ _ reverse analyst n))
  · intro rev b e present
    cases rev <;> simp [renyiOperand,PrivacyGuarantee.withPureZCDP,PrivacyGuarantee.symmetric,
      DirectionalGuarantee.pureBound] at present
  · intro rev b present
    cases rev <;> simp [renyiOperand,PrivacyGuarantee.withPureZCDP,PrivacyGuarantee.symmetric,
      DirectionalGuarantee.pureBound] at present
  · intro rev b present _ _
    cases rev <;>
      simp [renyiOperand,PrivacyGuarantee.withPureZCDP,PrivacyGuarantee.symmetric,
        DirectionalGuarantee.pureBound] at present <;>
      subst b <;> first | exact forward | exact reverse

end OpenDP
