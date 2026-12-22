module

public import OpenDP.PureCore.DP

@[expose] public section

open scoped ENNReal

namespace OpenDP.PureCore

set_option warningAsError true

/-- Approximate-zCDP accounting in scalar coordinates `(ρ, δ)`. Costs add in
    `ρ`; good masses multiply in `δ`. The same closure theorem covers a
    decrementing filter and a fixed list of allocations. -/
structure ZCDPAccountant where
  State : Type
  initial : State
  remaining : State → Rat × Rat
  charge : State → Rat × Rat → Option State
  valid : ∀ s, 0 ≤ (remaining s).1 ∧ 0 ≤ (remaining s).2 ∧ (remaining s).2 ≤ 1
  strict : (remaining initial).2 < 1
  charge_sound : ∀ s c next, charge s c = some next →
    (0 ≤ c.2 ∧ c.2 < 1) ∧ c.1 + (remaining next).1 ≤ (remaining s).1 ∧
      productSlack c.2 (remaining next).2 ≤ (remaining s).2

theorem scalarBudgetCharge_cost (r c next : Rat × Rat) (h : scalarBudgetCharge r c = some next) :
    0 ≤ c.2 ∧ c.2 < 1 := by
  unfold scalarBudgetCharge at h
  split at h
  next hc => exact ⟨hc.2.2.1, lt_of_le_of_lt hc.2.2.2.1 hc.2.2.2.2⟩
  next => contradiction

/-- A running approximate-zCDP filter. -/
def zcdpFilter (budget : Rat × Rat) (h : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1) :
    ZCDPAccountant where
  State := { r : Rat × Rat // 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.2 ≤ 1 }
  initial := ⟨budget, h.1, h.2.1, h.2.2.le⟩
  remaining := Subtype.val
  charge r c := (scalarBudgetCharge r.val c).pbind fun next hnext =>
    some ⟨next, (scalarBudgetCharge_sound _ _ _ hnext).1⟩
  valid r := r.property
  strict := h.2.2
  charge_sound r c next hc := by
    obtain ⟨t,hs,hnext⟩ := Option.pbind_eq_some_iff.mp hc
    have ht : t = next.val := congrArg Subtype.val (Option.some.inj hnext)
    subst ht
    have sound := scalarBudgetCharge_sound _ _ _ hs
    exact ⟨scalarBudgetCharge_cost _ _ _ hs, sound.2.1.le, sound.2.2.le⟩

def zcdpSlotFits (slot c : Rat × Rat) : Bool :=
  decide (0 ≤ c.1 ∧ c.1 ≤ slot.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ slot.2)

/-- Fixed allocations consume one slot and discard any unused capacity. -/
def zcdpFixed (slots : List (Rat × Rat)) (h : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1) :
    ZCDPAccountant where
  State := { s : List (Rat × Rat) // ∀ b ∈ s, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1 }
  initial := ⟨slots, h⟩
  remaining s := scalarMixtureTotal s.val
  charge s c := (fixedSlotCharge zcdpSlotFits s.val c).pbind fun next hnext =>
    some ⟨next, by
      obtain ⟨b,hb,_⟩ := fixedSlotCharge_sound _ _ _ _ hnext
      exact fun t ht => s.property t (by simp [hb, ht])⟩
  valid s := scalarMixtureTotal_valid _ fun b hb =>
    ⟨(s.property b hb).1, (s.property b hb).2.1, (s.property b hb).2.2.le⟩
  strict := scalarMixtureTotal_lt_one _ fun b hb => (h b hb).2.2
  charge_sound s c next hc := by
    obtain ⟨t,hs,hnext⟩ := Option.pbind_eq_some_iff.mp hc
    have ht : t = next.val := congrArg Subtype.val (Option.some.inj hnext)
    subst ht
    obtain ⟨b,hb,fit⟩ := fixedSlotCharge_sound _ _ _ _ hs
    have fits := of_decide_eq_true fit
    have hslot := s.property b (by simp [hb])
    have sound := fixedScalarCharge_sound zcdpSlotFits id s.val next.val c
      (fun e he => ⟨(s.property e he).1, (s.property e he).2.1, (s.property e he).2.2.le⟩)
      (fun e i hi => ⟨(of_decide_eq_true hi).2.1, (of_decide_eq_true hi).2.2.2⟩) hs
    exact ⟨⟨fits.2.2.1, lt_of_le_of_lt fits.2.2.2 hslot.2.2⟩, sound.2.1, sound.2.2⟩

/-- One direction of the closure theorem. The good protocols come from
    `concurrent_strongRenyi`, chosen once per catalogue index, before the
    analyst, horizon or order is chosen. -/
theorem ZCDPAccountant.direction (a : ZCDPAccountant) {I R X A Q : Type}
    (child : I → Protocol X Q A) (x y : X)
    (g : I → Option PrivacyGuarantee) (admit : R → I → Option R) (start : R) (project : R → a.State)
    (hstart : project start = a.initial)
    (hadmit : ∀ r i next, admit r i = some next → ∃ gi c, g i = some gi ∧
      gi.approxZCDPScalarCost = some c ∧ a.charge (project r) c = some (project next))
    (strong : ∀ i gi c, g i = some gi → CanAdmit admit i → gi.approxZCDPScalarCost = some c →
      c.2 < 1 → (child i).StrongMixture x y c.2 (ZCDP.Holds c.1)) :
    (concurrentProtocol child admit start).StrongMixture x y (a.remaining a.initial).2
      (ZCDP.Holds (a.remaining a.initial).1) := by
  let J := { t : ℝ // 1 < t }
  let weight : J → ℝ := fun t => t.val*(t.val-1)
  have hw (t : J) : 0 ≤ weight t := mul_nonneg (by linarith [t.property]) (by linarith [t.property])
  let cost := fun i => ((g i).bind PrivacyGuarantee.approxZCDPScalarCost).getD (0,0)
  have charged (r : R) (i : I) (next : R) (h : admit r i = some next) :
      ∃ gi, g i = some gi ∧ gi.approxZCDPScalarCost = some (cost i) ∧
        a.charge (project r) (cost i) = some (project next) := by
    obtain ⟨gi,c,hg,hc,hr⟩ := hadmit r i next h
    have : cost i = c := by simp [cost,hg,hc]
    exact ⟨gi,hg,this ▸ hc,this ▸ hr⟩
  have mixture := concurrent_strongRenyi child x y (fun t : J => t.val) (fun _ => false)
    (fun t => t.property)
    (fun i t => ENNReal.ofReal (Real.exp (((cost i).1 : ℝ)*weight t)))
    (fun r t => ENNReal.ofReal (Real.exp (((a.remaining (project r)).1 : ℝ)*weight t)))
    (fun i => (cost i).2) (fun r => 1-slack (a.remaining (project r)).2)
    admit start (fun _ => True) (a.remaining a.initial).2 (a.valid _).2.1 a.strict trivial
    (by rw [hstart]) (fun _ _ => tsub_le_self)
    (by
      intro r _ t
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr
        (mul_nonneg (by exact_mod_cast (a.valid _).1) (hw t))))
    (by
      intro r i next _ h
      obtain ⟨_,_,_,hr⟩ := charged r i next h
      obtain ⟨hc,hsum,hslack⟩ := a.charge_sound _ _ _ hr
      exact ⟨trivial,
        scalarCharge_weight_le _ _ _ ⟨hc.1,hc.2.le⟩ ⟨(a.valid _).2.1,(a.valid _).2.2⟩ hslack,
        fun t => scalarCharge_exp_le _ _ _ (weight t) (hw t) hsum⟩)
    (by
      rintro i ⟨r,next,h⟩
      obtain ⟨gi,hg,hc,hr⟩ := charged r i next h
      have lt := (a.charge_sound _ _ _ hr).1.2
      apply Protocol.StrongMixture.imp _ _ _ _ _ _ (strong i gi (cost i) hg ⟨r,next,h⟩ hc lt)
      intro u v _ _ hz
      simpa only [weight, mul_assoc] using
        ZCDP.indexedRenyiBound (cost i).1 u v hz (fun t : J => t.val) (fun t => t.property))
  rw [hstart] at mixture
  apply Protocol.StrongMixture.imp _ _ _ _ _ _ mixture
  intro u v hu hv hb
  refine ⟨(a.valid _).1, fun out => ⟨Law.point_ne_top u hu out, Law.point_ne_top v hv out⟩, ?_⟩
  intro t ht
  simpa only [weight, mul_assoc, Bool.false_eq_true, ite_false] using hb ⟨t,ht⟩

/-- Approximate-zCDP instance of the accountant interface. Positive child
    slack is carried by each leaf's own mechanism-level witness. -/
def ZCDPAccountant.toAccountant (a : ZCDPAccountant) : Accountant where
  Cost := Rat × Rat
  State := a.State
  Report := Rat × Rat
  initial := a.initial
  cost := PrivacyGuarantee.approxZCDPScalarCost
  charge := a.charge
  total := scalarMixtureTotal
  guarantee := .symmetric { zcdp := some ⟨(a.remaining a.initial).1, (a.remaining a.initial).2⟩ }
  nonempty := Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  sound := by
    intro I R X A Q child x y g admit start project hstart hadmit leaf
    have direction (rev : Bool) := a.direction child (if rev then y else x) (if rev then x else y)
      g admit start project hstart hadmit
      (fun i gi c hg hi hc lt => (leaf i gi hg hi).strongZCDP c hc lt rev)
    exact rosterLeaf_of_scalarZCDP _ x y (a.remaining a.initial) (a.valid _).1
      (direction false) (direction true)

end OpenDP.PureCore
