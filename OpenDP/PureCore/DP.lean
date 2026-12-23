module

public import OpenDP.PureCore.Accountant

@[expose] public section

open scoped ENNReal
open FloatLib.Floats.Formats.BinaryInterchange

namespace OpenDP.PureCore

set_option warningAsError true

/-- Additive pure-DP accounting. The same closure theorem applies to a
    decrementing filter and to a fixed list of allocations. Policy and
    potential depend only on public costs, never on samplers or inputs. -/
structure DPAccountant where
  State : Type
  initial : State
  remaining : State → Rat
  charge : State → Rat → Option State
  nonnegative : ∀ s, 0 ≤ remaining s
  charge_sound : ∀ s c next, charge s c = some next → c + remaining next ≤ remaining s

theorem filterCharge_sound (r e next : Rat) (hc : pureDPCharge r (some e) = some next) :
    0 ≤ next ∧ e + next ≤ r := by
  by_cases hfit : 0 ≤ e ∧ e ≤ r
  · simp [pureDPCharge, hfit] at hc
    subst next
    exact ⟨sub_nonneg.mpr hfit.2,by simp⟩
  · simp [pureDPCharge, hfit] at hc

/-- A running pure-DP filter. -/
def dpFilter (budget : Rat) (h : 0 ≤ budget) : DPAccountant where
  State := { r : Rat // 0 ≤ r }
  initial := ⟨budget,h⟩
  remaining := Subtype.val
  charge r e := (pureDPCharge r.val (some e)).pbind fun next hnext =>
    some ⟨next,(filterCharge_sound _ _ _ hnext).1⟩
  nonnegative r := r.property
  charge_sound r e next hc := by
    obtain ⟨t,hs,hnext⟩ := Option.pbind_eq_some_iff.mp hc
    have ht : t = next.val := congrArg Subtype.val (Option.some.inj hnext)
    exact ht ▸ (filterCharge_sound _ _ _ hs).2

theorem fixedCharge_sound (slots : List Rat) (h : ∀ e ∈ slots, 0 ≤ e) (e : Rat)
    (next : List Rat) (hc : fixedBudgetCharge slots (some e) = some next) :
    (∀ t ∈ next, 0 ≤ t) ∧ e + next.sum ≤ slots.sum := by
  obtain ⟨slot, rfl, hfit⟩ := fixedSlotCharge_sound _ _ _ _ hc
  have le : e ≤ slot := (of_decide_eq_true hfit).2
  exact ⟨fun t ht => h t (List.mem_cons_of_mem _ ht),by simpa using le⟩

/-- Fixed allocations consume one slot and discard any unused capacity. -/
def dpFixed (slots : List Rat) (h : ∀ e ∈ slots, 0 ≤ e) : DPAccountant where
  State := { s : List Rat // ∀ e ∈ s, 0 ≤ e }
  initial := ⟨slots,h⟩
  remaining := fun s => s.val.sum
  charge s e := (fixedBudgetCharge s.val (some e)).pbind fun next hnext =>
    some ⟨next,(fixedCharge_sound _ s.property _ _ hnext).1⟩
  nonnegative s := List.sum_nonneg s.property
  charge_sound s e next hc := by
    obtain ⟨t,hs,hnext⟩ := Option.pbind_eq_some_iff.mp hc
    have ht : t = next.val := congrArg Subtype.val (Option.some.inj hnext)
    exact ht ▸ (fixedCharge_sound _ s.property _ _ hs).2

theorem pureDP_privacy (p : Protocol X Q A) (x y : X) (e : Rat) (he : 0 ≤ e)
    (bound : ∀ analyst n, PureRatioBound (ENNReal.ofReal (Real.exp (e : ℝ)))
      (p.view x analyst n) (p.view y analyst n) ∧
      PureRatioBound (ENNReal.ofReal (Real.exp (e : ℝ))) (p.view y analyst n) (p.view x analyst n)) :
    RosterLeafPrivacy p x y (.pureDP (Numerics.roundUp e)) := by
  let field : DirectionalGuarantee := { approxDP := some ⟨Numerics.roundUp e,0⟩ }
  have fields (rev : Bool) : (renyiOperand (.symmetric field) rev).approxDP = field.approxDP ∧
      (renyiOperand (.symmetric field) rev).renyi = none ∧
      ∀ z, (renyiOperand (.symmetric field) rev).zcdp = some z → z.delta = 0 := by
    cases h : field.pureBound with
    | none => cases rev <;> simp [renyiOperand, PrivacyGuarantee.withPureZCDP, PrivacyGuarantee.symmetric, h, field]
    | some r => cases rev <;> simp [renyiOperand, PrivacyGuarantee.withPureZCDP, PrivacyGuarantee.symmetric, h, field]
  refine ⟨?_,?_,?_,?_⟩
  · intro analyst n
    obtain ⟨f,r⟩ := bound analyst n
    have approx (u v : Law (History Q A)) (h : PureRatioBound (ENNReal.ofReal (Real.exp (e : ℝ))) u v) :
        (⟨Numerics.roundUp e,0⟩ : ApproxDP).Holds u v :=
      ApproxDPBound.roundUp e 0 u v he le_rfl (by decide)
        (fun event => (PureRatioBound.mass _ _ _ h event).trans (le_add_right le_rfl))
    simpa [PrivacyGuarantee.Holds, DirectionalGuarantee.Holds, PrivacyGuarantee.pureDP,
      DirectionalGuarantee.pureDP, PrivacyGuarantee.symmetric, OptionalHolds] using
      And.intro (approx _ _ f) (approx _ _ r)
  · intro rev b _ hb _ hp
    change (renyiOperand (.symmetric field) rev).approxDP = some b at hb
    rw [(fields rev).1] at hb
    change some (⟨Numerics.roundUp e,0⟩ : ApproxDP) = some b at hb
    cases Option.some.inj hb
    exact (lt_irrefl _ hp).elim
  · intro rev b hb
    change (renyiOperand (.symmetric field) rev).renyi = some b at hb
    rw [(fields rev).2.1] at hb
    contradiction
  · intro rev b hb hp
    rw [(fields rev).2.2 b hb] at hp
    exact (lt_irrefl _ hp).elim

/-- The exact pure ratio bound over the concurrent registry, from charges
    of a pure-DP accountant. Both directions, for every analyst. -/
theorem DPAccountant.concurrent_bound.{ui, ur, uq, us} (a : DPAccountant) {I : Type ui}
    {R : Type ur} {X A : Type} {Q : Type uq} (child : I → Protocol.{uq, us} X Q A) (x y : X)
    (g : I → Option PrivacyGuarantee) (admit : R → I → Option R) (start : R)
    (project : R → a.State) (hstart : project start = a.initial)
    (hadmit : ∀ r i next, admit r i = some next → ∃ gi c, g i = some gi ∧
      gi.finitePureCost = some c ∧ a.charge (project r) c = some (project next))
    (leaf : ∀ i gi, g i = some gi → CanAdmit admit i → RosterLeafPrivacy (child i) x y gi)
    (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    PureRatioBound (ENNReal.ofReal (Real.exp ((a.remaining a.initial : Rat) : ℝ)))
      ((concurrentProtocol child admit start).view x analyst n)
      ((concurrentProtocol child admit start).view y analyst n) ∧
    PureRatioBound (ENNReal.ofReal (Real.exp ((a.remaining a.initial : Rat) : ℝ)))
      ((concurrentProtocol child admit start).view y analyst n)
      ((concurrentProtocol child admit start).view x analyst n) := by
  let factor := fun r : Rat => ENNReal.ofReal (Real.exp (r : ℝ))
  let cost := fun i => ((g i).bind PrivacyGuarantee.finitePureCost).getD 0
  have charged (r : R) (i : I) (next : R) (h : admit r i = some next) :
      ∃ gi c, g i = some gi ∧ gi.finitePureCost = some c ∧ cost i = c ∧
        a.charge (project r) c = some (project next) := by
    obtain ⟨gi,c,hg,hc,hr⟩ := hadmit r i next h
    exact ⟨gi,c,hg,hc,by simp [cost,hg,hc],hr⟩
  have bound (rev : Bool) (h : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :=
    concurrent_exactPureDP child (if rev then y else x) (if rev then x else y)
      (fun i => factor (cost i)) (fun s => factor (a.remaining (project s))) admit start
      (fun _ => True) trivial (by
        intro s _
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by exact_mod_cast a.nonnegative _)))
      (by
        intro s i next _ hs
        obtain ⟨_,c,_,_,hcost,hcharge⟩ := charged s i next hs
        have hle := a.charge_sound _ _ _ hcharge
        refine ⟨trivial,?_⟩
        simp only [hcost, factor, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by exact_mod_cast hle)))
      (by
        rintro i ⟨s,next,hs⟩ h n
        obtain ⟨gi,c,hg,hc,hcost,_⟩ := charged s i next hs
        have priv := leaf i gi hg ⟨s,next,hs⟩
        have hb := (gi.finitePureCost_sound _ _ (priv.views h n) c hc).2
        rw [hcost]
        cases rev
        · exact hb.1
        · exact hb.2) h n
  rw [hstart] at bound
  exact ⟨bound false analyst n, bound true analyst n⟩

/-- Pure-DP instance of the accountant interface. The closure proof is
    the exact pure ratio bound over the concurrent registry. -/
def DPAccountant.toAccountant.{ui, ur, uq, us} (a : DPAccountant) : Accountant.{ui, ur, uq, us} where
  Cost := Rat
  State := a.State
  initial := a.initial
  cost := PrivacyGuarantee.finitePureCost
  charge := a.charge
  guarantee := .pureDP (Numerics.roundUp (a.remaining a.initial))
  sound := by
    intro I R X A Q child x y g admit start project hstart hadmit leaf
    exact pureDP_privacy _ x y _ (a.nonnegative _)
      (a.concurrent_bound child x y g admit start project hstart hadmit leaf)

/-- A protocol is its own good protocol: if a core holds between its
    views at `x` and `y`, it holds as a strong mixture at any slack. -/
theorem _root_.OpenDP.Protocol.strongMixture_self.{uq, us} {X A : Type} {Q : Type uq} (p : Protocol.{uq, us} X Q A)
    (x y : X) (delta : Rat) (core : Law (History Q A) → Law (History Q A) → Prop)
    (hd : 0 ≤ delta) (hd1 : delta < 1)
    (h : ∀ analyst n, core (p.view x analyst n) (p.view y analyst n)) :
    p.StrongMixture x y delta core := by
  refine ⟨hd, hd1, p.pairAt x y, fun analyst n => ⟨fun t => ?_, fun t => ?_, ?_⟩⟩
  · rw [Protocol.pairAt_view]
    exact mul_le_of_le_one_left (by positivity) tsub_le_self
  · rw [Protocol.pairAt_view]
    exact mul_le_of_le_one_left (by positivity) tsub_le_self
  · rw [Protocol.pairAt_view, Protocol.pairAt_view]
    exact h analyst n

/-- Exact pure ratio bounds give the contract at approximate DP with any
    slack `d < 1`. With `d = 0` this is `pureDP_privacy`. -/
theorem approxDP_privacy {X A : Type} {Q : Type u} (p : Protocol X Q A) (x y : X) (e d : Rat)
    (he : 0 ≤ e) (hd : 0 ≤ d) (strict : d < 1)
    (bound : ∀ analyst n, PureRatioBound (ENNReal.ofReal (Real.exp (e : ℝ)))
      (p.view x analyst n) (p.view y analyst n) ∧
      PureRatioBound (ENNReal.ofReal (Real.exp (e : ℝ))) (p.view y analyst n) (p.view x analyst n)) :
    RosterLeafPrivacy p x y (.symmetric {approxDP := some ⟨Numerics.roundUp e,d⟩}) := by
  have forward := p.strongMixture_self x y d _ hd strict fun a n => (bound a n).1
  have reverse := p.strongMixture_self y x d _ hd strict fun a n => (bound a n).2
  let a : DirectionalGuarantee := {approxDP := some ⟨Numerics.roundUp e,d⟩}
  have fields (rev : Bool) : (renyiOperand (.symmetric a) rev).approxDP = a.approxDP ∧
      (renyiOperand (.symmetric a) rev).renyi = none ∧
      ∀ z, (renyiOperand (.symmetric a) rev).zcdp = some z → z.delta = 0 := by
    cases h : a.pureBound with
    | none => cases rev <;> simp [renyiOperand,PrivacyGuarantee.withPureZCDP,PrivacyGuarantee.symmetric,h,a]
    | some r => cases rev <;> simp [renyiOperand,PrivacyGuarantee.withPureZCDP,PrivacyGuarantee.symmetric,h,a]
  refine ⟨?_,?_,?_,?_⟩
  · intro analyst n
    have f := WithMixture.approxDP_of_pureRatio e d _ _ (forward.view p x y d _ analyst n) strict
    have r := WithMixture.approxDP_of_pureRatio e d _ _ (reverse.view p y x d _ analyst n) strict
    simpa [PrivacyGuarantee.Holds,DirectionalGuarantee.Holds,PrivacyGuarantee.symmetric,OptionalHolds] using
      And.intro (f.roundUp e d _ _ he hd strict.le) (r.roundUp e d _ _ he hd strict.le)
  · intro rev b t present decoded _ _
    rw [(fields rev).1] at present
    change some (⟨Numerics.roundUp e,d⟩ : ApproxDP) = some b at present
    cases Option.some.inj present
    have round : e ≤ t := by
      have ht := Model.Algebraic.toReal_of_toRat?_eq_some decoded
      have hf := Model.Algebraic.isFinite_of_toRat?_eq_some decoded
      have hh := Numerics.roundUp_sound e
      rw [Model.toEReal_eq_coe_toReal_of_isFinite _ hf,ht] at hh
      exact_mod_cast (EReal.coe_le_coe_iff.mp hh)
    have good : p.StrongMixture (if rev then y else x) (if rev then x else y) d
        (PureRatioBound (ENNReal.ofReal (Real.exp (e : ℝ)))) := by cases rev <;> assumption
    apply Protocol.StrongMixture.imp _ _ _ _ _ _ good
    intro u v _ _ hb out
    exact (hb out).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by exact_mod_cast round))) le_rfl)
  · intro rev b present
    rw [(fields rev).2.1] at present
    contradiction
  · intro rev b present pos
    rw [(fields rev).2.2 b present] at pos
    exact (lt_irrefl _ pos).elim

/-- A pure-DP accountant read as approximate DP with slack `d`: the same
    charges, the guarantee `(ε, d)`. An approximate-DP budget is spent
    in pure DP only, so its δ is slack the accountant does not use. -/
def DPAccountant.toApproxAccountant.{ui, ur, uq, us} (a : DPAccountant) (d : Rat) (hd : 0 ≤ d)
    (strict : d < 1) : Accountant.{ui, ur, uq, us} where
  Cost := Rat
  State := a.State
  initial := a.initial
  cost := PrivacyGuarantee.finitePureCost
  charge := a.charge
  guarantee := .symmetric {approxDP := some ⟨Numerics.roundUp (a.remaining a.initial),d⟩}
  sound := by
    intro I R X A Q child x y g admit start project hstart hadmit leaf
    exact approxDP_privacy _ x y _ d (a.nonnegative _) hd strict
      (a.concurrent_bound child x y g admit start project hstart hadmit leaf)

end OpenDP.PureCore
