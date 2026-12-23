module

public import OpenDP.PureCore.Budget
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Count

@[expose] public section

open scoped ENNReal
open FloatLib.Floats.Formats.BinaryInterchange

namespace OpenDP.PureCore

set_option warningAsError true

/-! # Rényi divergence grows with the order

`renyiMoment_order_le`: for a probability law `u`, the Rényi moment at
order `a` is at most the moment at a larger order `b`, raised to
`(a-1)/(b-1)`. So a bound `exp((b-1)ε)` at `b` gives `exp((a-1)ε)` at every
`a` in `(1, b]`. The proof is Hölder's inequality with exponents
`1/(1-t)` and `1/t`, `t = (a-1)/(b-1)`, on
`u^a v^(1-a) = u^(1-t) · (u^b v^(1-b))^t`. -/

/-- The pointwise factorization behind the order bound. -/
private theorem moment_factor (u v : ℝ≥0∞) (hu : u ≠ ⊤) {a b t : ℝ} (ha : 1 < a) (_hb : 1 < b)
    (ht0 : 0 < t) (ht1 : t < 1) (hab : a - 1 = t * (b - 1)) :
    u ^ a * v ^ (1 - a) = u ^ (1 - t) * (u ^ b * v ^ (1 - b)) ^ t := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ ht0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← mul_assoc]
  by_cases h0 : u = 0
  · subst h0
    rw [ENNReal.zero_rpow_of_pos (by linarith), ENNReal.zero_rpow_of_pos (by linarith)]
    simp
  · rw [← ENNReal.rpow_add _ _ h0 hu]
    congr 2 <;> nlinarith

theorem renyiMoment_order_le {A : Type*} (u v : A → ℝ≥0∞) (hu : ∑' z, u z = 1)
    {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∑' z, u z ^ a * v z ^ (1 - a) ≤ (∑' z, u z ^ b * v z ^ (1 - b)) ^ ((a - 1) / (b - 1)) := by
  have hb : 1 < b := lt_of_lt_of_le ha hab
  rcases hab.lt_or_eq with hlt | heq
  · let t := (a - 1) / (b - 1)
    have hb1 : 0 < b - 1 := by linarith
    have ht0 : 0 < t := div_pos (by linarith) hb1
    have ht1 : t < 1 := (div_lt_one hb1).mpr (by linarith)
    have hab' : a - 1 = t * (b - 1) := by simp only [t]; field_simp
    have hfin (z : A) : u z ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (hu ▸ le_tsum u z)
    let _ : MeasurableSpace A := ⊤
    have hpq : (1 / (1 - t)).HolderConjugate (1 / t) := by
      rw [Real.holderConjugate_iff]
      refine ⟨?_, ?_⟩
      · rw [lt_div_iff₀ (by linarith)]; linarith
      · simp only [one_div, inv_inv]; ring
    have holder := ENNReal.lintegral_mul_le_Lp_mul_Lq MeasureTheory.Measure.count hpq
      (f := fun z => u z ^ (1 - t)) (g := fun z => (u z ^ b * v z ^ (1 - b)) ^ t)
      measurable_from_top.aemeasurable measurable_from_top.aemeasurable
    simp only [MeasureTheory.lintegral_count' measurable_from_top, Pi.mul_apply] at holder
    have hp : (1 - t) * (1 / (1 - t)) = 1 := by field_simp
    have hq : t * (1 / t) = 1 := by field_simp
    have h1p : 1 / (1 / (1 - t)) = 1 - t := one_div_one_div _
    have h1q : 1 / (1 / t) = t := one_div_one_div _
    simp only [← ENNReal.rpow_mul, hp, hq, ENNReal.rpow_one, hu, ENNReal.one_rpow, one_mul,
      h1p, h1q] at holder
    calc ∑' z, u z ^ a * v z ^ (1 - a)
        = ∑' z, u z ^ (1 - t) * (u z ^ b * v z ^ (1 - b)) ^ t :=
          tsum_congr fun z => moment_factor _ _ (hfin z) ha hb ht0 ht1 hab'
      _ ≤ _ := holder
  · subst heq
    rw [div_self (by linarith), ENNReal.rpow_one]

/-- The moment bound of `(α, ε)`-RDP at one order. -/
def MomentBound (a e : Rat) (u v : Law B) : Prop :=
  ∑' z, u z ^ (a : ℝ) * v z ^ (1 - (a : ℝ)) ≤ ENNReal.ofReal (Real.exp ((e : ℝ) * ((a : ℝ) - 1)))

/-- A moment bound at order `b` gives the same ε at every order in `(1, b]`. -/
theorem MomentBound.lower {u v : Law B} (hu : u.IsProbability) {a b e : Rat} (ha : 1 < a)
    (hab : a ≤ b) (h : MomentBound b e u v) :
    ∑' z, u z ^ (a : ℝ) * v z ^ (1 - (a : ℝ)) ≤ ENNReal.ofReal (Real.exp (((a : ℝ) - 1) * e)) := by
  have ha' : (1 : ℝ) < a := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hb1 : (0 : ℝ) < b - 1 := by linarith
  have ht : (0 : ℝ) ≤ ((a : ℝ) - 1) / ((b : ℝ) - 1) := div_nonneg (by linarith) hb1.le
  refine (renyiMoment_order_le u v hu ha' hab').trans ?_
  refine (ENNReal.rpow_le_rpow h ht).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) ht, ← Real.exp_mul]
  congr 2
  field_simp

/-- One direction's Rényi cost at the order `o`: its Rényi field for
    composition, read at `o`, and its slack. A pure-DP bound ε caps the
    cost at ε at every order (`pureRenyiMoment`), so a pure child costs
    `min(ε, ε²α/2)`. -/
def _root_.OpenDP.DirectionalGuarantee.renyiCostAt (o : Numerics.Binary64) (g : DirectionalGuarantee) :
    Option (Rat × Rat) := do
  let b ← g.compositionRenyi
  let ys ← b.curve #[o]
  let e ← Model.toRat? ys[0]
  return ((g.pureBound.map (min · e)).getD e, b.delta)

/-- A guarantee's Rényi cost at the order `o`, the larger of the two
    directions in each coordinate. Pure DP is promoted to zCDP first
    (`renyiOperand`), and zCDP read as a linear Rényi curve; a pure-DP
    bound then caps each direction (`renyiCostAt`). -/
def _root_.OpenDP.PrivacyGuarantee.renyiCost (o : Numerics.Binary64) (g : PrivacyGuarantee) : Option (Rat × Rat) := do
  let f ← (renyiOperand g false).renyiCostAt o
  let r ← (renyiOperand g true).renyiCostAt o
  return (max f.1 r.1, max f.2 r.2)

theorem _root_.OpenDP.PrivacyGuarantee.renyiCost_direction {o : Numerics.Binary64} {g : PrivacyGuarantee}
    {c : Rat × Rat} (hc : g.renyiCost o = some c) (rev : Bool) :
    ∃ d, (renyiOperand g rev).renyiCostAt o = some d ∧ d.1 ≤ c.1 ∧ d.2 ≤ c.2 := by
  unfold PrivacyGuarantee.renyiCost at hc
  cases hf : (renyiOperand g false).renyiCostAt o with
  | none => simp [hf] at hc
  | some f =>
  cases hr : (renyiOperand g true).renyiCostAt o with
  | none => simp [hf, hr] at hc
  | some r =>
  have hc' : c = (max f.1 r.1, max f.2 r.2) := by simpa [hf, hr] using hc.symm
  subst hc'
  cases rev
  · exact ⟨f, hf, le_max_left _ _, le_max_left _ _⟩
  · exact ⟨r, hr, le_max_right _ _, le_max_right _ _⟩

private theorem toEReal_of_toRat {x : Numerics.Binary64} {e : Rat} (h : Model.toRat? x = some e) :
    Model.toEReal x = ((e : ℝ) : EReal) := by
  rw [Model.toEReal_eq_coe_toReal_of_isFinite _ (Model.Algebraic.isFinite_of_toRat?_eq_some h),
    Model.Algebraic.toReal_of_toRat?_eq_some h]

/-- A child's contract gives, in each direction, a good protocol whose
    views meet the moment bound of its Rényi cost at `o`. The Rényi
    counterpart of `RosterLeafPrivacy.strongZCDP`. -/
theorem _root_.OpenDP.RosterLeafPrivacy.strongRenyiAt {X A : Type} {Q : Type u} {p : Protocol X Q A} {x y : X}
    {g : PrivacyGuarantee} (leaf : RosterLeafPrivacy p x y g) (o : Numerics.Binary64) (a : Rat)
    (ho : Model.toRat? o = some a) (h1 : 1 < a) (c : Rat × Rat) (hc : g.renyiCost o = some c)
    (lt : c.2 < 1) (rev : Bool) :
    p.StrongMixture (if rev then y else x) (if rev then x else y) c.2 (MomentBound a c.1) := by
  obtain ⟨d, hd, hle1, hle2⟩ := PrivacyGuarantee.renyiCost_direction hc rev
  unfold DirectionalGuarantee.renyiCostAt at hd
  cases hb : (renyiOperand g rev).compositionRenyi with
  | none => simp [hb] at hd
  | some b =>
  cases hys : b.curve #[o] with
  | none => simp [hb, hys] at hd
  | some ys =>
  cases he : Model.toRat? ys[0] with
  | none => simp [hb, hys, he] at hd
  | some e =>
  have hde : d = (((renyiOperand g rev).pureBound.map (min · e)).getD e, b.delta) := by
    simpa [hb, hys, he] using hd.symm
  subst hde
  have views (analyst : Analyst Q A) (n : Nat) :
      (renyiOperand g rev).Holds (p.view (if rev then y else x) analyst n)
        (p.view (if rev then x else y) analyst n) := by
    have h := g.withPureZCDP_sound _ _ (leaf.views analyst n)
      (p.view_probability x analyst n) (p.view_probability y analyst n)
    cases rev
    · exact h.1
    · exact h.2
  have strong := Protocol.strongCompositionRenyi p _ _ (renyiOperand g rev) b hb
    (lt_of_le_of_lt hle2 lt) views (leaf.renyi rev) (leaf.zcdp rev)
  have viaCurve (t : Rat) (ht : e ≤ t) :
      p.StrongMixture (if rev then y else x) (if rev then x else y) c.2 (MomentBound a t) := by
    refine (Protocol.StrongMixture.imp _ _ _ _ _ _ strong ?_).weakenSlack _ _ _ _ _ _ hle2 lt
    intro u v _ _ hcore
    obtain ⟨_, _, bound⟩ := hcore.2 #[o] ys hys ⟨0, by simp⟩ a ho h1
    have hy : Model.toEReal ys[0] ≤ ((t : ℝ) : EReal) := by
      rw [toEReal_of_toRat he]
      exact_mod_cast ht
    unfold MomentBound
    rw [mul_comm (t : ℝ)]
    exact bound _ hy
  have viaPure (pe : Rat) (hp : (renyiOperand g rev).pureBound = some pe) (t : Rat) (ht : pe ≤ t) :
      p.StrongMixture (if rev then y else x) (if rev then x else y) c.2 (MomentBound a t) := by
    refine (p.strongMixture_exact _ _ _ fun analyst n => ?_).weakenSlack _ _ _ _ _ _
      (strong.1.trans hle2) lt
    obtain ⟨_, hevent⟩ := (renyiOperand g rev).pureBound_sound _ _ (views analyst n) pe hp
    have ha : (1 : ℝ) < a := by exact_mod_cast h1
    refine (pureRenyiMoment _ _ (p.view_probability _ analyst n) (p.view_probability _ analyst n)
      pe hevent a ha).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    rw [mul_comm (t : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by linarith)
  cases hp : (renyiOperand g rev).pureBound with
  | none =>
    simp only [hp, Option.map_none, Option.getD_none] at hle1
    exact viaCurve c.1 hle1
  | some pe =>
    simp only [hp, Option.map_some, Option.getD_some] at hle1
    rcases min_le_iff.mp hle1 with h | h
    · exact viaPure pe hp c.1 h
    · exact viaCurve c.1 h

/-- A protocol whose two directions meet the moment bound of `(ε, δ)` at
    the order `o` satisfies the contract of the budget `renyiDP o ε δ`. -/
theorem rosterLeaf_of_scalarRenyi {X A : Type} {Q : Type u} (p : Protocol X Q A) (x y : X)
    (o : Numerics.Binary64) (a : Rat) (ho : Model.toRat? o = some a)
    (budget : Rat × Rat) (he : 0 ≤ budget.1)
    (forward : p.StrongMixture x y budget.2 (MomentBound a budget.1))
    (reverse : p.StrongMixture y x budget.2 (MomentBound a budget.1)) :
    RosterLeafPrivacy p x y (PrivacyBudget.renyiDP o budget.1 budget.2).toGuarantee := by
  let curve := PrivacyBudget.renyiCurve (PrivacyBudget.orderValue o) budget.1
  have hval : PrivacyBudget.orderValue o = a := by simp [PrivacyBudget.orderValue, ho]
  have core (u v : Law (History Q A)) (hu : u.IsProbability) (hv : v.IsProbability)
      (h : MomentBound a budget.1 u v) : RenyiCoreHolds curve u v := by
    have finite (w : Law (History Q A)) (hw : w.IsProbability) (z : History Q A) : w z ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (hw ▸ le_tsum w z)
    refine ⟨fun z => ⟨finite u hu z, finite v hv z⟩, fun xs ys hc i a' ha' h1' => ?_⟩
    cases Option.some.inj hc
    have infinite : Model.isNaN (Model.posInf FloatFormat.binary64) = false ∧
        0 ≤ Model.toEReal (Model.posInf FloatFormat.binary64) ∧
        ∀ g : ℝ, Model.toEReal (Model.posInf FloatFormat.binary64) ≤ (g : EReal) →
          (∑' z, u z ^ (a' : ℝ) * v z ^ (1 - (a' : ℝ))) ≤
            ENNReal.ofReal (Real.exp (((a' : ℝ) - 1) * g)) := by
      refine ⟨Model.isNaN_posInf _, ?_, fun g hg => ?_⟩
      · rw [Model.toEReal_posInf _ (by decide)]
        exact le_top
      · rw [Model.toEReal_posInf _ (by decide)] at hg
        exact absurd hg (by simp)
    simp only [Vector.getElem_ofFn, ha', hval]
    split
    · next hle =>
      refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),
        (show (0 : EReal) ≤ ((budget.1 : ℝ) : EReal) by exact_mod_cast he).trans
          (Numerics.roundUp_sound _), fun g hg => ?_⟩
      have heg : (budget.1 : ℝ) ≤ g := by
        have := (Numerics.roundUp_sound budget.1).trans hg
        exact_mod_cast this
      refine (MomentBound.lower hu h1' hle h).trans (ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left heg ?_)))
      have : (1 : ℝ) < a' := by exact_mod_cast h1'
      linarith
    · exact infinite
  have forward' := Protocol.StrongMixture.imp _ _ _ _ _ _ forward
    fun u v hu hv h => core u v hu hv h
  have reverse' := Protocol.StrongMixture.imp _ _ _ _ _ _ reverse
    fun u v hu hv h => core u v hu hv h
  let r : DirectionalGuarantee := {renyi := some ⟨curve, budget.2, none⟩}
  have fields (rev : Bool) : (renyiOperand (.symmetric r) rev).approxDP = none ∧
      (renyiOperand (.symmetric r) rev).renyi = some ⟨curve, budget.2, none⟩ ∧
      (renyiOperand (.symmetric r) rev).zcdp = none := by
    cases rev <;> simp [renyiOperand, PrivacyGuarantee.withPureZCDP, PrivacyGuarantee.symmetric,
      DirectionalGuarantee.pureBound, r]
  refine ⟨fun analyst n => ?_, fun rev b _ hb => ?_, fun rev b hb _ _ => ?_, fun rev b hb => ?_⟩
  · have f := forward'.view p x y _ _ analyst n
    have b := reverse'.view p y x _ _ analyst n
    simp only [PrivacyBudget.toGuarantee, PrivacyGuarantee.Holds, PrivacyGuarantee.symmetric,
      DirectionalGuarantee.Holds, OptionalHolds, RenyiRepresentation.Holds]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;> intro c hc <;> cases hc
    · exact f
    · exact b
  · change (renyiOperand (.symmetric r) rev).approxDP = some b at hb
    rw [(fields rev).1] at hb
    contradiction
  · change (renyiOperand (.symmetric r) rev).renyi = some b at hb
    rw [(fields rev).2.1] at hb
    cases Option.some.inj hb
    cases rev
    · exact forward'
    · exact reverse'
  · change (renyiOperand (.symmetric r) rev).zcdp = some b at hb
    rw [(fields rev).2.2] at hb
    contradiction

/-- One direction of the closure theorem at one Rényi order: a scalar
    `(ε, δ)` accountant charged with each child's Rényi cost at `o`. -/
theorem ZCDPAccountant.renyiDirection.{ui, ur, uq, us} (acc : ZCDPAccountant) (o : Numerics.Binary64)
    (a : Rat) (h1 : 1 < a) {I : Type ui} {R : Type ur} {X A : Type} {Q : Type uq}
    (child : I → Protocol.{uq, us} X Q A) (x y : X)
    (g : I → Option PrivacyGuarantee) (admit : R → I → Option R) (start : R) (project : R → acc.State)
    (hstart : project start = acc.initial)
    (hadmit : ∀ r i next, admit r i = some next → ∃ gi c, g i = some gi ∧
      gi.renyiCost o = some c ∧ acc.charge (project r) c = some (project next))
    (strong : ∀ i gi c, g i = some gi → CanAdmit admit i → gi.renyiCost o = some c →
      c.2 < 1 → (child i).StrongMixture x y c.2 (MomentBound a c.1)) :
    (concurrentProtocol child admit start).StrongMixture x y (acc.remaining acc.initial).2
      (MomentBound a (acc.remaining acc.initial).1) := by
  let w : ℝ := (a : ℝ) - 1
  have hw : 0 ≤ w := by
    have : (1 : ℝ) < a := by exact_mod_cast h1
    simp only [w]; linarith
  let cost := fun i => ((g i).bind (PrivacyGuarantee.renyiCost o)).getD (0,0)
  have charged (r : R) (i : I) (next : R) (h : admit r i = some next) :
      ∃ gi, g i = some gi ∧ gi.renyiCost o = some (cost i) ∧
        acc.charge (project r) (cost i) = some (project next) := by
    obtain ⟨gi,c,hg,hc,hr⟩ := hadmit r i next h
    have : cost i = c := by simp [cost,hg,hc]
    exact ⟨gi,hg,this ▸ hc,this ▸ hr⟩
  have mixture := concurrent_strongRenyi child x y (fun _ : Unit => (a : ℝ)) (fun _ => false)
    (fun _ => by exact_mod_cast h1)
    (fun i _ => ENNReal.ofReal (Real.exp (((cost i).1 : ℝ)*w)))
    (fun r _ => ENNReal.ofReal (Real.exp (((acc.remaining (project r)).1 : ℝ)*w)))
    (fun i => (cost i).2) (fun r => 1-slack (acc.remaining (project r)).2)
    admit start (fun _ => True) (acc.remaining acc.initial).2 (acc.valid _).2.1 acc.strict trivial
    (by rw [hstart]) (fun _ _ => tsub_le_self)
    (by
      intro r _ _
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr
        (mul_nonneg (by exact_mod_cast (acc.valid _).1) hw)))
    (by
      intro r i next _ h
      obtain ⟨_,_,_,hr⟩ := charged r i next h
      obtain ⟨hc,hsum,hslack⟩ := acc.charge_sound _ _ _ hr
      exact ⟨trivial,
        scalarCharge_weight_le _ _ _ ⟨hc.1,hc.2.le⟩ ⟨(acc.valid _).2.1,(acc.valid _).2.2⟩ hslack,
        fun _ => scalarCharge_exp_le _ _ _ w hw hsum⟩)
    (by
      rintro i ⟨r,next,h⟩
      obtain ⟨gi,hg,hc,hr⟩ := charged r i next h
      have lt := (acc.charge_sound _ _ _ hr).1.2
      apply Protocol.StrongMixture.imp _ _ _ _ _ _ (strong i gi (cost i) hg ⟨r,next,h⟩ hc lt)
      intro u v _ _ hz _
      unfold MomentBound at hz
      simpa only [Bool.false_eq_true, ite_false, w] using hz)
  rw [hstart] at mixture
  apply Protocol.StrongMixture.imp _ _ _ _ _ _ mixture
  intro u v _ _ hb
  unfold MomentBound
  simpa only [Bool.false_eq_true, ite_false, w] using hb ()

/-- A scalar `(ε, δ)` accountant read at one Rényi order: each child is
    charged its Rényi cost at `o`, and the composite is `renyiDP o ε δ`
    for the accountant's initial `(ε, δ)`. -/
def ZCDPAccountant.toRenyiAccountant.{ui, ur, uq, us} (acc : ZCDPAccountant) (o : Numerics.Binary64)
    (a : Rat) (ho : Model.toRat? o = some a) (h1 : 1 < a) : Accountant.{ui, ur, uq, us} where
  Cost := Rat × Rat
  State := acc.State
  initial := acc.initial
  cost := PrivacyGuarantee.renyiCost o
  charge := acc.charge
  guarantee := (PrivacyBudget.renyiDP o (acc.remaining acc.initial).1 (acc.remaining acc.initial).2).toGuarantee
  sound := by
    intro I R X A Q child x y g admit start project hstart hadmit leaf
    have direction (rev : Bool) := acc.renyiDirection o a h1 child (if rev then y else x)
      (if rev then x else y) g admit start project hstart hadmit
      (fun i gi c hg hi hc lt => (leaf i gi hg hi).strongRenyiAt o a ho h1 c hc lt rev)
    exact rosterLeaf_of_scalarRenyi _ x y o a ho (acc.remaining acc.initial) (acc.valid _).1
      (direction false) (direction true)

end OpenDP.PureCore
