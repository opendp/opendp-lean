module

public import OpenDP.PureCore.ZCDP

@[expose] public section

open scoped ENNReal
open FloatLib.Floats.Formats.BinaryInterchange

namespace OpenDP.PureCore

set_option warningAsError true

/-- A fixed privacy bound, as OpenDP's `PrivacyBudget`. Unlike a guarantee,
    it holds no curve supplied by the caller. -/
inductive PrivacyBudget where
  /-- `(ε, δ)`-DP; δ = 0 is pure DP. -/
  | approxDP (epsilon delta : Rat)
  /-- `(ρ, δ)`-approximate zCDP. -/
  | zCDP (rho delta : Rat)
  /-- `(α, ε, δ)`-approximate Rényi DP at the one order α. -/
  | renyiDP (order epsilon delta : Rat)
  deriving DecidableEq, Repr

namespace PrivacyBudget

/-- OpenDP's `validate`, except that δ must be below one. Rust accepts
    δ = 1, where every guarantee is vacuous; the zCDP filter here needs
    δ < 1, and all three kinds keep the same bound. -/
def valid : PrivacyBudget → Bool
  | approxDP e d => decide (0 ≤ e ∧ 0 ≤ d ∧ d < 1)
  | zCDP r d => decide (0 ≤ r ∧ 0 ≤ d ∧ d < 1)
  | renyiDP a e d => decide (1 < a ∧ 0 ≤ e ∧ 0 ≤ d ∧ d < 1)

/-- The Rényi curve of a one-order budget: ε at orders up to α, and no
    bound above it. -/
def renyiCurve (order epsilon : Rat) : Curve := fun xs =>
  some (Vector.ofFn fun i => match Model.toRat? xs[i] with
    | some a => if a ≤ order then Numerics.roundUp epsilon else Model.posInf FloatFormat.binary64
    | none => Model.posInf FloatFormat.binary64)

/-- The budget read as a guarantee, as OpenDP's `to_guarantee`. -/
def toGuarantee : PrivacyBudget → PrivacyGuarantee
  | approxDP e d => .symmetric {approxDP := some ⟨Numerics.roundUp e, d⟩}
  | zCDP r d => .symmetric {zcdp := some ⟨r, d⟩}
  | renyiDP a e d => .symmetric {renyi := some ⟨renyiCurve a e, d, none⟩}

/-- An approximate-DP field within `(ε, δ)`. -/
def fitsApproxDP (e d : Rat) : Option ApproxDP → Bool
  | some b => (match Model.toRat? b.epsilon with
      | some t => decide (t ≤ e)
      | none => false) && decide (b.delta ≤ d)
  | none => false

/-- A zCDP field within `(ρ, δ)`. -/
def fitsZCDP (r d : Rat) : Option ZCDPRepresentation → Bool
  | some b => decide (b.rho ≤ r ∧ b.delta ≤ d)
  | none => false

/-- Whether a guarantee certifies the budget, as OpenDP's `allows`. This
    reads only the guarantee's field of the budget's own kind, in both
    directions. OpenDP also converts between kinds: pure DP certifies a
    zCDP or Rényi budget, and zCDP a Rényi one. That is left for later,
    so a Rényi budget is certified by nothing yet. -/
def allows : PrivacyBudget → PrivacyGuarantee → Bool
  | approxDP e d, g => fitsApproxDP e d g.forward.approxDP && fitsApproxDP e d g.reverse.approxDP
  | zCDP r d, g => fitsZCDP r d g.forward.zcdp && fitsZCDP r d g.reverse.zcdp
  | renyiDP _ _ _, _ => false

/-- A reported loss within the budget; no loss is never within. -/
def allowsLoss (budget : PrivacyBudget) : Option PrivacyGuarantee → Bool
  | some g => budget.allows g
  | none => false

end PrivacyBudget

/-! ### The trivial Rényi case -/

private theorem renyiMoment_self (u : Law α) (hu : u.IsProbability) (a : ℝ) (ha : 1 < a) :
    (∑' z, u z ^ a * u z ^ (1 - a)) = 1 := by
  rw [← hu]
  refine tsum_congr fun z => ?_
  by_cases hz : u z = 0
  · rw [hz, ENNReal.zero_rpow_of_pos (by linarith), zero_mul]
  · have ht : u z ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hu ▸ le_tsum (fun w => u w) z)
    rw [← ENNReal.rpow_add _ _ hz ht, add_sub_cancel, ENNReal.rpow_one]

/-- The curve of a one-order budget bounds the divergence of a law from
    itself. -/
theorem PrivacyBudget.renyiCurve_self (order epsilon : Rat) (he : 0 ≤ epsilon) (u : Law α)
    (hu : u.IsProbability) : RenyiCoreHolds (PrivacyBudget.renyiCurve order epsilon) u u := by
  have finite (z : α) : u z ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hu ▸ le_tsum (fun w => u w) z)
  refine ⟨fun z => ⟨finite z, finite z⟩, fun xs ys hc i a ha h1 => ?_⟩
  cases Option.some.inj hc
  have moment (g : ℝ) (hg : 0 ≤ g) :
      (∑' z, u z ^ (a : ℝ) * u z ^ (1 - (a : ℝ))) ≤ ENNReal.ofReal (Real.exp (((a : ℝ) - 1) * g)) := by
    rw [renyiMoment_self u hu _ (by exact_mod_cast h1), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr
      (mul_nonneg (by linarith [(show (1 : ℝ) < a by exact_mod_cast h1)]) hg))
  have infinite : Model.isNaN (Model.posInf FloatFormat.binary64) = false ∧
      0 ≤ Model.toEReal (Model.posInf FloatFormat.binary64) ∧
      ∀ g : ℝ, Model.toEReal (Model.posInf FloatFormat.binary64) ≤ (g : EReal) →
        (∑' z, u z ^ (a : ℝ) * u z ^ (1 - (a : ℝ))) ≤ ENNReal.ofReal (Real.exp (((a : ℝ) - 1) * g)) := by
    refine ⟨Model.isNaN_posInf _, ?_, fun g hg => ?_⟩
    · rw [Model.toEReal_posInf _ (by decide)]
      exact le_top
    · rw [Model.toEReal_posInf _ (by decide)] at hg
      exact absurd hg (by simp)
  simp only [Vector.getElem_ofFn, ha]
  split
  · refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),
      (show (0 : EReal) ≤ ((epsilon : ℝ) : EReal) by exact_mod_cast he).trans (Numerics.roundUp_sound _),
      fun g hg => moment g ?_⟩
    have h0 : ((0 : ℝ) : EReal) ≤ (g : EReal) :=
      ((show (0 : EReal) ≤ ((epsilon : ℝ) : EReal) by exact_mod_cast he).trans
        (Numerics.roundUp_sound _)).trans hg
    exact_mod_cast h0
  · exact infinite

/-- A protocol whose views at `x` and `y` agree satisfies the contract of
    any valid one-order Rényi budget. -/
theorem RosterLeafPrivacy.renyi_of_views_eq {X A : Type} {Q : Type u} (p : Protocol X Q A)
    (x y : X) (order epsilon delta : Rat) (he : 0 ≤ epsilon) (hd : 0 ≤ delta) (strict : delta < 1)
    (same : ∀ analyst n, p.view x analyst n = p.view y analyst n) :
    RosterLeafPrivacy p x y (PrivacyBudget.renyiDP order epsilon delta).toGuarantee := by
  let curve := PrivacyBudget.renyiCurve order epsilon
  have core (u v : X) (huv : ∀ analyst n, p.view u analyst n = p.view v analyst n) :
      p.StrongMixture u v delta (RenyiCoreHolds curve) :=
    p.strongMixture_self u v delta _ hd strict fun analyst n => by
      rw [huv analyst n]
      exact PrivacyBudget.renyiCurve_self order epsilon he _ (p.view_probability v analyst n)
  have forward := core x y same
  have reverse := core y x fun analyst n => (same analyst n).symm
  let r : DirectionalGuarantee := {renyi := some ⟨curve, delta, none⟩}
  have fields (rev : Bool) : (renyiOperand (.symmetric r) rev).approxDP = none ∧
      (renyiOperand (.symmetric r) rev).renyi = some ⟨curve, delta, none⟩ ∧
      (renyiOperand (.symmetric r) rev).zcdp = none := by
    cases rev <;> simp [renyiOperand, PrivacyGuarantee.withPureZCDP, PrivacyGuarantee.symmetric,
      DirectionalGuarantee.pureBound, r]
  refine ⟨fun analyst n => ?_, fun rev b _ hb => ?_, fun rev b hb _ _ => ?_, fun rev b hb => ?_⟩
  · have f := forward.view p x y delta _ analyst n
    have b := reverse.view p y x delta _ analyst n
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
    · exact forward
    · exact reverse
  · change (renyiOperand (.symmetric r) rev).zcdp = some b at hb
    rw [(fields rev).2.2] at hb
    contradiction

end OpenDP.PureCore
