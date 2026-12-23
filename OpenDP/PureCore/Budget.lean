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
  /-- `(α, ε, δ)`-approximate Rényi DP at order α, and so at every order
      below it. The order is a float, as in Rust, since curves are read at
      float orders. -/
  | renyiDP (order : Numerics.Binary64) (epsilon delta : Rat)
  deriving DecidableEq

namespace PrivacyBudget

/-- OpenDP's `validate`, except that δ must be below one. Rust accepts
    δ = 1, where every guarantee is vacuous; the zCDP filter here needs
    δ < 1, and all three kinds keep the same bound. -/
def valid : PrivacyBudget → Bool
  | approxDP e d => decide (0 ≤ e ∧ 0 ≤ d ∧ d < 1)
  | zCDP r d => decide (0 ≤ r ∧ 0 ≤ d ∧ d < 1)
  | renyiDP o e d => match Model.toRat? o with
    | some a => decide (1 < a ∧ 0 ≤ e ∧ 0 ≤ d ∧ d < 1)
    | none => false

/-- The value of a float order; a non-finite one counts as zero, which no
    valid budget has. -/
def orderValue (o : Numerics.Binary64) : Rat := (Model.toRat? o).getD 0

/-- The Rényi curve of a one-order budget: ε at orders up to α, as in
    Rust, and no bound above it. Rényi divergence does not decrease with
    the order (`renyiMoment_order_le`), so a bound at α holds below it. -/
def renyiCurve (order epsilon : Rat) : Curve := fun xs =>
  some (Vector.ofFn fun i => match Model.toRat? xs[i] with
    | some a => if a ≤ order then Numerics.roundUp epsilon else Model.posInf FloatFormat.binary64
    | none => Model.posInf FloatFormat.binary64)

/-- The budget read as a guarantee, as OpenDP's `to_guarantee`. -/
def toGuarantee : PrivacyBudget → PrivacyGuarantee
  | approxDP e d => .symmetric {approxDP := some ⟨Numerics.roundUp e, d⟩}
  | zCDP r d => .symmetric {zcdp := some ⟨r, d⟩}
  | renyiDP o e d => .symmetric {renyi := some ⟨renyiCurve (orderValue o) e, d, none⟩}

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

/-- A Rényi field within `(ε, δ)` at the order `o`: its curve read at `o`. -/
def fitsRenyi (o : Numerics.Binary64) (e d : Rat) : Option RenyiRepresentation → Bool
  | some b => (match b.curve #[o] with
      | some ys => (match Model.toRat? ys[0] with
        | some t => decide (t ≤ e)
        | none => false)
      | none => false) && decide (b.delta ≤ d)
  | none => false

/-- Whether a guarantee certifies the budget, as OpenDP's `allows`. This
    reads only the guarantee's field of the budget's own kind, in both
    directions. It does not convert between kinds, so a filter rejects a
    child that would need a conversion, such as a zCDP release under an
    `(ε, δ)` budget. Converting inside a fully adaptive filter is not
    covered by either accountant's proof. -/
def allows : PrivacyBudget → PrivacyGuarantee → Bool
  | approxDP e d, g => fitsApproxDP e d g.forward.approxDP && fitsApproxDP e d g.reverse.approxDP
  | zCDP r d, g => fitsZCDP r d g.forward.zcdp && fitsZCDP r d g.reverse.zcdp
  | renyiDP o e d, g => fitsRenyi o e d g.forward.renyi && fitsRenyi o e d g.reverse.renyi

/-- A reported loss within the budget; no loss is never within. -/
def allowsLoss (budget : PrivacyBudget) : Option PrivacyGuarantee → Bool
  | some g => budget.allows g
  | none => false

end PrivacyBudget

end OpenDP.PureCore
