module

public import OpenDP.Measures.Definitions

@[expose] public section

open scoped ENNReal

set_option warningAsError true

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange

/-- A finite-query log-delta upper bound. Quantifying over finite upper
    bounds also gives the correct meaning to negative infinity. -/
def LogDeltaHolds (eps : Rat) (b : Numerics.Binary64) (p q : Law A) : Prop :=
  Model.isNaN b = false ∧
    ∀ l : ℝ, Model.toEReal b ≤ (l : EReal) → ∀ event,
      p.mass event ≤ ENNReal.ofReal (Real.exp (eps : ℝ))*q.mass event +
        ENNReal.ofReal (Real.exp l)

/-- A finite log-delta budget and an upward epsilon certificate. As with
    ApproxDP.Holds, positive infinity is the conservative fallback. -/
def EpsilonHolds (logDelta : Rat) (b : Numerics.Binary64) (p q : Law A) : Prop :=
  Model.isNaN b = false ∧ 0 ≤ Model.toEReal b ∧
    ∀ e : ℝ, Model.toEReal b ≤ (e : EReal) → ∀ event,
      p.mass event ≤ ENNReal.ofReal (Real.exp e)*q.mass event +
        ENNReal.ofReal (Real.exp (logDelta : ℝ))

/-- A fixed-order Rényi budget is a mixture bound on one moment. -/
def RenyiAt (a e : Rat) (p q : Law A) : Prop :=
  (∑' x, p x ^ (a : ℝ) * q x ^ (1-(a : ℝ))) ≤
    ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(e : ℝ)))

/-- Bound the type-II error of every randomized test with type-I error
    at most alpha. This is directional: P is the null law. -/
def TradeoffHolds (alpha : Rat) (b : Numerics.Binary64) (p q : Law A) : Prop :=
  Model.isNaN b = false ∧
  ∀ test : A → ℝ≥0∞, (∀ x, test x ≤ 1) →
    (p.testMass test).toReal ≤ (alpha : ℝ) →
    Model.toEReal b ≤ ((q.testMass (fun x => 1-test x)).toReal : EReal)

end OpenDP
