module

public meta import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

open scoped ENNReal

set_option warningAsError true

namespace OpenDP

abbrev Law (A : Type u) := A → ℝ≥0∞

noncomputable def Law.mass (p : Law A) (event : A → Bool) : ℝ≥0∞ :=
  ∑' a, if event a then p a else 0

noncomputable def Law.product (p : Law A) (q : Law B) : Law (A × B) :=
  fun ab => p ab.1 * q ab.2

noncomputable def slack (d : Rat) : ℝ≥0∞ := ENNReal.ofReal (d : ℝ)

/-- A law of total mass one. Mixture components are probability laws,
    not subprobabilities or restrictions to observable events. -/
def Law.IsProbability (p : Law A) : Prop := (∑' x, p x) = 1

noncomputable def Law.mixture (delta : Rat) (good bad : Law A) : Law A :=
  fun x => (1 - slack delta)*good x + slack delta*bad x

/-- Pushforward is defined on mathematical laws, including mixture witnesses
    that need not have executable samplers. -/
noncomputable def Law.push (p : Law A) (f : A → B) : Law B :=
  fun b => by
    classical
    exact ∑' x, if f x = b then p x else 0

/-- A mathematical distribution, not necessarily the law of an executable sampler. -/
noncomputable def Law.dirac (a : A) : Law A := by
  classical
  exact fun b => if b = a then 1 else 0

noncomputable def Law.bind (p : Law A) (f : A → Law B) : Law B :=
  fun b => ∑' a, p a * f a b

end OpenDP
