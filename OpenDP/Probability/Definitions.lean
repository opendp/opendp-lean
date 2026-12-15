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

/-- Approximate Rényi bounds use a common-weight mixture decomposition.
    The same pair of good laws witnesses the entire Rényi curve, and the
    bad laws may overlap the support of the good laws. At delta zero the
    original laws are used, and at delta one the bound is vacuous. -/
def WithMixture (delta : Rat) (p q : Law A) (holds : Law A → Law A → Prop) : Prop :=
  0 ≤ delta ∧ delta ≤ 1 ∧
    (if delta = 0 then holds p q
     else if delta = 1 then True
     else ∃ (pg qg pb qb : Law A),
       pg.IsProbability ∧ qg.IsProbability ∧ pb.IsProbability ∧ qb.IsProbability ∧
       p = Law.mixture delta pg pb ∧ q = Law.mixture delta qg qb ∧ holds pg qg)

/-- A dominating pair bounds the original hockey-stick curve at every
    finite likelihood-ratio threshold, including thresholds below one.
    This is the comparison needed for pessimistic PLD composition. -/
def Law.HockeyStickLE (p q : Law A) (u v : Law B) : Prop :=
  ∀ c : ℝ≥0∞, c ≠ ∞ →
    (∑' x, (p x-c*q x)) ≤ ∑' y, (u y-c*v y)

/-- Reuse the event-level hockey-stick certificate for randomized tests. -/
noncomputable def Law.testMass (p : Law A) (test : A → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x, p x * test x

end OpenDP
