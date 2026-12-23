module

public import OpenDP.Measures.Definitions

@[expose] public section

open scoped ENNReal

set_option warningAsError true

namespace OpenDP

abbrev History (Q : Type u) (A : Type) := List (Q × A)

/-- The latest query and answer are at the head of the history.
    Returning none terminates the interaction. -/
abbrev Analyst (Q : Type u) (A : Type) := History Q A → Option Q

/-- A hidden-state interactive mechanism. The private input is fixed across
    initialization and all transitions. Only queries and replies are visible.
    Mathematical witnesses need not be executable. -/
structure Protocol (X : Type) (Q : Type u) (A : Type) where
  State : Type v
  init : X → Law State
  step : X → State → Q → Law (State × A)
  init_probability : ∀ x, (init x).IsProbability
  step_probability : ∀ x s q, (step x s q).IsProbability

noncomputable def Protocol.run (p : Protocol X Q A) (x : X)
    (analyst : Analyst Q A) : Nat → p.State → History Q A → Law (History Q A)
  | 0, _, history => Law.dirac history
  | n+1, s, history =>
    match analyst history with
    | none => Law.dirac history
    | some q => (p.step x s q).bind fun (next,a) =>
      p.run x analyst n next ((q,a)::history)

noncomputable def Protocol.view (p : Protocol X Q A) (x : X)
    (analyst : Analyst Q A) (n : Nat) : Law (History Q A) :=
  (p.init x).bind fun s => p.run x analyst n s []

/-- Ordinary finite-transcript privacy for every deterministic adaptive
    analyst. This does not assert common mechanism-level mixture witnesses. -/
def Protocol.TranscriptPrivate (p : Protocol X Q A) (x y : X)
    (g : PrivacyGuarantee) : Prop :=
  ∀ analyst n, g.Holds (p.view x analyst n) (p.view y analyst n)

/-- A common good protocol dominates the declared good fraction of every
    view. The witness is fixed before the analyst and horizon are chosen. -/
def Protocol.StrongMixture.{uq, us} {Q : Type uq} (p : Protocol.{uq, us} X Q A) (x y : X) (delta : Rat)
    (core : Law (History Q A) → Law (History Q A) → Prop) : Prop :=
  0 ≤ delta ∧ delta < 1 ∧
    ∃ v : Protocol.{uq, us} Bool Q A, ∀ analyst n,
      (∀ h, (1-slack delta)*v.view false analyst n h ≤ p.view x analyst n h) ∧
      (∀ h, (1-slack delta)*v.view true analyst n h ≤ p.view y analyst n h) ∧
      core (v.view false analyst n) (v.view true analyst n)

/-- A request either starts a new mechanism or addresses a previously
    allocated public handle. Rejection is represented by none. -/
abbrev ConcurrentQuery (I : Type u) (Q : Type v) := I ⊕ (Nat × Q)
abbrev ConcurrentAnswer (A : Type) := Option (Nat ⊕ A)

/-- Both ordered privacy guarantees have mechanism-level witnesses. The
    directional witnesses need not be the same pair of protocols. -/
def Protocol.StrongApproxDP (p : Protocol X Q A) (x y : X) (b : Rat × Rat) : Prop :=
  p.StrongMixture x y b.2 (PureRatioBound (ENNReal.ofReal (Real.exp (b.1 : ℝ)))) ∧
  p.StrongMixture y x b.2 (PureRatioBound (ENNReal.ofReal (Real.exp (b.1 : ℝ))))

/-- A common good protocol at all real Rényi orders, separately for
    each direction. This is the strong approximate-zCDP contract. -/
def Protocol.StrongApproxZCDP (p : Protocol X Q A) (x y : X) (b : Rat × Rat) : Prop :=
  p.StrongMixture x y b.2 (ZCDP.Holds b.1) ∧
  p.StrongMixture y x b.2 (ZCDP.Holds b.1)

open FloatLib.Floats.Formats.BinaryInterchange

/-- A common directional witness for every coordinate of a finite table. -/
def Protocol.StrongRenyiTable (p : Protocol X Q A) (x y : X)
    {orders : Array Numerics.Binary64} (t : RenyiTable orders) : Prop :=
  p.StrongMixture x y t.delta
    (GridRenyiBound orders (fun j => Model.toReal t.values[j.val]))

end OpenDP
