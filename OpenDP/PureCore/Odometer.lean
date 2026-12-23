module

public import OpenDP.PureCore.Composition
public import OpenDP.PureCore.DP
public import OpenDP.PureCore.ZCDP

@[expose] public section

open scoped ENNReal

namespace OpenDP.PureCore

set_option warningAsError true

/-! # Odometers and privacy filters

An odometer is OpenDP's `make_fully_adaptive_composition`: a queryable
that invokes every measurement on its space and reports the privacy loss
spent so far. It has no privacy contract: its loss is unbounded.

A privacy filter is the odometer stopped at a budget. Its queryable keeps
the odometer's ledger and, beside it, an accountant state; it admits a
child only if the accountant can charge it. Such a stopped odometer is a
measurement (`Odometer.stop`), and `makePrivacyFilter` is the pure-DP case
with `dpFilter` as the accountant. -/

/-- A query to an odometer: invoke a measurement, or ask the privacy loss
    so far at an input distance. -/
inductive OdometerQuery (Q : Type u) (QU : Type) where
  | invoke (q : Q)
  | privacyLoss (d : QU)

/-- The maps of the measurements an odometer has invoked, in order. It is
    public: it depends only on what the analyst submitted. -/
abbrev Ledger (QU : Type) := List (QU → Option PrivacyGuarantee)

variable [Domain D] [Metric K] [MetricSpace D K] [DecidableEq D] [DecidableEq K]
variable {TO : Type u} [Observable.{u, v, w} TO]

/-- An odometer admits every measurement on its space. -/
def ledgerAdmit (l : Ledger (Metric.Distance K)) (m : Measurement D K TO) :
    Option (Ledger (Metric.Distance K)) :=
  some (l ++ [m.map])

/-- Pure-DP privacy loss of a ledger at `d`: the sum of the children's
    pure costs, or `none` if some child has none at `d`. -/
def pureDPLoss (l : Ledger QU) (d : QU) : Option Rat :=
  l.foldr (fun f acc => do
    let e ← (f d).bind PrivacyGuarantee.finitePureCost
    let t ← acc
    pure (e + t)) (some 0)

/-- Approximate-zCDP privacy loss of a ledger at `d`: ρ adds, and δ
    composes as `1 - Π (1 - δᵢ)`, as the zCDP filter charges it. `none` if
    some child has no zCDP cost at `d`. -/
def zcdpLoss (l : Ledger QU) (d : QU) : Option (Rat × Rat) :=
  l.foldr (fun f acc => do
    let c ← (f d).bind PrivacyGuarantee.approxZCDPScalarCost
    let t ← acc
    pure (c.1 + t.1, productSlack c.2 t.2)) (some (0, 0))

/-- An odometer, as `make_fully_adaptive_composition` gives it: its space
    and how it reports loss. It is a program only. -/
structure Odometer (D K : Type) [Domain D] [Metric K] [MetricSpace D K] (L : Type) where
  inputDomain : D
  inputMetric : K
  inputCompatible : MetricSpace.compatible inputDomain inputMetric
  loss : Ledger (Metric.Distance K) → Metric.Distance K → L

/-- OpenDP's `make_fully_adaptive_composition` with pure-DP loss. -/
def makeFullyAdaptiveComposition (domain : D) (metric : K)
    (compatible : MetricSpace.compatible domain metric) : Odometer D K (Option Rat) :=
  ⟨domain, metric, compatible, pureDPLoss⟩

/-- `make_fully_adaptive_composition` with approximate-zCDP loss. -/
def makeFullyAdaptiveCompositionZCDP (domain : D) (metric : K)
    (compatible : MetricSpace.compatible domain metric) : Odometer D K (Option (Rat × Rat)) :=
  ⟨domain, metric, compatible, zcdpLoss⟩

namespace Odometer

variable {L : Type}

/-- One step of the odometer's queryable. Invocation is the compositor's
    step with every child on the space admitted. -/
def step (o : Odometer D K L) (x : ValidInput o.inputDomain) (l : Ledger (Metric.Distance K)) :
    OdometerQuery (Measurement D K TO) (Metric.Distance K) →
      Random (Ledger (Metric.Distance K) × Option (TO ⊕ L))
  | .invoke m => (compositionStep ledgerAdmit o.inputDomain o.inputMetric x l m).map
      fun p => (p.1, p.2.map Sum.inl)
  | .privacyLoss d => Random.pure (l, some (.inr (o.loss l d)))

theorem step_normalized (o : Odometer D K L) (x : ValidInput o.inputDomain)
    (l : Ledger (Metric.Distance K)) (q : OdometerQuery (Measurement D K TO) (Metric.Distance K)) :
    (o.step (TO := TO) x l q).Normalized := by
  cases q with
  | invoke m => exact Random.map_normalized _ _ (compositionStep_normalized _ _ _ _ _ _)
  | privacyLoss _ => exact Random.pure_normalized _

/-- The odometer's queryable on the data `x`. -/
def queryable (o : Odometer D K L) (x : ValidInput o.inputDomain) (l : Ledger (Metric.Distance K)) :
    Queryable (OdometerQuery (Measurement D K TO) (Metric.Distance K)) (TO ⊕ L) where
  State := Ledger (Metric.Distance K)
  state := l
  step := o.step x
  normalized := o.step_normalized x

/-- Invoke the odometer: a queryable with an empty ledger. -/
def invoke (o : Odometer D K L) (x : ValidInput o.inputDomain) :
    Random (Queryable (OdometerQuery (Measurement D K TO) (Metric.Distance K)) (TO ⊕ L)) :=
  Random.pure (o.queryable x [])

/-- Admission of the stopped odometer: the odometer's ledger grows as
    before, and the accountant must charge the child's map at `d_in`. -/
def stopAdmit (a : Accountant) (d_in : Metric.Distance K)
    (r : Ledger (Metric.Distance K) × a.State) (m : Measurement D K TO) :
    Option (Ledger (Metric.Distance K) × a.State) :=
  (a.chargeMap d_in r.2 m.map).map fun s => (r.1 ++ [m.map], s)

/-- The odometer stopped by accountant `a` at input distance `d_in`. It is
    a measurement with the accountant's guarantee. -/
def stop (o : Odometer D K L) (a : Accountant.{max 1 u, 0, v, w}) (d_in : Metric.Distance K) :
    Measurement D K (Queryable (Measurement D K TO) TO) :=
  makeCompositionWith o.inputDomain o.inputMetric o.inputCompatible a d_in (stopAdmit a d_in)
    ([], a.initial) Prod.snd rfl (fun r m next h => by
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
      exact hs)

/-- The stopped odometer runs the odometer's own invocation: when the
    accountant admits a child, the step is the odometer's step with the
    new accountant state beside the ledger. -/
theorem stop_step_admitted (o : Odometer D K L) (a : Accountant) (d_in : Metric.Distance K)
    (x : ValidInput o.inputDomain) (l : Ledger (Metric.Distance K)) (s next : a.State)
    (m : Measurement D K TO) (hc : a.chargeMap d_in s m.map = some next) :
    compositionStep (stopAdmit a d_in) o.inputDomain o.inputMetric x (l, s) m =
      (compositionStep ledgerAdmit o.inputDomain o.inputMetric x l m).map
        fun p => ((p.1, if p.2.isSome then next else s), p.2) := by
  unfold compositionStep
  split
  · simp only [stopAdmit, hc, Option.map_some, ledgerAdmit, Random.map_map]
    rfl
  · rfl

/-- When the accountant refuses, the stopped odometer refuses and changes
    nothing. -/
theorem stop_step_refused (a : Accountant) (d_in : Metric.Distance K) (domain : D) (metric : K)
    (x : ValidInput domain) (l : Ledger (Metric.Distance K)) (s : a.State)
    (m : Measurement D K TO) (hc : a.chargeMap d_in s m.map = none) :
    compositionStep (stopAdmit a d_in) domain metric x (l, s) m = Random.pure ((l, s), none) := by
  unfold compositionStep
  split
  · simp only [stopAdmit, hc, Option.map_none]
  · rfl

end Odometer

/-- OpenDP's `make_privacy_filter` for pure DP: the odometer stopped once
    its loss at `d_in` would exceed `budget`. -/
def makePrivacyFilter (o : Odometer D K (Option Rat)) (d_in : Metric.Distance K) (budget : Rat)
    (h : 0 ≤ budget) : Measurement D K (Queryable (Measurement D K TO) TO) :=
  o.stop (dpFilter budget h).toAccountant d_in

/-- `make_privacy_filter` for approximate zCDP: the odometer stopped once
    its loss at `d_in` would exceed `budget = (ρ, δ)`, with δ < 1. -/
def makeZCDPPrivacyFilter (o : Odometer D K (Option (Rat × Rat))) (d_in : Metric.Distance K)
    (budget : Rat × Rat) (h : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1) :
    Measurement D K (Queryable (Measurement D K TO) TO) :=
  o.stop (zcdpFilter budget h).toAccountant d_in

end OpenDP.PureCore
