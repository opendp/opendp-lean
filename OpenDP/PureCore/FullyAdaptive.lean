module

public import OpenDP.PureCore.Odometer
public import OpenDP.PureCore.Renyi

@[expose] public section

open scoped ENNReal
open FloatLib.Floats.Formats.BinaryInterchange

namespace OpenDP.PureCore

set_option warningAsError true

/-! # Fully adaptive composition

OpenDP's `make_fully_adaptive_composition`: an odometer that invokes every
measurement on its space and reports the loss spent so far. Its state is
the ledger of the maps of the children it released.

The proof that a filtered release is private compares it with a reference
protocol in three steps.

1. The reference is the concurrent composition of the children that fit
   the budget, admitted by the ledger. It is private by the accountant of
   the budget's kind: `dpFilter`, `zcdpFilter`, or for a Rényi budget at
   order α the scalar filter read at α (`toRenyiAccountant`).
2. Loss queries and every invocation after the filter halts are answered
   from a summary of the public history (`withSummaryTurns`). That keeps
   the contract for any protocol.
3. The filtered release has the same views as that protocol. An over-budget
   child is run and its answer withheld, which has the law of not running
   it. -/

/-- The maps of the children an odometer released, in order. -/
abbrev Ledger (QU : Type) := List (QU → Option PrivacyGuarantee)

/-- A point mass is zero off its point. -/
theorem _root_.OpenDP.Law.dirac_ne_zero {a b : α} (h : Law.dirac a b ≠ 0) : b = a := by
  classical
  by_contra hne
  exact h (by unfold Law.dirac; simp [hne])

/-- A pushforward is zero off the image of the support. -/
theorem _root_.OpenDP.Law.push_ne_zero {p : Law α} {f : α → β} {b : β} (h : p.push f b ≠ 0) :
    ∃ a, p a ≠ 0 ∧ f a = b := by
  classical
  by_contra hno
  push Not at hno
  apply h
  unfold Law.push
  refine tsum_eq_zero_iff.mpr fun a => ?_
  split
  next hf => by_contra hp; exact hno a hp hf
  next => rfl

/-- Pushing a probability law to a constant gives the point mass. -/
theorem _root_.OpenDP.Law.push_const {p : Law α} (hp : p.IsProbability) (c : β) :
    p.push (fun _ => c) = Law.dirac c := by
  classical
  funext b
  unfold Law.push Law.dirac
  by_cases h : c = b
  · subst h
    have hp' : (∑' x, p x) = 1 := hp
    simpa using hp'
  · simp [h, Ne.symm h]

/-- Pushing a probability law by a function constant on it gives the
    point mass. -/
theorem _root_.OpenDP.Law.push_eq_dirac {p : Law α} (hp : p.IsProbability) {f : α → β} {c : β}
    (h : ∀ a, f a = c) : p.push f = Law.dirac c := by
  rw [show f = fun _ => c from funext h]
  exact Law.push_const hp c

theorem _root_.OpenDP.Law.push_push (p : Law α) (f : α → β) (g : β → γ) :
    (p.push f).push g = p.push fun a => g (f a) :=
  Law.push_comp p f g

theorem _root_.OpenDP.Law.push_push_push (p : Law α) (f : α → β) (g : β → γ) (h : γ → δ) :
    ((p.push f).push g).push h = p.push fun a => h (g (f a)) := by
  rw [Law.push_comp, Law.push_comp]
  rfl

theorem _root_.OpenDP.Law.push_push_push_push (p : Law α) (f : α → β) (g : β → γ) (h : γ → δ)
    (k : δ → ε) : (((p.push f).push g).push h).push k = p.push fun a => k (h (g (f a))) := by
  rw [Law.push_comp, Law.push_comp, Law.push_comp]
  rfl

theorem _root_.OpenDP.PureCore.Random.law_map_map_map (E : Env) (f : α → β) (g : β → γ) (h : γ → δ)
    (r : Random α) : (Random.map h (Random.map g (Random.map f r))).law E =
      (r.law E).push fun a => h (g (f a)) := by
  rw [Random.map_map, Random.map_map, Random.map_law]
  rfl

theorem _root_.OpenDP.Law.dirac_push_push (a : α) (f : α → β) (g : β → γ) :
    ((Law.dirac a).push f).push g = Law.dirac (g (f a)) := by
  rw [Law.dirac_push, Law.dirac_push]

/-! ## Loss -/

section Loss

variable {QU : Type}

/-- Add one child's pure-DP cost at `d`. A child with no cost, or a
    negative one, leaves no loss. -/
def pureDPStep (d : QU) (acc : Option Rat) (f : QU → Option PrivacyGuarantee) : Option Rat :=
  acc.bind fun t => ((f d).bind PrivacyGuarantee.finitePureCost).bind fun e =>
    if 0 ≤ e then some (t + e) else none

/-- Pure-DP loss of a ledger at `d`: the sum of the children's costs. -/
def pureDPLoss (l : Ledger QU) (d : QU) : Option Rat :=
  l.foldl (pureDPStep d) (some 0)

/-- Add one child's approximate-zCDP cost at `d`: ρ adds, and δ composes
    as `1 - (1 - δ)(1 - δᵢ)`. A cost outside `0 ≤ ρ`, `0 ≤ δ < 1` leaves no
    loss. -/
def zcdpStep (d : QU) (acc : Option (Rat × Rat)) (f : QU → Option PrivacyGuarantee) :
    Option (Rat × Rat) :=
  acc.bind fun t => ((f d).bind PrivacyGuarantee.approxZCDPScalarCost).bind fun c =>
    if 0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 < 1 then some (t.1 + c.1, productSlack t.2 c.2) else none

/-- Approximate-zCDP loss of a ledger at `d`. -/
def zcdpLoss (l : Ledger QU) (d : QU) : Option (Rat × Rat) :=
  l.foldl (zcdpStep d) (some (0, 0))

/-- Add one child's Rényi cost at the order `o` and distance `d`: ε adds,
    and δ composes as for zCDP. -/
def renyiStep (o : Numerics.Binary64) (d : QU) (acc : Option (Rat × Rat))
    (f : QU → Option PrivacyGuarantee) : Option (Rat × Rat) :=
  acc.bind fun t => ((f d).bind (PrivacyGuarantee.renyiCost o)).bind fun c =>
    if 0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 < 1 then some (t.1 + c.1, productSlack t.2 c.2) else none

/-- Rényi loss of a ledger at the order `o` and distance `d`. -/
def renyiLoss (o : Numerics.Binary64) (l : Ledger QU) (d : QU) : Option (Rat × Rat) :=
  l.foldl (renyiStep o d) (some (0, 0))

/-- A guarantee's Rényi slack: the larger of its two directions' slacks.
    It does not depend on the order. -/
def renyiSlackOf (g : PrivacyGuarantee) : Option Rat := do
  let f ← (renyiOperand g false).compositionRenyi
  let r ← (renyiOperand g true).compositionRenyi
  return max f.delta r.delta

/-- Compose one child's Rényi slack. -/
def renyiSlackStep (d : QU) (acc : Option Rat) (f : QU → Option PrivacyGuarantee) : Option Rat :=
  acc.bind fun t => ((f d).bind renyiSlackOf).bind fun δ =>
    if 0 ≤ δ ∧ δ < 1 then some (productSlack t δ) else none

/-- The Rényi slack of a ledger at `d`. -/
def renyiSlack (l : Ledger QU) (d : QU) : Option Rat :=
  l.foldl (renyiSlackStep d) (some 0)

/-- The Rényi curve of a ledger at `d`: at each order, the children's
    costs summed and rounded up, and no bound where some child has none. -/
def renyiLossCurve (l : Ledger QU) (d : QU) : Curve := fun xs =>
  some (Vector.ofFn fun i => match renyiLoss xs[i] l d with
    | some L => Numerics.roundUp L.1
    | none => Model.posInf FloatFormat.binary64)

/-- The loss of a ledger at `d`, as one guarantee with its pure-DP, zCDP
    and Rényi fields. `none` if some child's map does not certify `d`. -/
def compositionLoss (l : Ledger QU) (d : QU) : Option PrivacyGuarantee :=
  if l.all fun f => (f d).isSome then
    some (.symmetric { approxDP := (pureDPLoss l d).map fun e => ⟨Numerics.roundUp e, 0⟩,
                       zcdp := (zcdpLoss l d).map fun c => ⟨c.1, c.2⟩,
                       renyi := (renyiSlack l d).map fun δ => ⟨renyiLossCurve l d, δ, none⟩ })
  else none

theorem pureDPLoss_append (l : Ledger QU) (f : QU → Option PrivacyGuarantee) (d : QU) :
    pureDPLoss (l ++ [f]) d = pureDPStep d (pureDPLoss l d) f := by
  simp [pureDPLoss, List.foldl_append]

theorem zcdpLoss_append (l : Ledger QU) (f : QU → Option PrivacyGuarantee) (d : QU) :
    zcdpLoss (l ++ [f]) d = zcdpStep d (zcdpLoss l d) f := by
  simp [zcdpLoss, List.foldl_append]

theorem renyiLoss_append (o : Numerics.Binary64) (l : Ledger QU) (f : QU → Option PrivacyGuarantee)
    (d : QU) : renyiLoss o (l ++ [f]) d = renyiStep o d (renyiLoss o l d) f := by
  simp [renyiLoss, List.foldl_append]

theorem renyiSlack_append (l : Ledger QU) (f : QU → Option PrivacyGuarantee) (d : QU) :
    renyiSlack (l ++ [f]) d = renyiSlackStep d (renyiSlack l d) f := by
  simp [renyiSlack, List.foldl_append]

theorem renyiStep_eq_some {o : Numerics.Binary64} {d : QU} {acc : Option (Rat × Rat)}
    {f : QU → Option PrivacyGuarantee} {L : Rat × Rat} (h : renyiStep o d acc f = some L) :
    ∃ t c, acc = some t ∧ (f d).bind (PrivacyGuarantee.renyiCost o) = some c ∧
      (0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 < 1) ∧ L = (t.1 + c.1, productSlack t.2 c.2) := by
  unfold renyiStep at h
  cases ha : acc with
  | none => simp [ha] at h
  | some t =>
    cases hc : (f d).bind (PrivacyGuarantee.renyiCost o) with
    | none => simp [ha, hc] at h
    | some c =>
      simp only [ha, hc, Option.bind_some] at h
      split at h
      next hg => exact ⟨t, c, rfl, rfl, hg, (Option.some.inj h).symm⟩
      next => contradiction

theorem renyiCost_slack {o : Numerics.Binary64} {g : PrivacyGuarantee} {c : Rat × Rat}
    (h : g.renyiCost o = some c) : renyiSlackOf g = some c.2 := by
  unfold PrivacyGuarantee.renyiCost DirectionalGuarantee.renyiCostAt at h
  unfold renyiSlackOf
  cases hf : (renyiOperand g false).compositionRenyi with
  | none => simp [hf] at h
  | some f =>
  cases hr : (renyiOperand g true).compositionRenyi with
  | none => simp [hf, hr] at h
  | some r =>
  cases hfy : f.curve #[o] with
  | none => simp [hf, hfy] at h
  | some fy =>
  cases hry : r.curve #[o] with
  | none => simp [hf, hr, hfy, hry] at h
  | some ry =>
  cases hfe : Model.toRat? fy[0] with
  | none => simp [hf, hr, hfy, hry, hfe] at h
  | some fe =>
  cases hre : Model.toRat? ry[0] with
  | none => simp [hf, hr, hfy, hry, hfe, hre] at h
  | some re =>
  simp [hf, hr, hfy, hry, hfe, hre] at h
  simp [← h]

/-- The slack of a ledger's Rényi loss is its Rényi slack, at every order. -/
theorem renyiLoss_slack (o : Numerics.Binary64) (l : Ledger QU) (d : QU) {L : Rat × Rat}
    (h : renyiLoss o l d = some L) : renyiSlack l d = some L.2 := by
  induction l using List.reverseRecOn generalizing L with
  | nil => cases Option.some.inj h; rfl
  | append_singleton l f ih =>
    rw [renyiLoss_append] at h
    obtain ⟨t, c, ht, hc, hg, rfl⟩ := renyiStep_eq_some h
    rw [renyiSlack_append, ih ht]
    cases hf : f d with
    | none => simp [hf] at hc
    | some g =>
    rw [hf, Option.bind_some] at hc
    simp only [renyiSlackStep, Option.bind_some, hf, renyiCost_slack hc, hg.2, and_self,
      ite_true]

theorem renyiLoss_range (o : Numerics.Binary64) (l : Ledger QU) (d : QU) {L : Rat × Rat}
    (h : renyiLoss o l d = some L) : 0 ≤ L.1 ∧ 0 ≤ L.2 ∧ L.2 < 1 := by
  induction l using List.reverseRecOn generalizing L with
  | nil => cases Option.some.inj h; exact ⟨le_rfl, le_rfl, zero_lt_one⟩
  | append_singleton l f ih =>
    rw [renyiLoss_append] at h
    obtain ⟨t, c, ht, _, ⟨hc1, hc2, hc3⟩, rfl⟩ := renyiStep_eq_some h
    obtain ⟨ht1, ht2, ht3⟩ := ih ht
    refine ⟨add_nonneg ht1 hc1, ?_, ?_⟩ <;> unfold productSlack <;>
      nlinarith [mul_pos (sub_pos.mpr ht3) (sub_pos.mpr hc3)]

theorem pureDPStep_eq_some {d : QU} {acc : Option Rat} {f : QU → Option PrivacyGuarantee} {L : Rat}
    (h : pureDPStep d acc f = some L) :
    ∃ t e, acc = some t ∧ (f d).bind PrivacyGuarantee.finitePureCost = some e ∧ 0 ≤ e ∧ L = t + e := by
  unfold pureDPStep at h
  cases ha : acc with
  | none => simp [ha] at h
  | some t =>
    cases hc : (f d).bind PrivacyGuarantee.finitePureCost with
    | none => simp [ha, hc] at h
    | some e =>
      simp only [ha, hc, Option.bind_some] at h
      split at h
      next he => exact ⟨t, e, rfl, rfl, he, (Option.some.inj h).symm⟩
      next => contradiction

theorem zcdpStep_eq_some {d : QU} {acc : Option (Rat × Rat)} {f : QU → Option PrivacyGuarantee}
    {L : Rat × Rat} (h : zcdpStep d acc f = some L) :
    ∃ t c, acc = some t ∧ (f d).bind PrivacyGuarantee.approxZCDPScalarCost = some c ∧
      (0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 < 1) ∧ L = (t.1 + c.1, productSlack t.2 c.2) := by
  unfold zcdpStep at h
  cases ha : acc with
  | none => simp [ha] at h
  | some t =>
    cases hc : (f d).bind PrivacyGuarantee.approxZCDPScalarCost with
    | none => simp [ha, hc] at h
    | some c =>
      simp only [ha, hc, Option.bind_some] at h
      split at h
      next hg => exact ⟨t, c, rfl, rfl, hg, (Option.some.inj h).symm⟩
      next => contradiction

theorem pureDPLoss_nonneg (l : Ledger QU) (d : QU) {L : Rat} (h : pureDPLoss l d = some L) :
    0 ≤ L := by
  induction l using List.reverseRecOn generalizing L with
  | nil => cases Option.some.inj h; exact le_rfl
  | append_singleton l f ih =>
    rw [pureDPLoss_append] at h
    obtain ⟨t, e, ht, _, he, rfl⟩ := pureDPStep_eq_some h
    exact add_nonneg (ih ht) he

theorem zcdpLoss_range (l : Ledger QU) (d : QU) {L : Rat × Rat} (h : zcdpLoss l d = some L) :
    0 ≤ L.1 ∧ 0 ≤ L.2 ∧ L.2 < 1 := by
  induction l using List.reverseRecOn generalizing L with
  | nil => cases Option.some.inj h; exact ⟨le_rfl, le_rfl, zero_lt_one⟩
  | append_singleton l f ih =>
    rw [zcdpLoss_append] at h
    obtain ⟨t, c, ht, _, ⟨hc1, hc2, hc3⟩, rfl⟩ := zcdpStep_eq_some h
    obtain ⟨ht1, ht2, ht3⟩ := ih ht
    refine ⟨add_nonneg ht1 hc1, ?_, ?_⟩ <;> unfold productSlack <;>
      nlinarith [mul_pos (sub_pos.mpr ht3) (sub_pos.mpr hc3)]

private theorem roundUp_le {e t : Rat} (h : Model.toRat? (Numerics.roundUp e) = some t) : e ≤ t := by
  have ht := Model.Algebraic.toReal_of_toRat?_eq_some h
  have hf := Model.Algebraic.isFinite_of_toRat?_eq_some h
  have hh := Numerics.roundUp_sound e
  rw [Model.toEReal_eq_coe_toReal_of_isFinite _ hf, ht] at hh
  exact_mod_cast (EReal.coe_le_coe_iff.mp hh)

/-- An approximate-DP budget allows a ledger's loss only if its pure-DP
    loss is within ε. -/
theorem allowsLoss_approxDP {e δ : Rat} {l : Ledger QU} {d : QU}
    (h : (PrivacyBudget.approxDP e δ).allowsLoss (compositionLoss l d) = true) :
    ∃ L, pureDPLoss l d = some L ∧ L ≤ e := by
  unfold compositionLoss at h
  split at h
  · cases hl : pureDPLoss l d with
    | none =>
      simp [PrivacyBudget.allowsLoss, PrivacyBudget.allows, PrivacyGuarantee.symmetric, hl,
        PrivacyBudget.fitsApproxDP] at h
    | some L =>
      refine ⟨L, rfl, ?_⟩
      simp only [PrivacyBudget.allowsLoss, PrivacyBudget.allows, PrivacyGuarantee.symmetric, hl,
        Option.map_some, PrivacyBudget.fitsApproxDP, Bool.and_eq_true] at h
      obtain ⟨⟨h1, _⟩, _⟩ := h
      split at h1
      next t ht => exact (roundUp_le ht).trans (of_decide_eq_true h1)
      next => contradiction
  · contradiction

/-- A zCDP budget allows a ledger's loss only if its zCDP loss is within
    `(ρ, δ)`. -/
theorem allowsLoss_zCDP {r δ : Rat} {l : Ledger QU} {d : QU}
    (h : (PrivacyBudget.zCDP r δ).allowsLoss (compositionLoss l d) = true) :
    ∃ L, zcdpLoss l d = some L ∧ L.1 ≤ r ∧ L.2 ≤ δ := by
  unfold compositionLoss at h
  split at h
  · cases hl : zcdpLoss l d with
    | none =>
      simp [PrivacyBudget.allowsLoss, PrivacyBudget.allows, PrivacyGuarantee.symmetric, hl,
        PrivacyBudget.fitsZCDP] at h
    | some L =>
      refine ⟨L, rfl, ?_⟩
      simp only [PrivacyBudget.allowsLoss, PrivacyBudget.allows, PrivacyGuarantee.symmetric, hl,
        Option.map_some, PrivacyBudget.fitsZCDP, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
  · contradiction

/-- A Rényi budget allows a ledger's loss only if its Rényi loss at the
    budget's order is within `(ε, δ)`. -/
theorem allowsLoss_renyiDP {o : Numerics.Binary64} {e δ : Rat} {l : Ledger QU} {d : QU}
    (h : (PrivacyBudget.renyiDP o e δ).allowsLoss (compositionLoss l d) = true) :
    ∃ L, renyiLoss o l d = some L ∧ L.1 ≤ e ∧ L.2 ≤ δ := by
  unfold compositionLoss at h
  split at h
  · cases hs : renyiSlack l d with
    | none =>
      simp [PrivacyBudget.allowsLoss, PrivacyBudget.allows, PrivacyGuarantee.symmetric, hs,
        PrivacyBudget.fitsRenyi] at h
    | some s =>
      simp only [PrivacyBudget.allowsLoss, PrivacyBudget.allows, PrivacyGuarantee.symmetric, hs,
        Option.map_some, PrivacyBudget.fitsRenyi, Bool.and_eq_true, decide_eq_true_eq,
        renyiLossCurve] at h
      obtain ⟨⟨h1, hδ⟩, _⟩ := h
      cases hl : renyiLoss o l d with
      | none =>
        simp only [Vector.getElem_ofFn, Fin.getElem_fin, List.getElem_toArray,
          List.getElem_singleton, hl] at h1
        have hinf : Model.toRat? (Model.posInf FloatFormat.binary64) = none := by decide
        simp [hinf] at h1
      | some L =>
        refine ⟨L, rfl, ?_, (Option.some.inj ((renyiLoss_slack o l d hl).symm.trans hs)) ▸ hδ⟩
        simp only [Vector.getElem_ofFn, Fin.getElem_fin, List.getElem_toArray,
          List.getElem_singleton, hl] at h1
        split at h1
        next t ht => exact (roundUp_le ht).trans (of_decide_eq_true h1)
        next => contradiction
  · contradiction

end Loss

/-! ## The odometer -/

variable [Domain D] [Metric K] [MetricSpace D K] [DecidableEq D] [DecidableEq K]
variable {TO : Type u} [Observable.{u, v, w} TO]

/-- The odometer admits every measurement on its space. -/
def ledgerAdmit (l : Ledger (Metric.Distance K)) (m : Measurement D K TO) :
    Option (Ledger (Metric.Distance K)) :=
  some (l ++ [m.map])

/-- The odometer's queryable on the data `x`: the compositor's queryable
    with a ledger, reporting the ledger's loss. -/
def compositionOdometerQueryable (domain : D) (metric : K) (x : ValidInput domain)
    (l : Ledger (Metric.Distance K)) :
    OdometerQueryable (Measurement D K TO) TO (Metric.Distance K) :=
  { compositionQueryable ledgerAdmit domain metric x l with loss := compositionLoss }

/-- The odometer's function: its queryable with an empty ledger. -/
def fullyAdaptiveFunction (domain : D) (metric : K) (x : ValidInput domain) :
    Random (OdometerQueryable (Measurement D K TO) TO (Metric.Distance K)) :=
  Random.pure (compositionOdometerQueryable domain metric x [])

/-! ## The reference protocol -/

section Reference

variable (E : Env) (domain : D) (metric : K) (d_in : Metric.Distance K) (budget : PrivacyBudget)

/-- Admit a child exactly when the ledger with it fits the budget. -/
def fitAdmit (l : Ledger (Metric.Distance K)) (m : Measurement D K TO) :
    Option (Ledger (Metric.Distance K)) :=
  if budget.allowsLoss (compositionLoss (l ++ [m.map]) d_in) then some (l ++ [m.map]) else none

/-- The concurrent composition of the children that fit the budget. -/
noncomputable def fitComposition :
    Protocol (ValidInput domain) (ConcurrentQuery (Measurement D K TO) (Observable.Query TO))
      (ConcurrentAnswer (Observable.Answer TO)) :=
  concurrentProtocol (compositionChild (TO := TO) E domain metric)
    (compositionCharge domain metric (fitAdmit d_in budget)) []

/-- The children that fit, composed, are private at the budget. -/
theorem fitComposition_private (x y : ValidInput domain)
    (near : MetricSpace.close domain metric x.val y.val d_in) (hvalid : budget.valid) :
    RosterLeafPrivacy (fitComposition (TO := TO) E domain metric d_in budget) x y
      budget.toGuarantee := by
  cases budget with
  | approxDP e δ =>
    obtain ⟨he, hδ, hδ1⟩ : 0 ≤ e ∧ 0 ≤ δ ∧ δ < 1 := of_decide_eq_true hvalid
    let a : Accountant.{max 1 u, 0, v, w} := (dpFilter e he).toApproxAccountant δ hδ hδ1
    let project : Ledger (Metric.Distance K) → { r : Rat // 0 ≤ r } := fun l =>
      match pureDPLoss l d_in with
      | some L => if h : L ≤ e then ⟨e - L, sub_nonneg.mpr h⟩ else ⟨0, le_rfl⟩
      | none => ⟨0, le_rfl⟩
    have hproject (l : Ledger (Metric.Distance K)) (L : Rat) (hL : pureDPLoss l d_in = some L)
        (hle : L ≤ e) : project l = ⟨e - L, sub_nonneg.mpr hle⟩ := by
      simp only [project, hL, hle, ↓reduceDIte]
    refine composition_concurrent E domain metric a d_in (fitAdmit d_in (.approxDP e δ)) []
      project (by
        rw [hproject [] 0 rfl he]
        exact Subtype.ext (sub_zero e)) ?_ x y near
    intro l m next h
    unfold fitAdmit at h
    split at h
    next hal =>
      cases Option.some.inj h
      obtain ⟨L', hL', hle⟩ := allowsLoss_approxDP hal
      have hnext := hL'
      rw [pureDPLoss_append] at hL'
      obtain ⟨L, c, hL, hc, hc0, rfl⟩ := pureDPStep_eq_some hL'
      have hL0 := pureDPLoss_nonneg _ _ hL
      have hfit : 0 ≤ c ∧ c ≤ e - L := ⟨hc0, by linarith⟩
      change (((m.map d_in).bind PrivacyGuarantee.finitePureCost).bind
        fun c => (dpFilter e he).charge (project l) c) = some (project (l ++ [m.map]))
      rw [hc, hproject l L hL (by linarith), hproject _ _ hnext hle]
      simp only [Option.bind_some, dpFilter, pureDPCharge, hfit, and_self, ite_true,
        Option.pbind_some]
      congr 1
      exact Subtype.ext (by ring)
    next => contradiction
  | zCDP r δ =>
    obtain ⟨hr, hδ, hδ1⟩ : 0 ≤ r ∧ 0 ≤ δ ∧ δ < 1 := of_decide_eq_true hvalid
    let z := zcdpFilter (r, δ) ⟨hr, hδ, hδ1⟩
    let a : Accountant.{max 1 u, 0, v, w} := z.toAccountant
    let remaining (L : Rat × Rat) (h : L.1 ≤ r ∧ L.2 ≤ δ ∧ 0 ≤ L.2) : z.State :=
      ⟨(r - L.1, (δ - L.2) / (1 - L.2)), sub_nonneg.mpr h.1,
        div_nonneg (sub_nonneg.mpr h.2.1) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩
    let project : Ledger (Metric.Distance K) → z.State := fun l =>
      match zcdpLoss l d_in with
      | some L => if h : L.1 ≤ r ∧ L.2 ≤ δ ∧ 0 ≤ L.2 then remaining L h else z.initial
      | none => z.initial
    have hproject (l : Ledger (Metric.Distance K)) (L : Rat × Rat) (hL : zcdpLoss l d_in = some L)
        (h : L.1 ≤ r ∧ L.2 ≤ δ ∧ 0 ≤ L.2) : project l = remaining L h := by
      unfold project
      rw [hL]
      exact dite_eq_left_of_eq_true (eq_true h)
    refine composition_concurrent E domain metric a d_in (fitAdmit d_in (.zCDP r δ)) []
      project (by
        rw [hproject [] (0, 0) rfl ⟨hr, hδ, le_rfl⟩]
        apply Subtype.ext
        change ((r - 0, (δ - 0) / (1 - 0)) : Rat × Rat) = (r, δ)
        simp) ?_ x y near
    intro l m next h
    unfold fitAdmit at h
    split at h
    next hal =>
      cases Option.some.inj h
      obtain ⟨L', hL', h1, h2⟩ := allowsLoss_zCDP hal
      have hnext := hL'
      rw [zcdpLoss_append] at hL'
      obtain ⟨L, c, hL, hc, ⟨c1, c2, c3⟩, rfl⟩ := zcdpStep_eq_some hL'
      obtain ⟨L1, L2, L3⟩ := zcdpLoss_range _ _ hL
      simp only at h1 h2
      have hps : L.2 ≤ productSlack L.2 c.2 := by unfold productSlack; nlinarith
      have hden : 0 < 1 - L.2 := by linarith
      have hfit : 0 ≤ c.1 ∧ c.1 ≤ r - L.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ (δ - L.2) / (1 - L.2) ∧
          (δ - L.2) / (1 - L.2) < 1 := by
        refine ⟨c1, by linarith, c2, (le_div_iff₀ hden).mpr ?_, (div_lt_one hden).mpr (by linarith)⟩
        unfold productSlack at h2
        nlinarith
      change (((m.map d_in).bind PrivacyGuarantee.approxZCDPScalarCost).bind
        fun c => z.charge (project l) c) = some (project (l ++ [m.map]))
      rw [hc, hproject l L hL ⟨by linarith, by linarith, L2⟩,
        hproject _ _ hnext ⟨h1, h2, L2.trans hps⟩]
      simp only [Option.bind_some, z, zcdpFilter, remaining, scalarBudgetCharge, hfit, and_self,
        ite_true, Option.pbind_some]
      congr 1
      apply Subtype.ext
      have hc' : (1 : Rat) - c.2 ≠ 0 := by linarith
      have hps' : (1 : Rat) - productSlack L.2 c.2 ≠ 0 := by
        unfold productSlack
        nlinarith [mul_pos hden (sub_pos.mpr c3)]
      refine Prod.ext (by simp only; ring) ?_
      simp only
      unfold productSlack at hps' ⊢
      field_simp
      ring
    next => contradiction
  | renyiDP o e δ =>
    cases ho : Model.toRat? o with
    | none => simp [PrivacyBudget.valid, ho] at hvalid
    | some α =>
    obtain ⟨h1, he, hδ, hδ1⟩ : 1 < α ∧ 0 ≤ e ∧ 0 ≤ δ ∧ δ < 1 := by
      simpa [PrivacyBudget.valid, ho] using hvalid
    let z := zcdpFilter (e, δ) ⟨he, hδ, hδ1⟩
    let a : Accountant.{max 1 u, 0, v, w} := z.toRenyiAccountant o α ho h1
    let remaining (L : Rat × Rat) (h : L.1 ≤ e ∧ L.2 ≤ δ ∧ 0 ≤ L.2) : z.State :=
      ⟨(e - L.1, (δ - L.2) / (1 - L.2)), sub_nonneg.mpr h.1,
        div_nonneg (sub_nonneg.mpr h.2.1) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩
    let project : Ledger (Metric.Distance K) → z.State := fun l =>
      match renyiLoss o l d_in with
      | some L => if h : L.1 ≤ e ∧ L.2 ≤ δ ∧ 0 ≤ L.2 then remaining L h else z.initial
      | none => z.initial
    have hproject (l : Ledger (Metric.Distance K)) (L : Rat × Rat) (hL : renyiLoss o l d_in = some L)
        (h : L.1 ≤ e ∧ L.2 ≤ δ ∧ 0 ≤ L.2) : project l = remaining L h := by
      unfold project
      rw [hL]
      exact dite_eq_left_of_eq_true (eq_true h)
    have hguarantee : a.guarantee = (PrivacyBudget.renyiDP o e δ).toGuarantee := rfl
    rw [← hguarantee]
    refine composition_concurrent E domain metric a d_in (fitAdmit d_in (.renyiDP o e δ)) []
      project (by
        rw [hproject [] (0, 0) rfl ⟨he, hδ, le_rfl⟩]
        apply Subtype.ext
        change ((e - 0, (δ - 0) / (1 - 0)) : Rat × Rat) = (e, δ)
        simp) ?_ x y near
    intro l m next h
    unfold fitAdmit at h
    split at h
    next hal =>
      cases Option.some.inj h
      obtain ⟨L', hL', h1, h2⟩ := allowsLoss_renyiDP hal
      have hnext := hL'
      rw [renyiLoss_append] at hL'
      obtain ⟨L, c, hL, hc, ⟨c1, c2, c3⟩, rfl⟩ := renyiStep_eq_some hL'
      obtain ⟨L1, L2, L3⟩ := renyiLoss_range _ _ _ hL
      simp only at h1 h2
      have hps : L.2 ≤ productSlack L.2 c.2 := by unfold productSlack; nlinarith
      have hden : 0 < 1 - L.2 := by linarith
      have hfit : 0 ≤ c.1 ∧ c.1 ≤ e - L.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ (δ - L.2) / (1 - L.2) ∧
          (δ - L.2) / (1 - L.2) < 1 := by
        refine ⟨c1, by linarith, c2, (le_div_iff₀ hden).mpr ?_, (div_lt_one hden).mpr (by linarith)⟩
        unfold productSlack at h2
        nlinarith
      change (((m.map d_in).bind (PrivacyGuarantee.renyiCost o)).bind
        fun c => z.charge (project l) c) = some (project (l ++ [m.map]))
      rw [hc, hproject l L hL ⟨by linarith, by linarith, L2⟩,
        hproject _ _ hnext ⟨h1, h2, L2.trans hps⟩]
      simp only [Option.bind_some, z, zcdpFilter, remaining, scalarBudgetCharge, hfit, and_self,
        ite_true, Option.pbind_some]
      congr 1
      apply Subtype.ext
      have hc' : (1 : Rat) - c.2 ≠ 0 := by linarith
      have hps' : (1 : Rat) - productSlack L.2 c.2 ≠ 0 := by
        unfold productSlack
        nlinarith [mul_pos hden (sub_pos.mpr c3)]
      refine Prod.ext (by simp only; ring) ?_
      simp only
      unfold productSlack at hps' ⊢
      field_simp
      ring
    next => contradiction

/-- The filter's state, replayed from the public history: the ledger and
    whether it has halted. Each invocation updates it as the filter does,
    from the query alone. -/
def haltUpdate (r : Ledger (Metric.Distance K) × Bool)
    (q : ConcurrentQuery (Measurement D K TO) (Observable.Query TO) ⊕ (Metric.Distance K ⊕ Unit))
    (_ : ConcurrentAnswer (Observable.Answer TO) ⊕ (Option PrivacyGuarantee ⊕ Bool)) :
    Ledger (Metric.Distance K) × Bool :=
  if r.2 then r else
  match q with
  | .inl (.inl m) =>
    let l := if OnSpace domain metric m then r.1 ++ [m.map] else r.1
    if budget.allowsLoss (compositionLoss l d_in) then (l, false) else (r.1, true)
  | _ => r

/-- The answers given from the replayed state: every report (the loss, and
    whether the filter has halted), and every invocation after the halt. -/
def haltStop (r : Ledger (Metric.Distance K) × Bool)
    (q : ConcurrentQuery (Measurement D K TO) (Observable.Query TO) ⊕ (Metric.Distance K ⊕ Unit)) :
    Option (ConcurrentAnswer (Observable.Answer TO) ⊕ (Option PrivacyGuarantee ⊕ Bool)) :=
  match q with
  | .inr (.inl d) => some (.inr (.inl (compositionLoss r.1 d)))
  | .inr (.inr _) => some (.inr (.inr r.2))
  | .inl (.inl _) => if r.2 then some (.inl none) else none
  | .inl (.inr _) => none

/-- The reference protocol: the children that fit, with loss queries and
    every invocation after a halt answered from the replayed state. -/
noncomputable def filteredFit :
    Protocol (ValidInput domain)
      (ConcurrentQuery (Measurement D K TO) (Observable.Query TO) ⊕ (Metric.Distance K ⊕ Unit))
      (ConcurrentAnswer (Observable.Answer TO) ⊕ (Option PrivacyGuarantee ⊕ Bool)) :=
  ((fitComposition (TO := TO) E domain metric d_in budget).inlTurns (Metric.Distance K ⊕ Unit)
    (.inl none : Option PrivacyGuarantee ⊕ Bool)).withSummaryTurns ([], false)
    (haltUpdate (TO := TO) domain metric d_in budget) (haltStop (TO := TO))

theorem filteredFit_private (x y : ValidInput domain)
    (near : MetricSpace.close domain metric x.val y.val d_in) (hvalid : budget.valid) :
    RosterLeafPrivacy (filteredFit (TO := TO) E domain metric d_in budget) x y
      budget.toGuarantee :=
  RosterLeafPrivacy.withSummaryTurns _ _ _
    (RosterLeafPrivacy.inlTurns _ _ (fitComposition_private E domain metric d_in budget x y near hvalid))

end Reference

/-! ## The filtered release -/

section Filtered

variable (E : Env) (domain : D) (metric : K) (compatible : MetricSpace.compatible domain metric)
  (d_in : Metric.Distance K) (budget : PrivacyBudget)

/-- The program of the filtered release. -/
def fullyAdaptiveProgram :
    MeasurementProgram D K (OdometerQueryable (Measurement D K TO) TO (Metric.Distance K)) :=
  filteredProgram domain metric compatible (fullyAdaptiveFunction (TO := TO) domain metric)
    (fun _ => Random.pure_normalized _) d_in budget

/-- The filtered queryable on the data `x`, before any query. -/
def filteredAt (x : ValidInput domain) :
    OdometerQueryable (Measurement D K TO) TO (Metric.Distance K) :=
  (compositionOdometerQueryable domain metric x []).filter d_in budget

section Steps

variable {E domain metric d_in budget}
variable (x : ValidInput domain)

theorem fitComposition_step_refused (l : Ledger (Metric.Distance K))
    (cs : List ((i : Measurement D K TO) × (compositionChild (TO := TO) E domain metric i).State)) (m : Measurement D K TO)
    (hc : compositionCharge domain metric (fitAdmit d_in budget) l m = none) :
    (fitComposition (TO := TO) E domain metric d_in budget).step x (l, cs) (.inl m) =
      Law.dirac ((l, cs), none) := by
  simp only [fitComposition, concurrentProtocol, concurrentStep, hc]

theorem fitComposition_step_admitted (l : Ledger (Metric.Distance K))
    (cs : List ((i : Measurement D K TO) × (compositionChild (TO := TO) E domain metric i).State)) (m : Measurement D K TO)
    (next : Ledger (Metric.Distance K))
    (hc : compositionCharge domain metric (fitAdmit d_in budget) l m = some next) :
    (fitComposition (TO := TO) E domain metric d_in budget).step x (l, cs) (.inl m) =
      ((compositionChild E domain metric m).init x).push fun t =>
        ((next, cs ++ [⟨m, t⟩]), some (.inl cs.length)) := by
  simp only [fitComposition, concurrentProtocol, concurrentStep, hc]

theorem fitComposition_step_child_none (l : Ledger (Metric.Distance K))
    (cs : List ((i : Measurement D K TO) × (compositionChild (TO := TO) E domain metric i).State)) (k : Nat) (q : Observable.Query TO)
    (hk : cs[k]? = none) :
    (fitComposition (TO := TO) E domain metric d_in budget).step x (l, cs) (.inr (k, q)) =
      Law.dirac ((l, cs), none) := by
  simp only [fitComposition, concurrentProtocol, concurrentStep, hk]

theorem fitComposition_step_child_some (l : Ledger (Metric.Distance K))
    (cs : List ((i : Measurement D K TO) × (compositionChild (TO := TO) E domain metric i).State)) (k : Nat) (q : Observable.Query TO)
    (i : Measurement D K TO) (t : Observable.State TO) (hk : cs[k]? = some ⟨i, t⟩) :
    (fitComposition (TO := TO) E domain metric d_in budget).step x (l, cs) (.inr (k, q)) =
      ((Observable.step t q).law E).push fun z => ((l, cs.set k ⟨i, z.1⟩), some (.inr z.2)) := by
  simp only [fitComposition, concurrentProtocol, concurrentStep, hk]
  rfl

/-- When the children that fit admit an invocation, the replayed ledger is
    the admitted one. -/
theorem haltUpdate_admitted (l : Ledger (Metric.Distance K)) (m : Measurement D K TO)
    (a : ConcurrentAnswer (Observable.Answer TO) ⊕ (Option PrivacyGuarantee ⊕ Bool))
    (next : Ledger (Metric.Distance K))
    (hc : compositionCharge domain metric (fitAdmit d_in budget) l m = some next) :
    haltUpdate (TO := TO) domain metric d_in budget (l, false) (.inl (.inl m)) a = (next, false) := by
  unfold compositionCharge at hc
  split at hc
  next hon =>
    unfold fitAdmit at hc
    split at hc
    next ha =>
      cases Option.some.inj hc
      simp only [haltUpdate, ite_eq_left hon, ha, Bool.false_eq_true, ite_false, ite_true]
    next => contradiction
  next => contradiction

theorem filteredFit_step_loss (s : (filteredFit (TO := TO) E domain metric d_in budget).State)
    (d : Metric.Distance K) :
    (filteredFit (TO := TO) E domain metric d_in budget).step x s (.inr (.inl d)) =
      Law.dirac (s, .inr (.inl (compositionLoss s.1.1 d))) := by
  obtain ⟨⟨l, h⟩, c⟩ := s
  cases h <;> rfl

theorem filteredFit_step_exhausted (s : (filteredFit (TO := TO) E domain metric d_in budget).State)
    (u : Unit) :
    (filteredFit (TO := TO) E domain metric d_in budget).step x s (.inr (.inr u)) =
      Law.dirac (s, .inr (.inr s.1.2)) := by
  obtain ⟨⟨l, h⟩, c⟩ := s
  cases h <;> rfl

theorem filteredFit_step_child (s : (filteredFit (TO := TO) E domain metric d_in budget).State)
    (k : Nat) (q : Observable.Query TO) :
    (filteredFit (TO := TO) E domain metric d_in budget).step x s (.inl (.inr (k, q))) =
      Law.push ((fitComposition (TO := TO) E domain metric d_in budget).step x s.2.down (.inr (k, q)))
        fun z => ((s.1, ULift.up z.1), .inl z.2) := by
  obtain ⟨⟨l, h⟩, c⟩ := s
  cases h <;> exact Law.push_comp _ _ _

theorem filteredFit_step_halted (s : (filteredFit (TO := TO) E domain metric d_in budget).State)
    (h : s.1.2 = true) (m : Measurement D K TO) :
    (filteredFit (TO := TO) E domain metric d_in budget).step x s (.inl (.inl m)) =
      Law.dirac (s, .inl none) := by
  obtain ⟨⟨l, h'⟩, c⟩ := s
  cases h
  rfl

theorem filteredFit_step_live (l : Ledger (Metric.Distance K))
    (c : (fitComposition (TO := TO) E domain metric d_in budget).State) (m : Measurement D K TO) :
    (filteredFit (TO := TO) E domain metric d_in budget).step x ((l, false), ULift.up c) (.inl (.inl m)) =
      Law.push ((fitComposition (TO := TO) E domain metric d_in budget).step x c (.inl m))
        fun z => ((haltUpdate (TO := TO) domain metric d_in budget (l, false) (.inl (.inl m)) (.inl none),
          ULift.up z.1), .inl z.2) :=
  Law.push_comp _ _ _

/-- When the children that fit refuse an invocation, the replayed ledger
    does not grow. -/
theorem haltUpdate_refused (l : Ledger (Metric.Distance K)) (m : Measurement D K TO)
    (a : ConcurrentAnswer (Observable.Answer TO) ⊕ (Option PrivacyGuarantee ⊕ Bool))
    (hc : compositionCharge domain metric (fitAdmit d_in budget) l m = none) :
    (haltUpdate (TO := TO) domain metric d_in budget (l, false) (.inl (.inl m)) a).1 = l := by
  unfold haltUpdate
  by_cases hon : OnSpace domain metric m
  · have ha : budget.allowsLoss (compositionLoss (l ++ [m.map]) d_in) = false := by
      by_contra ha
      simp [compositionCharge, ite_eq_left hon, fitAdmit, ha] at hc
    simp only [ite_eq_left hon, ha, Bool.false_eq_true, ite_false]
  · simp only [hon, ite_false, Bool.false_eq_true]
    split <;> rfl

end Steps

/-- The filtered release has the views of the reference protocol. -/
theorem fullyAdaptive_view (x : ValidInput domain)
    (analyst : Analyst (ConcurrentQuery (Measurement D K TO) (Observable.Query TO) ⊕ (Metric.Distance K ⊕ Unit))
      (ConcurrentAnswer (Observable.Answer TO) ⊕ (Option PrivacyGuarantee ⊕ Bool))) (n : Nat) :
    ((fullyAdaptiveProgram (TO := TO) domain metric compatible d_in budget).world E).view x analyst n =
      (filteredFit (TO := TO) E domain metric d_in budget).view x analyst n := by
  have hinit : (filteredFit (TO := TO) E domain metric d_in budget).init x =
      Law.dirac ((([], false), ULift.up ([], [])) : (filteredFit (TO := TO) E domain metric d_in budget).State) := by
    simp only [filteredFit, Protocol.withSummaryTurns, Protocol.inlTurns, fitComposition,
      concurrentProtocol, Law.dirac_push]
  refine (Protocol.view_refinement_on (filteredFit (TO := TO) E domain metric d_in budget)
    ((fullyAdaptiveProgram (TO := TO) domain metric compatible d_in budget).world E)
    (fun s => ({ filteredAt (TO := TO) domain metric d_in budget x with state := (s.2.down.1, !s.1.2) },
      s.2.down.2.map Sigma.snd))
    (fun s => s.1.1 = s.2.down.1) x x ?_ ?_ ?_ ?_ analyst n).symm
  · rw [hinit]
    refine (Law.dirac_push _ _).trans ?_
    change _ = Law.push (((Random.pure (compositionOdometerQueryable (TO := TO) domain metric x [])).map
      (OdometerQueryable.filter d_in budget)).law E) Observable.start
    rw [Random.map_law, Random.pure_law, Law.dirac_push, Law.dirac_push]
    rfl
  · intro s hs
    rw [hinit] at hs
    cases Law.dirac_ne_zero hs
    rfl
  · rintro ⟨⟨l', halted⟩, ⟨⟨l, cs⟩⟩⟩ q hs
    change l' = l at hs
    subst l'
    rcases q with (m | ⟨k, cq⟩) | d | u
    · cases halted
      · refine (congrArg (fun L => Law.push L _) (filteredFit_step_live x l (l, cs) m)).trans ?_
        change _ = (Random.map _ (Random.map _ (compositionStep ledgerAdmit domain metric x l m))).law E
        by_cases hon : OnSpace domain metric m
        · by_cases ha : budget.allowsLoss (compositionLoss (l ++ [m.map]) d_in) = true
          · have hc : compositionCharge domain metric (fitAdmit d_in budget) l m = some (l ++ [m.map]) := by
              rw [compositionCharge, ite_eq_left hon, fitAdmit, ite_eq_left ha]
            refine (congrArg (fun L => Law.push (Law.push L _) _)
              (fitComposition_step_admitted x l cs m _ hc)).trans ?_
            refine (congrArg (fun L => Law.push (Law.push (Law.push L _) _) _)
              (show (compositionChild E domain metric m).init x =
                ((m.invoke (castInput m hon.1 x)).law E).push Observable.start from dite_eq_left hon)).trans ?_
            refine (Law.push_push_push_push _ _ _ _ _).trans ?_
            have hs : compositionStep ledgerAdmit domain metric x l m =
                (m.invoke (castInput m hon.1 x)).map fun o => (l ++ [m.map], some o) := by
              rw [compositionStep, dite_eq_left hon]
              rfl
            refine Eq.trans ?_ (congrArg (fun r => (Random.map _ (Random.map _ r)).law E) hs).symm
            refine Eq.trans ?_ (Random.law_map_map_map E _ _ _ _).symm
            congr 1
            funext o
            dsimp only [OdometerQueryable.filterDecide, compositionOdometerQueryable]
            rw [haltUpdate_admitted (TO := TO) l m _ _ hc, ite_eq_left ha]
            refine Prod.ext (Prod.ext rfl List.map_append) ?_
            exact congrArg (fun n => (Sum.inl (some (Sum.inl n)) :
              ConcurrentAnswer (Observable.Answer TO) ⊕ (Option PrivacyGuarantee ⊕ Bool))) (List.length_map _).symm
          · have hc : compositionCharge domain metric (fitAdmit d_in budget) l m = none := by
              rw [compositionCharge, ite_eq_left hon, fitAdmit, ite_eq_right ha]
            refine (congrArg (fun L => Law.push (Law.push L _) _)
              (fitComposition_step_refused x l cs m hc)).trans ?_
            refine (Law.dirac_push_push _ _ _).trans ?_
            have hs : compositionStep ledgerAdmit domain metric x l m =
                (m.invoke (castInput m hon.1 x)).map fun o => (l ++ [m.map], some o) := by
              rw [compositionStep, dite_eq_left hon]
              rfl
            refine Eq.trans ?_ (congrArg (fun r => (Random.map _ (Random.map _ r)).law E) hs).symm
            refine Eq.trans ?_ (Random.law_map_map_map E _ _ _ _).symm
            refine (Law.push_eq_dirac ((m.invoke _).law_probability E (m.normalized _)) fun o => ?_).symm
            dsimp only [OdometerQueryable.filterDecide, compositionOdometerQueryable, haltUpdate]
            rw [ite_eq_right ha, ite_eq_left hon, ite_eq_right ha,
              ite_eq_right (by decide : ¬ (false = true))]
            rfl
        · have hc : compositionCharge domain metric (fitAdmit d_in budget) l m = none := by
            rw [compositionCharge, ite_eq_right hon]
          refine (congrArg (fun L => Law.push (Law.push L _) _)
            (fitComposition_step_refused x l cs m hc)).trans ?_
          refine (Law.dirac_push_push _ _ _).trans ?_
          have hs : compositionStep ledgerAdmit domain metric x l m = Random.pure (l, none) := by
            rw [compositionStep, dite_eq_right hon]
          refine Eq.trans ?_ (congrArg (fun r => (Random.map _ (Random.map _ r)).law E) hs).symm
          change Law.dirac _ = Law.dirac _
          congr 1
          dsimp only [OdometerQueryable.filterDecide, compositionOdometerQueryable, haltUpdate]
          rw [ite_eq_right hon, ite_eq_right (by decide : ¬ (false = true))]
          by_cases hal : budget.allowsLoss (compositionLoss l d_in) = true
          · rw [ite_eq_left hal, ite_eq_left hal]
            rfl
          · rw [ite_eq_right hal, ite_eq_right hal]
            rfl
      · refine (congrArg (fun L => Law.push L _)
          (filteredFit_step_halted x ((l, true), ULift.up (l, cs)) rfl m)).trans ?_
        exact Law.dirac_push _ _
    · refine (congrArg (fun L => Law.push L _) (filteredFit_step_child x _ k cq)).trans ?_
      change _ = (OdometerQueryable.observe _ (.inl (.inr (k, cq)))).law E
      cases hk : cs[k]? with
      | none =>
        have hk' : (cs.map Sigma.snd : List (Observable.State TO))[k]? = none :=
          List.getElem?_map.trans (congrArg (Option.map Sigma.snd) hk)
        refine (congrArg (fun L => Law.push (Law.push L _) _)
          (fitComposition_step_child_none x l cs k cq hk)).trans ?_
        refine (Law.dirac_push_push _ _ _).trans ?_
        dsimp only
        simp only [OdometerQueryable.observe, hk']
        rfl
      | some e =>
        obtain ⟨i, ts⟩ := e
        have hk' : (cs.map Sigma.snd : List (Observable.State TO))[k]? =
            (some ts : Option (Observable.State TO)) :=
          List.getElem?_map.trans (congrArg (Option.map Sigma.snd) hk)
        refine (congrArg (fun L => Law.push (Law.push L _) _)
          (fitComposition_step_child_some x l cs k cq i ts hk)).trans ?_
        refine (Law.push_push_push _ _ _ _).trans ?_
        dsimp only
        simp only [OdometerQueryable.observe, hk']
        refine Eq.trans ?_ (Random.map_law E _ _).symm
        congr 1
        funext z
        exact Prod.ext (Prod.ext rfl List.map_set) rfl
    · refine (congrArg (fun L => Law.push L _) (filteredFit_step_loss x _ d)).trans ?_
      exact Law.dirac_push _ _
    · refine (congrArg (fun L => Law.push L _) (filteredFit_step_exhausted x _ u)).trans ?_
      refine (Law.dirac_push _ _).trans ?_
      cases halted <;> rfl
  · rintro ⟨⟨l', halted⟩, ⟨⟨l, cs⟩⟩⟩ q t b hs hne
    change l' = l at hs
    subst l'
    rcases q with (m | ⟨k, cq⟩) | d | u
    · cases halted
      · rw [filteredFit_step_live x l (l, cs) m] at hne
        obtain ⟨z, hz, hzt⟩ := Law.push_ne_zero hne
        cases hzt
        cases hc : compositionCharge domain metric (fitAdmit d_in budget) l m with
        | none =>
          rw [fitComposition_step_refused x l cs m hc] at hz
          rw [Law.dirac_ne_zero hz]
          exact haltUpdate_refused (TO := TO) l m (.inl none) hc
        | some next =>
          rw [fitComposition_step_admitted x l cs m next hc] at hz
          obtain ⟨y, _, hy⟩ := Law.push_ne_zero hz
          cases hy
          change (haltUpdate (TO := TO) domain metric d_in budget (l, false) (.inl (.inl m)) (.inl none)).1 = next
          rw [haltUpdate_admitted (TO := TO) l m _ next hc]
      · rw [filteredFit_step_halted x ((l, true), ULift.up (l, cs)) rfl m] at hne
        cases Law.dirac_ne_zero hne
        rfl
    · have hne' := fun h => hne ((congrFun (filteredFit_step_child x
        ((l, halted), ULift.up (l, cs)) k cq) (t, b)).trans h)
      obtain ⟨z, hz, hzt⟩ := Law.push_ne_zero hne'
      cases hzt
      cases hk : cs[k]? with
      | none =>
        rw [fitComposition_step_child_none x l cs k cq hk] at hz
        cases Law.dirac_ne_zero hz
        rfl
      | some e =>
        obtain ⟨i, ts⟩ := e
        rw [fitComposition_step_child_some x l cs k cq i ts hk] at hz
        obtain ⟨y, _, hy⟩ := Law.push_ne_zero hz
        cases hy
        rfl
    · have hne' := fun h => hne ((congrFun (filteredFit_step_loss x
        ((l, halted), ULift.up (l, cs)) d) (t, b)).trans h)
      cases Law.dirac_ne_zero hne'
      rfl
    · have hne' := fun h => hne ((congrFun (filteredFit_step_exhausted x
        ((l, halted), ULift.up (l, cs)) u) (t, b)).trans h)
      cases Law.dirac_ne_zero hne'
      rfl

end Filtered

/-- OpenDP's `make_fully_adaptive_composition`: an odometer whose queryable
    admits any measurement on its input space and reports the loss of what it
    has released. Its loss, at a distance every child covers, carries a pure-DP
    and a zCDP field; the filter it is wrapped in admits a child while the loss
    of the ledger with that child is within the budget. -/
def makeFullyAdaptiveComposition (domain : D) (metric : K)
    (compatible : MetricSpace.compatible domain metric) :
    Odometer D K (Measurement D K TO) TO where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := compatible
  function := fullyAdaptiveFunction domain metric
  normalized := fun _ => Random.pure_normalized _
  private' := fun E x y d_in budget near hvalid =>
    RosterLeafPrivacy.of_views
      (fun h n => fullyAdaptive_view (TO := TO) E domain metric compatible d_in budget x h n)
      (fun h n => fullyAdaptive_view (TO := TO) E domain metric compatible d_in budget y h n)
      (filteredFit_private E domain metric d_in budget x y near hvalid)

end OpenDP.PureCore
