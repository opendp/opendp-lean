module

public import OpenDP.Protocols
public meta import Mathlib.Tactic.Linarith

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

theorem Law.dirac_bind (a : A) (f : A → Law B) :
    (Law.dirac a).bind f = f a := by
  classical
  funext b
  change (∑' x, Law.dirac a x * f x b) = f a b
  rw [tsum_eq_single a]
  · simp [Law.dirac]
  · intro x hx
    simp [Law.dirac,hx]

theorem Law.push_bind (p : Law A) (f : A → B) (g : B → Law C) :
    (p.push f).bind g = p.bind (g ∘ f) := by
  funext c
  exact p.push_expectation f (fun b => g b c)

theorem Law.bind_point_bound (p q : Law A) (f g : A → Law B)
    (m n : ℝ≥0∞) (hp : ∀ a, p a ≤ m * q a)
    (hf : ∀ a b, f a b ≤ n * g a b) (b : B) :
    p.bind f b ≤ (m*n) * q.bind g b := by
  change (∑' a, p a * f a b) ≤ (m*n) * ∑' a, q a * g a b
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro a
  calc
    _ ≤ (m * q a) * (n * g a b) := mul_le_mul' (hp a) (hf a b)
    _ = _ := by ac_rfl

/-- Public budget transition; missing costs are rejected. -/
def pureDPCharge (r : Rat) (cost : Option Rat) : Option Rat :=
  match cost with
  | some e => if 0 ≤ e ∧ e ≤ r then some (r-e) else none
  | none => none

/-- A budget policy controls admission; rejection makes no private draw. -/
noncomputable def budgetProtocol (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (admit : R → Q → Option R) (initial : R) : Protocol X Q (Option A) where
  State := R
  init _ := Law.dirac initial
  step x r q :=
    match admit r q with
    | some next => (reply x q).push (fun a => (next,some a))
    | none => Law.dirac (r,none)
  init_probability _ := Law.dirac_probability _
  step_probability x r q := by
    cases admit r q with
    | none => exact Law.dirac_probability _
    | some next => exact Law.push_probability _ (hreply x q) _

noncomputable def pureDPFilter (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (cost : Q → Option Rat) (budget : Rat) : Protocol X Q (Option A) :=
  budgetProtocol reply hreply (fun r q => pureDPCharge r (cost q)) budget

private theorem exp_factor_mul (a b : Rat) :
    ENNReal.ofReal (Real.exp (a : ℝ)) * ENNReal.ofReal (Real.exp (b : ℝ)) =
      ENNReal.ofReal (Real.exp ((a+b : Rat) : ℝ)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  push_cast
  rfl

/-- Pathwise remaining budget controls the entire observable transcript,
    not just the next answer. Rejections consume no budget or private draw. -/
theorem pureDPFilter_run_bound (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (cost : Q → Option Rat) (budget : Rat) (x y : X)
    (hcost : ∀ q e, cost q = some e → ∀ a,
      reply x q a ≤ ENNReal.ofReal (Real.exp (e : ℝ)) * reply y q a)
    (analyst : Analyst Q (Option A)) (n : Nat)
    (r : Rat) (hr : 0 ≤ r) (history : History Q (Option A))
    (out : History Q (Option A)) :
    (pureDPFilter reply hreply cost budget).run x analyst n r history out ≤
      ENNReal.ofReal (Real.exp (r : ℝ)) *
        (pureDPFilter reply hreply cost budget).run y analyst n r history out := by
  have hone (r : Rat) (hr : 0 ≤ r) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (r : ℝ)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by exact_mod_cast hr))
  have hrefl (p : ℝ≥0∞) (r : Rat) (hr : 0 ≤ r) :
      p ≤ ENNReal.ofReal (Real.exp (r : ℝ)) * p := by
    simpa only [one_mul] using mul_le_mul' (hone r hr) (le_refl p)
  induction n generalizing r history out with
  | zero => exact hrefl _ r hr
  | succ n ih =>
    let p := pureDPFilter reply hreply cost budget
    change (match analyst history with
      | none => Law.dirac history
      | some q => (p.step x r q).bind fun (next,a) =>
          p.run x analyst n next ((q,a)::history)) out ≤
      ENNReal.ofReal (Real.exp (r : ℝ)) *
        (match analyst history with
        | none => Law.dirac history
        | some q => (p.step y r q).bind fun (next,a) =>
            p.run y analyst n next ((q,a)::history)) out
    dsimp only [p]
    cases hq : analyst history with
    | none => exact hrefl _ r hr
    | some q =>
      cases he : cost q with
      | none =>
        simp only [pureDPFilter,budgetProtocol,pureDPCharge,he,Law.dirac_bind]
        exact ih r hr ((q,none)::history) out
      | some e =>
        by_cases ha : 0 ≤ e ∧ e ≤ r
        · simp only [pureDPFilter,budgetProtocol,pureDPCharge,he,ite_eq_left ha,Law.push_bind]
          have hrem : 0 ≤ r-e := sub_nonneg.mpr ha.2
          have h := Law.bind_point_bound (reply x q) (reply y q)
            (fun a => (pureDPFilter reply hreply cost budget).run x analyst n
              (r-e) ((q,some a)::history))
            (fun a => (pureDPFilter reply hreply cost budget).run y analyst n
              (r-e) ((q,some a)::history))
            (ENNReal.ofReal (Real.exp (e : ℝ)))
            (ENNReal.ofReal (Real.exp ((r-e : Rat) : ℝ)))
            (hcost q e he)
            (fun a b => by
              exact ih (r-e) hrem ((q,some a)::history) b) out
          rw [exp_factor_mul,show e+(r-e) = r by linarith] at h
          exact h
        · simp only [pureDPFilter,budgetProtocol,pureDPCharge,he,ite_eq_right ha,Law.dirac_bind]
          exact ih r hr ((q,none)::history) out

/-- Finite adaptive transcripts satisfy the fixed pure-DP budget, including
    all analyst queries and rejected requests. The reverse direction follows
    from the same theorem with x and y exchanged. -/
theorem pureDPFilter_view_bound (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (cost : Q → Option Rat) (budget : Rat) (hb : 0 ≤ budget) (x y : X)
    (hcost : ∀ q e, cost q = some e → ∀ a,
      reply x q a ≤ ENNReal.ofReal (Real.exp (e : ℝ)) * reply y q a)
    (analyst : Analyst Q (Option A)) (n : Nat) (event : History Q (Option A) → Bool) :
    ((pureDPFilter reply hreply cost budget).view x analyst n).mass event ≤
      ENNReal.ofReal (Real.exp (budget : ℝ)) *
        ((pureDPFilter reply hreply cost budget).view y analyst n).mass event := by
  apply Law.mass_le_mul
  intro out
  change ((Law.dirac budget).bind fun s =>
    (pureDPFilter reply hreply cost budget).run x analyst n s []) out ≤
    ENNReal.ofReal (Real.exp (budget : ℝ)) *
      ((Law.dirac budget).bind fun s =>
        (pureDPFilter reply hreply cost budget).run y analyst n s []) out
  simp only [Law.dirac_bind]
  exact pureDPFilter_run_bound reply hreply cost budget x y hcost analyst n budget hb [] out

/-- The cost of a realized transcript is not a fixed privacy parameter.
    Every admitted one-shot query contributes its public pure-DP bound. -/
def transcriptPureCost (cost : Q → Rat) (history : History Q (Option A)) : Rat :=
  (history.map fun qa => cost qa.1).sum

/-- An uncapped sequence of one-shot queries. The query history, rather than
    a remaining budget, determines the realized accounting report. -/
noncomputable def pureDPOdometer (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability) : Protocol X Q (Option A) :=
  budgetProtocol reply hreply (fun (_ : Unit) _ => some ()) ()

/-- Pointwise ex-post pure DP. This is deliberately not a claim that a
    random realized sum is an ordinary DP bound on the whole transcript. -/
theorem pureDPOdometer_run_bound (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (cost : Q → Rat) (x y : X)
    (hcost : ∀ q a, reply x q a ≤ ENNReal.ofReal (Real.exp (cost q : ℝ)) * reply y q a)
    (analyst : Analyst Q (Option A)) (n : Nat)
    (history out : History Q (Option A)) :
    (pureDPOdometer reply hreply).run x analyst n () history out ≤
      ENNReal.ofReal (Real.exp ((transcriptPureCost cost out -
        transcriptPureCost cost history : Rat) : ℝ)) *
        (pureDPOdometer reply hreply).run y analyst n () history out := by
  classical
  induction n generalizing history with
  | zero =>
    change Law.dirac history out ≤ _ * Law.dirac history out
    by_cases h : out = history
    · subst out
      simp [Law.dirac]
    · simp [Law.dirac,h]
  | succ n ih =>
    change (match analyst history with
      | none => Law.dirac history
      | some q => ((pureDPOdometer reply hreply).step x () q).bind fun (next,a) =>
          (pureDPOdometer reply hreply).run x analyst n next ((q,a)::history)) out ≤
      _ * (match analyst history with
      | none => Law.dirac history
      | some q => ((pureDPOdometer reply hreply).step y () q).bind fun (next,a) =>
          (pureDPOdometer reply hreply).run y analyst n next ((q,a)::history)) out
    cases hq : analyst history with
    | none =>
      by_cases h : out = history
      · subst out
        simp [Law.dirac]
      · simp [Law.dirac,h]
    | some q =>
      simp only [pureDPOdometer,budgetProtocol,Law.push_bind]
      change (∑' a, reply x q a *
        (pureDPOdometer reply hreply).run x analyst n () ((q,some a)::history) out) ≤
        _ * ∑' a, reply y q a *
          (pureDPOdometer reply hreply).run y analyst n () ((q,some a)::history) out
      rw [← ENNReal.tsum_mul_left]
      apply tsum_le_tsum
      intro a
      have hh := ih ((q,some a)::history)
      have hc : transcriptPureCost cost ((q,some a)::history) =
          cost q + transcriptPureCost cost history := rfl
      rw [hc] at hh
      calc
        _ ≤ _ := mul_le_mul' (hcost q a) hh
        _ = _ := by
          rw [mul_mul_mul_comm,exp_factor_mul,show cost q +
            (transcriptPureCost cost out - (cost q + transcriptPureCost cost history)) =
            transcriptPureCost cost out - transcriptPureCost cost history by linarith]

end OpenDP
