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

/-- A deterministic continuation is a pushforward. -/
theorem Law.bind_dirac (p : Law A) (f : A → B) :
    p.bind (fun a => Law.dirac (f a)) = p.push f := by
  classical
  funext b
  unfold Law.bind Law.dirac Law.push
  apply tsum_congr
  intro a
  by_cases h : f a = b
  · subst b
    simp
  · have hn : b ≠ f a := Ne.symm h
    simp [h,hn]

theorem Law.push_bind (p : Law A) (f : A → B) (g : B → Law C) :
    (p.push f).bind g = p.bind (g ∘ f) := by
  funext c
  exact p.push_expectation f (fun b => g b c)

/-- Two deterministic changes of state coordinates compose. -/
theorem Law.push_comp (p : Law A) (f : A → B) (g : B → C) :
    Law.push (Law.push p f) g = Law.push p (g ∘ f) := by
  classical
  funext c
  change (∑' b, if g b = c then p.push f b else 0) =
    ∑' a, if g (f a) = c then p a else 0
  have h := p.push_expectation f (fun b => if g b = c then 1 else 0)
  simpa only [mul_ite,mul_one,mul_zero] using h

theorem Law.dirac_push (a : A) (f : A → B) :
    Law.push (Law.dirac a) f = Law.dirac (f a) := by
  classical
  funext b
  change (∑' x, if f x = b then Law.dirac a x else 0) = Law.dirac (f a) b
  rw [tsum_eq_single a]
  · by_cases h : f a = b
    · subst b; simp [Law.dirac]
    · simp [Law.dirac,h,Ne.symm h]
  · intro x hx
    simp [Law.dirac,hx]

/-- A local state abstraction that preserves the joint next-state and
    answer law also preserves every finite adaptive interaction. The
    abstract state need not expose concrete allocation identities or
    bookkeeping. -/
theorem Protocol.run_refinement (p v : Protocol X Q A) (project : p.State → v.State)
    (x : X)
    (hstep : ∀ s q, Law.push (p.step x s q) (fun a => (project a.1,a.2)) =
      v.step x (project s) q)
    (analyst : Analyst Q A) (n : Nat) (s : p.State) (history : History Q A) :
    p.run x analyst n s history = v.run x analyst n (project s) history := by
  induction n generalizing s history with
  | zero => rfl
  | succ n ih =>
    rw [Protocol.run,Protocol.run]
    cases analyst history with
    | none => rfl
    | some q =>
      change (p.step x s q).bind (fun a =>
        p.run x analyst n a.1 ((q,a.2)::history)) =
        (v.step x (project s) q).bind (fun a =>
          v.run x analyst n a.1 ((q,a.2)::history))
      rw [← hstep s q,Law.push_bind]
      apply congrArg (Law.bind (p.step x s q))
      funext a
      exact ih a.1 ((q,a.2)::history)

/-- The full view equality follows from the two local obligations,
    initialization and a joint transition law, even for adaptive analysts.
    This is a conditional simulation theorem, not an axiom about IO. -/
theorem Protocol.view_refinement (p v : Protocol X Q A) (project : p.State → v.State)
    (x : X) (hinit : Law.push (p.init x) project = v.init x)
    (hstep : ∀ s q, Law.push (p.step x s q) (fun a => (project a.1,a.2)) =
      v.step x (project s) q)
    (analyst : Analyst Q A) (n : Nat) :
    p.view x analyst n = v.view x analyst n := by
  rw [Protocol.view,Protocol.view,← hinit,Law.push_bind]
  apply congrArg (Law.bind (p.init x))
  funext s
  exact p.run_refinement v project x hstep analyst n s []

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

/-- Charge and record an admitted request in the same transition.
    The ledger is in reverse chronological order. -/
def recordBudgetCharge (charge : R → C → Option R)
    (s : R × List I) (request : C × I) : Option (R × List I) :=
  (charge s.1 request.1).map fun next => (next,request.2::s.2)

/-- Public budget transition; missing costs are rejected. -/
def pureDPCharge (r : Rat) (cost : Option Rat) : Option Rat :=
  match cost with
  | some e => if 0 ≤ e ∧ e ≤ r then some (r-e) else none
  | none => none

/-- Atomic admission transition. The first component is the mutex slot;
    the second is the charged state owned by the reservation finalizer. -/
def reserveBudgetStep (charge : R → C → Option R)
    (current : Option R) (g : C) : Option R × Option R :=
  match current.bind (fun r => charge r g) with
  | none => (current,none)
  | some next => (none,some next)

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

/-- Ordinary approximate DP in exact rational accounting coordinates. -/
def ApproxDPBound (e d : Rat) (p q : Law A) : Prop :=
  ∀ event, p.mass event ≤ ENNReal.ofReal (Real.exp (e : ℝ))*q.mass event+slack d

/-- The conditional bound uses the same multiplicative slack as
    independent composition. No mixture witness is required. -/
theorem ApproxDPBound.bind (e f d k : Rat) (p q : Law A) (u v : A → Law B)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hu : ∀ a, (u a).IsProbability)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hk : 0 ≤ k) (hk1 : k ≤ 1)
    (h : ApproxDPBound e d p q)
    (hnext : ∀ a, ApproxDPBound f k (u a) (v a)) :
    ApproxDPBound (e+f) (productSlack d k) (p.bind u) (q.bind v) := by
  intro event
  have hle (r : Rat) (hr : r ≤ 1) : slack r ≤ 1 := by
    unfold slack
    simpa using ENNReal.ofReal_le_ofReal (show (r : ℝ) ≤ 1 by exact_mod_cast hr)
  have hb := hockeyStick_bind p q u v hp hq hu
    (ENNReal.ofReal (Real.exp (e : ℝ))) (ENNReal.ofReal (Real.exp (f : ℝ)))
    (slack d) (slack k) (by simp) (hle d hd1) (hle k hk1) h hnext event
  rw [exp_factor_mul] at hb
  have hslack : slack d+(1-slack d)*slack k = slack (productSlack d k) := by
    unfold slack
    have hd' : 0 ≤ (d : ℝ) := by exact_mod_cast hd
    have hk' : 0 ≤ (k : ℝ) := by exact_mod_cast hk
    have hd1' : (d : ℝ) ≤ 1 := by exact_mod_cast hd1
    have hs : 1-ENNReal.ofReal (d : ℝ) = ENNReal.ofReal (1-(d : ℝ)) := by
      rw [ENNReal.ofReal_sub _ hd',ENNReal.ofReal_one]
    rw [hs,← ENNReal.ofReal_mul (sub_nonneg.mpr hd1'),
      ← ENNReal.ofReal_add hd' (mul_nonneg (sub_nonneg.mpr hd1') hk')]
    congr 1
    unfold productSlack
    push_cast
    ring
  rwa [hslack] at hb

theorem ApproxDPBound.weaken (e d E D : Rat) (p q : Law A)
    (h : ApproxDPBound e d p q) (he : e ≤ E) (hd : d ≤ D) :
    ApproxDPBound E D p q := by
  intro event
  apply (h event).trans
  exact add_le_add
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by exact_mod_cast he))) le_rfl)
    (ENNReal.ofReal_le_ofReal (by exact_mod_cast hd))

/-- A deterministic public admission transition is sufficient for an
    approximate-DP transcript bound with remaining scalar budgets. -/
theorem budgetProtocol_run_approxDP (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (admit : R → Q → Option R) (initial : R)
    (eps delta : R → Rat) (valid : R → Prop)
    (hv : ∀ r, valid r → 0 ≤ eps r ∧ 0 ≤ delta r ∧ delta r ≤ 1)
    (x y : X)
    (hcharge : ∀ r q next, valid r → admit r q = some next →
      ∃ e d : Rat, valid next ∧ 0 ≤ d ∧ d ≤ 1 ∧
        ApproxDPBound e d (reply x q) (reply y q) ∧
        e+eps next ≤ eps r ∧ productSlack d (delta next) ≤ delta r)
    (analyst : Analyst Q (Option A)) (n : Nat)
    (r : R) (hr : valid r) (history : History Q (Option A)) :
    ApproxDPBound (eps r) (delta r)
      ((budgetProtocol reply hreply admit initial).run x analyst n r history)
      ((budgetProtocol reply hreply admit initial).run y analyst n r history) := by
  let p := budgetProtocol reply hreply admit initial
  have stop (r : R) (hr : valid r) (h : History Q (Option A)) :
      ApproxDPBound (eps r) (delta r) (Law.dirac h) (Law.dirac h) := by
    apply ApproxDPBound.weaken 0 0 _ _ _ _ _ (hv r hr).1 (hv r hr).2.1
    intro event
    simp [slack]
  induction n generalizing r history with
  | zero => exact stop r hr history
  | succ n ih =>
    change ApproxDPBound (eps r) (delta r)
      (match analyst history with
       | none => Law.dirac history
       | some q => (p.step x r q).bind fun (next,a) =>
          p.run x analyst n next ((q,a)::history))
      (match analyst history with
       | none => Law.dirac history
       | some q => (p.step y r q).bind fun (next,a) =>
          p.run y analyst n next ((q,a)::history))
    dsimp only [p]
    cases hq : analyst history with
    | none => exact stop r hr history
    | some q =>
      cases hc : admit r q with
      | none =>
        simp only [budgetProtocol,hc,Law.dirac_bind]
        exact ih r hr ((q,none)::history)
      | some next =>
        simp only [budgetProtocol,hc,Law.push_bind]
        obtain ⟨e,d,hn,hd,hd1,hb,he,hsl⟩ := hcharge r q next hr hc
        let f := fun a => p.run x analyst n next ((q,some a)::history)
        let g := fun a => p.run y analyst n next ((q,some a)::history)
        have h := ApproxDPBound.bind e (eps next) d (delta next)
          (reply x q) (reply y q) f g (hreply x q) (hreply y q)
          (fun a => p.run_probability x analyst n next ((q,some a)::history))
          hd hd1 (hv next hn).2.1 (hv next hn).2.2 hb
          (fun a => ih next hn ((q,some a)::history))
        exact ApproxDPBound.weaken _ _ _ _ _ _ h he hsl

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
    Every one-shot query contributes its public cost. -/
def transcriptCost (cost : Q → Rat) (history : History Q (Option A)) : Rat :=
  (history.map fun qa => cost qa.1).sum

/-- An uncapped sequence of one-shot queries. The query history, rather than
    a remaining budget, determines the realized accounting report. -/
noncomputable def odometerProtocol (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability) : Protocol X Q (Option A) :=
  budgetProtocol reply hreply (fun (_ : Unit) _ => some ()) ()

/-- Replay a public admission policy on an uncapped transcript. A rejected
    query or an over-budget prefix makes the entire transcript inadmissible. -/
def replayBudget (admit : R → Q → Option R) (initial : R) :
    History Q (Option A) → Option R
  | [] => some initial
  | (_,none)::_ => none
  | (q,some _)::history => (replayBudget admit initial history).bind (fun r => admit r q)

private theorem Protocol.run_zero_of_failed_replay (p : Protocol X Q (Option A))
    (admit : R → Q → Option R) (initial : R) (x : X)
    (analyst : Analyst Q (Option A)) (n : Nat) (s : p.State)
    (history out : History Q (Option A)) (final : R)
    (hbad : replayBudget admit initial history = none)
    (hout : replayBudget admit initial out = some final) :
    p.run x analyst n s history out = 0 := by
  classical
  have hne (h : History Q (Option A)) (hh : replayBudget admit initial h = none) :
      out ≠ h := by
    intro he
    rw [he,hh] at hout
    contradiction
  induction n generalizing s history with
  | zero => simp [Protocol.run,Law.dirac,hne history hbad]
  | succ n ih =>
    rw [Protocol.run]
    cases hq : analyst history with
    | none => simp [Law.dirac,hne history hbad]
    | some q =>
      unfold Law.bind
      have hz (v : p.State × Option A) :
          p.run x analyst n v.1 ((q,v.2)::history) out = 0 := by
        apply ih
        cases v.2 with
        | none => rfl
        | some a => simp [replayBudget,hbad]
      simp [hz]

/-- On a transcript that passes every admission, the capped and uncapped
    executions assign exactly the same probability. This holds for any
    deterministic public budget policy. -/
theorem budgetProtocol_run_eq_odometer_on_accepted (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (admit : R → Q → Option R) (initial : R) (x : X)
    (analyst : Analyst Q (Option A)) (n : Nat) (r final : R)
    (history out : History Q (Option A))
    (hprefix : replayBudget admit initial history = some r)
    (hout : replayBudget admit initial out = some final) :
    (budgetProtocol reply hreply admit initial).run x analyst n r history out =
      (odometerProtocol reply hreply).run x analyst n () history out := by
  induction n generalizing r history with
  | zero => rfl
  | succ n ih =>
    simp only [Protocol.run]
    cases hq : analyst history with
    | none => rfl
    | some q =>
      cases hc : admit r q with
      | none =>
        simp only [odometerProtocol,budgetProtocol,hc,Law.dirac_bind,Law.push_bind]
        change (budgetProtocol reply hreply admit initial).run x analyst n r
          ((q,none)::history) out = ∑' a, reply x q a *
            (odometerProtocol reply hreply).run x analyst n () ((q,some a)::history) out
        have hf := Protocol.run_zero_of_failed_replay
          (budgetProtocol reply hreply admit initial) admit initial x analyst n r
          ((q,none)::history) out final rfl hout
        have ho (a : A) := Protocol.run_zero_of_failed_replay
          (odometerProtocol reply hreply) admit initial x analyst n ()
          ((q,some a)::history) out final (by simp [replayBudget,hprefix,hc]) hout
        simp [hf,ho]
      | some next =>
        simp only [odometerProtocol,budgetProtocol,hc,Law.push_bind]
        change (∑' a, reply x q a *
          (budgetProtocol reply hreply admit initial).run x analyst n next
            ((q,some a)::history) out) = ∑' a, reply x q a *
          (odometerProtocol reply hreply).run x analyst n () ((q,some a)::history) out
        apply tsum_congr
        intro a
        rw [ih next ((q,some a)::history) (by simp [replayBudget,hprefix,hc])]

/-- Events restricted to admissible transcripts have identical mass under
    the odometer and the corresponding filter. -/
theorem odometer_mass_eq_filter (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (admit : R → Q → Option R) (initial : R) (x : X)
    (analyst : Analyst Q (Option A)) (n : Nat)
    (event : History Q (Option A) → Bool)
    (hevent : ∀ out, event out = true →
      ∃ r, replayBudget admit initial out = some r) :
    ((odometerProtocol reply hreply).view x analyst n).mass event =
      ((budgetProtocol reply hreply admit initial).view x analyst n).mass event := by
  unfold Law.mass
  apply tsum_congr
  intro out
  by_cases he : event out = true
  · simp [he]
    obtain ⟨r,hr⟩ := hevent out he
    have h := budgetProtocol_run_eq_odometer_on_accepted reply hreply admit initial
      x analyst n initial r [] out rfl hr
    simpa only [Protocol.view,odometerProtocol,budgetProtocol,Law.dirac_bind] using h.symm
  · simp [he]

/-- Two normalized laws agreeing on an event remain identical after
    censoring everything outside that event to a single outcome. -/
theorem Law.censored_eq_of_point (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (event : A → Bool) (hpoint : ∀ a, event a = true → p a = q a) :
    p.push (fun a => if event a then some a else none) =
      q.push (fun a => if event a then some a else none) := by
  classical
  have hmass : p.mass event = q.mass event := by
    unfold Law.mass
    apply tsum_congr
    intro a
    by_cases he : event a = true
    · simp [he,hpoint a he]
    · simp [he]
  have hsplit (u : Law A) (hu : u.IsProbability) :
      u.mass (fun out => !event out) + u.mass event = 1 := by
    unfold Law.mass
    rw [← tsum_add,← hu]
    apply tsum_congr
    intro out
    cases he : event out <;> simp [he]
  have hnot : p.mass (fun out => !event out) = q.mass (fun out => !event out) := by
    have hs := hsplit p hp
    rw [hmass] at hs
    exact (ENNReal.add_right_inj
      (ne_top_of_le_ne_top (by simp) (q.mass_le_one_of_probability hq event))).mp
      (by simpa only [add_comm] using hs.trans (hsplit q hq).symm)
  funext out
  cases out with
  | none =>
    have hn (u : Law A) :
        u.push (fun out => if event out then some out else none) none =
          u.mass (fun out => !event out) := by
      unfold Law.push Law.mass
      apply tsum_congr
      intro out
      cases he : event out <;> simp [he]
    rw [hn p,hn q,hnot]
  | some out =>
    unfold Law.push
    apply tsum_congr
    intro h
    by_cases he : event h = true
    · rw [hpoint h he]
    · simp [he]

/-- Censoring all inadmissible transcripts to a single outcome produces
    the same normalized law under the capped and uncapped executions. -/
theorem odometer_censored_eq_filter (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (admit : R → Q → Option R) (initial : R) (x : X)
    (analyst : Analyst Q (Option A)) (n : Nat)
    (event : History Q (Option A) → Bool)
    (hevent : ∀ out, event out = true →
      ∃ r, replayBudget admit initial out = some r) :
    ((odometerProtocol reply hreply).view x analyst n).push
      (fun out => if event out then some out else none) =
    ((budgetProtocol reply hreply admit initial).view x analyst n).push
      (fun out => if event out then some out else none) := by
  classical
  let p := (odometerProtocol reply hreply).view x analyst n
  let q := (budgetProtocol reply hreply admit initial).view x analyst n
  have hpoint (out : History Q (Option A)) (he : event out = true) :
      p out = q out := by
    obtain ⟨r,hr⟩ := hevent out he
    have h := budgetProtocol_run_eq_odometer_on_accepted reply hreply admit initial
      x analyst n initial r [] out rfl hr
    simpa only [p,q,Protocol.view,odometerProtocol,budgetProtocol,Law.dirac_bind] using h.symm
  exact Law.censored_eq_of_point p q
    ((odometerProtocol reply hreply).view_probability x analyst n)
    ((budgetProtocol reply hreply admit initial).view_probability x analyst n)
    event hpoint

/-- Pointwise ex-post pure DP. This is deliberately not a claim that a
    random realized sum is an ordinary DP bound on the whole transcript. -/
theorem pureDPOdometer_run_bound (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (cost : Q → Rat) (x y : X)
    (hcost : ∀ q a, reply x q a ≤ ENNReal.ofReal (Real.exp (cost q : ℝ)) * reply y q a)
    (analyst : Analyst Q (Option A)) (n : Nat)
    (history out : History Q (Option A)) :
    (odometerProtocol reply hreply).run x analyst n () history out ≤
      ENNReal.ofReal (Real.exp ((transcriptCost cost out -
        transcriptCost cost history : Rat) : ℝ)) *
        (odometerProtocol reply hreply).run y analyst n () history out := by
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
      | some q => ((odometerProtocol reply hreply).step x () q).bind fun (next,a) =>
          (odometerProtocol reply hreply).run x analyst n next ((q,a)::history)) out ≤
      _ * (match analyst history with
      | none => Law.dirac history
      | some q => ((odometerProtocol reply hreply).step y () q).bind fun (next,a) =>
          (odometerProtocol reply hreply).run y analyst n next ((q,a)::history)) out
    cases hq : analyst history with
    | none =>
      by_cases h : out = history
      · subst out
        simp [Law.dirac]
      · simp [Law.dirac,h]
    | some q =>
      simp only [odometerProtocol,budgetProtocol,Law.push_bind]
      change (∑' a, reply x q a *
        (odometerProtocol reply hreply).run x analyst n () ((q,some a)::history) out) ≤
        _ * ∑' a, reply y q a *
          (odometerProtocol reply hreply).run y analyst n () ((q,some a)::history) out
      rw [← ENNReal.tsum_mul_left]
      apply tsum_le_tsum
      intro a
      have hh := ih ((q,some a)::history)
      have hc : transcriptCost cost ((q,some a)::history) =
          cost q + transcriptCost cost history := rfl
      rw [hc] at hh
      calc
        _ ≤ _ := mul_le_mul' (hcost q a) hh
        _ = _ := by
          rw [mul_mul_mul_comm,exp_factor_mul,show cost q +
            (transcriptCost cost out - (cost q + transcriptCost cost history)) =
            transcriptCost cost out - transcriptCost cost history by linarith]

end OpenDP
