module

public import OpenDP.Protocols
public import OpenDP.Accounting.Budget
public meta import Mathlib.Tactic.Linarith

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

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

/-- Public admission needs only a relation on transcript laws, its
    deterministic stopping case, and its conditional bind rule. Rejection
    preserves the state and requires no private composition step. -/
theorem budgetProtocol_run_relation (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (admit : R → Q → Option R) (initial : R)
    (valid : R → Prop)
    (rel : R → Law (History Q (Option A)) → Law (History Q (Option A)) → Prop)
    (x y : X)
    (hstop : ∀ r, valid r → ∀ h, rel r (Law.dirac h) (Law.dirac h))
    (hcharge : ∀ r q next, valid r → admit r q = some next →
      valid next ∧ ∀ f g : A → Law (History Q (Option A)),
        (∀ a, (f a).IsProbability) → (∀ a, (g a).IsProbability) →
        (∀ a, rel next (f a) (g a)) →
        rel r ((reply x q).bind f) ((reply y q).bind g))
    (analyst : Analyst Q (Option A)) (n : Nat)
    (r : R) (hr : valid r) (history : History Q (Option A)) :
    rel r ((budgetProtocol reply hreply admit initial).run x analyst n r history)
      ((budgetProtocol reply hreply admit initial).run y analyst n r history) := by
  let p := budgetProtocol reply hreply admit initial
  induction n generalizing r history with
  | zero => exact hstop r hr history
  | succ n ih =>
    change rel r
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
    | none => exact hstop r hr history
    | some q =>
      cases hc : admit r q with
      | none =>
        simp only [budgetProtocol,hc,Law.dirac_bind]
        exact ih r hr ((q,none)::history)
      | some next =>
        simp only [budgetProtocol,hc,Law.push_bind]
        obtain ⟨hn,hbind⟩ := hcharge r q next hr hc
        exact hbind _ _
          (fun a => p.run_probability x analyst n next ((q,some a)::history))
          (fun a => p.run_probability y analyst n next ((q,some a)::history))
          (fun a => ih next hn ((q,some a)::history))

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
  have stop (r : R) (hr : valid r) (h : History Q (Option A)) :
      ApproxDPBound (eps r) (delta r) (Law.dirac h) (Law.dirac h) := by
    apply ApproxDPBound.weaken 0 0 _ _ _ _ _ (hv r hr).1 (hv r hr).2.1
    intro event
    simp [slack]
  apply budgetProtocol_run_relation reply hreply admit initial valid
    (fun r => ApproxDPBound (eps r) (delta r)) x y stop _ analyst n r hr history
  intro r q next hr hc
  obtain ⟨e,d,hn,hd,hd1,hb,he,hsl⟩ := hcharge r q next hr hc
  refine ⟨hn,?_⟩
  intro f g hf _ hk
  have h := ApproxDPBound.bind e (eps next) d (delta next)
    (reply x q) (reply y q) f g (hreply x q) (hreply y q) hf
    hd hd1 (hv next hn).2.1 (hv next hn).2.2 hb hk
  exact ApproxDPBound.weaken _ _ _ _ _ _ h he hsl

/-- Exact DP is the zero-slack case of the sequential budget invariant. -/
theorem budgetProtocol_run_pureDP (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (admit : R → Q → Option R) (initial : R)
    (eps : R → Rat) (valid : R → Prop)
    (hv : ∀ r, valid r → 0 ≤ eps r) (x y : X)
    (hcharge : ∀ r q next, valid r → admit r q = some next →
      ∃ e : Rat, valid next ∧
        (∀ a, reply x q a ≤ ENNReal.ofReal (Real.exp (e : ℝ)) * reply y q a) ∧
        e + eps next ≤ eps r)
    (analyst : Analyst Q (Option A)) (n : Nat)
    (r : R) (hr : valid r) (history out : History Q (Option A)) :
    (budgetProtocol reply hreply admit initial).run x analyst n r history out ≤
      ENNReal.ofReal (Real.exp (eps r : ℝ)) *
        (budgetProtocol reply hreply admit initial).run y analyst n r history out := by
  have h := budgetProtocol_run_approxDP reply hreply admit initial eps (fun _ => 0) valid
    (fun r hr => ⟨hv r hr,le_rfl,by decide⟩) x y (by
      intro r q next hr ha
      obtain ⟨e,hn,hb,he⟩ := hcharge r q next hr ha
      refine ⟨e,0,hn,le_rfl,by decide,?_,he,by simp [productSlack]⟩
      intro event
      simpa [slack] using (Law.mass_le_mul (reply x q) (reply y q) _ hb event))
    analyst n r hr history
  apply Law.point_le_mul
  intro event
  simpa [slack] using h event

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
  apply budgetProtocol_run_pureDP reply hreply (fun r q => pureDPCharge r (cost q))
    budget id (0 ≤ ·) (fun _ h => h) x y _ analyst n r hr history out
  intro r q next _ h
  cases hc : cost q with
  | none => simp [pureDPCharge,hc] at h
  | some e =>
    by_cases he : 0 ≤ e ∧ e ≤ r
    · have hn : r-e = next := by simpa [pureDPCharge,hc,he] using h
      subst next
      exact ⟨e,sub_nonneg.mpr he.2,hcost q e hc,by change e + (r-e) ≤ r; linarith⟩
    · simp [pureDPCharge,hc,he] at h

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

/-- A transcript with valid scalar costs that fits the fixed cap can
    have all of its costs charged. The residual budget is conserved
    in exact rational coordinates. -/
theorem scalarReplay_of_fits (cost : Q → Option (Rat × Rat))
    (f : Q → Rat × Rat) (budget : Rat × Rat) (history : History Q (Option A))
    (hc : ∀ qa ∈ history, qa.2 ≠ none ∧ cost qa.1 = some (f qa.1) ∧
      0 ≤ (f qa.1).1 ∧ 0 ≤ (f qa.1).2 ∧ (f qa.1).2 ≤ 1)
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (he : (scalarMixtureTotal (history.map fun qa => f qa.1)).1 ≤ budget.1)
    (hd : (scalarMixtureTotal (history.map fun qa => f qa.1)).2 ≤ budget.2) :
    ∃ r, replayBudget (fun r q => (cost q).bind (scalarBudgetCharge r)) budget history = some r ∧
      (0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.2 < 1) ∧
      (scalarMixtureTotal (history.map fun qa => f qa.1)).1+r.1 = budget.1 ∧
      productSlack (scalarMixtureTotal (history.map fun qa => f qa.1)).2 r.2 = budget.2 := by
  induction history with
  | nil =>
    refine ⟨budget,rfl,hb,?_,?_⟩
    · simp [scalarMixtureTotal]
    · simp [scalarMixtureTotal,productSlack]
  | cons qa history ih =>
    obtain ⟨q,answer⟩ := qa
    have hq := hc (q,answer) (by simp)
    cases answer with
    | none => exact False.elim (hq.1 rfl)
    | some answer =>
      let c := f q
      let t := scalarMixtureTotal (history.map fun qa => f qa.1)
      have ht := scalarMixtureTotal_valid (history.map fun qa => f qa.1) (by
        intro b h
        obtain ⟨qa,hqa,rfl⟩ := List.mem_map.mp h
        exact (hc qa (by simp [hqa])).2.2)
      have hc' : 0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ 1 := hq.2.2
      have he' : c.1+t.1 ≤ budget.1 := he
      have hd' : productSlack c.2 t.2 ≤ budget.2 := hd
      have hte : t.1 ≤ budget.1 := by linarith [hc'.1]
      have htd : t.2 ≤ budget.2 := by
        unfold productSlack at hd'
        nlinarith [mul_nonneg hc'.2.1 (sub_nonneg.mpr ht.2.2)]
      obtain ⟨r,hr,hv,her,hdr⟩ := ih (fun qa h => hc qa (by simp [h])) hte htd
      have hce : c.1 ≤ r.1 := by linarith
      have hpos : 0 < 1-t.2 := by linarith [hb.2.2]
      have hcd : c.2 ≤ r.2 := by
        have hm : (1-t.2)*c.2 ≤ (1-t.2)*r.2 := by
          unfold productSlack at hd' hdr
          nlinarith
        by_contra! h
        exact (not_lt_of_ge hm) (mul_lt_mul_of_pos_left h hpos)
      have hcharge : scalarBudgetCharge r c =
          some (r.1-c.1,(r.2-c.2)/(1-c.2)) := by
        simp [scalarBudgetCharge,hc'.1,hce,hc'.2.1,hcd,hv.2.2]
      let next := (r.1-c.1,(r.2-c.2)/(1-c.2))
      have hn := scalarBudgetCharge_sound r c next hcharge
      have hlt : next.2 < 1 := by
        by_contra! h
        have hone : next.2 = 1 := le_antisymm hn.1.2.2 h
        have hbad := hn.2.2
        rw [hone] at hbad
        simp [productSlack] at hbad
        linarith [hv.2.2]
      refine ⟨next,?_,⟨hn.1.1,hn.1.2.1,hlt⟩,?_,?_⟩
      · change (replayBudget (fun r q => (cost q).bind (scalarBudgetCharge r))
          budget history).bind (fun r => (cost q).bind (scalarBudgetCharge r)) = some next
        rw [hr,hq.2.1]
        exact hcharge
      · change c.1+t.1+next.1 = budget.1
        linarith [hn.2.1]
      · change productSlack (productSlack c.2 t.2) next.2 = budget.2
        calc
          _ = productSlack t.2 (productSlack c.2 next.2) := by
            unfold productSlack
            ring
          _ = budget.2 := by rw [hn.2.2,hdr]

end OpenDP
