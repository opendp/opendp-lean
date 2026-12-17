module

public import OpenDP.Protocols
public import OpenDP.Accounting.Replay
public meta import Mathlib.Tactic.Linarith

public import OpenDP.Odometer.Definitions

@[expose] public section

open scoped ENNReal

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange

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

/-- A state refinement preserving public admission preserves the entire
    transcript law, including rejected requests. -/
theorem budgetProtocol_run_refines (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (admit : R → Q → Option R) (abstract : S → Q → Option S)
    (project : R → S) (valid : R → Prop)
    (hvalid : ∀ r q next, valid r → admit r q = some next → valid next)
    (hrefine : ∀ r q, valid r → (admit r q).map project = abstract (project r) q)
    (initial : R) (x : X) (analyst : Analyst Q (Option A)) (n : Nat)
    (r : R) (hr : valid r) (history : History Q (Option A)) :
    (budgetProtocol reply hreply admit initial).run x analyst n r history =
      (budgetProtocol reply hreply abstract (project initial)).run x analyst n (project r) history := by
  induction n generalizing r history with
  | zero => rfl
  | succ n ih =>
    simp only [Protocol.run]
    cases hq : analyst history with
    | none => rfl
    | some q =>
      have he := hrefine r q hr
      cases hc : admit r q with
      | none =>
        have ha : abstract (project r) q = none := by simpa [hc] using he.symm
        simp only [budgetProtocol,hc,ha,Law.dirac_bind]
        exact ih r hr ((q,none)::history)
      | some next =>
        have ha : abstract (project r) q = some (project next) := by simpa [hc] using he.symm
        simp only [budgetProtocol,hc,ha,Law.push_bind]
        apply congrArg (Law.bind (reply x q))
        funext v
        exact ih next (hvalid r q next hr hc) ((q,some v)::history)

/-- The native good-mass filter has exactly the existing scalar filter's
    transcript law. Only the public accounting state representation changes. -/
theorem scalarMassFilter_run (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (cost : Q → Option (Rat × Rat)) (budget : Rat × Rat)
    (hb : 0 ≤ budget.2 ∧ budget.2 < 1)
    (x : X) (analyst : Analyst Q (Option A)) (n : Nat) :
    (budgetProtocol reply hreply (fun r q => (cost q).bind (scalarMassCharge (1-budget.2) r))
      (budget.1,1)).run x analyst n (budget.1,1) [] =
    (budgetProtocol reply hreply (fun r q => (cost q).bind (scalarBudgetCharge r))
      budget).run x analyst n budget [] := by
  have hi : scalarMassRemaining (1-budget.2) (budget.1,1) = budget := by
    apply Prod.ext
    · rfl
    · change 1-(1-budget.2)/1 = budget.2
      ring
  have h := budgetProtocol_run_refines reply hreply
    (fun r q => (cost q).bind (scalarMassCharge (1-budget.2) r))
    (fun r q => (cost q).bind (scalarBudgetCharge r))
    (scalarMassRemaining (1-budget.2))
    (fun r => 0 < 1-budget.2 ∧ 1-budget.2 ≤ r.2 ∧ r.2 ≤ 1)
    (by
      intro r q next hr hc
      cases he : cost q with
      | none => simp [he] at hc
      | some c => exact scalarMassCharge_valid _ r c next hr (by simpa [he] using hc))
    (by
      intro r q hr
      cases he : cost q with
      | none => simp
      | some c => simpa only [he,Option.bind_some] using scalarMassCharge_refines _ r c hr)
    (budget.1,1) x analyst n (budget.1,1) (by
      refine ⟨?_,?_,le_rfl⟩ <;> linarith [hb.1,hb.2]) []
  exact h.trans (congrArg (fun b : Rat × Rat =>
    (budgetProtocol reply hreply (fun r q => (cost q).bind (scalarBudgetCharge r)) b).run
      x analyst n b []) hi)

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

/-- The approximate-DP projection of the public product map also bounds
    sequential composition with an answer-dependent continuation. -/
theorem ApproxDP.bind_sound (b c out : ApproxDP) (p q : Law A) (u v : A → Law B)
    (hp : p.IsProbability) (hq : q.IsProbability) (hu : ∀ a, (u a).IsProbability)
    (hb : b.Holds p q) (hc : ∀ a, c.Holds (u a) (v a)) (map : b.product c = some out) :
    out.Holds (p.bind u) (q.bind v) := by
  unfold ApproxDP.product at map
  cases he : Model.toRat? b.epsilon with
  | none => simp [he] at map
  | some e =>
    cases hf : Model.toRat? c.epsilon with
    | none => simp [he,hf] at map
    | some f =>
      have hout : ⟨Numerics.roundUp (e+f),productSlack b.delta c.delta⟩ = out := by
        simpa [he,hf] using map
      subst out
      have hE := decode_epsilon _ _ he
      have hF := decode_epsilon _ _ hf
      have hb0 := hb.2.2.1
      have hb1 := hb.2.2.2.1
      have inhabited : Nonempty A := by
        by_contra hn
        have : IsEmpty A := not_nonempty_iff.mp hn
        simp [Law.IsProbability] at hp
      let a : A := Classical.choice inhabited
      have hc0 := (hc a).2.2.1
      have hc1 := (hc a).2.2.2.1
      have he0 : 0 ≤ e := by
        have h := hb.2.1
        rw [hE] at h
        exact_mod_cast h
      have hf0 : 0 ≤ f := by
        have h := (hc a).2.1
        rw [hF] at h
        exact_mod_cast h
      obtain ⟨hd0,hd1⟩ := productSlack_bounds b.delta c.delta hb0 hb1 hc0 hc1
      exact ApproxDPBound.roundUp _ _ _ _ (add_nonneg he0 hf0) hd0 hd1
        (ApproxDPBound.bind e f b.delta c.delta p q u v hp hq hu hb0 hb1 hc0 hc1
          (hb.2.2.2.2 e hE.le) (fun a => (hc a).2.2.2.2 f hF.le))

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

/-- An uncapped sequence of one-shot queries. The query history, rather than
    a remaining budget, determines the realized accounting report. -/
noncomputable def odometerProtocol (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability) : Protocol X Q (Option A) :=
  budgetProtocol reply hreply (fun (_ : Unit) _ => some ()) ()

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

/-- Censoring all inadmissible transcripts to a single outcome produces
    the same normalized law under the capped and uncapped executions. -/
theorem odometer_censored_eq_filter (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (admit : R → Q → Option R) (initial : R) (x : X)
    (analyst : Analyst Q (Option A)) (n : Nat)
    (event : History Q (Option A) → Bool)
    (hevent : ∀ out, event out = true →
      ∃ r, replayBudget admit initial out = some r) :
    Odometer.censor ((odometerProtocol reply hreply).view x analyst n) event =
    Odometer.censor ((budgetProtocol reply hreply admit initial).view x analyst n) event := by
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
