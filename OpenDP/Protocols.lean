module

public import OpenDP.Measures

@[expose] public section

open scoped ENNReal

set_option warningAsError true

namespace OpenDP

open Compact (Sampler)

/-- A mathematical distribution, not necessarily the law of an executable sampler. -/
noncomputable def Law.dirac (a : A) : Law A := by
  classical
  exact fun b => if b = a then 1 else 0

noncomputable def Law.bind (p : Law A) (f : A → Law B) : Law B :=
  fun b => ∑' a, p a * f a b

theorem Law.dirac_probability (a : A) : (Law.dirac a).IsProbability := by
  classical
  unfold Law.IsProbability Law.dirac
  rw [tsum_eq_single a]
  · simp
  · intro b hb
    simp [hb]

theorem Law.bind_probability (p : Law A) (f : A → Law B)
    (hp : p.IsProbability) (hf : ∀ a, (f a).IsProbability) :
    (p.bind f).IsProbability := by
  change (∑' b, ∑' a, p a * f a b) = 1
  rw [tsum_comm]
  simp only [ENNReal.tsum_mul_left,
    show ∀ a, (∑' b, f a b) = 1 from hf, mul_one]
  exact hp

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

theorem Law.push_id (p : Law A) : p.push id = p := by
  classical
  funext a
  unfold Law.push
  rw [tsum_eq_single a]
  · simp
  · intro t ht
    simp [ht]

theorem Law.dirac_push (a : A) (f : A → B) :
    Law.push (Law.dirac a) f = Law.dirac (f a) := by
  rw [← Law.bind_dirac,Law.dirac_bind]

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

/-- Conditional composition of mixture certificates. The continuation's
    good laws can depend on the first release, but their allocated slack
    is fixed. Their normalized bind is dominated by the original bind
    with the product of the two good weights. -/
theorem WithMixture.bind (d e : Rat) (p q : Law A) (f g : A → Law B)
    (H : Law A → Law A → Prop) (K L : Law B → Law B → Prop)
    (h : WithMixture d p q H) (k : ∀ a, WithMixture e (f a) (g a) K)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hf : ∀ a, (f a).IsProbability) (hg : ∀ a, (g a).IsProbability)
    (he : 0 ≤ e) (he1 : e ≤ 1)
    (core : ∀ (pg qg : Law A) (fg gg : A → Law B),
      pg.IsProbability → qg.IsProbability →
      (∀ a, (fg a).IsProbability) → (∀ a, (gg a).IsProbability) →
      H pg qg → (∀ a, K (fg a) (gg a)) → L (pg.bind fg) (qg.bind gg)) :
    WithMixture (productSlack d e) (p.bind f) (q.bind g) L := by
  classical
  have hd := h.1
  have hd1 := h.2.1
  have hD0 : 0 ≤ productSlack d e := by
    unfold productSlack
    nlinarith [mul_nonneg hd (sub_nonneg.mpr he1)]
  have hD1 : productSlack d e ≤ 1 := by
    unfold productSlack
    nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr he1)]
  by_cases ho : productSlack d e = 1
  · simp [ho,WithMixture]
  have hd' : d < 1 := by
    by_contra! hh
    exact ho (by simp [productSlack,le_antisymm hd1 hh])
  have he' : e < 1 := by
    by_contra! hh
    exact ho (by simp [productSlack,le_antisymm he1 hh])
  obtain ⟨pg,qg,hpg,hqg,hH,hpd,hqd⟩ := WithMixture.good d p q H h hp hq hd'
  choose fg gg hfg hgg hK hfd hgd using
    (fun a => WithMixture.good e (f a) (g a) K (k a) (hf a) (hg a) he')
  have weight := productSlack_weight d e hd hd1 he he1
  have dom (r rg : Law A) (t tg : A → Law B)
      (hr : ∀ a, (1-slack d)*rg a ≤ r a)
      (ht : ∀ a b, (1-slack e)*tg a b ≤ t a b) (b : B) :
      (1-slack (productSlack d e))*(rg.bind tg) b ≤ (r.bind t) b := by
    rw [weight]
    change _ * (∑' a, rg a*tg a b) ≤ ∑' a, r a*t a b
    rw [← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro a
    calc
      _ = ((1-slack d)*rg a)*((1-slack e)*tg a b) := by ac_rfl
      _ ≤ _ := mul_le_mul' (hr a) (ht a b)
  exact WithMixture.of_dominated _ _ _ (pg.bind fg) (qg.bind gg) L hD0 hD1
    (p.bind_probability f hp hf) (q.bind_probability g hq hg)
    (pg.bind_probability fg hpg hfg) (qg.bind_probability gg hqg hgg)
    (dom p pg f fg hpd hfd) (dom q qg g gg hqd hgd)
    (core pg qg fg gg hpg hqg hfg hgg hH hK)

/-- Integrate a conditional event probability against the initial law. -/
theorem Law.bind_mass (p : Law A) (f : A → Law B) (event : B → Bool) :
    (p.bind f).mass event = ∑' a, p a * (f a).mass event := by
  unfold Law.mass
  calc
    _ = ∑' b : B, ∑' a : A, p a * (if event b then f a b else 0) := by
      apply tsum_congr
      intro b
      cases event b <;> simp [Law.bind]
    _ = ∑' a : A, ∑' b : B, p a * (if event b then f a b else 0) := tsum_comm
    _ = _ := by
      apply tsum_congr
      intro a
      rw [ENNReal.tsum_mul_left]

/-- A uniform conditional hockey-stick bound composes with an initial
    bound. The discarded mass is at most k + (1-k)l, including when
    the second mechanism depends on the first release. -/
theorem hockeyStick_bind (p q : Law A) (f g : A → Law B)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hf : ∀ a, (f a).IsProbability)
    (c d k l : ℝ≥0∞) (hc : c ≠ ∞) (hk : k ≤ 1) (hl : l ≤ 1)
    (h1 : ∀ event, p.mass event ≤ c*q.mass event+k)
    (h2 : ∀ a event, (f a).mass event ≤ d*(g a).mass event+l)
    (event : B → Bool) :
    (p.bind f).mass event ≤ (c*d)*(q.bind g).mass event+(k+(1-k)*l) := by
  let u (a : A) := min (p a) (c*q a)
  let excess (a : A) := p a-c*q a
  have splitMin (a : A) : p a = u a+excess a := by
    unfold u excess
    rcases le_total (p a) (c*q a) with h | h
    · rw [min_eq_left h,tsub_eq_zero_of_le h,add_zero]
    · rw [min_eq_right h,add_comm,tsub_add_cancel_of_le h]
  have hsum : (∑' a, excess a)+(∑' a, u a) = 1 := by
    rw [← tsum_add,← hp]
    apply tsum_congr
    intro a
    rw [add_comm,← splitMin a]
  have hk' : k+(1-k) = 1 := by rw [add_comm,tsub_add_cancel_of_le hk]
  have hl' : (1-l)+l = 1 := tsub_add_cancel_of_le hl
  have hres : (∑' a, excess a)+(∑' a, u a)*l ≤ k+(1-k)*l := by
    calc
      _ = (∑' a, excess a)*(1-l)+((∑' a, excess a)+(∑' a, u a))*l := by
        rw [add_mul,← add_assoc,← mul_add,hl',mul_one]
      _ ≤ k*(1-l)+l := by
        rw [hsum,one_mul]
        exact add_le_add (mul_le_mul' (hockeyStick_le p q hq c k hc h1) le_rfl) le_rfl
      _ = k+(1-k)*l := by
        calc
          _ = k*(1-l)+(k+(1-k))*l := by rw [hk',one_mul]
          _ = _ := by rw [add_mul,← add_assoc,← mul_add,hl',mul_one]
  rw [Law.bind_mass,Law.bind_mass]
  calc
    _ ≤ ∑' a, ((c*d)*(q a*(g a).mass event)+(excess a+u a*l)) := by
      apply tsum_le_tsum
      intro a
      calc
        _ = u a*(f a).mass event+excess a*(f a).mass event := by
          rw [← add_mul,← splitMin a]
        _ ≤ u a*(d*(g a).mass event+l)+excess a*1 :=
          add_le_add (mul_le_mul' le_rfl (h2 a event))
            (mul_le_mul' le_rfl ((f a).mass_le_one_of_probability (hf a) event))
        _ ≤ (c*q a)*(d*(g a).mass event)+u a*l+excess a := by
          rw [mul_add,mul_one]
          exact add_le_add (add_le_add (mul_le_mul' (min_le_right _ _) le_rfl) le_rfl) le_rfl
        _ = _ := by ac_rfl
    _ = _ + ((∑' a, excess a)+(∑' a, u a)*l) := by
      rw [tsum_add,ENNReal.tsum_mul_left,tsum_add,ENNReal.tsum_mul_right]
    _ ≤ _ := add_le_add le_rfl hres

/-- Adaptive continuations may depend on the first answer, but each
    conditional pair must be dominated by the same fixed second pair.
    The resulting law is dominated by the independent product of the
    two bounding pairs, even when the first answer is not released. -/
theorem Law.HockeyStickLE.bind (p q : Law A) (u v : Law C)
    (f g : A → Law B) (w z : Law D)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hw : w.IsProbability) (hz : z.IsProbability)
    (h₁ : Law.HockeyStickLE p q u v)
    (h₂ : ∀ a, Law.HockeyStickLE (f a) (g a) w z) :
    Law.HockeyStickLE (p.bind f) (q.bind g) (u.product w) (v.product z) := by
  intro c hc
  have hpoint (b : B) :
      (p.bind f b-c*q.bind g b) ≤ ∑' a,(p a*f a b-c*(q a*g a b)) := by
    apply tsub_le_iff_right.mpr
    unfold Law.bind
    rw [← ENNReal.tsum_mul_left,← tsum_add]
    apply tsum_le_tsum
    intro a
    dsimp only
    rcases le_total (p a*f a b) (c*(q a*g a b)) with h | h
    · rw [tsub_eq_zero_of_le h,zero_add]
      exact h
    · rw [tsub_add_cancel_of_le h]
  have hstep₁ (a : A) :
      (∑' b : B,(p a*f a b-c*(q a*g a b))) ≤
        ∑' d : D,(p a*w d-c*(q a*z d)) := by
    have h := Law.HockeyStickLE.scaled (f a) (g a) w z (h₂ a)
      (p a) (c*q a) (p.point_ne_top hp a) (ENNReal.mul_ne_top hc (q.point_ne_top hq a))
    simpa only [mul_assoc] using h
  have hstep₂ (d : D) :
      (∑' a : A,(p a*w d-c*(q a*z d))) ≤
        ∑' e : C,(u e*w d-c*(v e*z d)) := by
    have h := Law.HockeyStickLE.scaled p q u v h₁ (w d) (c*z d)
      (w.point_ne_top hw d) (ENNReal.mul_ne_top hc (z.point_ne_top hz d))
    simpa only [mul_comm (w d),mul_assoc,mul_comm (z d)] using h
  calc
    _ ≤ ∑' b : B,∑' a : A,(p a*f a b-c*(q a*g a b)) :=
      tsum_le_tsum hpoint
    _ = ∑' a : A,∑' b : B,(p a*f a b-c*(q a*g a b)) := by rw [tsum_comm]
    _ ≤ ∑' a : A,∑' d : D,(p a*w d-c*(q a*z d)) :=
      tsum_le_tsum hstep₁
    _ = ∑' d : D,∑' a : A,(p a*w d-c*(q a*z d)) := by rw [tsum_comm]
    _ ≤ ∑' d : D,∑' e : C,(u e*w d-c*(v e*z d)) :=
      tsum_le_tsum hstep₂
    _ = _ := by simp only [Law.product]; rw [tsum_prod',tsum_comm]

abbrev History (Q : Type u) (A : Type) := List (Q × A)

/-- The latest query and answer are at the head of the history.
    Returning none terminates the interaction. -/
abbrev Analyst (Q : Type u) (A : Type) := History Q A → Option Q

/-- A hidden-state interactive mechanism. The private input is fixed across
    initialization and all transitions. Only queries and replies are visible.
    Mathematical witnesses need not be executable. -/
structure Protocol (X : Type) (Q : Type u) (A : Type) where
  State : Type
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

theorem Protocol.run_probability (p : Protocol X Q A) (x : X)
    (analyst : Analyst Q A) (n : Nat) (s : p.State) (history : History Q A) :
    (p.run x analyst n s history).IsProbability := by
  induction n generalizing s history with
  | zero => exact Law.dirac_probability _
  | succ n ih =>
    rw [Protocol.run]
    split
    · exact Law.dirac_probability _
    next q _ =>
      apply Law.bind_probability _ _ (p.step_probability x s q)
      rintro ⟨next,a⟩
      exact ih next ((q,a)::history)

noncomputable def Protocol.view (p : Protocol X Q A) (x : X)
    (analyst : Analyst Q A) (n : Nat) : Law (History Q A) :=
  (p.init x).bind fun s => p.run x analyst n s []

theorem Protocol.view_probability (p : Protocol X Q A) (x : X)
    (analyst : Analyst Q A) (n : Nat) :
    (p.view x analyst n).IsProbability :=
  Law.bind_probability _ _ (p.init_probability x) fun s =>
    p.run_probability x analyst n s []

/-- A local state abstraction that preserves the joint next-state and
    answer law also preserves every finite adaptive interaction. The
    abstract state need not expose concrete allocation identities or
    bookkeeping. -/
theorem Protocol.run_refinement (p : Protocol X Q A) (v : Protocol Y Q A) (project : p.State → v.State)
    (x : X) (y : Y)
    (hstep : ∀ s q, Law.push (p.step x s q) (fun a => (project a.1,a.2)) =
      v.step y (project s) q)
    (analyst : Analyst Q A) (n : Nat) (s : p.State) (history : History Q A) :
    p.run x analyst n s history = v.run y analyst n (project s) history := by
  induction n generalizing s history with
  | zero => rfl
  | succ n ih =>
    rw [Protocol.run,Protocol.run]
    cases analyst history with
    | none => rfl
    | some q =>
      change (p.step x s q).bind (fun a =>
        p.run x analyst n a.1 ((q,a.2)::history)) =
        (v.step y (project s) q).bind (fun a =>
          v.run y analyst n a.1 ((q,a.2)::history))
      rw [← hstep s q,Law.push_bind]
      apply congrArg (Law.bind (p.step x s q))
      funext a
      exact ih a.1 ((q,a.2)::history)

/-- The full view equality follows from the two local obligations,
    initialization and a joint transition law, even for adaptive analysts.
    This is a conditional simulation theorem, not an axiom about IO. -/
theorem Protocol.view_refinement (p : Protocol X Q A) (v : Protocol Y Q A) (project : p.State → v.State)
    (x : X) (y : Y) (hinit : Law.push (p.init x) project = v.init y)
    (hstep : ∀ s q, Law.push (p.step x s q) (fun a => (project a.1,a.2)) =
      v.step y (project s) q)
    (analyst : Analyst Q A) (n : Nat) :
    p.view x analyst n = v.view y analyst n := by
  rw [Protocol.view,Protocol.view,← hinit,Law.push_bind]
  apply congrArg (Law.bind (p.init x))
  funext s
  exact p.run_refinement v project x y hstep analyst n s []

/-- Unnormalized hidden-state law after a prescribed query-response
    history. Histories are newest first; no analyst probabilities enter. -/
noncomputable def Protocol.prefixState (p : Protocol X Q A) (x : X) :
    History Q A → Law p.State
  | [] => p.init x
  | (q,a)::h => fun t => ∑' s, p.prefixState x h s * p.step x s q (t,a)

/-- Extend the fixed prefix by one prescribed query and response,
    integrating any function of the new hidden state. -/
theorem Protocol.prefixState_expectation_cons (p : Protocol X Q A) (x : X)
    (h : History Q A) (q : Q) (a : A) (f : p.State → ℝ≥0∞) :
    (∑' t, p.prefixState x ((q,a)::h) t * f t) =
      ∑' s, p.prefixState x h s * ∑' t, p.step x s q (t,a) * f t := by
  change (∑' t, (∑' s, p.prefixState x h s * p.step x s q (t,a)) * f t) = _
  simp only [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  apply tsum_congr
  intro s
  simp only [mul_assoc,ENNReal.tsum_mul_left]

/-- Probability of the prescribed responses to the prescribed queries. -/
noncomputable def Protocol.prefixWeight (p : Protocol X Q A) (x : X)
    (h : History Q A) : ℝ≥0∞ :=
  ∑' s, p.prefixState x h s

theorem Protocol.prefixWeight_nil (p : Protocol X Q A) (x : X) :
    p.prefixWeight x [] = 1 :=
  p.init_probability x

/-- Prefix consistency requires only normalization of transitions.
    Neither a finite response type nor a finite history space is needed. -/
theorem Protocol.prefixWeight_sum (p : Protocol X Q A) (x : X)
    (h : History Q A) (q : Q) :
    (∑' a, p.prefixWeight x ((q,a)::h)) = p.prefixWeight x h := by
  change (∑' a : A, ∑' t : p.State, ∑' s : p.State,
    p.prefixState x h s * p.step x s q (t,a)) = ∑' s, p.prefixState x h s
  calc
    _ = ∑' a : A, ∑' s : p.State, ∑' t : p.State,
        p.prefixState x h s * p.step x s q (t,a) := by
      apply tsum_congr
      intro a
      exact tsum_comm
    _ = ∑' s : p.State, ∑' a : A, ∑' t : p.State,
        p.prefixState x h s * p.step x s q (t,a) := tsum_comm
    _ = _ := by
      apply tsum_congr
      intro s
      simp only [ENNReal.tsum_mul_left]
      rw [tsum_comm]
      have hs : (∑' t : p.State, ∑' a : A, p.step x s q (t,a)) = 1 :=
        (tsum_prod' (f := p.step x s q)).symm.trans (p.step_probability x s q)
      rw [hs,mul_one]

theorem Protocol.prefixWeight_le_one (p : Protocol X Q A) (x : X)
    (h : History Q A) : p.prefixWeight x h ≤ 1 := by
  induction h with
  | nil => rw [p.prefixWeight_nil]
  | cons qa h ih =>
    obtain ⟨q,a⟩ := qa
    calc
      _ ≤ ∑' b, p.prefixWeight x ((q,b)::h) := le_tsum _ a
      _ = p.prefixWeight x h := p.prefixWeight_sum x h q
      _ ≤ 1 := ih

/-- The residual mass after subtracting a dominated good protocol, before
    dividing by the positive mixture weight. -/
noncomputable def Protocol.residualWeight (p : Protocol X Q A) (x : X)
    (v : Protocol Y Q A) (y : Y) (delta : Rat) (h : History Q A) : ℝ≥0∞ :=
  p.prefixWeight x h - (1-slack delta)*v.prefixWeight y h

/-- Subtraction preserves prefix consistency under pointwise domination.
    This works for infinite discrete response spaces by cancellation of
    finite nonnegative mass, rather than subtraction of infinite sums. -/
theorem Protocol.residualWeight_sum (p : Protocol X Q A) (x : X)
    (v : Protocol Y Q A) (y : Y) (delta : Rat)
    (hdom : ∀ h, (1-slack delta)*v.prefixWeight y h ≤ p.prefixWeight x h)
    (h : History Q A) (q : Q) :
    (∑' a, p.residualWeight x v y delta ((q,a)::h)) =
      p.residualWeight x v y delta h := by
  let c := 1-slack delta
  have hg : (∑' a, c*v.prefixWeight y ((q,a)::h)) = c*v.prefixWeight y h := by
    rw [ENNReal.tsum_mul_left,v.prefixWeight_sum]
  have hf : c*v.prefixWeight y h ≠ ∞ :=
    ne_top_of_le_ne_top (ne_top_of_le_ne_top (by simp) (p.prefixWeight_le_one x h)) (hdom h)
  change (∑' a, (p.prefixWeight x ((q,a)::h)-c*v.prefixWeight y ((q,a)::h))) =
    p.prefixWeight x h-c*v.prefixWeight y h
  rw [sum_dominated_residual _ _ (by rw [hg]; exact hf) (fun a => hdom ((q,a)::h)),
    p.prefixWeight_sum,hg]

/-- Normalize residual weights using the original mixture probability. -/
theorem Protocol.residualWeight_nil (p : Protocol X Q A) (x : X)
    (v : Protocol Y Q A) (y : Y) (delta : Rat) (hd1 : delta ≤ 1) :
    p.residualWeight x v y delta [] = slack delta := by
  have hs : slack delta ≤ 1 := by
    unfold slack
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hd1)
  have hfin : 1-slack delta ≠ ∞ := ne_top_of_le_ne_top (by simp) tsub_le_self
  have hsum : (1-slack delta)+slack delta = 1 := tsub_add_cancel_of_le hs
  have hsum' : (1-slack delta)+(1-(1-slack delta)) = 1 := by
    rw [add_comm]
    exact tsub_add_cancel_of_le tsub_le_self
  have he := (ENNReal.add_right_inj hfin).mp (hsum'.trans hsum.symm)
  simpa [Protocol.residualWeight,p.prefixWeight_nil,v.prefixWeight_nil] using he

/-- Conditional response distribution obtained from consistent prefix
    weights. At unreachable histories the response is arbitrary. -/
noncomputable def prefixKernel (w : History Q A → ℝ≥0∞) (fallback : A)
    (h : History Q A) (q : Q) : Law A :=
  if w h = 0 then Law.dirac fallback else
    fun a => (w h)⁻¹*w ((q,a)::h)

theorem prefixKernel_probability (w : History Q A → ℝ≥0∞) (fallback : A)
    (hs : ∀ h q, (∑' a, w ((q,a)::h)) = w h)
    (hf : ∀ h, w h ≠ ∞) (h : History Q A) (q : Q) :
    (prefixKernel w fallback h q).IsProbability := by
  by_cases hz : w h = 0
  · rw [prefixKernel,ite_eq_left hz]
    exact Law.dirac_probability _
  · rw [prefixKernel,ite_eq_right hz]
    change (∑' a, (w h)⁻¹*w ((q,a)::h)) = 1
    rw [ENNReal.tsum_mul_left,hs h q,ENNReal.inv_mul_cancel hz (hf h)]

theorem prefixKernel_weight (w : History Q A → ℝ≥0∞) (fallback : A)
    (hs : ∀ h q, (∑' a, w ((q,a)::h)) = w h)
    (hf : ∀ h, w h ≠ ∞) (h : History Q A) (q : Q) (a : A) :
    w h * prefixKernel w fallback h q a = w ((q,a)::h) := by
  by_cases hz : w h = 0
  · have he : w ((q,a)::h) ≤ w h := by
      exact (le_tsum (fun b : A => w ((q,b)::h)) a).trans_eq (hs h q)
    rw [hz] at he
    rw [hz,zero_mul,nonpos_iff_eq_zero.mp he]
  · rw [prefixKernel,ite_eq_right hz]
    exact ENNReal.mul_inv_cancel_left hz (hf h)

/-- Realize consistent normalized prefix weights by retaining the public
    history as the hidden protocol state. No finite support is required. -/
noncomputable def Protocol.ofPrefixWeights (w : X → History Q A → ℝ≥0∞)
    (fallback : A) (hs : ∀ x h q, (∑' a, w x ((q,a)::h)) = w x h)
    (hf : ∀ x h, w x h ≠ ∞) : Protocol X Q A where
  State := History Q A
  init _ := Law.dirac []
  step x h q := (prefixKernel (w x) fallback h q).push fun a => ((q,a)::h,a)
  init_probability _ := Law.dirac_probability _
  step_probability x h q := Law.push_probability _
    (prefixKernel_probability (w x) fallback (hs x) (hf x) h q) _

private theorem prefixStep_point (w : History Q A → ℝ≥0∞) (fallback : A)
    (h t : History Q A) (q : Q) (a : A) :
    (prefixKernel w fallback h q).push (fun b => ((q,b)::h,b)) (t,a) =
      Law.dirac ((q,a)::h) t * prefixKernel w fallback h q a := by
  classical
  unfold Law.push
  rw [tsum_eq_single a]
  · by_cases ht : t = (q,a)::h
    · subst t
      simp [Law.dirac]
    · have ht' : (q,a)::h ≠ t := Ne.symm ht
      simp [Law.dirac,ht,ht']
  · intro b hb
    simp [hb]

/-- The realized state is the prescribed history, with exactly its
    prescribed weight. -/
theorem Protocol.ofPrefixWeights_state (w : X → History Q A → ℝ≥0∞)
    (fallback : A) (hs : ∀ x h q, (∑' a, w x ((q,a)::h)) = w x h)
    (hf : ∀ x h, w x h ≠ ∞) (h0 : ∀ x, w x [] = 1)
    (x : X) (h t : History Q A) :
    (Protocol.ofPrefixWeights w fallback hs hf).prefixState x h t =
      Law.dirac h t * w x h := by
  classical
  induction h generalizing t with
  | nil =>
    change Law.dirac [] t = Law.dirac [] t * w x []
    rw [h0,mul_one]
  | cons qa h ih =>
    obtain ⟨q,a⟩ := qa
    change (∑' s : History Q A,
      (Protocol.ofPrefixWeights w fallback hs hf).prefixState x h s *
        (prefixKernel (w x) fallback s q).push (fun b => ((q,b)::s,b)) (t,a)) = _
    calc
      _ = ∑' s : History Q A, (Law.dirac h s * w x h) *
          (prefixKernel (w x) fallback s q).push (fun b => ((q,b)::s,b)) (t,a) := by
        apply tsum_congr
        intro s
        rw [ih s]
      _ = _ := by
        rw [tsum_eq_single h]
        · rw [prefixStep_point]
          have hd : Law.dirac h h = 1 := by simp [Law.dirac]
          rw [hd,one_mul,← mul_assoc,mul_comm (w x h),mul_assoc,
            prefixKernel_weight (w x) fallback (hs x) (hf x)]
        · intro s hne
          simp [Law.dirac,hne]

theorem Protocol.ofPrefixWeights_weight (w : X → History Q A → ℝ≥0∞)
    (fallback : A) (hs : ∀ x h q, (∑' a, w x ((q,a)::h)) = w x h)
    (hf : ∀ x h, w x h ≠ ∞) (h0 : ∀ x, w x [] = 1)
    (x : X) (h : History Q A) :
    (Protocol.ofPrefixWeights w fallback hs hf).prefixWeight x h = w x h := by
  change (∑' t : History Q A,
    (Protocol.ofPrefixWeights w fallback hs hf).prefixState x h t) = _
  calc
    _ = ∑' t : History Q A, Law.dirac h t * w x h :=
      tsum_congr (Protocol.ofPrefixWeights_state w fallback hs hf h0 x h)
    _ = _ := by
      rw [ENNReal.tsum_mul_right,
        show (∑' t : History Q A, Law.dirac h t) = 1 from Law.dirac_probability h,
        one_mul]

/-- The unnormalized continuation from a prescribed prefix. Keeping
    the prefix's hidden-state mass avoids conditional probabilities
    and zero-probability cases in transcript composition. -/
noncomputable def Protocol.prefixRun (p : Protocol X Q A) (x : X)
    (analyst : Analyst Q A) (n : Nat) (h : History Q A) : Law (History Q A) :=
  (p.prefixState x h).bind fun s => p.run x analyst n s h

theorem Protocol.prefixRun_zero (p : Protocol X Q A) (x : X)
    (analyst : Analyst Q A) (h out : History Q A) :
    p.prefixRun x analyst 0 h out = p.prefixWeight x h * Law.dirac h out := by
  change (∑' s, p.prefixState x h s * Law.dirac h out) = _
  rw [ENNReal.tsum_mul_right]
  rfl

theorem Protocol.prefixRun_stop (p : Protocol X Q A) (x : X)
    (analyst : Analyst Q A) (n : Nat) (h out : History Q A)
    (ha : analyst h = none) :
    p.prefixRun x analyst (n+1) h out = p.prefixWeight x h * Law.dirac h out := by
  unfold Protocol.prefixRun Law.bind
  simp only [Protocol.run,ha,ENNReal.tsum_mul_right]
  rfl

/-- Group the next transition by its public answer, marginalizing the
    hidden state. This is just reassociation of nonnegative sums. -/
theorem Protocol.prefixRun_step (p : Protocol X Q A) (x : X)
    (analyst : Analyst Q A) (n : Nat) (h out : History Q A) (q : Q)
    (ha : analyst h = some q) :
    p.prefixRun x analyst (n+1) h out =
      ∑' a, p.prefixRun x analyst n ((q,a)::h) out := by
  unfold Protocol.prefixRun Law.bind
  simp only [Protocol.run,ha]
  calc
    _ = ∑' s : p.State, ∑' v : p.State × A,
        (p.prefixState x h s * p.step x s q v) *
          p.run x analyst n v.1 ((q,v.2)::h) out := by
      apply tsum_congr
      intro s
      unfold Law.bind
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro v
      rw [mul_assoc]
    _ = ∑' s : p.State, ∑' t : p.State, ∑' a : A,
        (p.prefixState x h s * p.step x s q (t,a)) *
          p.run x analyst n t ((q,a)::h) out := by
      apply tsum_congr
      intro s
      exact tsum_prod' (f := fun v : p.State × A =>
        (p.prefixState x h s * p.step x s q v) *
          p.run x analyst n v.1 ((q,v.2)::h) out)
    _ = ∑' t : p.State, ∑' s : p.State, ∑' a : A,
        (p.prefixState x h s * p.step x s q (t,a)) *
          p.run x analyst n t ((q,a)::h) out := tsum_comm
    _ = ∑' t : p.State, ∑' a : A, ∑' s : p.State,
        (p.prefixState x h s * p.step x s q (t,a)) *
          p.run x analyst n t ((q,a)::h) out := by
      apply tsum_congr
      intro t
      exact tsum_comm
    _ = ∑' a : A, ∑' t : p.State, ∑' s : p.State,
        (p.prefixState x h s * p.step x s q (t,a)) *
          p.run x analyst n t ((q,a)::h) out := tsum_comm
    _ = _ := by
      apply tsum_congr
      intro a
      apply tsum_congr
      intro t
      rw [ENNReal.tsum_mul_right]
      rfl

/-- The public condition that a prescribed transcript is a leaf of an
    analyst's finite interaction tree. It does not depend on the input or
    the mechanism. -/
def transcriptLeaf (analyst : Analyst Q A) :
    Nat → History Q A → History Q A → Prop
  | 0, h, out => out = h
  | n+1, h, out =>
    match analyst h with
    | none => out = h
    | some q => ∃ a, transcriptLeaf analyst n ((q,a)::h) out

theorem transcriptLeaf_suffix (analyst : Analyst Q A) (n : Nat)
    (h out : History Q A) (he : transcriptLeaf analyst n h out) :
    ∃ rest, out = rest ++ h := by
  induction n generalizing h with
  | zero => exact ⟨[],he⟩
  | succ n ih =>
    rw [transcriptLeaf] at he
    cases ha : analyst h with
    | none => exact ⟨[],by simpa only [ha,List.nil_append] using he⟩
    | some q =>
      rw [ha] at he
      obtain ⟨a,ha'⟩ := he
      obtain ⟨rest,hr⟩ := ih ((q,a)::h) ha'
      exact ⟨rest ++ [(q,a)],by simpa only [List.append_assoc,List.singleton_append] using hr⟩

theorem transcriptLeaf_answer_unique (analyst : Analyst Q A)
    (n : Nat) (h out : History Q A) (q : Q) (a b : A)
    (ha : transcriptLeaf analyst n ((q,a)::h) out)
    (hb : transcriptLeaf analyst n ((q,b)::h) out) : a = b := by
  obtain ⟨r,hr⟩ := transcriptLeaf_suffix analyst n ((q,a)::h) out ha
  obtain ⟨s,hs⟩ := transcriptLeaf_suffix analyst n ((q,b)::h) out hb
  have he := hr.symm.trans hs
  have hl : r.length = s.length := by
    have hlen := congrArg List.length he
    simp only [List.length_append,List.length_cons] at hlen
    omega
  have hc := List.append_inj_right he hl
  exact congrArg Prod.snd (List.cons.inj hc).1

/-- At most one answer can lead to a prescribed leaf, because the
    transcript retains the full public history. -/
theorem transcriptLeaf_step_sum (w : History Q A → ℝ≥0∞)
    (analyst : Analyst Q A) (n : Nat) (h out : History Q A) (q : Q)
    (hq : analyst h = some q) :
    (by classical exact
      (if transcriptLeaf analyst (n+1) h out then w out else 0) =
        ∑' a : A, if transcriptLeaf analyst n ((q,a)::h) out then w out else 0) := by
  classical
  by_cases he : ∃ a, transcriptLeaf analyst n ((q,a)::h) out
  · obtain ⟨a,ha⟩ := he
    have hl : transcriptLeaf analyst (n+1) h out := by
      rw [transcriptLeaf,hq]
      exact ⟨a,ha⟩
    rw [ite_eq_left hl,tsum_eq_single a,ite_eq_left ha]
    intro b hb
    exact ite_eq_right (fun hh =>
      hb (transcriptLeaf_answer_unique analyst n h out q b a hh ha))
  · have hl : ¬ transcriptLeaf analyst (n+1) h out := by
      simpa only [transcriptLeaf,hq] using he
    rw [ite_eq_right hl]
    symm
    apply tsum_eq_zero_iff.mpr
    intro a
    exact ite_eq_right (fun hh => he ⟨a,hh⟩)

/-- A reachable leaf has exactly its prescribed prefix mass, and every
    other history has zero mass. This transfers pointwise Rényi factors
    to the public interaction tree. -/
theorem Protocol.prefixRun_leaf (p : Protocol X Q A) (x : X)
    (analyst : Analyst Q A) (n : Nat) (h out : History Q A) :
    p.prefixRun x analyst n h out =
      (by classical exact if transcriptLeaf analyst n h out then p.prefixWeight x out else 0) := by
  classical
  induction n generalizing h with
  | zero =>
    rw [p.prefixRun_zero]
    by_cases he : out = h
    · subst out; simp [transcriptLeaf,Law.dirac]
    · simp [transcriptLeaf,Law.dirac,he]
  | succ n ih =>
    cases hq : analyst h with
    | none =>
      rw [p.prefixRun_stop x analyst n h out hq]
      by_cases he : out = h
      · subst out; simp [transcriptLeaf,hq,Law.dirac]
      · simp [transcriptLeaf,hq,Law.dirac,he]
    | some q =>
      rw [p.prefixRun_step x analyst n h out q hq]
      simp only [ih]
      exact (transcriptLeaf_step_sum (p.prefixWeight x) analyst n h out q hq).symm

/-- Linear relations between prefix weights hold for the views of every
    analyst at every finite horizon. -/
theorem Protocol.prefixRun_linear (p : Protocol X Q A) (x : X)
    (v : Protocol Y Q A) (y : Y) (w : Protocol Z Q A) (z : Z)
    (c d : ℝ≥0∞)
    (he : ∀ h, p.prefixWeight x h = c*v.prefixWeight y h+d*w.prefixWeight z h)
    (analyst : Analyst Q A) (n : Nat) (h out : History Q A) :
    p.prefixRun x analyst n h out =
      c*v.prefixRun y analyst n h out+d*w.prefixRun z analyst n h out := by
  classical
  rw [p.prefixRun_leaf,v.prefixRun_leaf,w.prefixRun_leaf]
  by_cases hl : transcriptLeaf analyst n h out
  · simpa only [hl,ite_true] using he out
  · simp [hl]

theorem Protocol.view_linear (p : Protocol X Q A) (x : X)
    (v : Protocol Y Q A) (y : Y) (w : Protocol Z Q A) (z : Z)
    (c d : ℝ≥0∞)
    (he : ∀ h, p.prefixWeight x h = c*v.prefixWeight y h+d*w.prefixWeight z h)
    (analyst : Analyst Q A) (n : Nat) (out : History Q A) :
    p.view x analyst n out =
      c*v.view y analyst n out+d*w.view z analyst n out :=
  p.prefixRun_linear x v y w z c d he analyst n [] out

theorem transcriptLeaf_congr_suffix (analyst other : Analyst Q A) (n : Nat)
    (h out : History Q A)
    (he : ∀ k, (∃ rest, k = rest ++ h) → analyst k = other k) :
    transcriptLeaf analyst n h out ↔ transcriptLeaf other n h out := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    have hh := he h ⟨[],rfl⟩
    simp only [transcriptLeaf,hh]
    cases other h with
    | none => rfl
    | some q =>
      apply exists_congr
      intro a
      apply ih
      intro k hk
      obtain ⟨rest,hr⟩ := hk
      exact he k ⟨rest ++ [(q,a)],by simpa only [List.append_assoc,List.singleton_append] using hr⟩

theorem transcriptLeaf_congr (analyst other : Analyst Q A) (n : Nat)
    (h out : History Q A)
    (he : ∀ k, h.length ≤ k.length → analyst k = other k) :
    transcriptLeaf analyst n h out ↔ transcriptLeaf other n h out :=
  transcriptLeaf_congr_suffix analyst other n h out (by
    intro k hk
    obtain ⟨rest,rfl⟩ := hk
    apply he
    simp)

/-- Every prescribed prefix is a leaf for some deterministic analyst.
    The analyst is free to behave arbitrarily off the prescribed path. -/
theorem transcriptLeaf_exists (h rest : History Q A) :
    ∃ analyst : Analyst Q A, transcriptLeaf analyst rest.length h (rest.reverse ++ h) := by
  induction rest generalizing h with
  | nil => exact ⟨fun _ => none,rfl⟩
  | cons qa rest ih =>
    obtain ⟨q,a⟩ := qa
    obtain ⟨analyst,ha⟩ := ih ((q,a)::h)
    let other : Analyst Q A := fun k => if k.length = h.length then some q else analyst k
    have hq : other h = some q := by simp [other]
    have he : transcriptLeaf other rest.length ((q,a)::h) (rest.reverse ++ ((q,a)::h)) := by
      apply (transcriptLeaf_congr analyst other rest.length _ _ ?_).mp ha
      intro k hk
      have hn : k.length ≠ h.length := by simp only [List.length_cons] at hk; omega
      simp [other,hn]
    refine ⟨other,?_⟩
    simp only [List.length_cons,transcriptLeaf,hq,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨a,he⟩

theorem Protocol.view_at_prefix (p : Protocol X Q A) (x : X)
    (analyst : Analyst Q A) (n : Nat) (h : History Q A)
    (he : transcriptLeaf analyst n [] h) :
    p.view x analyst n h = p.prefixWeight x h := by
  change p.prefixRun x analyst n [] h = _
  rw [p.prefixRun_leaf,ite_eq_left he]

/-- Ordinary finite-transcript privacy for every deterministic adaptive
    analyst. This does not assert common mechanism-level mixture witnesses. -/
def Protocol.TranscriptPrivate (p : Protocol X Q A) (x y : X)
    (g : PrivacyGuarantee) : Prop :=
  ∀ analyst n, g.Holds (p.view x analyst n) (p.view y analyst n)

/-- A common good protocol dominates the declared good fraction of every
    view. The witness is fixed before the analyst and horizon are chosen. -/
def Protocol.StrongMixture (p : Protocol X Q A) (x y : X) (delta : Rat)
    (core : Law (History Q A) → Law (History Q A) → Prop) : Prop :=
  0 ≤ delta ∧ delta < 1 ∧
    ∃ v : Protocol Bool Q A, ∀ analyst n,
      (∀ h, (1-slack delta)*v.view false analyst n h ≤ p.view x analyst n h) ∧
      (∀ h, (1-slack delta)*v.view true analyst n h ≤ p.view y analyst n h) ∧
      core (v.view false analyst n) (v.view true analyst n)

/-- A common good protocol yields an ordinary mixture for every view. -/
theorem Protocol.StrongMixture.view (p : Protocol X Q A) (x y : X) (delta : Rat)
    (core : Law (History Q A) → Law (History Q A) → Prop)
    (h : p.StrongMixture x y delta core) (analyst : Analyst Q A) (n : Nat) :
    WithMixture delta (p.view x analyst n) (p.view y analyst n) core := by
  obtain ⟨hd,hd1,v,hv⟩ := h
  obtain ⟨hx,hy,hcore⟩ := hv analyst n
  exact WithMixture.of_dominated delta _ _ _ _ core hd hd1.le
    (p.view_probability x analyst n) (p.view_probability y analyst n)
    (v.view_probability false analyst n) (v.view_probability true analyst n) hx hy hcore

/-- The common good protocol dominates every prescribed prefix. -/
theorem Protocol.StrongMixture.prefixDomination (p : Protocol X Q A) (x y : X)
    (delta : Rat) (core : Law (History Q A) → Law (History Q A) → Prop)
    (h : p.StrongMixture x y delta core) :
    ∃ v : Protocol Bool Q A,
      (∀ h, (1-slack delta)*v.prefixWeight false h ≤ p.prefixWeight x h) ∧
      (∀ h, (1-slack delta)*v.prefixWeight true h ≤ p.prefixWeight y h) ∧
      (∀ analyst n, core (v.view false analyst n) (v.view true analyst n)) := by
  obtain ⟨_,_,v,hv⟩ := h
  have dom (z : X) (b : Bool) (hm : ∀ analyst n out,
      (1-slack delta)*v.view b analyst n out ≤ p.view z analyst n out)
      (h : History Q A) : (1-slack delta)*v.prefixWeight b h ≤ p.prefixWeight z h := by
    obtain ⟨analyst,ha⟩ := transcriptLeaf_exists ([] : History Q A) h.reverse
    have hl : transcriptLeaf analyst h.length [] h := by simpa using ha
    have he := hm analyst h.length h
    rw [v.view_at_prefix b analyst h.length h hl,p.view_at_prefix z analyst h.length h hl] at he
    exact he
  exact ⟨v,dom x false (fun a n => (hv a n).1),
    dom y true (fun a n => (hv a n).2.1),fun a n => (hv a n).2.2⟩

/-- A common prefix domination certificate suffices for all finite views. -/
theorem Protocol.strongMixture_of_prefixDomination (p : Protocol X Q A) (x y : X)
    (v : Protocol Bool Q A) (delta : Rat)
    (core : Law (History Q A) → Law (History Q A) → Prop)
    (hd : 0 ≤ delta) (hd1 : delta < 1)
    (hx : ∀ h, (1-slack delta)*v.prefixWeight false h ≤ p.prefixWeight x h)
    (hy : ∀ h, (1-slack delta)*v.prefixWeight true h ≤ p.prefixWeight y h)
    (hc : ∀ analyst n, core (v.view false analyst n) (v.view true analyst n)) :
    p.StrongMixture x y delta core := by
  classical
  have dom (z : X) (b : Bool) (hdom : ∀ h,
      (1-slack delta)*v.prefixWeight b h ≤ p.prefixWeight z h)
      (analyst : Analyst Q A) (n : Nat) (out : History Q A) :
      (1-slack delta)*v.view b analyst n out ≤ p.view z analyst n out := by
    change (1-slack delta)*v.prefixRun b analyst n [] out ≤ p.prefixRun z analyst n [] out
    rw [v.prefixRun_leaf,p.prefixRun_leaf]
    by_cases hl : transcriptLeaf analyst n [] out
    · simpa only [hl,ite_true] using hdom out
    · simp [hl]
  exact ⟨hd,hd1,v,fun analyst n => ⟨dom x false hx analyst n,dom y true hy analyst n,hc analyst n⟩⟩

/-- Explicit good and residual protocols, fixed for every analyst and
    horizon. The residual protocol need not be constructed for composition. -/
def Protocol.ExplicitMixture (p : Protocol X Q A) (x y : X) (delta : Rat)
    (core : Law (History Q A) → Law (History Q A) → Prop) : Prop :=
  0 ≤ delta ∧ delta < 1 ∧
    ∃ v w : Protocol Bool Q A, ∀ analyst n,
      p.view x analyst n = Law.mixture delta (v.view false analyst n) (w.view false analyst n) ∧
      p.view y analyst n = Law.mixture delta (v.view true analyst n) (w.view true analyst n) ∧
      core (v.view false analyst n) (v.view true analyst n)

/-- Dominated normalized protocols have identical prefix weights. This
    handles zero slack without dividing by zero. -/
theorem Protocol.prefixWeight_eq_of_dominated (p : Protocol X Q A) (x : X)
    (v : Protocol Y Q A) (y : Y)
    (hdom : ∀ h, v.prefixWeight y h ≤ p.prefixWeight x h)
    (h : History Q A) : p.prefixWeight x h = v.prefixWeight y h := by
  have hd : ∀ h, (1-slack 0)*v.prefixWeight y h ≤ p.prefixWeight x h := by
    intro h
    simpa [slack] using hdom h
  have hz : ∀ h, p.residualWeight x v y 0 h = 0 := by
    intro h
    induction h with
    | nil => rw [p.residualWeight_nil x v y 0 (by decide)]; simp [slack]
    | cons qa h ih =>
      obtain ⟨q,a⟩ := qa
      have hle := (le_tsum (fun b : A => p.residualWeight x v y 0 ((q,b)::h)) a).trans_eq
        (p.residualWeight_sum x v y 0 hd h q)
      rw [ih] at hle
      exact nonpos_iff_eq_zero.mp hle
  have he : p.prefixWeight x h - v.prefixWeight y h = 0 := by
    simpa [Protocol.residualWeight,slack] using hz h
  exact le_antisymm (tsub_eq_zero_iff_le.mp he) (hdom h)

/-- The manuscript's sufficient condition for a mixture decomposition.
    One residual protocol works for both inputs and every analyst. -/
theorem Protocol.explicitMixture_of_prefixDomination {Q : Type} (p : Protocol X Q A) (x y : X)
    (v : Protocol Bool Q A) (delta : Rat) (fallback : A)
    (core : Law (History Q A) → Law (History Q A) → Prop)
    (hd : 0 ≤ delta) (hd1 : delta < 1)
    (hx : ∀ h, (1-slack delta)*v.prefixWeight false h ≤ p.prefixWeight x h)
    (hy : ∀ h, (1-slack delta)*v.prefixWeight true h ≤ p.prefixWeight y h)
    (hc : ∀ analyst n, core (v.view false analyst n) (v.view true analyst n)) :
    p.ExplicitMixture x y delta core := by
  refine ⟨hd,hd1,v,?_⟩
  by_cases hz : delta = 0
  · have h₀ := p.prefixWeight_eq_of_dominated x v false
        (fun h => by simpa [hz,slack] using hx h)
    have h₁ := p.prefixWeight_eq_of_dominated y v true
        (fun h => by simpa [hz,slack] using hy h)
    refine ⟨v,fun analyst n => ⟨?_,?_,hc analyst n⟩⟩
    · funext out
      exact p.view_linear x v false v false (1-slack delta) (slack delta)
        (fun h => by rw [h₀ h]; simp [hz,slack]) analyst n out
    · funext out
      exact p.view_linear y v true v true (1-slack delta) (slack delta)
        (fun h => by rw [h₁ h]; simp [hz,slack]) analyst n out
  have hs0 : slack delta ≠ 0 := by
    unfold slack
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by exact_mod_cast (lt_of_le_of_ne hd (Ne.symm hz))))
  have hsf : slack delta ≠ ∞ := by simp [slack]
  let input : Bool → X := fun b => if b then y else x
  have hdom : ∀ b h, (1-slack delta)*v.prefixWeight b h ≤ p.prefixWeight (input b) h := by
    intro b h
    cases b
    · exact hx h
    · exact hy h
  let w : Bool → History Q A → ℝ≥0∞ := fun b h =>
    (slack delta)⁻¹*p.residualWeight (input b) v b delta h
  have hsum : ∀ b h q, (∑' a, w b ((q,a)::h)) = w b h := by
    intro b h q
    change (∑' a, (slack delta)⁻¹*p.residualWeight (input b) v b delta ((q,a)::h)) = _
    rw [ENNReal.tsum_mul_left,p.residualWeight_sum (input b) v b delta (hdom b)]
  have hf : ∀ b h, w b h ≠ ∞ := by
    intro b h
    apply ENNReal.mul_ne_top (by simp [hs0])
    exact ne_top_of_le_ne_top (by simp)
      (le_trans tsub_le_self (p.prefixWeight_le_one (input b) h))
  have h0 : ∀ b, w b [] = 1 := by
    intro b
    change (slack delta)⁻¹*p.residualWeight (input b) v b delta [] = 1
    rw [p.residualWeight_nil (input b) v b delta hd1.le,ENNReal.inv_mul_cancel hs0 hsf]
  let bad := Protocol.ofPrefixWeights w fallback hsum hf
  have he : ∀ b h, p.prefixWeight (input b) h =
      (1-slack delta)*v.prefixWeight b h+slack delta*bad.prefixWeight b h := by
    intro b h
    rw [Protocol.ofPrefixWeights_weight w fallback hsum hf h0]
    change _ = (1-slack delta)*v.prefixWeight b h+
      slack delta*((slack delta)⁻¹*p.residualWeight (input b) v b delta h)
    rw [ENNReal.mul_inv_cancel_left hs0 hsf]
    unfold Protocol.residualWeight
    rw [add_comm]
    exact (tsub_add_cancel_of_le (hdom b h)).symm
  refine ⟨bad,fun analyst n => ⟨?_,?_,hc analyst n⟩⟩
  · funext out
    exact p.view_linear x v false bad false (1-slack delta) (slack delta)
      (he false) analyst n out
  · funext out
    exact p.view_linear y v true bad true (1-slack delta) (slack delta)
      (he true) analyst n out

/-- The primary certificate is equivalent to a full mechanism-level
    mixture on inhabited answer types. Residual reconstruction is only
    needed for this equivalence, not for composing certificates. -/
theorem Protocol.strongMixture_iff_explicit {Q : Type} (p : Protocol X Q A)
    (x y : X) (delta : Rat) (fallback : A)
    (core : Law (History Q A) → Law (History Q A) → Prop) :
    p.StrongMixture x y delta core ↔ p.ExplicitMixture x y delta core := by
  constructor
  · intro h
    obtain ⟨v,hx,hy,hc⟩ := Protocol.StrongMixture.prefixDomination p x y delta core h
    exact p.explicitMixture_of_prefixDomination x y v delta fallback core h.1 h.2.1 hx hy hc
  · rintro ⟨hd,hd1,v,w,hvw⟩
    refine ⟨hd,hd1,v,fun analyst n => ?_⟩
    obtain ⟨hx,hy,hc⟩ := hvw analyst n
    refine ⟨?_,?_,hc⟩
    · intro out
      rw [hx]
      exact le_add_right le_rfl
    · intro out
      rw [hy]
      exact le_add_right le_rfl

/-- Embed executable, normalized transitions in the mathematical semantics. -/
noncomputable def Protocol.ofSampler (init : X → Sampler S)
    (step : X → S → Q → Sampler (S × A))
    (hi : ∀ x, (init x).Normalized)
    (hs : ∀ x s q, (step x s q).Normalized) : Protocol X Q A where
  State := S
  init x := (init x).law
  step x s q := (step x s q).law
  init_probability := hi
  step_probability := hs

/-- Executable finite interaction, using the same public stopping rule. -/
def runSamplerProtocol (step : S → Q → Sampler (S × A))
    (analyst : Analyst Q A) : Nat → S → History Q A → Sampler (History Q A)
  | 0, _, history => Sampler.pure history
  | n+1, s, history =>
    match analyst history with
    | none => Sampler.pure history
    | some q => (step s q).bind fun (next,a) =>
      runSamplerProtocol step analyst n next ((q,a)::history)

private theorem law_pure_dirac (a : A) : (Sampler.pure a).law = Law.dirac a := by
  classical
  funext b
  exact Sampler.law_pure a b

theorem runSamplerProtocol_law (p : Protocol X Q A) (x : X)
    (step : p.State → Q → Sampler (p.State × A))
    (hs : ∀ s q, (step s q).law = p.step x s q)
    (analyst : Analyst Q A) (n : Nat) (s : p.State) (history : History Q A) :
    (runSamplerProtocol step analyst n s history).law = p.run x analyst n s history := by
  induction n generalizing s history with
  | zero => exact law_pure_dirac _
  | succ n ih =>
    rw [runSamplerProtocol,Protocol.run]
    cases analyst history with
    | none => exact law_pure_dirac _
    | some q =>
      funext out
      rw [Sampler.law_bind]
      change (∑' v : p.State × A, (step s q).law v *
        (runSamplerProtocol step analyst n v.1 ((q,v.2)::history)).law out) =
        ∑' v : p.State × A, p.step x s q v *
          p.run x analyst n v.1 ((q,v.2)::history) out
      apply tsum_congr
      rintro ⟨next,a⟩
      rw [hs s q, ih next ((q,a)::history)]

def viewSamplerProtocol (init : Sampler S) (step : S → Q → Sampler (S × A))
    (analyst : Analyst Q A) (n : Nat) : Sampler (History Q A) :=
  init.bind fun s => runSamplerProtocol step analyst n s []

theorem viewSamplerProtocol_law (p : Protocol X Q A) (x : X)
    (init : Sampler p.State) (step : p.State → Q → Sampler (p.State × A))
    (hi : init.law = p.init x) (hs : ∀ s q, (step s q).law = p.step x s q)
    (analyst : Analyst Q A) (n : Nat) :
    (viewSamplerProtocol init step analyst n).law = p.view x analyst n := by
  funext out
  rw [viewSamplerProtocol,Sampler.law_bind,Protocol.view]
  change (∑' s, init.law s * (runSamplerProtocol step analyst n s []).law out) =
    ∑' s, p.init x s * p.run x analyst n s [] out
  apply tsum_congr
  intro s
  rw [hi,runSamplerProtocol_law p x step hs]

/-- For an exact certificate, the good protocol is just the original
    protocol restricted to the two inputs. Existing exact interactive
    measurements therefore need no new decomposition proof. -/
theorem Protocol.strongMixture_exact (p : Protocol X Q A) (x y : X)
    (core : Law (History Q A) → Law (History Q A) → Prop)
    (h : ∀ analyst n, core (p.view x analyst n) (p.view y analyst n)) :
    p.StrongMixture x y 0 core := by
  let select (b : Bool) := if b then y else x
  let v : Protocol Bool Q A := {
    State := p.State
    init := fun b => p.init (select b)
    step := fun b => p.step (select b)
    init_probability := fun b => p.init_probability (select b)
    step_probability := fun b => p.step_probability (select b) }
  have hv (b : Bool) (analyst : Analyst Q A) (n : Nat) :
      v.view b analyst n = p.view (select b) analyst n := by
    refine Protocol.view_refinement v p id b (select b) ?_ ?_ analyst n
    · exact Law.push_id _
    · intro s q
      exact Law.push_id _
  refine ⟨le_rfl,by decide,v,fun analyst n => ?_⟩
  have hf : v.view false analyst n = p.view x analyst n := hv false analyst n
  have ht : v.view true analyst n = p.view y analyst n := hv true analyst n
  rw [hf,ht]
  exact ⟨fun _ => by simp [slack],fun _ => by simp [slack],h analyst n⟩

end OpenDP
