module

public import OpenDP.AdaptiveFixed
public import OpenDP.Accounting

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

/-- A public output-dependent weight survives coarsening of a Rényi
    moment. This also covers exponential compensation of realized costs. -/
theorem renyiMoment_bind_weighted_le (p q : Law A) (f g : A → Law B)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hf : ∀ x, (f x).IsProbability) (hg : ∀ x, (g x).IsProbability)
    (a : ℝ) (ha : 1 < a) (weight : B → ℝ≥0∞) (m n : ℝ≥0∞)
    (hm : (∑' x, p x^a * q x^(1-a)) ≤ m)
    (hn : ∀ x, (∑' y, weight y * (f x y^a * g x y^(1-a))) ≤ n) :
    (∑' y, weight y * (p.bind f y^a * q.bind g y^(1-a))) ≤ m*n := by
  have hqbind := Law.bind_probability q g hq hg
  calc
    _ ≤ ∑' y, weight y * ∑' x, (p x*f x y)^a*(q x*g x y)^(1-a) := by
      apply tsum_le_tsum
      intro y
      apply mul_le_mul' le_rfl
      exact renyiMoment_coarsen (fun x => p x*f x y) (fun x => q x*g x y) a ha
        ((q.bind g).point_ne_top hqbind y)
    _ = ∑' x, (p x^a*q x^(1-a)) * ∑' y, weight y * (f x y^a*g x y^(1-a)) := by
      simp only [← ENNReal.tsum_mul_left]
      rw [tsum_comm]
      apply tsum_congr
      intro x
      apply tsum_congr
      intro y
      rw [ENNReal.mul_rpow_of_ne_top (p.point_ne_top hp x) ((f x).point_ne_top (hf x) y),
        ENNReal.mul_rpow_of_ne_top (q.point_ne_top hq x) ((g x).point_ne_top (hg x) y)]
      ac_rfl
    _ ≤ ∑' x, (p x^a*q x^(1-a))*n :=
      tsum_le_tsum fun x => mul_le_mul' le_rfl (hn x)
    _ ≤ m*n := by
      rw [ENNReal.tsum_mul_right]
      exact mul_le_mul' hm le_rfl

/-- Conditional composition of exact Rényi moments. The output can forget
    the first draw; the proof sums over the joint law before coarsening. -/
theorem renyiMoment_bind_le (p q : Law A) (f g : A → Law B)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hf : ∀ x, (f x).IsProbability) (hg : ∀ x, (g x).IsProbability)
    (a : ℝ) (ha : 1 < a) (m n : ℝ≥0∞)
    (hm : (∑' x, p x^a * q x^(1-a)) ≤ m)
    (hn : ∀ x, (∑' y, f x y^a * g x y^(1-a)) ≤ n) :
    (∑' y, p.bind f y^a * q.bind g y^(1-a)) ≤ m*n := by
  simpa only [one_mul] using
    (renyiMoment_bind_weighted_le p q f g hp hq hf hg a ha (fun _ => 1) m n hm
      (fun x => by simpa only [one_mul] using hn x))

/-- Conditional zCDP composition uses the same moment inequality for
    all orders on a single pair of good transcript laws. -/
theorem ZCDP.bind (rho tau : Rat) (p q : Law A) (f g : A → Law B)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hf : ∀ a, (f a).IsProbability) (hg : ∀ a, (g a).IsProbability)
    (h : ZCDP.Holds rho p q) (k : ∀ a, ZCDP.Holds tau (f a) (g a))
    (ht : 0 ≤ tau) : ZCDP.Holds (rho+tau) (p.bind f) (q.bind g) := by
  refine ⟨add_nonneg h.1 ht,fun b => ⟨(p.bind f).point_ne_top
    (p.bind_probability f hp hf) b,(q.bind g).point_ne_top
    (q.bind_probability g hq hg) b⟩,?_⟩
  intro alpha ha
  apply (renyiMoment_bind_le p q f g hp hq hf hg alpha ha _ _
    (h.2.2 alpha ha) (fun a => (k a).2.2 alpha ha)).trans
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,Rat.cast_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  ring_nf
  exact le_rfl

theorem ZCDPRepresentation.bind (b c : ZCDPRepresentation)
    (p q : Law A) (f g : A → Law B)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hf : ∀ a, (f a).IsProbability) (hg : ∀ a, (g a).IsProbability)
    (h : b.Holds p q) (k : ∀ a, c.Holds (f a) (g a))
    (hrho : 0 ≤ c.rho) (hd : 0 ≤ c.delta) (hd1 : c.delta ≤ 1) :
    (ZCDPRepresentation.mk (b.rho+c.rho) (productSlack b.delta c.delta)).Holds
      (p.bind f) (q.bind g) := by
  refine ⟨add_nonneg h.1 hrho,?_⟩
  exact WithMixture.bind _ _ p q f g _ _ _ h.2 (fun a => (k a).2)
    hp hq hf hg hd hd1
    (fun pg qg fg gg hpg hqg hfg hgg hb hc =>
      ZCDP.bind b.rho c.rho pg qg fg gg hpg hqg hfg hgg hb hc hrho)

private theorem moment_reflexive (p : Law A) (hp : p.IsProbability)
    (a : ℝ) (ha : 1 < a) : (∑' x, p x^a*p x^(1-a)) = 1 := by
  calc
    _ = ∑' x, p x := by
      apply tsum_congr
      intro x
      by_cases h : p x = 0
      · simp [h,ENNReal.zero_rpow_of_pos (by linarith : 0 < a)]
      · rw [← ENNReal.rpow_add _ _ h (p.point_ne_top hp x),show a+(1-a)=1 by ring,
          ENNReal.rpow_one]
    _ = 1 := hp

/-- Increase both coordinates of an approximate zCDP certificate. -/
theorem ZCDPRepresentation.weaken (b c : ZCDPRepresentation) (p q : Law A)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (h : b.Holds p q) (hr : b.rho ≤ c.rho) (hd : b.delta ≤ c.delta)
    (hd1 : c.delta ≤ 1) : c.Holds p q := by
  refine ⟨h.1.trans hr,?_⟩
  exact WithMixture.weakenSlack _ _ p q _
    (WithMixture.imp _ p q _ _ h.2 (fun pg qg h => ZCDP.weaken _ _ pg qg h hr))
    hp hq hd hd1

/-- A deterministic stop consumes neither coordinate of the remaining budget. -/
theorem ZCDPRepresentation.refl (b : ZCDPRepresentation) (p : Law A)
    (hp : p.IsProbability) (hr : 0 ≤ b.rho) (hd : 0 ≤ b.delta) (hd1 : b.delta ≤ 1) :
    b.Holds p p := by
  have h : (ZCDPRepresentation.mk 0 0).Holds p p := by
    refine ⟨le_rfl,le_rfl,by decide,?_⟩
    refine ⟨le_rfl,fun a => ⟨p.point_ne_top hp a,p.point_ne_top hp a⟩,?_⟩
    intro alpha ha
    rw [moment_reflexive p hp alpha ha]
    simp
  exact ZCDPRepresentation.weaken _ b p p hp hp h hr hd hd1

/-- One common mixture witnesses the entire selected family of moments.
    Costs are exponents, so zCDP and RDP differ only in their exponent
    functions. This is proof infrastructure, not runtime accounting state. -/
def IndexedMomentMixture (orders : I → ℝ) (exponent : I → ℝ) (delta : Rat)
    (p q : Law A) : Prop :=
  WithMixture delta p q fun pg qg => ∀ i,
    (∑' x, pg x^(orders i)*qg x^(1-orders i)) ≤ ENNReal.ofReal (Real.exp (exponent i))

/-- The same remaining-budget invariant covers scalar zCDP and arbitrary
    fixed families of Rényi orders. In particular the good-law witnesses
    are chosen once, not separately for each order. -/
theorem budgetProtocol_run_indexedMixture (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (admit : R → Q → Option R) (initial : R)
    (orders : I → ℝ) (ha : ∀ i, 1 < orders i)
    (exponent : R → I → ℝ) (delta : R → Rat) (valid : R → Prop)
    (hv : ∀ r, valid r → (∀ i, 0 ≤ exponent r i) ∧
      0 ≤ delta r ∧ delta r ≤ 1)
    (x y : X)
    (hcharge : ∀ r q next, valid r → admit r q = some next →
      ∃ e : I → ℝ, ∃ d : Rat, valid next ∧
        IndexedMomentMixture orders e d (reply x q) (reply y q) ∧
        (∀ i, e i+exponent next i ≤ exponent r i) ∧
        productSlack d (delta next) ≤ delta r)
    (analyst : Analyst Q (Option A)) (n : Nat)
    (r : R) (hr : valid r) (history : History Q (Option A)) :
    IndexedMomentMixture orders (exponent r) (delta r)
      ((budgetProtocol reply hreply admit initial).run x analyst n r history)
      ((budgetProtocol reply hreply admit initial).run y analyst n r history) := by
  let p := budgetProtocol reply hreply admit initial
  have stop (r : R) (hr : valid r) (h : History Q (Option A)) :
      IndexedMomentMixture orders (exponent r) (delta r) (Law.dirac h) (Law.dirac h) := by
    have hzero : IndexedMomentMixture orders (exponent r) 0 (Law.dirac h) (Law.dirac h) := by
      refine ⟨le_rfl,by decide,?_⟩
      intro i
      rw [moment_reflexive _ (Law.dirac_probability h) (orders i) (ha i)]
      simpa using ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ((hv r hr).1 i))
    exact WithMixture.weakenSlack _ _ _ _ _ hzero (Law.dirac_probability h)
      (Law.dirac_probability h) (hv r hr).2.1 (hv r hr).2.2
  induction n generalizing r history with
  | zero => exact stop r hr history
  | succ n ih =>
    change IndexedMomentMixture orders (exponent r) (delta r)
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
        obtain ⟨e,d,hn,hb,hcost,hdelta⟩ := hcharge r q next hr hc
        let f := fun a => p.run x analyst n next ((q,some a)::history)
        let g := fun a => p.run y analyst n next ((q,some a)::history)
        have hf : ∀ a, (f a).IsProbability := fun a =>
          p.run_probability x analyst n next ((q,some a)::history)
        have hg : ∀ a, (g a).IsProbability := fun a =>
          p.run_probability y analyst n next ((q,some a)::history)
        have h : IndexedMomentMixture orders (exponent r) (productSlack d (delta next))
            ((reply x q).bind f) ((reply y q).bind g) := by
          apply WithMixture.bind d (delta next) _ _ f g _ _ _ hb
            (fun a => ih next hn ((q,some a)::history))
            (hreply x q) (hreply y q) hf hg (hv next hn).2.1 (hv next hn).2.2
          intro pg qg fg gg hpg hqg hfg hgg hm hk i
          apply (renyiMoment_bind_le pg qg fg gg hpg hqg hfg hgg (orders i) (ha i) _ _
            (hm i) (fun z => hk z i)).trans
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hcost i))
        exact WithMixture.weakenSlack _ _ _ _ _ h
          (Law.bind_probability _ _ (hreply x q) hf)
          (Law.bind_probability _ _ (hreply y q) hg) hdelta (hv r hr).2.2

def MomentMixture (orders : ℝ → Prop) (exponent : ℝ → ℝ) (delta : Rat)
    (p q : Law A) : Prop :=
  WithMixture delta p q fun pg qg => ∀ a, orders a →
    (∑' x, pg x^a*qg x^(1-a)) ≤ ENNReal.ofReal (Real.exp (exponent a))

/-- A predicate-indexed specialization for continuous families of orders. -/
theorem budgetProtocol_run_mixture (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (admit : R → Q → Option R) (initial : R)
    (orders : ℝ → Prop) (ha : ∀ a, orders a → 1 < a)
    (exponent : R → ℝ → ℝ) (delta : R → Rat) (valid : R → Prop)
    (hv : ∀ r, valid r → (∀ a, orders a → 0 ≤ exponent r a) ∧
      0 ≤ delta r ∧ delta r ≤ 1)
    (x y : X)
    (hcharge : ∀ r q next, valid r → admit r q = some next →
      ∃ e : ℝ → ℝ, ∃ d : Rat, valid next ∧
        MomentMixture orders e d (reply x q) (reply y q) ∧
        (∀ a, orders a → e a+exponent next a ≤ exponent r a) ∧
        productSlack d (delta next) ≤ delta r)
    (analyst : Analyst Q (Option A)) (n : Nat)
    (r : R) (hr : valid r) (history : History Q (Option A)) :
    MomentMixture orders (exponent r) (delta r)
      ((budgetProtocol reply hreply admit initial).run x analyst n r history)
      ((budgetProtocol reply hreply admit initial).run y analyst n r history) := by
  have h := budgetProtocol_run_indexedMixture reply hreply admit initial
    (fun i : {a : ℝ // orders a} => i.val) (fun i => ha i.val i.property)
    (fun r i => exponent r i.val) delta valid
    (fun r h => ⟨fun i => (hv r h).1 i.val i.property,(hv r h).2⟩)
    x y (by
      intro r q next hr hc
      obtain ⟨e,d,hn,hb,he,hd⟩ := hcharge r q next hr hc
      refine ⟨fun i => e i.val,d,hn,?_,fun i => he i.val i.property,hd⟩
      exact WithMixture.imp _ _ _ _ _ hb (fun pg qg h i => h i.val i.property))
    analyst n r hr history
  exact WithMixture.imp _ _ _ _ _ h (fun pg qg h a ha => h ⟨a,ha⟩)

/-- zCDP is the full family of moment bounds with exponent rho*a*(a-1). -/
theorem budgetProtocol_run_approxZCDP (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (admit : R → Q → Option R) (initial : R)
    (remaining : R → ZCDPRepresentation) (valid : R → Prop)
    (hv : ∀ r, valid r → 0 ≤ (remaining r).rho ∧
      0 ≤ (remaining r).delta ∧ (remaining r).delta ≤ 1)
    (x y : X)
    (hcharge : ∀ r q next, valid r → admit r q = some next →
      ∃ b : ZCDPRepresentation, valid next ∧
        b.Holds (reply x q) (reply y q) ∧
        b.rho+(remaining next).rho ≤ (remaining r).rho ∧
        productSlack b.delta (remaining next).delta ≤ (remaining r).delta)
    (analyst : Analyst Q (Option A)) (n : Nat)
    (r : R) (hr : valid r) (history : History Q (Option A)) :
    (remaining r).Holds ((budgetProtocol reply hreply admit initial).run x analyst n r history)
      ((budgetProtocol reply hreply admit initial).run y analyst n r history) := by
  let p := budgetProtocol reply hreply admit initial
  let expn := fun r a => ((remaining r).rho : ℝ)*a*(a-1)
  have h := budgetProtocol_run_mixture reply hreply admit initial (fun a => 1 < a)
    (fun _ h => h) expn (fun r => (remaining r).delta) valid
    (fun r h => ⟨fun a ha => mul_nonneg
      (mul_nonneg (by exact_mod_cast (hv r h).1) (by linarith))
      (by linarith), (hv r h).2⟩)
    x y (by
      intro r q next hr hc
      obtain ⟨b,hn,hb,he,hd⟩ := hcharge r q next hr hc
      refine ⟨fun a => (b.rho : ℝ)*a*(a-1),b.delta,hn,?_,?_,hd⟩
      · exact WithMixture.imp _ _ _ _ _ hb.2 (fun _ _ h => h.2.2)
      · intro a ha
        dsimp [expn]
        have he' : (b.rho : ℝ)+(remaining next).rho ≤ (remaining r).rho := by exact_mod_cast he
        calc
          _ = ((b.rho : ℝ)+(remaining next).rho)*a*(a-1) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right he' (by linarith)) (by linarith))
    analyst n r hr history
  refine ⟨(hv r hr).1,?_⟩
  exact WithMixture.imp _ _ _ _ _ (WithMixture.withProbability _ _ _ _ h
    (p.run_probability x analyst n r history) (p.run_probability y analyst n r history))
    (fun pg qg hg => ⟨(hv r hr).1,fun a => ⟨pg.point_ne_top hg.1 a,
      qg.point_ne_top hg.2.1 a⟩,hg.2.2⟩)

/-- Ex-post Rényi accounting for an uncapped adaptive sequence.
    Compensate each transcript by its realized sum of per-query costs.
    This is a normalized moment bound, not ordinary RDP with a random
    right-hand side. For zCDP, use scale = alpha*(alpha-1). -/
theorem odometer_run_weighted_moment (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (cost : Q → Rat) (x y : X) (alpha scale : ℝ) (ha : 1 < alpha)
    (hcost : ∀ q, (∑' a, reply x q a^alpha * reply y q a^(1-alpha)) ≤
      ENNReal.ofReal (Real.exp (scale*(cost q : ℝ))))
    (analyst : Analyst Q (Option A)) (n : Nat) (history : History Q (Option A)) :
    (∑' out,
      ENNReal.ofReal (Real.exp (-scale*((transcriptCost cost out -
        transcriptCost cost history : Rat) : ℝ))) *
      ((odometerProtocol reply hreply).run x analyst n () history out^alpha *
       (odometerProtocol reply hreply).run y analyst n () history out^(1-alpha))) ≤ 1 := by
  let p := odometerProtocol reply hreply
  have hstop (h : History Q (Option A)) :
      (∑' out, ENNReal.ofReal (Real.exp (-scale*((transcriptCost cost out -
        transcriptCost cost h : Rat) : ℝ))) *
        (Law.dirac h out^alpha * Law.dirac h out^(1-alpha))) ≤ 1 := by
    rw [tsum_eq_single h]
    · simp [Law.dirac]
    · intro out ho
      have hh : Law.dirac h out = 0 := by simp [Law.dirac,ho]
      rw [hh,ENNReal.zero_rpow_of_pos (by linarith : 0 < alpha),zero_mul,mul_zero]
  induction n generalizing history with
  | zero => exact hstop history
  | succ n ih =>
    change (∑' out,
      ENNReal.ofReal (Real.exp (-scale*((transcriptCost cost out -
        transcriptCost cost history : Rat) : ℝ))) *
      ((match analyst history with
        | none => Law.dirac history
        | some q => (p.step x () q).bind fun (next,a) =>
          p.run x analyst n next ((q,a)::history)) out^alpha *
       (match analyst history with
        | none => Law.dirac history
        | some q => (p.step y () q).bind fun (next,a) =>
          p.run y analyst n next ((q,a)::history)) out^(1-alpha))) ≤ 1
    dsimp only [p]
    cases hq : analyst history with
    | none => exact hstop history
    | some q =>
      simp only [odometerProtocol,budgetProtocol,Law.push_bind]
      let weight := fun out : History Q (Option A) =>
        ENNReal.ofReal (Real.exp (-scale*((transcriptCost cost out -
          transcriptCost cost history : Rat) : ℝ)))
      let m := ENNReal.ofReal (Real.exp (scale*(cost q : ℝ)))
      let k := ENNReal.ofReal (Real.exp (-scale*(cost q : ℝ)))
      have hnext (a : A) :
          (∑' out, weight out *
            (p.run x analyst n () ((q,some a)::history) out^alpha *
             p.run y analyst n () ((q,some a)::history) out^(1-alpha))) ≤ k := by
        have he (out : History Q (Option A)) : weight out =
            k * ENNReal.ofReal (Real.exp (-scale*((transcriptCost cost out -
              transcriptCost cost ((q,some a)::history) : Rat) : ℝ))) := by
          dsimp [weight,k]
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
          congr 2
          simp only [transcriptCost,List.map_cons,List.sum_cons,Rat.cast_sub,Rat.cast_add]
          ring
        simp only [he,mul_assoc,ENNReal.tsum_mul_left]
        simpa only [mul_one] using mul_le_mul' (le_refl k) (ih ((q,some a)::history))
      have h := renyiMoment_bind_weighted_le (reply x q) (reply y q)
        (fun a => p.run x analyst n () ((q,some a)::history))
        (fun a => p.run y analyst n () ((q,some a)::history))
        (hreply x q) (hreply y q)
        (fun a => p.run_probability x analyst n () ((q,some a)::history))
        (fun a => p.run_probability y analyst n () ((q,some a)::history))
        alpha ha weight m k (hcost q) hnext
      apply h.trans
      dsimp [m,k]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      simp

/-- The normalized moment bound for the full interaction from empty history. -/
theorem odometer_view_weighted_moment (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (cost : Q → Rat) (x y : X) (alpha scale : ℝ) (ha : 1 < alpha)
    (hcost : ∀ q, (∑' a, reply x q a^alpha * reply y q a^(1-alpha)) ≤
      ENNReal.ofReal (Real.exp (scale*(cost q : ℝ))))
    (analyst : Analyst Q (Option A)) (n : Nat) :
    (∑' out, ENNReal.ofReal (Real.exp (-scale*(transcriptCost cost out : ℝ))) *
      ((odometerProtocol reply hreply).view x analyst n out^alpha *
       (odometerProtocol reply hreply).view y analyst n out^(1-alpha))) ≤ 1 := by
  simpa only [Protocol.view,odometerProtocol,budgetProtocol,Law.dirac_bind,
    show transcriptCost cost ([] : History Q (Option A)) = 0 from rfl,sub_zero] using
    odometer_run_weighted_moment reply hreply cost x y alpha scale ha hcost analyst n []

/-- The accounting invariant is a public nonnegative remaining potential.
    A successful transition spends at most the reduction in that potential. -/
theorem budgetProtocol_run_moment (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (admit : R → Q → Option R) (initial : R) (potential : R → ℝ) (valid : R → Prop)
    (hvalid : ∀ r, valid r → 0 ≤ potential r)
    (x y : X) (alpha scale : ℝ) (ha : 1 < alpha) (hs : 0 ≤ scale)
    (hcharge : ∀ r q next, valid r → admit r q = some next →
      ∃ e : ℝ, valid next ∧ e + potential next ≤ potential r ∧
        (∑' a, reply x q a^alpha * reply y q a^(1-alpha)) ≤
          ENNReal.ofReal (Real.exp (scale*e)))
    (analyst : Analyst Q (Option A)) (n : Nat)
    (r : R) (hr : valid r) (history : History Q (Option A)) :
    (∑' out, (budgetProtocol reply hreply admit initial).run x analyst n r history out^alpha *
      (budgetProtocol reply hreply admit initial).run y analyst n r history out^(1-alpha)) ≤
      ENNReal.ofReal (Real.exp (scale*(potential r))) := by
  let p := budgetProtocol reply hreply admit initial
  have hrefl (t : Law (History Q (Option A))) (ht : t.IsProbability)
      (r : R) (hr : valid r) :
      (∑' out, t out^alpha*t out^(1-alpha)) ≤ ENNReal.ofReal (Real.exp (scale*(potential r))) := by
    rw [moment_reflexive t ht alpha ha,← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg hs (hvalid r hr))
  induction n generalizing r history with
  | zero => exact hrefl (Law.dirac history) (Law.dirac_probability _) r hr
  | succ n ih =>
    change (∑' out,
      (match analyst history with
       | none => Law.dirac history
       | some q => (p.step x r q).bind fun (next,a) =>
           p.run x analyst n next ((q,a)::history)) out^alpha *
      (match analyst history with
       | none => Law.dirac history
       | some q => (p.step y r q).bind fun (next,a) =>
           p.run y analyst n next ((q,a)::history)) out^(1-alpha)) ≤ _
    dsimp only [p]
    cases hq : analyst history with
    | none => exact hrefl (Law.dirac history) (Law.dirac_probability _) r hr
    | some q =>
      cases hc : admit r q with
      | none =>
        simp only [budgetProtocol,hc,Law.dirac_bind]
        exact ih r hr ((q,none)::history)
      | some next =>
        simp only [budgetProtocol,hc,Law.push_bind]
        obtain ⟨e,hn,hle,he⟩ := hcharge r q next hr hc
        have h := renyiMoment_bind_le (reply x q) (reply y q)
          (fun a => p.run x analyst n next ((q,some a)::history))
          (fun a => p.run y analyst n next ((q,some a)::history))
          (hreply x q) (hreply y q)
          (fun a => p.run_probability x analyst n next ((q,some a)::history))
          (fun a => p.run_probability y analyst n next ((q,some a)::history))
          alpha ha _ _ he (fun a => ih next hn ((q,some a)::history))
        apply h.trans
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hle hs

theorem budgetFilter_run_moment (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (cost : Q → Option Rat) (budget : Rat) (x y : X)
    (alpha scale : ℝ) (ha : 1 < alpha) (hs : 0 ≤ scale)
    (hcost : ∀ q e, cost q = some e →
      (∑' a, reply x q a^alpha * reply y q a^(1-alpha)) ≤
        ENNReal.ofReal (Real.exp (scale*(e : ℝ))))
    (analyst : Analyst Q (Option A)) (n : Nat)
    (r : Rat) (hr : 0 ≤ r) (history : History Q (Option A)) :
    (∑' out, (pureDPFilter reply hreply cost budget).run x analyst n r history out^alpha *
      (pureDPFilter reply hreply cost budget).run y analyst n r history out^(1-alpha)) ≤
      ENNReal.ofReal (Real.exp (scale*(r : ℝ))) := by
  apply budgetProtocol_run_moment reply hreply (fun r q => pureDPCharge r (cost q))
    budget (fun r : Rat => (r : ℝ)) (0 ≤ ·) (fun r h => by exact_mod_cast h)
    x y alpha scale ha hs _ analyst n r hr history
  intro r q next _ h
  cases hc : cost q with
  | none => simp [pureDPCharge,hc] at h
  | some e =>
    by_cases he : 0 ≤ e ∧ e ≤ r
    · have hn : r-e = next := by simpa [pureDPCharge,hc,he] using h
      subst next
      refine ⟨(e : ℝ),sub_nonneg.mpr he.2,?_,hcost q e hc⟩
      simp only [Rat.cast_sub]
      linarith
    · simp [pureDPCharge,hc,he] at h

open FloatLib.Floats.Formats.BinaryInterchange

/-- The same upward-rounded addition used in independent accounting also
    bounds the increase in an adaptive RDP accumulator. An overflowing
    coordinate cannot be admitted under a finite cap. -/
theorem addRenyi_spent_le (spent cost : Numerics.Binary64)
    (hs : Model.isFinite spent = true) (hc : Model.isFinite cost = true)
    (hn : Model.isFinite (addRenyi spent cost) = true) (cap : ℝ) :
    Model.toReal cost + (cap - Model.toReal (addRenyi spent cost)) ≤
      cap - Model.toReal spent := by
  have h := addRenyi_finite spent cost hs hc
  rw [Model.toEReal_eq_coe_toReal_of_isFinite _ hn] at h
  have hreal : Model.toReal spent + Model.toReal cost ≤ Model.toReal (addRenyi spent cost) := by
    exact_mod_cast h
  linarith

/-- A finite coordinate of an exact table bounds the conditional moment.
    The proof uses the existing table certificate, not a new RDP map. -/
theorem RenyiTable.exactMoment {orders : Array Numerics.Binary64}
    (t : RenyiTable orders) (p q : Law A) (ht : t.Holds p q)
    (hd : t.delta = 0) (i : Fin orders.size) (alpha : Rat)
    (ha : Model.toRat? orders[i] = some alpha) (ha1 : 1 < alpha)
    (hf : Model.isFinite t.values[i.val] = true) :
    (∑' x, p x^(alpha : ℝ)*q x^(1-(alpha : ℝ))) ≤
      ENNReal.ofReal (Real.exp (((alpha : ℝ)-1)*Model.toReal t.values[i.val])) := by
  have hcore : RenyiCoreHolds (tableCurve orders t.values) p q := by
    simpa [RenyiTable.Holds,RenyiTable.representation,RenyiRepresentation.Holds,WithMixture,hd] using ht
  have h := hcore.2 orders t.values (by simp [tableCurve]) i alpha ha ha1
  exact h.2.2 _ (Model.toEReal_eq_coe_toReal_of_isFinite _ hf).le

/-- Exact finite tables are the coordinates of a finite-cap RDP filter.
    The check excludes overflow, negative costs, and mixture slack. -/
def renyiCoordinateFits (v : Numerics.Binary64) (cap : Rat) : Bool :=
  match Model.toRat? v with
  | some r => decide (0 ≤ r ∧ r ≤ cap)
  | none => false

/-- Valid decoded coordinates of a public Rényi grid. -/
abbrev RenyiGridIndex (orders : Array Numerics.Binary64) :=
  {ia : Fin orders.size × Rat // Model.toRat? orders[ia.1] = some ia.2 ∧ 1 < ia.2}

theorem RenyiGridIndex.order_gt_one {orders : Array Numerics.Binary64}
    (i : RenyiGridIndex orders) : (1 : ℝ) < (i.val.2 : ℝ) := by
  exact_mod_cast i.property.2

def RenyiTable.fits {orders : Array Numerics.Binary64}
    (t : RenyiTable orders) (caps : Vector Rat orders.size) (delta : Rat := 0) : Bool :=
  decide (0 ≤ t.delta ∧ t.delta ≤ delta ∧ ∀ i : Fin orders.size,
    renyiCoordinateFits t.values[i.val] caps[i.val] = true)

theorem RenyiTable.fits_slack {orders : Array Numerics.Binary64}
    (t : RenyiTable orders) (caps : Vector Rat orders.size)
    (delta : Rat) (h : t.fits caps delta = true) : 0 ≤ t.delta ∧ t.delta ≤ delta := by
  have hh : 0 ≤ t.delta ∧ t.delta ≤ delta ∧ ∀ i : Fin orders.size,
      renyiCoordinateFits t.values[i.val] caps[i.val] = true := of_decide_eq_true h
  exact ⟨hh.1,hh.2.1⟩

theorem RenyiTable.fits_mixture_coordinate {orders : Array Numerics.Binary64}
    (t : RenyiTable orders) (caps : Vector Rat orders.size)
    (delta : Rat) (h : t.fits caps delta = true) (i : Fin orders.size) :
    (0 ≤ t.delta ∧ t.delta ≤ delta) ∧ Model.isFinite t.values[i.val] = true ∧
      0 ≤ Model.toReal t.values[i.val] ∧ Model.toReal t.values[i.val] ≤ (caps[i.val] : ℝ) := by
  have hh : 0 ≤ t.delta ∧ t.delta ≤ delta ∧ ∀ i : Fin orders.size,
      renyiCoordinateFits t.values[i.val] caps[i.val] = true := of_decide_eq_true h
  have hi := hh.2.2 i
  cases hv : Model.toRat? t.values[i.val] with
  | none => simp [renyiCoordinateFits,hv] at hi
  | some v =>
    have hb : 0 ≤ v ∧ v ≤ caps[i.val] := by simpa [renyiCoordinateFits,hv] using hi
    refine ⟨⟨hh.1,hh.2.1⟩,Model.Algebraic.isFinite_of_toRat?_eq_some hv,?_,?_⟩
    · rw [Model.Algebraic.toReal_of_toRat?_eq_some hv]
      exact_mod_cast hb.1
    · rw [Model.Algebraic.toReal_of_toRat?_eq_some hv]
      exact_mod_cast hb.2

/-- Add one mixture table using the existing directed RDP arithmetic.
    A failure leaves the previous state unchanged. -/
def RenyiTable.addWithin {orders : Array Numerics.Binary64}
    (spent cost : RenyiTable orders) (caps : Vector Rat orders.size) (delta : Rat := 0) :
    Option (RenyiTable orders) :=
  let next : RenyiTable orders :=
    ⟨Vector.ofFn (fun i => addRenyi spent.values[i.val] cost.values[i.val]),productSlack spent.delta cost.delta⟩
  if spent.fits caps delta && cost.fits caps delta && next.fits caps delta then some next else none

/-- Successful admission validates both operands and the updated table. -/
theorem RenyiTable.addWithin_sound {orders : Array Numerics.Binary64}
    (spent cost next : RenyiTable orders) (caps : Vector Rat orders.size)
    (delta : Rat) (h : spent.addWithin cost caps delta = some next) :
    spent.fits caps delta = true ∧ cost.fits caps delta = true ∧
      next.fits caps delta = true ∧
      next.delta = productSlack spent.delta cost.delta ∧
      (∀ i : Fin orders.size, next.values[i.val] = addRenyi spent.values[i.val] cost.values[i.val]) := by
  unfold RenyiTable.addWithin at h
  let out : RenyiTable orders :=
    ⟨Vector.ofFn (fun j => addRenyi spent.values[j.val] cost.values[j.val]),productSlack spent.delta cost.delta⟩
  change (if spent.fits caps delta && cost.fits caps delta && out.fits caps delta then some out else none) =
    some next at h
  split at h
  · rename_i hc
    have he : out = next := Option.some.inj h
    subst next
    have hb : spent.fits caps delta = true ∧ cost.fits caps delta = true ∧ out.fits caps delta = true := by
      simpa only [Bool.and_eq_true, and_assoc] using hc
    exact ⟨hb.1,hb.2.1,hb.2.2,rfl,fun i => by simp [out]⟩
  · contradiction

theorem RenyiTable.addWithin_mixture_coordinate {orders : Array Numerics.Binary64}
    (spent cost next : RenyiTable orders) (caps : Vector Rat orders.size)
    (delta : Rat) (h : spent.addWithin cost caps delta = some next) (i : Fin orders.size) :
    next.fits caps delta = true ∧
      (0 ≤ cost.delta ∧ cost.delta ≤ delta) ∧
      next.delta = productSlack spent.delta cost.delta ∧
      Model.isFinite cost.values[i.val] = true ∧
      Model.toReal cost.values[i.val] +
        ((caps[i.val] : ℝ) - Model.toReal next.values[i.val]) ≤
          (caps[i.val] : ℝ) - Model.toReal spent.values[i.val] := by
  obtain ⟨hs,hc,hn,hd,hv⟩ := spent.addWithin_sound cost next caps delta h
  have hspent := spent.fits_mixture_coordinate caps delta hs i
  have hcost := cost.fits_mixture_coordinate caps delta hc i
  have hnext := next.fits_mixture_coordinate caps delta hn i
  refine ⟨hn,hcost.1,hd,hcost.2.1,?_⟩
  rw [hv i] at hnext ⊢
  exact addRenyi_spent_le _ _ hspent.2.1 hcost.2.1 hnext.2.1 _

/-- Select one certified curve per direction before tabulation. -/
def DirectionalGuarantee.mixtureTable (g : DirectionalGuarantee)
    (orders : Array Numerics.Binary64) : Option (RenyiTable orders) := do
  let b ← g.compositionRenyi
  b.tabulate orders

theorem DirectionalGuarantee.mixtureTable_sound (g : DirectionalGuarantee)
    (orders : Array Numerics.Binary64) (p q : Law A) (hg : g.Holds p q)
    (hp : p.IsProbability) (hq : q.IsProbability) (t : RenyiTable orders)
    (ht : g.mixtureTable orders = some t) : t.Holds p q := by
  cases hb : g.compositionRenyi with
  | none => simp [DirectionalGuarantee.mixtureTable,hb] at ht
  | some b =>
    exact b.tabulate_sound orders t p q (g.compositionRenyi_sound p q hg hp hq b hb)
      (by simpa [DirectionalGuarantee.mixtureTable,hb] using ht)

/-- Reuse the exact native curve and the existing table representation.
    No approximate-mixture certificate enters a finite-cap exact filter. -/
def DirectionalGuarantee.exactTable (g : DirectionalGuarantee)
    (orders : Array Numerics.Binary64) : Option (RenyiTable orders) := do
  let c ← g.exactRenyi
  let values ← c orders
  return ⟨values,0⟩

theorem DirectionalGuarantee.exactTable_sound (g : DirectionalGuarantee)
    (orders : Array Numerics.Binary64) (p q : Law A)
    (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (t : RenyiTable orders) (ht : g.exactTable orders = some t) :
    t.Holds p q := by
  unfold DirectionalGuarantee.exactTable at ht
  cases hc : g.exactRenyi with
  | none => simp [hc] at ht
  | some c =>
    cases hv : c orders with
    | none => simp [hc,hv] at ht
    | some values =>
      have he : (⟨values,0⟩ : RenyiTable orders) = t := by simpa [hc,hv] using ht
      subst t
      let b : RenyiRepresentation := ⟨c,0,none⟩
      have hb : b.Holds p q := by
        change WithMixture 0 p q (RenyiCoreHolds c)
        exact ⟨le_rfl,by decide,by simpa using g.exactRenyi_sound p q hg hp hq c hc⟩
      exact b.tabulate_sound orders _ p q hb (by simp [b,RenyiRepresentation.tabulate,hv])

/-- A transactional update of the existing directional RDP tables.
    Only certificates covered by this accounting regime are retained. -/
def MultiDPAccountant.addRDPWithin {orders : Array Numerics.Binary64}
    (a : MultiDPAccountant orders) (g : PrivacyGuarantee)
    (caps : Vector Rat orders.size) (delta : Rat) : Option (MultiDPAccountant orders) := do
  let f ← a.forward.renyi
  let r ← a.reverse.renyi
  let g := g.withPureZCDP
  let fc ← g.forward.mixtureTable orders
  let rc ← g.reverse.mixtureTable orders
  let fnext ← f.addWithin fc caps delta
  let rn ← r.addWithin rc caps delta
  return ⟨{renyi := some fnext},{renyi := some rn},none⟩

/-- A finite coordinate of each query's exact table is a valid realized
    Rényi cost. The coordinate and direction are fixed before interaction;
    the chosen measurements and the sum may depend on previous answers. -/
theorem odometer_view_exactRDP_cost {orders : Array Numerics.Binary64}
    (reply : X → Q → Law A) (hreply : ∀ x q, (reply x q).IsProbability)
    (guarantee : Q → DirectionalGuarantee) (cost : Q → Rat) (x y : X)
    (hg : ∀ q, (guarantee q).Holds (reply x q) (reply y q))
    (i : Fin orders.size) (alpha : Rat) (ha : Model.toRat? orders[i] = some alpha)
    (ha1 : 1 < alpha)
    (hc : ∀ q, ∃ t : RenyiTable orders, (guarantee q).exactTable orders = some t ∧
      t.delta = 0 ∧ Model.toRat? t.values[i.val] = some (cost q))
    (analyst : Analyst Q (Option A)) (n : Nat) :
    (∑' out, ENNReal.ofReal (Real.exp (-((alpha : ℝ)-1)*(transcriptCost cost out : ℝ))) *
      ((odometerProtocol reply hreply).view x analyst n out^(alpha : ℝ) *
       (odometerProtocol reply hreply).view y analyst n out^(1-(alpha : ℝ)))) ≤ 1 := by
  apply odometer_view_weighted_moment reply hreply cost x y (alpha : ℝ) ((alpha : ℝ)-1)
    (by exact_mod_cast ha1) _ analyst n
  intro q
  obtain ⟨t,ht,hd,hv⟩ := hc q
  have h := t.exactMoment _ _ ((guarantee q).exactTable_sound orders _ _ (hg q)
    (hreply x q) (hreply y q) t ht) hd i alpha ha ha1
    (Model.Algebraic.isFinite_of_toRat?_eq_some hv)
  rw [Model.Algebraic.toReal_of_toRat?_eq_some hv] at h
  exact h

/-- The zero-spend state uses the same table representation as the
    independent accountant. All coordinates start at exact zero. -/
def MultiDPAccountant.exactRDPZero (orders : Array Numerics.Binary64) :
    MultiDPAccountant orders :=
  let t : RenyiTable orders :=
    ⟨Vector.ofFn (fun _ => Model.posZero FloatFormat.binary64),0⟩
  ⟨{renyi := some t},{renyi := some t},none⟩

def MultiDPAccountant.directionTable {orders : Array Numerics.Binary64}
    (a : MultiDPAccountant orders) (reverse : Bool) : Option (RenyiTable orders) :=
  if reverse then a.reverse.renyi else a.forward.renyi

/-- Validate the public order grid and initial budget once, before accessing
    private data. The native and typed drivers share the same validation. -/
def exactRDPInitial (orders : Array Numerics.Binary64) (caps : Vector Rat orders.size) (delta : Rat := 0) :
    Option (MultiDPAccountant orders) := do
  if delta < 0 || delta ≥ 1 || orders.isEmpty || !(orders.all fun a => match Model.toRat? a with
      | some r => decide (1 < r)
      | none => false) then none else
    let initial := MultiDPAccountant.exactRDPZero orders
    if (initial.forward.renyi.any (·.fits caps delta)) &&
        (initial.reverse.renyi.any (·.fits caps delta)) then some initial else none

/-- Expose the two successful coordinate updates from the single admission
    decision. A missing or overflowing table on either side rejects both. -/
theorem MultiDPAccountant.addRDPWithin_step {orders : Array Numerics.Binary64}
    (a next : MultiDPAccountant orders) (g : PrivacyGuarantee)
    (caps : Vector Rat orders.size) (delta : Rat)
    (h : a.addRDPWithin g caps delta = some next) (reverse : Bool) :
    ∃ spent cost out : RenyiTable orders,
      a.directionTable reverse = some spent ∧
      (if reverse then g.withPureZCDP.reverse else g.withPureZCDP.forward).mixtureTable orders = some cost ∧
      spent.addWithin cost caps delta = some out ∧
      next.directionTable reverse = some out := by
  cases hf : a.forward.renyi with
  | none => simp [MultiDPAccountant.addRDPWithin,hf] at h
  | some f =>
    cases hr : a.reverse.renyi with
    | none => simp [MultiDPAccountant.addRDPWithin,hf,hr] at h
    | some r =>
      cases hfc : g.withPureZCDP.forward.mixtureTable orders with
      | none => simp [MultiDPAccountant.addRDPWithin,hf,hr,hfc] at h
      | some fc =>
        cases hrc : g.withPureZCDP.reverse.mixtureTable orders with
        | none => simp [MultiDPAccountant.addRDPWithin,hf,hr,hfc,hrc] at h
        | some rc =>
          cases hn : f.addWithin fc caps delta with
          | none => simp [MultiDPAccountant.addRDPWithin,hf,hr,hfc,hrc,hn] at h
          | some fn =>
            cases hm : r.addWithin rc caps delta with
            | none => simp [MultiDPAccountant.addRDPWithin,hf,hr,hfc,hrc,hm] at h
            | some rn =>
              have he : (⟨{renyi := some fn},{renyi := some rn},none⟩ :
                  MultiDPAccountant orders) = next := by
                simpa [MultiDPAccountant.addRDPWithin,hf,hr,hfc,hrc,hn,hm] using h
              subst next
              cases reverse
              · exact ⟨f,fc,fn,by simp [MultiDPAccountant.directionTable,hf],hfc,hn,rfl⟩
              · exact ⟨r,rc,rn,by simp [MultiDPAccountant.directionTable,hr],hrc,hm,rfl⟩

/-- Report the declared cap, rather than the data-dependent spent budget. -/
def renyiCapTable (orders : Array Numerics.Binary64) (caps : Vector Rat orders.size) :
    RenyiTable orders :=
  ⟨Vector.ofFn (fun i => Numerics.roundUp caps[i.val]),0⟩

theorem renyiCapTable_sound (orders : Array Numerics.Binary64) (caps : Vector Rat orders.size)
    (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (hn : ∀ i : Fin orders.size, 0 ≤ caps[i.val])
    (hm : ∀ (i : Fin orders.size) (a : Rat), Model.toRat? orders[i] = some a → 1 < a →
      (∑' x, p x^(a : ℝ)*q x^(1-(a : ℝ))) ≤
        ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(caps[i.val] : ℝ)))) :
    (renyiCapTable orders caps).Holds p q := by
  change WithMixture 0 p q (RenyiCoreHolds (tableCurve orders (renyiCapTable orders caps).values))
  refine ⟨le_rfl,by decide,?_⟩
  change RenyiCoreHolds _ p q
  refine ⟨fun x => ⟨p.point_ne_top hp x,q.point_ne_top hq x⟩,?_⟩
  intro xs ys hy j a ha ha1
  by_cases he : orders = xs
  · subst xs
    have hv : (renyiCapTable orders caps).values = ys := by simpa [tableCurve] using hy
    subst ys
    dsimp only
    rw [show (renyiCapTable orders caps).values[j.val] = Numerics.roundUp caps[j.val] by
      simp [renyiCapTable]]
    refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),
      (show (0 : EReal) ≤ ((caps[j.val] : ℝ) : EReal) by exact_mod_cast hn j).trans
        (Numerics.roundUp_sound _),?_⟩
    intro g hg
    have hle : (caps[j.val] : ℝ) ≤ g := by
      exact_mod_cast (Numerics.roundUp_sound caps[j.val]).trans hg
    have ha' : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    exact (hm j a ha ha1).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr ha'.le))))
  · simp [tableCurve,he] at hy

/-- Remaining mixture slack after spending a public prefix. -/
def remainingMixtureSlack (cap spent : Rat) : Rat :=
  (cap-spent)/(1-spent)

theorem remainingMixtureSlack_valid (cap spent : Rat)
    (hc : spent ≤ cap) (hcap : cap < 1) :
    0 ≤ remainingMixtureSlack cap spent ∧ remainingMixtureSlack cap spent ≤ 1 := by
  have hp : 0 < 1-spent := by linarith
  refine ⟨div_nonneg (sub_nonneg.mpr hc) hp.le,?_⟩
  exact (div_le_iff₀ hp).mpr (by linarith)

theorem remainingMixtureSlack_charge (cap spent cost : Rat)
    (hs' : spent ≤ cap)
    (hn : productSlack spent cost ≤ cap) (hd : cap < 1) :
    productSlack cost (remainingMixtureSlack cap (productSlack spent cost)) =
      remainingMixtureSlack cap spent := by
  have hp : 0 < 1-spent := by linarith
  have hq : 0 < 1-productSlack spent cost := by linarith
  have he : 1-productSlack spent cost = (1-spent)*(1-cost) := by
    unfold productSlack
    ring
  have hk : 1-cost ≠ 0 := by
    intro hz
    rw [he,hz,mul_zero] at hq
    exact (lt_irrefl 0) hq
  unfold remainingMixtureSlack
  rw [he]
  unfold productSlack
  field_simp [ne_of_gt hp,hk]
  ring

/-- All grid coordinates hold for a single pair of good transcript laws. -/
theorem approxRDPFilter_view {orders : Array Numerics.Binary64}
    (caps : Vector Rat orders.size) (delta : Rat) (hd : delta < 1)

    (reply : X → Q → Law A) (hreply : ∀ x q, (reply x q).IsProbability)
    (guarantee : Q → PrivacyGuarantee) (x y : X) (reverse : Bool)
    (hcert : ∀ q, (if reverse then (guarantee q).reverse else (guarantee q).forward).Holds
      (reply x q) (reply y q))
    (hcertOther : ∀ q, (if reverse then (guarantee q).forward else (guarantee q).reverse).Holds
      (reply y q) (reply x q))
    (hinit : ∀ t, (MultiDPAccountant.exactRDPZero orders).directionTable reverse = some t →
      t.fits caps delta = true)
    (analyst : Analyst Q (Option A)) (n : Nat) :
    let p := budgetProtocol reply hreply (fun s q => s.addRDPWithin (guarantee q) caps delta)
      (MultiDPAccountant.exactRDPZero orders)
    ({ renyiCapTable orders caps with delta := delta }).Holds
      (p.view x analyst n) (p.view y analyst n) := by
  let initial := MultiDPAccountant.exactRDPZero orders
  let admit (s : MultiDPAccountant orders) (q : Q) := s.addRDPWithin (guarantee q) caps delta
  let p := budgetProtocol reply hreply admit initial
  let I := RenyiGridIndex orders
  let alpha (i : I) : ℝ := (i.val.2 : ℝ)
  have ha (i : I) : 1 < alpha i := i.order_gt_one
  let valid (s : MultiDPAccountant orders) :=
    ∃ t, s.directionTable reverse = some t ∧ t.fits caps delta = true
  let potential (s : MultiDPAccountant orders) (i : I) : ℝ :=
    match s.directionTable reverse with
    | some t => (alpha i-1)*((caps[i.val.1.val] : ℝ)-Model.toReal t.values[i.val.1.val])
    | none => 0
  let slackLeft (s : MultiDPAccountant orders) : Rat :=
    match s.directionTable reverse with
    | some t => remainingMixtureSlack delta t.delta
    | none => 0
  have hv : valid initial := by
    let t : RenyiTable orders := ⟨Vector.ofFn (fun _ => Model.posZero FloatFormat.binary64),0⟩
    have ht : initial.directionTable reverse = some t := by cases reverse <;> rfl
    exact ⟨t,ht,hinit t ht⟩
  have hvalid (s : MultiDPAccountant orders) (hs : valid s) :
      (∀ i, 0 ≤ potential s i) ∧ 0 ≤ slackLeft s ∧ slackLeft s ≤ 1 := by
    obtain ⟨t,ht,hfit⟩ := hs
    have hsl := t.fits_slack caps delta hfit
    refine ⟨?_,by simpa [slackLeft,ht] using remainingMixtureSlack_valid delta t.delta hsl.2 hd⟩
    intro i
    have hcoord := t.fits_mixture_coordinate caps delta hfit i.val.1
    simpa [potential,ht] using mul_nonneg (sub_nonneg.mpr (ha i).le)
      (sub_nonneg.mpr hcoord.2.2.2)
  have h := budgetProtocol_run_indexedMixture reply hreply admit initial alpha ha
    potential slackLeft valid hvalid x y (by
      intro s q next hs hadmit
      obtain ⟨spent,cost,out,hspent,hcost,hadd,hout⟩ :=
        s.addRDPWithin_step next (guarantee q) caps delta hadmit reverse
      obtain ⟨t,ht,hfit⟩ := hs
      have he : t = spent := Option.some.inj (ht.symm.trans hspent)
      subst t
      obtain ⟨_,_,hn,hdelta,_⟩ := spent.addWithin_sound cost out caps delta hadd
      have hcert' : (if reverse then (guarantee q).withPureZCDP.reverse
          else (guarantee q).withPureZCDP.forward).Holds (reply x q) (reply y q) := by
        cases reverse
        · exact ((guarantee q).withPureZCDP_sound _ _ ⟨hcert q,hcertOther q⟩
            (hreply x q) (hreply y q)).1
        · exact ((guarantee q).withPureZCDP_sound _ _ ⟨hcertOther q,hcert q⟩
            (hreply y q) (hreply x q)).2
      have htable := DirectionalGuarantee.mixtureTable_sound _ orders _ _ hcert'
        (hreply x q) (hreply y q) cost hcost
      refine ⟨fun i => (alpha i-1)*Model.toReal cost.values[i.val.1.val],
        cost.delta,⟨out,hout,hn⟩,?_,?_,?_⟩
      · apply WithMixture.imp _ _ _ _ _ htable
        intro pg qg hg i
        have hf := (spent.addWithin_mixture_coordinate cost out caps delta hadd i.val.1).2.2.2.1
        change RenyiCoreHolds (tableCurve orders cost.values) pg qg at hg
        have he : tableCurve orders cost.values orders = some cost.values := by simp [tableCurve]
        have hm := hg.2 orders cost.values he i.val.1
          i.val.2 i.property.1 i.property.2
        exact hm.2.2 _ (Model.toEReal_eq_coe_toReal_of_isFinite _ hf).le
      · intro i
        have hb := (spent.addWithin_mixture_coordinate cost out caps delta hadd i.val.1).2.2.2.2
        simp only [potential,hspent,hout]
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (ha i).le)
      · have hs' := spent.fits_slack caps delta hfit
        have ho := out.fits_slack caps delta hn
        simp only [slackLeft,hspent,hout,hdelta]
        exact (remainingMixtureSlack_charge delta spent.delta cost.delta hs'.2
          (hdelta ▸ ho.2) hd).le)
    analyst n initial hv []
  have hzero (i : I) : potential initial i = (alpha i-1)*(caps[i.val.1.val] : ℝ) := by
    cases reverse <;> simp [potential,initial,MultiDPAccountant.exactRDPZero,
      MultiDPAccountant.directionTable,Model.toReal_posZero]
  have hz : slackLeft initial = delta := by
    cases reverse <;> simp [slackLeft,initial,MultiDPAccountant.exactRDPZero,
      MultiDPAccountant.directionTable,remainingMixtureSlack]
  rw [hz] at h
  change WithMixture delta (p.view x analyst n) (p.view y analyst n)
    (RenyiCoreHolds (tableCurve orders (renyiCapTable orders caps).values))
  apply WithMixture.imp _ _ _ _ _
    (WithMixture.withProbability _ _ _ _
      (show IndexedMomentMixture alpha (potential initial) delta
        (p.view x analyst n) (p.view y analyst n) from by
          simpa [Protocol.view,budgetProtocol,Law.dirac_bind,p,admit,initial] using h)
      (p.view_probability x analyst n) (p.view_probability y analyst n))
  intro pg qg hg
  have hnonneg (i : Fin orders.size) : 0 ≤ caps[i.val] := by
    let t : RenyiTable orders := ⟨Vector.ofFn (fun _ => Model.posZero FloatFormat.binary64),0⟩
    have ht : initial.directionTable reverse = some t := by cases reverse <;> rfl
    have hb := (t.fits_mixture_coordinate caps delta (hinit t ht) i).2.2.2
    simp [t,Model.toReal_posZero] at hb
    exact_mod_cast hb
  have hcore := renyiCapTable_sound orders caps pg qg hg.1 hg.2.1 hnonneg
    (fun i a hai ha1 => by
      let j : I := ⟨(i,a),hai,ha1⟩
      have hj := hg.2.2 j
      rw [hzero] at hj
      exact hj)
  simpa [RenyiTable.Holds,RenyiTable.representation,RenyiRepresentation.Holds,
    renyiCapTable,WithMixture] using hcore

def exactRDPFilterMap (orders : Array Numerics.Binary64) (caps : Vector Rat orders.size)
    (covers : T → Bool) (d : T) (delta : Rat := 0) : Option PrivacyGuarantee :=
  if covers d then some (.symmetric {renyi := some ({ renyiCapTable orders caps with delta := delta }).representation})
  else none

section
variable [Domain D] [Metric K] [MetricSpace D K]

/-- Fully adaptive approximate RDP filtering with public, fixed per-order caps.
    The privacy map reports the same caps regardless of accepted queries. -/
noncomputable def makeRDPFilter (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (orders : Array Numerics.Binary64) (caps : Vector Rat orders.size)
    (delta : Rat) (hdelta : delta < 1)
    (hinit : ∀ reverse t, (MultiDPAccountant.exactRDPZero orders).directionTable reverse = some t →
      t.fits caps delta = true) :
    InteractiveMeasurement D K (CompatibleQuery domain metric A) (Option A) :=
  let reply := fun (x : ValidInput domain) (q : CompatibleQuery domain metric A) => (q.val.eval x.val).law
  let hreply := measurementFilter_normalized (A := A) domain metric
  let cost := fun (q : CompatibleQuery domain metric A) => q.val.map dIn
  let p := budgetProtocol reply hreply (fun s q => s.addRDPWithin (cost q) caps delta)
    (MultiDPAccountant.exactRDPZero orders)
  { inputDomain := domain
    inputMetric := metric
    inputCompatible := hc
    protocol := p
    map := fun d => exactRDPFilterMap orders caps covers d delta
    private' := by
      intro x y d g hxy hg
      by_cases hd : covers d = true
      · have he : PrivacyGuarantee.symmetric {renyi := some ({ renyiCapTable orders caps with delta := delta }).representation} = g := by
          simpa [exactRDPFilterMap,hd] using hg
        subst g
        have hcost (q : CompatibleQuery domain metric A) : (cost q).Holds (reply x q) (reply y q) := by
          have hclose : MetricSpace.close q.val.inputDomain q.val.inputMetric x.val y.val dIn := by
            rw [q.property.1,q.property.2]
            exact hcover d x.val y.val hd hxy
          exact q.val.private' x.val y.val dIn
            (q.property.1.symm ▸ x.property) (q.property.1.symm ▸ y.property) hclose
        intro analyst n
        have hf := approxRDPFilter_view caps delta hdelta reply hreply cost x y false
          (fun q => (hcost q).1) (fun q => (hcost q).2) (hinit false) analyst n
        have hr := approxRDPFilter_view caps delta hdelta reply hreply cost y x true
          (fun q => (hcost q).2) (fun q => (hcost q).1) (hinit true) analyst n
        simpa [PrivacyGuarantee.symmetric,PrivacyGuarantee.Holds,DirectionalGuarantee.Holds,
          OptionalHolds,RenyiTable.Holds] using And.intro hf hr
      · simp [exactRDPFilterMap,hd] at hg }

end

/-- Scalar mixture allocations add their cost and multiply their good weights. -/
def scalarMixtureTotal : List (Rat × Rat) → Rat × Rat
  | [] => (0,0)
  | b::rest =>
    let t := scalarMixtureTotal rest
    (b.1+t.1,productSlack b.2 t.2)

theorem scalarMixtureTotal_valid (slots : List (Rat × Rat))
    (h : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1) :
    0 ≤ (scalarMixtureTotal slots).1 ∧
      0 ≤ (scalarMixtureTotal slots).2 ∧ (scalarMixtureTotal slots).2 ≤ 1 := by
  induction slots with
  | nil => exact ⟨le_rfl,le_rfl,by decide⟩
  | cons b rest ih =>
    have hb := h b (by simp)
    have ht := ih (fun c hc => h c (by simp [hc]))
    refine ⟨add_nonneg hb.1 ht.1,?_,?_⟩
    · change 0 ≤ productSlack b.2 (scalarMixtureTotal rest).2
      unfold productSlack
      nlinarith [mul_nonneg hb.2.1 (sub_nonneg.mpr ht.2.2)]
    · change productSlack b.2 (scalarMixtureTotal rest).2 ≤ 1
      unfold productSlack
      nlinarith [mul_nonneg (sub_nonneg.mpr hb.2.2) (sub_nonneg.mpr ht.2.2)]

def fixedApproxRenyiAllows (order : Numerics.Binary64) (b : Rat × Rat)
    (g : PrivacyGuarantee) : Bool :=
  let g := g.withPureZCDP
  g.forward.allowsRenyiAt order b.1 b.2 && g.reverse.allowsRenyiAt order b.1 b.2

def fixedApproxRenyiMap (order : Numerics.Binary64) (covers : T → Bool)
    (slots : List (Rat × Rat)) (d : T) : Option PrivacyGuarantee :=
  let b := scalarMixtureTotal slots
  let t := { renyiCapTable #[order] ⟨#[b.1],rfl⟩ with delta := b.2 }
  if covers d then some (.symmetric {renyi := some t.representation}) else none

/-- At a single public order, the shared moment-mixture theorem needs only
    one exponent coordinate. Each slot uses its declared mixture slack. -/
theorem fixedApproxRenyi_run (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (admit : (Rat × Rat) → Q → Bool) (slots : List (Rat × Rat))
    (alpha : Rat) (ha : 1 < alpha) (x y : X)
    (hcost : ∀ b q, admit b q = true →
      WithMixture b.2 (reply x q) (reply y q) (RenyiAt alpha b.1))
    (analyst : Analyst Q (Option A)) (n : Nat) (r : List (Rat × Rat))
    (hr : ∀ b ∈ r, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1)
    (history : History Q (Option A)) :
    WithMixture (scalarMixtureTotal r).2
      ((fixedSlotProtocol reply hreply admit slots).run x analyst n r history)
      ((fixedSlotProtocol reply hreply admit slots).run y analyst n r history)
      (RenyiAt alpha (scalarMixtureTotal r).1) := by
  have ha' : (1 : ℝ) < (alpha : ℝ) := by exact_mod_cast ha
  have h := budgetProtocol_run_mixture reply hreply (fixedSlotCharge admit) slots
    (fun a => a = (alpha : ℝ)) (fun a h => by subst a; exact ha')
    (fun r a => (a-1)*((scalarMixtureTotal r).1 : ℝ)) (fun r => (scalarMixtureTotal r).2)
    (fun r => ∀ b ∈ r, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1)
    (fun r h => by
      have ht := scalarMixtureTotal_valid r h
      refine ⟨?_,ht.2⟩
      intro a he
      subst a
      exact mul_nonneg (sub_nonneg.mpr ha'.le) (by exact_mod_cast ht.1))
    x y (by
      intro r q next hr h
      cases r with
      | nil => simp [fixedSlotCharge] at h
      | cons b rest =>
        by_cases hb : admit b q = true
        · have hn : rest = next := by simpa [fixedSlotCharge,hb] using h
          subst next
          refine ⟨fun a => (a-1)*(b.1 : ℝ),b.2,
            fun c hc => hr c (by simp [hc]),?_,?_,le_rfl⟩
          · exact WithMixture.imp _ _ _ _ _ (hcost b q hb)
              (fun pg qg hm a he => by subst a; exact hm)
          · intro a _
            change (a-1)*(b.1 : ℝ)+(a-1)*((scalarMixtureTotal rest).1 : ℝ) ≤
              (a-1)*((b.1+(scalarMixtureTotal rest).1 : Rat) : ℝ)
            rw [Rat.cast_add]
            ring_nf
            exact le_rfl
        · simp [fixedSlotCharge,hb] at h)
    analyst n r hr history
  exact WithMixture.imp _ _ _ _ _ h (fun pg qg hm => hm (alpha : ℝ) rfl)

section
variable [Domain D] [Metric K] [MetricSpace D K]

/-- A fixed-order RDP budget for each query, without pooling allocations. -/
noncomputable def makeRenyiAdaptiveComposition (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (order : Numerics.Binary64) (alpha : Rat)
    (ha : Model.toRat? order = some alpha) (ha1 : 1 < alpha)
    (slots : List (Rat × Rat)) (hs : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1) :
    InteractiveMeasurement D K (CompatibleQuery domain metric A) (Option A) :=
  let reply := fun (x : ValidInput domain) (q : CompatibleQuery domain metric A) => (q.val.eval x.val).law
  let hreply := measurementFilter_normalized (A := A) domain metric
  let admit := fun e (q : CompatibleQuery domain metric A) => fixedApproxRenyiAllows order e (q.val.map dIn)
  let p := fixedSlotProtocol reply hreply admit slots
  { inputDomain := domain
    inputMetric := metric
    inputCompatible := hc
    protocol := p
    map := fixedApproxRenyiMap order covers slots
    private' := by
      intro x y d g hxy hg
      by_cases hd : covers d = true
      · let total := scalarMixtureTotal slots
        let t := { renyiCapTable #[order] ⟨#[total.1],rfl⟩ with delta := total.2 }
        have he : PrivacyGuarantee.symmetric {renyi := some t.representation} = g := by
          simpa [fixedApproxRenyiMap,hd,t,total] using hg
        subst g
        have hcost (e : Rat × Rat) (q : CompatibleQuery domain metric A) (he : admit e q = true) :
            WithMixture e.2 (reply x q) (reply y q) (RenyiAt alpha e.1) ∧
            WithMixture e.2 (reply y q) (reply x q) (RenyiAt alpha e.1) := by
          have hclose : MetricSpace.close q.val.inputDomain q.val.inputMetric x.val y.val dIn := by
            rw [q.property.1,q.property.2]
            exact hcover d x.val y.val hd hxy
          have hp := q.val.private' x.val y.val dIn
            (q.property.1.symm ▸ x.property) (q.property.1.symm ▸ y.property) hclose
          let g := (q.val.map dIn).withPureZCDP
          have hg' := (q.val.map dIn).withPureZCDP_sound _ _ hp (hreply x q) (hreply y q)
          have hb : g.forward.allowsRenyiAt order e.1 e.2 = true ∧
              g.reverse.allowsRenyiAt order e.1 e.2 = true := by
            simpa [admit,fixedApproxRenyiAllows,g] using he
          constructor
          · exact (g.forward.allowsRenyiAt_sound order alpha e.1 e.2
              _ _ hg'.1 (hreply x q) (hreply y q) ha ha1 hb.1)
          · exact (g.reverse.allowsRenyiAt_sound order alpha e.1 e.2
              _ _ hg'.2 (hreply y q) (hreply x q) ha ha1 hb.2)
        have htable (u v : Law (History (CompatibleQuery domain metric A) (Option A)))
            (hu : u.IsProbability) (hv : v.IsProbability)
            (hm : WithMixture total.2 u v (RenyiAt alpha total.1)) :
            t.Holds u v := by
          apply WithMixture.imp _ _ _ _ _
            (WithMixture.withProbability _ _ _ _ hm hu hv)
          intro pg qg hgood
          have hcore := renyiCapTable_sound #[order] ⟨#[total.1],rfl⟩ pg qg
            hgood.1 hgood.2.1 (by
              intro i
              have hi : i.val = 0 := by
                have h : i.val < 1 := i.isLt
                omega
              simpa [hi,total] using (scalarMixtureTotal_valid slots hs).1) (by
              intro i a hai _
              have hi : i.val = 0 := by
                have h : i.val < 1 := i.isLt
                omega
              have hae : a = alpha := by
                have hh : Model.toRat? order = some a := by simpa [hi] using hai
                exact Option.some.inj (hh.symm.trans ha)
              subst a
              simpa [RenyiAt,hi] using hgood.2.2)
          simpa [RenyiTable.Holds,RenyiTable.representation,RenyiRepresentation.Holds,
            renyiCapTable,t,WithMixture] using hcore
        intro analyst n
        have hf := htable (p.view x analyst n) (p.view y analyst n)
          (p.view_probability x analyst n) (p.view_probability y analyst n) (by
            change WithMixture total.2 ((Law.dirac slots).bind fun s => p.run x analyst n s [])
              ((Law.dirac slots).bind fun s => p.run y analyst n s []) (RenyiAt alpha total.1)
            simp only [Law.dirac_bind]
            exact fixedApproxRenyi_run reply hreply admit slots alpha ha1 x y
              (fun e q h => (hcost e q h).1) analyst n slots hs [])
        have hr := htable (p.view y analyst n) (p.view x analyst n)
          (p.view_probability y analyst n) (p.view_probability x analyst n) (by
            change WithMixture total.2 ((Law.dirac slots).bind fun s => p.run y analyst n s [])
              ((Law.dirac slots).bind fun s => p.run x analyst n s []) (RenyiAt alpha total.1)
            simp only [Law.dirac_bind]
            exact fixedApproxRenyi_run reply hreply admit slots alpha ha1 y x
              (fun e q h => (hcost e q h).2) analyst n slots hs [])
        simpa [PrivacyGuarantee.symmetric,PrivacyGuarantee.Holds,DirectionalGuarantee.Holds,
          OptionalHolds,RenyiTable.Holds] using And.intro hf hr
      · simp [fixedApproxRenyiMap,hd] at hg }

end

/-- Decode the finite approximate-DP certificate without rounding. -/
def DirectionalGuarantee.approxDPCost (g : DirectionalGuarantee) : Option (Rat × Rat) := do
  let b ← g.approxDP
  let e ← Model.toRat? b.epsilon
  return (e,b.delta)

theorem DirectionalGuarantee.approxDPCost_sound (g : DirectionalGuarantee)
    (p q : Law A) (hg : g.Holds p q) (c : Rat × Rat)
    (hc : g.approxDPCost = some c) :
    (0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ 1) ∧ ApproxDPBound c.1 c.2 p q := by
  cases hb : g.approxDP with
  | none => simp [DirectionalGuarantee.approxDPCost,hb] at hc
  | some b =>
    cases he : Model.toRat? b.epsilon with
    | none => simp [DirectionalGuarantee.approxDPCost,hb,he] at hc
    | some e =>
      have hpair : (e,b.delta) = c := by
        simpa [DirectionalGuarantee.approxDPCost,hb,he] using hc
      subst c
      have h := hg.1 b hb
      have hreal := decode_epsilon _ _ he
      have hn : 0 ≤ e := by
        have hnonneg := h.2.1
        rw [hreal] at hnonneg
        exact_mod_cast hnonneg
      exact ⟨⟨hn,h.2.2.1,h.2.2.2.1⟩,h.2.2.2.2 (e : ℝ) hreal.le⟩

/-- Both directional certificates must cover the admitted query. -/
def PrivacyGuarantee.approxDPCost (g : PrivacyGuarantee) : Option (Rat × Rat) := do
  let f ← g.forward.approxDPCost
  let r ← g.reverse.approxDPCost
  return (max f.1 r.1,max f.2 r.2)

theorem PrivacyGuarantee.approxDPCost_sound (g : PrivacyGuarantee)
    (p q : Law A) (hg : g.Holds p q) (c : Rat × Rat)
    (hc : g.approxDPCost = some c) :
    (0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ 1) ∧
      ApproxDPBound c.1 c.2 p q ∧ ApproxDPBound c.1 c.2 q p := by
  cases hf : g.forward.approxDPCost with
  | none => simp [PrivacyGuarantee.approxDPCost,hf] at hc
  | some f =>
    cases hr : g.reverse.approxDPCost with
    | none => simp [PrivacyGuarantee.approxDPCost,hf,hr] at hc
    | some r =>
      have he : (max f.1 r.1,max f.2 r.2) = c := by
        simpa [PrivacyGuarantee.approxDPCost,hf,hr] using hc
      subst c
      have hF := g.forward.approxDPCost_sound p q hg.1 f hf
      have hR := g.reverse.approxDPCost_sound q p hg.2 r hr
      exact ⟨⟨hF.1.1.trans (le_max_left _ _),hF.1.2.1.trans (le_max_left _ _),
          max_le hF.1.2.2 hR.1.2.2⟩,
        ApproxDPBound.weaken _ _ _ _ _ _ hF.2 (le_max_left _ _) (le_max_left _ _),
        ApproxDPBound.weaken _ _ _ _ _ _ hR.2 (le_max_right _ _) (le_max_right _ _)⟩

/-- Convert exact accounting coordinates into the public certificate. -/
theorem ApproxDPBound.roundUp (e d : Rat) (p q : Law A)
    (he : 0 ≤ e) (hd : 0 ≤ d) (hd1 : d ≤ 1) (h : ApproxDPBound e d p q) :
    (⟨Numerics.roundUp e,d⟩ : ApproxDP).Holds p q := by
  refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),
    (show (0 : EReal) ≤ ((e : ℝ) : EReal) by exact_mod_cast he).trans
      (Numerics.roundUp_sound _),hd,hd1,?_⟩
  intro t ht event
  have ht' : (e : ℝ) ≤ t := by
    exact_mod_cast (Numerics.roundUp_sound e).trans ht
  exact (h event).trans (add_le_add
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ht')) le_rfl) le_rfl)

def approxDPBudgetMap (covers : T → Bool) (budget : Rat × Rat) (d : T) :
    Option PrivacyGuarantee :=
  if covers d then some (PrivacyGuarantee.symmetric
    {approxDP := some ⟨Numerics.roundUp budget.1,budget.2⟩}) else none

/-- Extract a symmetric approximate-zCDP certificate from the two
    directional certificates, including the existing pure-DP conversion. -/
def PrivacyGuarantee.approxZCDPCost (g : PrivacyGuarantee) : Option ZCDPRepresentation := do
  let g := g.withPureZCDP
  let f ← g.forward.zcdp
  let r ← g.reverse.zcdp
  return ⟨max f.rho r.rho,max f.delta r.delta⟩

theorem PrivacyGuarantee.approxZCDPCost_sound (g : PrivacyGuarantee)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (c : ZCDPRepresentation) (hc : g.approxZCDPCost = some c) :
    c.Holds p q ∧ c.Holds q p := by
  have h := g.withPureZCDP_sound p q hg hp hq
  cases hf : g.withPureZCDP.forward.zcdp with
  | none => simp [PrivacyGuarantee.approxZCDPCost,hf] at hc
  | some f =>
    cases hr : g.withPureZCDP.reverse.zcdp with
    | none => simp [PrivacyGuarantee.approxZCDPCost,hf,hr] at hc
    | some r =>
      have he : (⟨max f.rho r.rho,max f.delta r.delta⟩ : ZCDPRepresentation) = c := by
        simpa [PrivacyGuarantee.approxZCDPCost,hf,hr] using hc
      subst c
      have hF := h.1.2.2.2.1 f hf
      have hR := h.2.2.2.2.1 r hr
      have hd := max_le hF.2.2.1 hR.2.2.1
      exact ⟨ZCDPRepresentation.weaken _ _ p q hp hq hF (le_max_left _ _) (le_max_left _ _) hd,
        ZCDPRepresentation.weaken _ _ q p hq hp hR (le_max_right _ _) (le_max_right _ _) hd⟩

/-- Exact costs are the zero-slack restriction of the same extractor. -/
def PrivacyGuarantee.finiteZCDPCost (g : PrivacyGuarantee) : Option Rat := do
  let b ← g.approxZCDPCost
  if b.delta = 0 then some b.rho else none

theorem PrivacyGuarantee.finiteZCDPCost_sound (g : PrivacyGuarantee)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (e : Rat) (he : g.finiteZCDPCost = some e) :
    ZCDP.Holds e p q ∧ ZCDP.Holds e q p := by
  cases hb : g.approxZCDPCost with
  | none => simp [PrivacyGuarantee.finiteZCDPCost,hb] at he
  | some b =>
    by_cases hd : b.delta = 0
    · have hr : b.rho = e := by simpa [PrivacyGuarantee.finiteZCDPCost,hb,hd] using he
      obtain ⟨hf,hrev⟩ := g.approxZCDPCost_sound p q hg hp hq b hb
      exact ⟨by simpa [hd,hr] using hf.2.2.2,
        by simpa [hd,hr] using hrev.2.2.2⟩
    · simp [PrivacyGuarantee.finiteZCDPCost,hb,hd] at he

def ZCDPRepresentation.Valid (b : ZCDPRepresentation) : Prop :=
  0 ≤ b.rho ∧ 0 ≤ b.delta ∧ b.delta ≤ 1

/-- Shared scalar admission arithmetic for ordinary approximate DP and
    approximate zCDP. Unit slack is unsupported because the remaining
    slack would require division by zero. -/
def scalarBudgetCharge (r c : Rat × Rat) : Option (Rat × Rat) :=
  if 0 ≤ c.1 ∧ c.1 ≤ r.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ r.2 ∧ r.2 < 1 then
    some (r.1-c.1,(r.2-c.2)/(1-c.2))
  else none

theorem scalarBudgetCharge_sound (r c next : Rat × Rat)
    (h : scalarBudgetCharge r c = some next) :
    (0 ≤ next.1 ∧ 0 ≤ next.2 ∧ next.2 ≤ 1) ∧
      c.1+next.1 = r.1 ∧ productSlack c.2 next.2 = r.2 := by
  unfold scalarBudgetCharge at h
  split at h
  next hc =>
    have he := Option.some.inj h
    subst next
    have hp : 0 < 1-c.2 := by linarith [hc.2.2.2.1,hc.2.2.2.2]
    refine ⟨⟨sub_nonneg.mpr hc.2.1,
      div_nonneg (sub_nonneg.mpr hc.2.2.2.1) hp.le,?_⟩,?_,?_⟩
    · apply (div_le_iff₀ hp).mpr
      linarith [hc.2.2.2.2]
    · dsimp
      ring
    · dsimp [productSlack]
      field_simp [ne_of_gt hp]; ring
  next => contradiction

def approxZCDPCharge (r c : ZCDPRepresentation) : Option ZCDPRepresentation := do
  let b ← scalarBudgetCharge (r.rho,r.delta) (c.rho,c.delta)
  return ⟨b.1,b.2⟩

theorem approxZCDPCharge_sound (r c next : ZCDPRepresentation)
    (h : approxZCDPCharge r c = some next) :
    next.Valid ∧ c.rho+next.rho = r.rho ∧ productSlack c.delta next.delta = r.delta := by
  cases hb : scalarBudgetCharge (r.rho,r.delta) (c.rho,c.delta) with
  | none => simp [approxZCDPCharge,hb] at h
  | some b =>
    have he : (⟨b.1,b.2⟩ : ZCDPRepresentation) = next := by
      simpa [approxZCDPCharge,hb] using h
    subst next
    exact scalarBudgetCharge_sound _ _ _ hb

/-- Adaptive ordinary approximate DP uses the same exact scalar charge,
    but its transcript theorem is a hockey-stick bound. -/
theorem approxDPFilter_run (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (cost : Q → Option (Rat × Rat)) (budget : Rat × Rat) (x y : X)
    (hcost : ∀ q c, cost q = some c →
      (0 ≤ c.2 ∧ c.2 ≤ 1) ∧ ApproxDPBound c.1 c.2 (reply x q) (reply y q))
    (analyst : Analyst Q (Option A)) (n : Nat)
    (r : Rat × Rat) (hr : 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.2 ≤ 1)
    (history : History Q (Option A)) :
    ApproxDPBound r.1 r.2
      ((budgetProtocol reply hreply (fun r q => (cost q).bind (scalarBudgetCharge r)) budget).run
        x analyst n r history)
      ((budgetProtocol reply hreply (fun r q => (cost q).bind (scalarBudgetCharge r)) budget).run
        y analyst n r history) := by
  apply budgetProtocol_run_approxDP reply hreply
    (fun r q => (cost q).bind (scalarBudgetCharge r)) budget Prod.fst Prod.snd
    (fun r => 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.2 ≤ 1) (fun _ h => h) x y _ analyst n r hr history
  intro r q next _ h
  cases hc : cost q with
  | none => simp [hc] at h
  | some c =>
    have hs : scalarBudgetCharge r c = some next := by simpa [hc] using h
    have hn := scalarBudgetCharge_sound r c next hs
    have hb := hcost q c hc
    exact ⟨c.1,c.2,hn.1,hb.1.1,hb.1.2,hb.2,hn.2.1.le,hn.2.2.le⟩

/-- A fixed approximate-DP cap bounds every event of uncapped transcripts
    on which the corresponding filter would have admitted all queries.
    The cap must be fixed independently of the transcript. -/
theorem approxDPOdometer_accepted_bound (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (cost : Q → Option (Rat × Rat)) (budget : Rat × Rat) (x y : X)
    (hcost : ∀ q c, cost q = some c →
      (0 ≤ c.2 ∧ c.2 ≤ 1) ∧ ApproxDPBound c.1 c.2 (reply x q) (reply y q))
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 ≤ 1)
    (analyst : Analyst Q (Option A)) (n : Nat)
    (event : History Q (Option A) → Bool)
    (hevent : ∀ out, event out = true → ∃ r,
      replayBudget (fun r q => (cost q).bind (scalarBudgetCharge r)) budget out = some r) :
    ((odometerProtocol reply hreply).view x analyst n).mass event ≤
      ENNReal.ofReal (Real.exp (budget.1 : ℝ)) *
        ((odometerProtocol reply hreply).view y analyst n).mass event + slack budget.2 := by
  rw [odometer_mass_eq_filter reply hreply _ budget x analyst n event hevent,
    odometer_mass_eq_filter reply hreply _ budget y analyst n event hevent]
  have h := approxDPFilter_run reply hreply cost budget x y hcost analyst n budget hb []
  simpa only [Protocol.view,budgetProtocol,Law.dirac_bind] using h event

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

/-- The realized scalar-cost bound is a restricted-event guarantee, for
    a fixed public cap, rather than DP with random parameters. -/
theorem approxDPOdometer_cost_bound (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (cost : Q → Option (Rat × Rat)) (f : Q → Rat × Rat)
    (budget : Rat × Rat) (x y : X)
    (hcost : ∀ q c, cost q = some c →
      (0 ≤ c.2 ∧ c.2 ≤ 1) ∧ ApproxDPBound c.1 c.2 (reply x q) (reply y q))
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (analyst : Analyst Q (Option A)) (n : Nat)
    (event : History Q (Option A) → Bool)
    (hevent : ∀ out, event out = true →
      (∀ qa ∈ out, qa.2 ≠ none ∧ cost qa.1 = some (f qa.1) ∧
        0 ≤ (f qa.1).1 ∧ 0 ≤ (f qa.1).2 ∧ (f qa.1).2 ≤ 1) ∧
      (scalarMixtureTotal (out.map fun qa => f qa.1)).1 ≤ budget.1 ∧
      (scalarMixtureTotal (out.map fun qa => f qa.1)).2 ≤ budget.2) :
    ((odometerProtocol reply hreply).view x analyst n).mass event ≤
      ENNReal.ofReal (Real.exp (budget.1 : ℝ)) *
        ((odometerProtocol reply hreply).view y analyst n).mass event + slack budget.2 := by
  apply approxDPOdometer_accepted_bound reply hreply cost budget x y hcost
    ⟨hb.1,hb.2.1,hb.2.2.le⟩ analyst n event
  intro out he
  have h := hevent out he
  obtain ⟨r,hr,_⟩ := scalarReplay_of_fits cost f budget out h.1 hb h.2.1 h.2.2
  exact ⟨r,hr⟩

/-- A fixed cap on realized scalar costs gives a mixture-moment guarantee
    for the censored odometer law. Use scale a = a*(a-1) for zCDP or
    scale a = a-1 at a fixed Rényi order. This is a directional statement;
    the two directions may use different cost extractors. -/
theorem scalarMixtureOdometer_cost_bound (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (cost : Q → Option (Rat × Rat)) (f : Q → Rat × Rat)
    (budget : Rat × Rat) (x y : X)
    (orders : ℝ → Prop) (scale : ℝ → ℝ)
    (ha : ∀ a, orders a → 1 < a) (hs : ∀ a, orders a → 0 ≤ scale a)
    (hcost : ∀ q c, cost q = some c →
      MomentMixture orders (fun a => scale a*(c.1 : ℝ)) c.2 (reply x q) (reply y q))
    (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 < 1)
    (analyst : Analyst Q (Option A)) (n : Nat)
    (event : History Q (Option A) → Bool)
    (hevent : ∀ out, event out = true →
      (∀ qa ∈ out, qa.2 ≠ none ∧ cost qa.1 = some (f qa.1) ∧
        0 ≤ (f qa.1).1 ∧ 0 ≤ (f qa.1).2 ∧ (f qa.1).2 ≤ 1) ∧
      (scalarMixtureTotal (out.map fun qa => f qa.1)).1 ≤ budget.1 ∧
      (scalarMixtureTotal (out.map fun qa => f qa.1)).2 ≤ budget.2) :
    MomentMixture orders (fun a => scale a*(budget.1 : ℝ)) budget.2
      (((odometerProtocol reply hreply).view x analyst n).push
        (fun out => if event out then some out else none))
      (((odometerProtocol reply hreply).view y analyst n).push
        (fun out => if event out then some out else none)) := by
  let admit := fun r q => (cost q).bind (scalarBudgetCharge r)
  have he (out : History Q (Option A)) (ho : event out = true) :
      ∃ r, replayBudget admit budget out = some r := by
    have h := hevent out ho
    obtain ⟨r,hr,_⟩ := scalarReplay_of_fits cost f budget out h.1 hb h.2.1 h.2.2
    exact ⟨r,hr⟩
  rw [odometer_censored_eq_filter reply hreply admit budget x analyst n event he,
    odometer_censored_eq_filter reply hreply admit budget y analyst n event he]
  have h := budgetProtocol_run_mixture reply hreply admit budget orders ha
    (fun r a => scale a*(r.1 : ℝ)) Prod.snd
    (fun r => 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.2 ≤ 1)
    (fun r hr => ⟨fun a ha => mul_nonneg (hs a ha) (by exact_mod_cast hr.1),hr.2⟩)
    x y (by
      intro r q next _ hc
      cases hq : cost q with
      | none => simp [admit,hq] at hc
      | some c =>
        have hcharge : scalarBudgetCharge r c = some next := by
          simpa [admit,hq] using hc
        have hn := scalarBudgetCharge_sound r c next hcharge
        refine ⟨fun a => scale a*(c.1 : ℝ),c.2,hn.1,hcost q c hq,?_,hn.2.2.le⟩
        intro a _
        have heq : (c.1 : ℝ)+(next.1 : ℝ) = (r.1 : ℝ) := by
          exact_mod_cast hn.2.1
        rw [← mul_add,heq])
    analyst n budget ⟨hb.1,hb.2.1,hb.2.2.le⟩ []
  have hv : MomentMixture orders (fun a => scale a*(budget.1 : ℝ)) budget.2
      ((budgetProtocol reply hreply admit budget).view x analyst n)
      ((budgetProtocol reply hreply admit budget).view y analyst n) := by
    simpa only [Protocol.view,budgetProtocol,Law.dirac_bind] using h
  apply WithMixture.push _ _ _ _ _ _ hv
    ((budgetProtocol reply hreply admit budget).view_probability x analyst n)
    ((budgetProtocol reply hreply admit budget).view_probability y analyst n)
  intro pg qg hp hq hcore a ha'
  exact (renyiMoment_push pg qg hp hq _ a (ha a ha')).trans (hcore a ha')

/-- The public remaining-budget transition suffices for both directions.
    All costs are extracted from certified query maps. -/
theorem approxZCDPFilter_run (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (cost : Q → Option ZCDPRepresentation) (budget : ZCDPRepresentation)
    (x y : X)
    (hcost : ∀ q c, cost q = some c → c.Holds (reply x q) (reply y q))
    (analyst : Analyst Q (Option A)) (n : Nat)
    (r : ZCDPRepresentation) (hr : r.Valid) (history : History Q (Option A)) :
    r.Holds
      ((budgetProtocol reply hreply (fun r q => (cost q).bind (approxZCDPCharge r)) budget).run
        x analyst n r history)
      ((budgetProtocol reply hreply (fun r q => (cost q).bind (approxZCDPCharge r)) budget).run
        y analyst n r history) := by
  apply budgetProtocol_run_approxZCDP reply hreply
    (fun r q => (cost q).bind (approxZCDPCharge r)) budget id ZCDPRepresentation.Valid
    (fun _ h => h) x y _ analyst n r hr history
  intro r q next _ h
  cases hc : cost q with
  | none => simp [hc] at h
  | some c =>
    have hs : approxZCDPCharge r c = some next := by simpa [hc] using h
    have hn := approxZCDPCharge_sound r c next hs
    exact ⟨c,hn.1,hcost q c hc,hn.2.1.le,hn.2.2.le⟩

/-- The zCDP slot total uses the same scalar mixture arithmetic as RDP. -/
def composeZCDPSlots (slots : List ZCDPRepresentation) : ZCDPRepresentation :=
  let b := scalarMixtureTotal (slots.map fun z => (z.rho,z.delta))
  ⟨b.1,b.2⟩

theorem composeZCDPSlots_valid (slots : List ZCDPRepresentation)
    (h : ∀ b ∈ slots, b.Valid) : (composeZCDPSlots slots).Valid := by
  apply scalarMixtureTotal_valid
  intro b hb
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
  exact h z hz

def scalarSlotAllows (b : Rat × Rat) (cost : Option (Rat × Rat)) : Bool :=
  match cost with
  | none => false
  | some c => decide (c.1 ≤ b.1 ∧ c.2 ≤ b.2)

def approxZCDPSlotAllows (b : ZCDPRepresentation) (cost : Option ZCDPRepresentation) : Bool :=
  scalarSlotAllows (b.rho,b.delta) (cost.map fun c => (c.rho,c.delta))

/-- Fixed approximate-DP allocations discard unused capacity. -/
theorem fixedApproxDP_run (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (cost : Q → Option (Rat × Rat)) (slots : List (Rat × Rat))
    (x y : X) (hcost : ∀ q c, cost q = some c →
      ApproxDPBound c.1 c.2 (reply x q) (reply y q))
    (analyst : Analyst Q (Option A)) (n : Nat)
    (r : List (Rat × Rat)) (hr : ∀ b ∈ r, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1)
    (history : History Q (Option A)) :
    ApproxDPBound (scalarMixtureTotal r).1 (scalarMixtureTotal r).2
      ((fixedSlotProtocol reply hreply (fun b q => scalarSlotAllows b (cost q)) slots).run
        x analyst n r history)
      ((fixedSlotProtocol reply hreply (fun b q => scalarSlotAllows b (cost q)) slots).run
        y analyst n r history) := by
  apply budgetProtocol_run_approxDP reply hreply
    (fixedSlotCharge (fun b q => scalarSlotAllows b (cost q))) slots
    (fun r => (scalarMixtureTotal r).1) (fun r => (scalarMixtureTotal r).2)
    (fun r => ∀ b ∈ r, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1)
    scalarMixtureTotal_valid x y _ analyst n r hr history
  intro r q next hr h
  cases r with
  | nil => simp [fixedSlotCharge] at h
  | cons b rest =>
    cases hc : cost q with
    | none => simp [fixedSlotCharge,scalarSlotAllows,hc] at h
    | some c =>
      by_cases ha : c.1 ≤ b.1 ∧ c.2 ≤ b.2
      · have hn : rest = next := by
          simpa [fixedSlotCharge,scalarSlotAllows,hc,ha] using h
        subst next
        have hb := hr b (by simp)
        exact ⟨b.1,b.2,fun c hc => hr c (by simp [hc]),hb.2.1,hb.2.2,
          ApproxDPBound.weaken _ _ _ _ _ _ (hcost q c hc) ha.1 ha.2,le_rfl,le_rfl⟩
      · simp [fixedSlotCharge,scalarSlotAllows,hc,ha] at h

def fixedApproxDPMap (covers : T → Bool) (slots : List (Rat × Rat)) (d : T) :
    Option PrivacyGuarantee :=
  approxDPBudgetMap covers (scalarMixtureTotal slots) d

/-- The same remaining-budget theorem handles fixed slots. Unlike the
    filter, unused allocation is discarded rather than transferred. -/
theorem fixedApproxZCDP_run (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (cost : Q → Option ZCDPRepresentation) (slots : List ZCDPRepresentation)
    (x y : X) (hcost : ∀ q c, cost q = some c → c.Holds (reply x q) (reply y q))
    (analyst : Analyst Q (Option A)) (n : Nat)
    (r : List ZCDPRepresentation) (hr : ∀ b ∈ r, b.Valid)
    (history : History Q (Option A)) :
    (composeZCDPSlots r).Holds
      ((fixedSlotProtocol reply hreply (fun b q => approxZCDPSlotAllows b (cost q)) slots).run
        x analyst n r history)
      ((fixedSlotProtocol reply hreply (fun b q => approxZCDPSlotAllows b (cost q)) slots).run
        y analyst n r history) := by
  apply budgetProtocol_run_approxZCDP reply hreply
    (fixedSlotCharge (fun b q => approxZCDPSlotAllows b (cost q))) slots
    composeZCDPSlots (fun r => ∀ b ∈ r, b.Valid) composeZCDPSlots_valid
    x y _ analyst n r hr history
  intro r q next hr h
  cases r with
  | nil => simp [fixedSlotCharge] at h
  | cons b rest =>
    cases hc : cost q with
    | none => simp [fixedSlotCharge,approxZCDPSlotAllows,scalarSlotAllows,hc] at h
    | some c =>
      by_cases ha : c.rho ≤ b.rho ∧ c.delta ≤ b.delta
      · have hn : rest = next := by simpa [fixedSlotCharge,approxZCDPSlotAllows,scalarSlotAllows,hc,ha] using h
        subst next
        have hb := hr b (by simp)
        refine ⟨b,fun c hc => hr c (by simp [hc]),?_,le_rfl,le_rfl⟩
        exact ZCDPRepresentation.weaken _ _ _ _ (hreply x q) (hreply y q)
          (hcost q c hc) ha.1 ha.2 hb.2.2
      · simp [fixedSlotCharge,approxZCDPSlotAllows,scalarSlotAllows,hc,ha] at h

def fixedApproxZCDPMap (covers : T → Bool) (slots : List ZCDPRepresentation) (d : T) :
    Option PrivacyGuarantee :=
  if covers d then some (PrivacyGuarantee.symmetric {zcdp := some (composeZCDPSlots slots)})
  else none

/-- Connect the realized scalar report to the exact cost extractor used by
    both the odometer and its filter. The premise is per-query certification,
    not an assumed fixed bound on the adaptively selected sequence. -/
theorem odometer_view_zCDP_cost (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (guarantee : Q → PrivacyGuarantee) (cost : Q → Rat) (x y : X)
    (hg : ∀ q, (guarantee q).Holds (reply x q) (reply y q))
    (hc : ∀ q, (guarantee q).finiteZCDPCost = some (cost q))
    (alpha : ℝ) (ha : 1 < alpha) (analyst : Analyst Q (Option A)) (n : Nat) :
    (∑' out, ENNReal.ofReal (Real.exp (-(alpha*(alpha-1))*(transcriptCost cost out : ℝ))) *
      ((odometerProtocol reply hreply).view x analyst n out^alpha *
       (odometerProtocol reply hreply).view y analyst n out^(1-alpha))) ≤ 1 := by
  apply odometer_view_weighted_moment reply hreply cost x y alpha (alpha*(alpha-1)) ha
    _ analyst n
  intro q
  have h := ((guarantee q).finiteZCDPCost_sound _ _ (hg q)
    (hreply x q) (hreply y q) (cost q) (hc q)).1
  convert h.2.2 alpha ha using 1; ring

section
variable [Domain D] [Metric K] [MetricSpace D K]

private theorem approxZCDPQueryCost_sound (domain : D) (metric : K)
    (d : Metric.Distance K) (x y : ValidInput domain)
    (hxy : MetricSpace.close domain metric x.val y.val d)
    (q : CompatibleQuery domain metric A) (c : ZCDPRepresentation)
    (hc : (q.val.map d).approxZCDPCost = some c) :
    c.Holds (q.val.eval x.val).law (q.val.eval y.val).law ∧
    c.Holds (q.val.eval y.val).law (q.val.eval x.val).law := by
  have hclose : MetricSpace.close q.val.inputDomain q.val.inputMetric x.val y.val d := by
    rw [q.property.1,q.property.2]
    exact hxy
  exact (q.val.map d).approxZCDPCost_sound _ _
    (q.val.private' x.val y.val d (q.property.1.symm ▸ x.property)
      (q.property.1.symm ▸ y.property) hclose)
    (measurementFilter_normalized domain metric x q)
    (measurementFilter_normalized domain metric y q) c hc

/-- Fixed zCDP allocations, including exact budgets as the zero-slack case. -/
noncomputable def makeZCDPAdaptiveComposition (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (slots : List ZCDPRepresentation) (hs : ∀ b ∈ slots, b.Valid) :
    InteractiveMeasurement D K (CompatibleQuery domain metric A) (Option A) where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := hc
  protocol := fixedSlotProtocol (fun x q => (q.val.eval x.val).law)
    (measurementFilter_normalized domain metric)
    (fun b q => approxZCDPSlotAllows b (q.val.map dIn).approxZCDPCost) slots
  map := fixedApproxZCDPMap covers slots
  private' x y d g hxy hg := by
    by_cases hd : covers d = true
    · have he : PrivacyGuarantee.symmetric {zcdp := some (composeZCDPSlots slots)} = g := by
        simpa [fixedApproxZCDPMap,hd] using hg
      subst g
      have hcost := approxZCDPQueryCost_sound (A := A) domain metric dIn x y
        (hcover d x.val y.val hd hxy)
      intro analyst n
      have hf := fixedApproxZCDP_run _ (measurementFilter_normalized domain metric)
        (fun q => (q.val.map dIn).approxZCDPCost) slots x y
        (fun q c h => (hcost q c h).1) analyst n slots hs []
      have hr := fixedApproxZCDP_run _ (measurementFilter_normalized domain metric)
        (fun q => (q.val.map dIn).approxZCDPCost) slots y x
        (fun q c h => (hcost q c h).2) analyst n slots hs []
      simpa [Protocol.view,fixedSlotProtocol,budgetProtocol,Law.dirac_bind,
        PrivacyGuarantee.Holds,PrivacyGuarantee.symmetric,DirectionalGuarantee.Holds,
        OptionalHolds] using And.intro hf hr
    · simp [fixedApproxZCDPMap,hd] at hg

private theorem approxDPQueryCost_sound (domain : D) (metric : K)
    (d : Metric.Distance K) (x y : ValidInput domain)
    (hxy : MetricSpace.close domain metric x.val y.val d)
    (q : CompatibleQuery domain metric A) (c : Rat × Rat)
    (hc : (q.val.map d).approxDPCost = some c) :
    (0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ 1) ∧
    ApproxDPBound c.1 c.2 (q.val.eval x.val).law (q.val.eval y.val).law ∧
    ApproxDPBound c.1 c.2 (q.val.eval y.val).law (q.val.eval x.val).law := by
  have hclose : MetricSpace.close q.val.inputDomain q.val.inputMetric x.val y.val d := by
    rw [q.property.1,q.property.2]
    exact hxy
  exact (q.val.map d).approxDPCost_sound _ _
    (q.val.private' x.val y.val d (q.property.1.symm ▸ x.property)
      (q.property.1.symm ▸ y.property) hclose) c hc

/-- Fixed approximate-DP allocations, with a public bound on the transcript. -/
noncomputable def makeApproxDPAdaptiveComposition (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (slots : List (Rat × Rat)) (hs : ∀ b ∈ slots, 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1) :
    InteractiveMeasurement D K (CompatibleQuery domain metric A) (Option A) where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := hc
  protocol := fixedSlotProtocol (fun x q => (q.val.eval x.val).law)
    (measurementFilter_normalized domain metric)
    (fun b q => scalarSlotAllows b (q.val.map dIn).approxDPCost) slots
  map := fixedApproxDPMap covers slots
  private' x y d g hxy hg := by
    by_cases hd : covers d = true
    · have he : PrivacyGuarantee.symmetric
          {approxDP := some ⟨Numerics.roundUp (scalarMixtureTotal slots).1,
            (scalarMixtureTotal slots).2⟩} = g := by
        simpa [fixedApproxDPMap,approxDPBudgetMap,hd] using hg
      subst g
      have hcost := approxDPQueryCost_sound (A := A) domain metric dIn x y
        (hcover d x.val y.val hd hxy)
      intro analyst n
      have hf := fixedApproxDP_run _ (measurementFilter_normalized domain metric)
        (fun q => (q.val.map dIn).approxDPCost) slots x y
        (fun q c h => (hcost q c h).2.1) analyst n slots hs []
      have hr := fixedApproxDP_run _ (measurementFilter_normalized domain metric)
        (fun q => (q.val.map dIn).approxDPCost) slots y x
        (fun q c h => (hcost q c h).2.2) analyst n slots hs []
      have hb := scalarMixtureTotal_valid slots hs
      have hF := ApproxDPBound.roundUp _ _ _ _ hb.1 hb.2.1 hb.2.2 hf
      have hR := ApproxDPBound.roundUp _ _ _ _ hb.1 hb.2.1 hb.2.2 hr
      simpa [Protocol.view,fixedSlotProtocol,budgetProtocol,Law.dirac_bind,PrivacyGuarantee.Holds,
        PrivacyGuarantee.symmetric,DirectionalGuarantee.Holds,OptionalHolds] using And.intro hF hR
    · simp [fixedApproxDPMap,approxDPBudgetMap,hd] at hg

/-- Fully adaptive approximate-DP filter with a public total budget. -/
noncomputable def makeApproxDPPrivacyFilter (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (budget : Rat × Rat) (hb : 0 ≤ budget.1 ∧ 0 ≤ budget.2 ∧ budget.2 ≤ 1) :
    InteractiveMeasurement D K (CompatibleQuery domain metric A) (Option A) where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := hc
  protocol := budgetProtocol (fun x q => (q.val.eval x.val).law)
    (measurementFilter_normalized domain metric)
    (fun r q => (q.val.map dIn).approxDPCost.bind (scalarBudgetCharge r)) budget
  map := approxDPBudgetMap covers budget
  private' x y d g hxy hg := by
    by_cases hd : covers d = true
    · have he : PrivacyGuarantee.symmetric
          {approxDP := some ⟨Numerics.roundUp budget.1,budget.2⟩} = g := by
        simpa [approxDPBudgetMap,hd] using hg
      subst g
      have hcost := approxDPQueryCost_sound (A := A) domain metric dIn x y
        (hcover d x.val y.val hd hxy)
      intro analyst n
      have hf := approxDPFilter_run _ (measurementFilter_normalized domain metric)
        (fun q => (q.val.map dIn).approxDPCost) budget x y
        (fun q c h => ⟨(hcost q c h).1.2,(hcost q c h).2.1⟩) analyst n budget hb []
      have hr := approxDPFilter_run _ (measurementFilter_normalized domain metric)
        (fun q => (q.val.map dIn).approxDPCost) budget y x
        (fun q c h => ⟨(hcost q c h).1.2,(hcost q c h).2.2⟩) analyst n budget hb []
      have hF := ApproxDPBound.roundUp _ _ _ _ hb.1 hb.2.1 hb.2.2 hf
      have hR := ApproxDPBound.roundUp _ _ _ _ hb.1 hb.2.1 hb.2.2 hr
      simpa [Protocol.view,budgetProtocol,Law.dirac_bind,PrivacyGuarantee.Holds,
        PrivacyGuarantee.symmetric,DirectionalGuarantee.Holds,OptionalHolds] using And.intro hF hR
    · simp [approxDPBudgetMap,hd] at hg

/-- Fully adaptive zCDP filter with a public total mixture budget. -/
noncomputable def makeZCDPPrivacyFilter (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (budget : ZCDPRepresentation) (hb : budget.Valid) :
    InteractiveMeasurement D K (CompatibleQuery domain metric A) (Option A) where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := hc
  protocol := budgetProtocol (fun x q => (q.val.eval x.val).law)
    (measurementFilter_normalized domain metric)
    (fun r q => (q.val.map dIn).approxZCDPCost.bind (approxZCDPCharge r)) budget
  map := fun d => if covers d then some (PrivacyGuarantee.symmetric {zcdp := some budget}) else none
  private' x y d g hxy hg := by
    by_cases hd : covers d = true
    · have he : PrivacyGuarantee.symmetric {zcdp := some budget} = g := by simpa [hd] using hg
      subst g
      have hcost := approxZCDPQueryCost_sound (A := A) domain metric dIn x y
        (hcover d x.val y.val hd hxy)
      intro analyst n
      have hf := approxZCDPFilter_run _ (measurementFilter_normalized domain metric)
        (fun q => (q.val.map dIn).approxZCDPCost) budget x y
        (fun q c h => (hcost q c h).1) analyst n budget hb []
      have hr := approxZCDPFilter_run _ (measurementFilter_normalized domain metric)
        (fun q => (q.val.map dIn).approxZCDPCost) budget y x
        (fun q c h => (hcost q c h).2) analyst n budget hb []
      simpa [Protocol.view,budgetProtocol,Law.dirac_bind,PrivacyGuarantee.Holds,
        PrivacyGuarantee.symmetric,DirectionalGuarantee.Holds,OptionalHolds] using And.intro hf hr
    · simp [hd] at hg

end

/-- A missing or negative certificate cannot contribute a finite total.
    Rational accumulation avoids repeated floating-point rounding. -/
def sumFiniteCosts (cost : T → Option Rat) : List T → Option Rat
  | [] => some 0
  | x::xs => do
    let e ← cost x
    if 0 ≤ e then
      let rest ← sumFiniteCosts cost xs
      some (e+rest)
    else none

theorem sumFiniteCosts_eq (cost : T → Option Rat) (xs : List T) (f : T → Rat)
    (h : ∀ x ∈ xs, cost x = some (f x) ∧ 0 ≤ f x) :
    sumFiniteCosts cost xs = some (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp [sumFiniteCosts,hx.1,hx.2,ht]

/-- Evaluate each curve once per batch, not through a nested chain of
    callbacks. Round each finite sum upward once; unavailable coordinates
    cannot certify a finite bound. -/
def sumExactRenyi (cs : List Curve) : Curve := fun orders => do
  let vs ← cs.mapM (· orders)
  return Vector.ofFn fun i =>
    match sumFiniteCosts (fun v => Model.toRat? v[i.val]) vs with
    | some e => Numerics.roundUp e
    | none => Model.posInf FloatFormat.binary64

theorem sumExactRenyi_coordinate (cs : List Curve) (orders : Array Numerics.Binary64)
    (vs : List (Vector Numerics.Binary64 orders.size))
    (hv : cs.mapM (· orders) = some vs) (i : Fin orders.size)
    (f : Vector Numerics.Binary64 orders.size → Rat)
    (hf : ∀ v ∈ vs, Model.toRat? v[i.val] = some (f v) ∧ 0 ≤ f v)
    (ys : Vector Numerics.Binary64 orders.size) (hy : sumExactRenyi cs orders = some ys) :
    ((((vs.map f).sum : Rat) : ℝ) : EReal) ≤ Model.toEReal ys[i.val] := by
  have hs := sumFiniteCosts_eq (fun v : Vector Numerics.Binary64 orders.size =>
    Model.toRat? v[i.val]) vs f hf
  have he : Vector.ofFn (fun j : Fin orders.size =>
      match sumFiniteCosts (fun v => Model.toRat? v[j.val]) vs with
      | some e => Numerics.roundUp e
      | none => Model.posInf FloatFormat.binary64) = ys := by
    simpa [sumExactRenyi,hv] using hy
  rw [← he,Vector.getElem_ofFn,hs]
  exact Numerics.roundUp_sound _

/-- Accumulate the same public costs as the filter, rejecting missing or
    invalid certificates. Round only when exporting the result. -/
def checkedScalarCost (cost : T → Option (Rat × Rat)) (g : T) : Option (Rat × Rat) := do
  let c ← cost g
  if 0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ 1 then some c else none

def sumScalarCosts (cost : T → Option (Rat × Rat)) (gs : List T) : Option (Rat × Rat) :=
  (gs.mapM (checkedScalarCost cost)).map scalarMixtureTotal

theorem sumScalarCosts_eq (cost : T → Option (Rat × Rat)) (gs : List T) (f : T → Rat × Rat)
    (h : ∀ g ∈ gs, cost g = some (f g) ∧
      0 ≤ (f g).1 ∧ 0 ≤ (f g).2 ∧ (f g).2 ≤ 1) :
    sumScalarCosts cost gs = some (scalarMixtureTotal (gs.map f)) := by
  have hm : gs.mapM (checkedScalarCost cost) = some (gs.map f) := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      have hg := h g (by simp)
      have ht := ih (fun x hx => h x (by simp [hx]))
      rw [List.mapM_cons]
      simp [checkedScalarCost,hg.1,hg.2,ht]
  simp [sumScalarCosts,hm]

def sumApproxDPCosts := sumScalarCosts PrivacyGuarantee.approxDPCost

theorem sumApproxDPCosts_eq (gs : List PrivacyGuarantee) (f : PrivacyGuarantee → Rat × Rat)
    (h : ∀ g ∈ gs, g.approxDPCost = some (f g) ∧
      0 ≤ (f g).1 ∧ 0 ≤ (f g).2 ∧ (f g).2 ≤ 1) :
    sumApproxDPCosts gs = some (scalarMixtureTotal (gs.map f)) :=
  sumScalarCosts_eq _ gs f h

def PrivacyGuarantee.approxZCDPScalarCost (g : PrivacyGuarantee) : Option (Rat × Rat) :=
  g.approxZCDPCost.map fun c => (c.rho,c.delta)

private theorem scalarMixtureTotal_exact (gs : List T) (f : T → Rat) :
    scalarMixtureTotal (gs.map fun g => (f g,0)) = ((gs.map f).sum,0) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp [scalarMixtureTotal,ih,productSlack]

def exactScalarCost (c : Option (Rat × Rat)) : Option Rat := do
  let b ← c
  if b.2 = 0 then some b.1 else none

/-- Exact scalar accumulation is independent of chronological orientation. -/
theorem scalarMixtureTotal_reverse (xs : List (Rat × Rat)) :
    scalarMixtureTotal xs.reverse = scalarMixtureTotal xs := by
  have appendOne (xs : List (Rat × Rat)) (c : Rat × Rat) :
      scalarMixtureTotal (xs ++ [c]) =
        (c.1+(scalarMixtureTotal xs).1,productSlack c.2 (scalarMixtureTotal xs).2) := by
    induction xs with
    | nil =>
      simp [scalarMixtureTotal,productSlack]
    | cons b xs ih =>
      simp only [List.cons_append,scalarMixtureTotal,ih]
      apply Prod.ext
      · dsimp
        ring
      · dsimp [productSlack]
        ring
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    rw [List.reverse_cons,appendOne,ih]
    rfl

/-- The runtime reports accepted maps chronologically, while the protocol
    history is newest first. Both yield the same exact scalar total. -/
theorem sumScalarCosts_history (cost : T → Option (Rat × Rat)) (guarantee : Q → T)
    (f : Q → Rat × Rat) (history : History Q (Option A))
    (h : ∀ qa ∈ history, cost (guarantee qa.1) = some (f qa.1) ∧
      0 ≤ (f qa.1).1 ∧ 0 ≤ (f qa.1).2 ∧ (f qa.1).2 ≤ 1) :
    sumScalarCosts cost (history.reverse.map fun qa => guarantee qa.1) =
      some (scalarMixtureTotal (history.map fun qa => f qa.1)) := by
  let get := fun g : T => (cost g).getD (0,0)
  have hg (qa : Q × Option A) (ha : qa ∈ history) :
      get (guarantee qa.1) = f qa.1 := by
    simp [get,(h qa ha).1]
  have hs := sumScalarCosts_eq cost (history.reverse.map fun qa => guarantee qa.1) get (by
    intro g hg'
    obtain ⟨qa,ha,rfl⟩ := List.mem_map.mp hg'
    have ha' := List.mem_reverse.mp ha
    rw [hg qa ha']
    exact h qa ha')
  rw [hs]
  congr 1
  rw [List.map_map,List.map_reverse,scalarMixtureTotal_reverse]
  congr 1
  apply List.map_congr_left
  exact hg

theorem sumApproxDPCosts_history (guarantee : Q → PrivacyGuarantee)
    (f : Q → Rat × Rat) (history : History Q (Option A))
    (h : ∀ qa ∈ history, (guarantee qa.1).approxDPCost = some (f qa.1) ∧
      0 ≤ (f qa.1).1 ∧ 0 ≤ (f qa.1).2 ∧ (f qa.1).2 ≤ 1) :
    sumApproxDPCosts (history.reverse.map fun qa => guarantee qa.1) =
      some (scalarMixtureTotal (history.map fun qa => f qa.1)) :=
  sumScalarCosts_history _ guarantee f history h

/-- Accumulate directional Rényi representations without intersecting
    approximate curves that may describe different good laws. The existing
    batch curve sum rounds each coordinate once. -/
def sumMixtureRenyi (bs : List RenyiRepresentation) : Option RenyiRepresentation := do
  let total ← sumScalarCosts (fun b => some (0,b.delta)) bs
  return ⟨sumExactRenyi (bs.map (·.curve)),total.2,none⟩

theorem sumMixtureRenyi_eq (bs : List RenyiRepresentation)
    (h : ∀ b ∈ bs, 0 ≤ b.delta ∧ b.delta ≤ 1) :
    sumMixtureRenyi bs = some
      ⟨sumExactRenyi (bs.map (·.curve)),
        (scalarMixtureTotal (bs.map fun b => (0,b.delta))).2,none⟩ := by
  have hs := sumScalarCosts_eq (fun b : RenyiRepresentation => some (0,b.delta))
    bs (fun b => (0,b.delta)) (fun b hb => ⟨rfl,le_rfl,(h b hb).1,(h b hb).2⟩)
  simp [sumMixtureRenyi,hs]

/-- Realized costs of an adaptive transcript. In contrast to
    PrivacyGuarantee, these fields do not describe a pair of fixed laws. -/
structure RealizedPrivacyLoss where
  approxDP : Option (Rat × Rat)
  approxZCDP : Option (Rat × Rat)
  forward : Option RenyiRepresentation
  reverse : Option RenyiRepresentation

def RealizedPrivacyLoss.pureDP (g : RealizedPrivacyLoss) : Option Rat :=
  exactScalarCost g.approxDP

def RealizedPrivacyLoss.zCDP (g : RealizedPrivacyLoss) : Option Rat :=
  exactScalarCost g.approxZCDP

def realizedCosts (gs : List PrivacyGuarantee) : RealizedPrivacyLoss :=
  let renyi (direction : PrivacyGuarantee → DirectionalGuarantee) : Option RenyiRepresentation := do
    let bs ← gs.mapM fun g => (direction g.withPureZCDP).compositionRenyi
    sumMixtureRenyi bs
  ⟨sumApproxDPCosts gs,
    sumScalarCosts PrivacyGuarantee.approxZCDPScalarCost gs,
    renyi (·.forward),renyi (·.reverse)⟩

/-- Evaluate the public admitted-map ledger in chronological order.
    Missing or failed maps are not silently omitted. -/
def reportBudgetLedger (ledger : List I) (eval : I → Except E PrivacyGuarantee) :
    Except E RealizedPrivacyLoss :=
  (ledger.reverse.mapM eval).map realizedCosts

theorem realizedCosts_approxZCDP (gs : List PrivacyGuarantee) (f : PrivacyGuarantee → Rat × Rat)
    (h : ∀ g ∈ gs, g.approxZCDPScalarCost = some (f g) ∧
      0 ≤ (f g).1 ∧ 0 ≤ (f g).2 ∧ (f g).2 ≤ 1) :
    (realizedCosts gs).approxZCDP = some (scalarMixtureTotal (gs.map f)) :=
  sumScalarCosts_eq _ gs f h

private theorem PrivacyGuarantee.approxZCDPScalarCost_of_finiteZCDPCost
    (g : PrivacyGuarantee) (e : Rat) (h : g.finiteZCDPCost = some e) :
    g.approxZCDPScalarCost = some (e,0) := by
  cases hb : g.approxZCDPCost with
  | none => simp [PrivacyGuarantee.finiteZCDPCost,hb] at h
  | some b =>
    by_cases hd : b.delta = 0
    · have he : b.rho = e := by simpa [PrivacyGuarantee.finiteZCDPCost,hb,hd] using h
      simp [PrivacyGuarantee.approxZCDPScalarCost,hb,he,hd]
    · simp [PrivacyGuarantee.finiteZCDPCost,hb,hd] at h

theorem realizedCosts_zCDP (gs : List PrivacyGuarantee) (f : PrivacyGuarantee → Rat)
    (h : ∀ g ∈ gs, g.finiteZCDPCost = some (f g) ∧ 0 ≤ f g) :
    (realizedCosts gs).zCDP = some (gs.map f).sum := by
  have ha := realizedCosts_approxZCDP gs (fun g => (f g,0)) (by
    intro g hg
    exact ⟨g.approxZCDPScalarCost_of_finiteZCDPCost _ (h g hg).1,(h g hg).2,
      le_rfl,by change (0 : Rat) ≤ 1; decide⟩)
  simp [RealizedPrivacyLoss.zCDP,exactScalarCost,ha,scalarMixtureTotal_exact]

theorem realizedCosts_approxDP (gs : List PrivacyGuarantee) (f : PrivacyGuarantee → Rat × Rat)
    (h : ∀ g ∈ gs, g.approxDPCost = some (f g) ∧
      0 ≤ (f g).1 ∧ 0 ≤ (f g).2 ∧ (f g).2 ≤ 1) :
    (realizedCosts gs).approxDP = some (scalarMixtureTotal (gs.map f)) :=
  sumApproxDPCosts_eq gs f h

private theorem DirectionalGuarantee.approxDPCost_of_pureBound (g : DirectionalGuarantee)
    (e : Rat) (h : g.pureBound = some e) : g.approxDPCost = some (e,0) := by
  cases hb : g.approxDP with
  | none => simp [DirectionalGuarantee.pureBound,hb] at h
  | some b =>
    by_cases hd : b.delta = 0
    · have he : Model.toRat? b.epsilon = some e := by
        simpa [DirectionalGuarantee.pureBound,hb,hd] using h
      simp [DirectionalGuarantee.approxDPCost,hb,he,hd]
    · simp [DirectionalGuarantee.pureBound,hb,hd] at h

private theorem PrivacyGuarantee.approxDPCost_of_finitePureCost (g : PrivacyGuarantee)
    (e : Rat) (h : g.finitePureCost = some e) : g.approxDPCost = some (e,0) := by
  cases hf : g.forward.pureBound with
  | none => simp [PrivacyGuarantee.finitePureCost,hf] at h
  | some f =>
    cases hr : g.reverse.pureBound with
    | none => simp [PrivacyGuarantee.finitePureCost,hf,hr] at h
    | some r =>
      have he : max f r = e := by
        simpa [PrivacyGuarantee.finitePureCost,hf,hr] using h
      simp [PrivacyGuarantee.approxDPCost,
        g.forward.approxDPCost_of_pureBound f hf,g.reverse.approxDPCost_of_pureBound r hr,he]

theorem realizedCosts_pureDP (gs : List PrivacyGuarantee) (f : PrivacyGuarantee → Rat)
    (h : ∀ g ∈ gs, g.finitePureCost = some (f g) ∧ 0 ≤ f g) :
    (realizedCosts gs).pureDP = some (gs.map f).sum := by
  have ha := realizedCosts_approxDP gs (fun g => (f g,0)) (by
    intro g hg
    exact ⟨g.approxDPCost_of_finitePureCost _ (h g hg).1,(h g hg).2,le_rfl,by change (0 : Rat) ≤ 1; decide⟩)
  simp [RealizedPrivacyLoss.pureDP,exactScalarCost,ha,scalarMixtureTotal_exact]

/-- The directional totals may have different slack. Take their maximum
    only after composition, without changing the constituent mixture witnesses. -/
def RealizedPrivacyLoss.renyiDelta (g : RealizedPrivacyLoss) : Option Rat := do
  let f ← g.forward
  let r ← g.reverse
  return max f.delta r.delta

/-- Read one realized Rényi coordinate and the corresponding mixture slack.
    No optimization over the order or conversion to another measure. -/
def RealizedPrivacyLoss.approxRenyiCost (g : RealizedPrivacyLoss)
    (order : Numerics.Binary64) : Option (Rat × Rat) := do
  let get (b : Option RenyiRepresentation) : Option Rat := do
    let b ← b
    let v ← b.curve #[order]
    let r ← Model.toRat? v[0]
    if 0 ≤ r then some r else none
  return (max (← get g.forward) (← get g.reverse), ← g.renyiDelta)

def RealizedPrivacyLoss.renyiCost (g : RealizedPrivacyLoss)
    (order : Numerics.Binary64) : Option Rat :=
  exactScalarCost (g.approxRenyiCost order)

def RealizedPrivacyLoss.fitsRenyi (g : RealizedPrivacyLoss)
    (order : Numerics.Binary64) (cap : Rat) : Bool :=
  scalarSlotAllows (cap,0) (g.approxRenyiCost order)

/-- The scalar zCDP extractor used by the realized report certifies the
    entire family of moment orders, in either direction. -/
theorem PrivacyGuarantee.approxZCDPScalarCost_moment (g : PrivacyGuarantee)
    (p q : Law A) (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (c : Rat × Rat) (hc : g.approxZCDPScalarCost = some c) :
    MomentMixture (fun a => 1 < a) (fun a => (a*(a-1))*(c.1 : ℝ)) c.2 p q := by
  cases hb : g.approxZCDPCost with
  | none => simp [PrivacyGuarantee.approxZCDPScalarCost,hb] at hc
  | some b =>
    have he : (b.rho,b.delta) = c := by
      simpa [PrivacyGuarantee.approxZCDPScalarCost,hb] using hc
    subst c
    have h := (g.approxZCDPCost_sound p q hg hp hq b hb).1
    apply WithMixture.imp _ _ _ _ _ h.2
    intro pg qg hm a ha
    change _ ≤ ENNReal.ofReal (Real.exp (a*(a-1)*(b.rho : ℝ)))
    rw [show a*(a-1)*(b.rho : ℝ) = (b.rho : ℝ)*a*(a-1) by ring]
    exact hm.2.2 a ha

/-- A finite coordinate of the same mixture representation used for
    reporting is a certified scalar moment cost. -/
def RenyiRepresentation.scalarCost (b : RenyiRepresentation)
    (order : Numerics.Binary64) : Option (Rat × Rat) := do
  let v ← b.curve #[order]
  let e ← Model.toRat? v[0]
  return (e,b.delta)

theorem RenyiRepresentation.scalarCost_moment (b : RenyiRepresentation)
    (order : Numerics.Binary64) (alpha : Rat)
    (ha : Model.toRat? order = some alpha) (ha1 : 1 < alpha)
    (p q : Law A) (hg : b.Holds p q)
    (c : Rat × Rat) (hc : b.scalarCost order = some c) :
    MomentMixture (fun a => a = (alpha : ℝ)) (fun a => (a-1)*(c.1 : ℝ)) c.2 p q := by
  cases hv : b.curve #[order] with
  | none => simp [RenyiRepresentation.scalarCost,hv] at hc
  | some v =>
    cases he : Model.toRat? v[0] with
    | none => simp [RenyiRepresentation.scalarCost,hv,he] at hc
    | some e =>
      have hh : (e,b.delta) = c := by
        simpa [RenyiRepresentation.scalarCost,hv,he] using hc
      subst c
      apply WithMixture.imp _ _ _ _ _ hg
      intro pg qg hm a ha'
      subst a
      have h := hm.2 #[order] v hv ⟨0,by simp⟩ alpha ha ha1
      exact h.2.2 _ (by rw [decode_epsilon _ _ he])

private theorem mixtureRenyi_coordinates (bs : List RenyiRepresentation)
    (order : Numerics.Binary64) (f : RenyiRepresentation → Rat × Rat)
    (h : ∀ b ∈ bs, b.scalarCost order = some (f b) ∧
      0 ≤ (f b).1 ∧ 0 ≤ (f b).2 ∧ (f b).2 ≤ 1) :
    ∃ vs : List (Vector Numerics.Binary64 1),
      (bs.map (·.curve)).mapM (· #[order]) = some vs ∧
      sumFiniteCosts (fun v => Model.toRat? v[0]) vs =
        some (scalarMixtureTotal (bs.map f)).1 ∧
      (scalarMixtureTotal (bs.map f)).2 =
        (scalarMixtureTotal (bs.map fun b => (0,b.delta))).2 ∧
      (∀ b ∈ bs, 0 ≤ b.delta ∧ b.delta ≤ 1) := by
  induction bs with
  | nil => exact ⟨[],rfl,rfl,rfl,by simp⟩
  | cons b bs ih =>
    have hb := h b (by simp)
    cases hv : b.curve #[order] with
    | none => simp [RenyiRepresentation.scalarCost,hv] at hb
    | some v =>
      cases hr : Model.toRat? v[0] with
      | none => simp [RenyiRepresentation.scalarCost,hv,hr] at hb
      | some e =>
        have he : (e,b.delta) = f b := by
          simpa [RenyiRepresentation.scalarCost,hv,hr] using hb.1
        have he₁ : e = (f b).1 := congrArg Prod.fst he
        have he₂ : b.delta = (f b).2 := congrArg Prod.snd he
        obtain ⟨vs,hvs,hs,hd,hvalid⟩ := ih (fun x hx => h x (by simp [hx]))
        refine ⟨v::vs,?_,?_,?_,?_⟩
        · rw [List.map_cons,List.mapM_cons]
          simp [hv,hvs]
        · simp [sumFiniteCosts,hr,he₁,hb.2.1,hs,scalarMixtureTotal]
        · simp only [List.map_cons,scalarMixtureTotal]
          rw [← he₂,hd]
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · rw [he₂]
            exact hb.2.2
          · exact hvalid x hx

/-- The rounded directional curve total dominates the exact scalar total
    at the same order, and preserves the exact mixture slack. -/
theorem sumMixtureRenyi_scalarCost_bound (bs : List RenyiRepresentation)
    (order : Numerics.Binary64) (f : RenyiRepresentation → Rat × Rat)
    (h : ∀ b ∈ bs, b.scalarCost order = some (f b) ∧
      0 ≤ (f b).1 ∧ 0 ≤ (f b).2 ∧ (f b).2 ≤ 1)
    (total : RenyiRepresentation) (ht : sumMixtureRenyi bs = some total)
    (c : Rat × Rat) (hc : total.scalarCost order = some c) :
    (scalarMixtureTotal (bs.map f)).1 ≤ c.1 ∧
      (scalarMixtureTotal (bs.map f)).2 = c.2 := by
  obtain ⟨vs,hvs,hs,hd,hvalid⟩ := mixtureRenyi_coordinates bs order f h
  rw [sumMixtureRenyi_eq bs hvalid] at ht
  have ht' := Option.some.inj ht
  subst total
  let e := (scalarMixtureTotal (bs.map f)).1
  have hc' : (do
      let v ← Model.toRat? (Numerics.roundUp e)
      some (v,(scalarMixtureTotal (bs.map fun b => (0,b.delta))).2)) = some c := by
    have hcoord := hc
    simp [RenyiRepresentation.scalarCost,sumExactRenyi,hvs] at hcoord
    change (do
      let v ← Model.toRat? (match sumFiniteCosts
          (fun v : Vector Numerics.Binary64 1 => Model.toRat? v[0]) vs with
        | some r => Numerics.roundUp r
        | none => Model.posInf FloatFormat.binary64)
      some (v,(scalarMixtureTotal (bs.map fun b => (0,b.delta))).2)) = some c at hcoord
    rw [hs] at hcoord
    exact hcoord
  cases hr : Model.toRat? (Numerics.roundUp e) with
  | none => simp [hr] at hc'
  | some v =>
    have he : (v,(scalarMixtureTotal (bs.map fun b => (0,b.delta))).2) = c := by
      simpa [hr] using hc'
    subst c
    refine ⟨?_,hd⟩
    change e ≤ v
    have hh := Numerics.roundUp_sound e
    rw [decode_epsilon _ _ hr] at hh
    exact_mod_cast hh

/-- Upward rounding of a realized report only decreases its compensated
    moment. The order and compensation scale must be fixed in advance. -/
theorem odometer_report_weighted_le (p q : Law A) (alpha scale : ℝ)
    (cost : A → Rat) (reported : A → ℝ) (hs : 0 ≤ scale)
    (hr : ∀ a, (cost a : ℝ) ≤ reported a)
    (h : (∑' a, ENNReal.ofReal (Real.exp (-scale*(cost a : ℝ))) *
      (p a^alpha*q a^(1-alpha))) ≤ 1) :
    (∑' a, ENNReal.ofReal (Real.exp (-scale*reported a)) *
      (p a^alpha*q a^(1-alpha))) ≤ 1 := by
  apply le_trans _ h
  apply tsum_le_tsum
  intro a
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (hr a) (neg_nonpos.mpr hs)

end OpenDP
