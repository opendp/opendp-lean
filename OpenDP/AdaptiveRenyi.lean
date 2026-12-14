module

public import OpenDP.Adaptive

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

/-- Conditional composition of exact Rényi moments. The output can forget
    the first draw; the proof sums over the joint law before coarsening. -/
theorem renyiMoment_bind_le (p q : Law A) (f g : A → Law B)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hf : ∀ x, (f x).IsProbability) (hg : ∀ x, (g x).IsProbability)
    (a : ℝ) (ha : 1 < a) (m n : ℝ≥0∞)
    (hm : (∑' x, p x^a * q x^(1-a)) ≤ m)
    (hn : ∀ x, (∑' y, f x y^a * g x y^(1-a)) ≤ n) :
    (∑' y, p.bind f y^a * q.bind g y^(1-a)) ≤ m*n := by
  have hqbind := Law.bind_probability q g hq hg
  calc
    _ ≤ ∑' y, ∑' x, (p x*f x y)^a*(q x*g x y)^(1-a) := by
      apply tsum_le_tsum
      intro y
      exact renyiMoment_coarsen (fun x => p x*f x y) (fun x => q x*g x y) a ha
        ((q.bind g).point_ne_top hqbind y)
    _ = ∑' x, (p x^a*q x^(1-a)) * ∑' y, f x y^a*g x y^(1-a) := by
      rw [tsum_comm]
      apply tsum_congr
      intro x
      rw [← ENNReal.tsum_mul_left]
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

private theorem exp_cost_mul (scale : ℝ) (e r : Rat) :
    ENNReal.ofReal (Real.exp (scale*(e : ℝ))) *
      ENNReal.ofReal (Real.exp (scale*((r-e : Rat) : ℝ))) =
        ENNReal.ofReal (Real.exp (scale*(r : ℝ))) := by
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,Rat.cast_sub]
  congr 2
  ring

/-- One pathwise budget proof for exact RDP at a fixed order and zCDP at
    every order. The budget protocol is the same as for pure DP. -/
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
  let p := pureDPFilter reply hreply cost budget
  have hrefl (t : Law (History Q (Option A))) (ht : t.IsProbability)
      (r : Rat) (hr : 0 ≤ r) :
      (∑' out, t out^alpha*t out^(1-alpha)) ≤ ENNReal.ofReal (Real.exp (scale*(r : ℝ))) := by
    rw [moment_reflexive t ht alpha ha,← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg hs (by exact_mod_cast hr))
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
      cases he : cost q with
      | none =>
        simp only [pureDPFilter,he,Law.dirac_bind]
        exact ih r hr ((q,none)::history)
      | some e =>
        by_cases hc : 0 ≤ e ∧ e ≤ r
        · simp only [pureDPFilter,he,ite_eq_left hc,Law.push_bind]
          have hrem : 0 ≤ r-e := sub_nonneg.mpr hc.2
          have h := renyiMoment_bind_le (reply x q) (reply y q)
            (fun a => p.run x analyst n (r-e) ((q,some a)::history))
            (fun a => p.run y analyst n (r-e) ((q,some a)::history))
            (hreply x q) (hreply y q)
            (fun a => p.run_probability x analyst n (r-e) ((q,some a)::history))
            (fun a => p.run_probability y analyst n (r-e) ((q,some a)::history))
            alpha ha _ _ (hcost q e he) (fun a => ih (r-e) hrem ((q,some a)::history))
          rw [exp_cost_mul] at h
          exact h
        · simp only [pureDPFilter,he,ite_eq_right hc,Law.dirac_bind]
          exact ih r hr ((q,none)::history)

theorem budgetFilter_view_moment (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (cost : Q → Option Rat) (budget : Rat) (hb : 0 ≤ budget) (x y : X)
    (alpha scale : ℝ) (ha : 1 < alpha) (hs : 0 ≤ scale)
    (hcost : ∀ q e, cost q = some e →
      (∑' a, reply x q a^alpha * reply y q a^(1-alpha)) ≤
        ENNReal.ofReal (Real.exp (scale*(e : ℝ))))
    (analyst : Analyst Q (Option A)) (n : Nat) :
    (∑' out, (pureDPFilter reply hreply cost budget).view x analyst n out^alpha *
      (pureDPFilter reply hreply cost budget).view y analyst n out^(1-alpha)) ≤
      ENNReal.ofReal (Real.exp (scale*(budget : ℝ))) := by
  change (∑' out,
    ((Law.dirac budget).bind fun s => (pureDPFilter reply hreply cost budget).run x analyst n s []) out^alpha *
    ((Law.dirac budget).bind fun s => (pureDPFilter reply hreply cost budget).run y analyst n s []) out^(1-alpha)) ≤ _
  simp only [Law.dirac_bind]
  exact budgetFilter_run_moment reply hreply cost budget x y alpha scale ha hs hcost
    analyst n budget hb []

theorem budgetFilter_zCDP (reply : X → Q → Law A)
    (hreply : ∀ x q, (reply x q).IsProbability)
    (cost : Q → Option Rat) (budget : Rat) (hb : 0 ≤ budget) (x y : X)
    (hcost : ∀ q e, cost q = some e → ZCDP.Holds e (reply x q) (reply y q))
    (analyst : Analyst Q (Option A)) (n : Nat) :
    ZCDP.Holds budget ((pureDPFilter reply hreply cost budget).view x analyst n)
      ((pureDPFilter reply hreply cost budget).view y analyst n) := by
  let p := pureDPFilter reply hreply cost budget
  refine ⟨hb,fun out => ⟨(p.view x analyst n).point_ne_top (p.view_probability x analyst n) out,
    (p.view y analyst n).point_ne_top (p.view_probability y analyst n) out⟩,?_⟩
  intro alpha ha
  have h := budgetFilter_view_moment reply hreply cost budget hb x y alpha (alpha*(alpha-1)) ha
    (mul_nonneg (by linarith) (by linarith)) (fun q e he => by
      convert (hcost q e he).2.2 alpha ha using 1; ring) analyst n
  convert h using 1; ring

end OpenDP
