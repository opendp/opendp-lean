module

public import OpenDP.Probability.Divergence
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public meta import Mathlib.Analysis.MeanInequalities
public meta import Mathlib.Tactic.FieldSimp
public meta import Mathlib.Tactic.Positivity

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

/-- Reuse the event-level hockey-stick certificate for randomized tests. -/
noncomputable def Law.testMass (p : Law A) (test : A → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x, p x * test x

theorem Law.testMass_le_one (p : Law A) (hp : p.IsProbability)
    (test : A → ℝ≥0∞) (ht : ∀ x, test x ≤ 1) : p.testMass test ≤ 1 := by
  calc
    _ ≤ ∑' x, p x := tsum_le_tsum (fun x => by simpa using mul_le_mul' (le_refl (p x)) (ht x))
    _ = 1 := hp

theorem Law.testMass_compl (p : Law A) (hp : p.IsProbability)
    (test : A → ℝ≥0∞) (ht : ∀ x, test x ≤ 1) :
    p.testMass test + p.testMass (fun x => 1-test x) = 1 := by
  unfold Law.testMass
  rw [← tsum_add]
  calc
    _ = ∑' x, p x := by
      apply tsum_congr
      intro x
      rw [← mul_add,add_comm (test x),tsub_add_cancel_of_le (ht x),mul_one]
    _ = 1 := hp

theorem Law.testMass_bound (p q : Law A) (hq : q.IsProbability)
    (c d : ℝ≥0∞) (hc : c ≠ ∞)
    (h : ∀ event, p.mass event ≤ c*q.mass event+d)
    (test : A → ℝ≥0∞) (ht : ∀ x, test x ≤ 1) :
    p.testMass test ≤ c*q.testMass test+d := by
  have hpoint (x : A) : p x*test x ≤ c*(q x*test x)+(p x-c*q x) := by
    by_cases hx : p x ≤ c*q x
    · exact (mul_le_mul' hx le_rfl).trans (by rw [mul_assoc]; exact le_self_add)
    · have he : p x = (p x-c*q x)+c*q x :=
        (tsub_add_cancel_of_le (le_of_not_ge hx)).symm
      calc
        _ = ((p x-c*q x)+c*q x)*test x := by rw [← he]
        _ ≤ (p x-c*q x)+c*(q x*test x) := by
          rw [add_mul,mul_assoc]
          exact add_le_add (by simpa using mul_le_mul' (le_refl (p x-c*q x)) (ht x)) le_rfl
        _ = _ := add_comm _ _
  unfold Law.testMass
  calc
    _ ≤ ∑' x, (c*(q x*test x)+(p x-c*q x)) := tsum_le_tsum hpoint
    _ = c*(∑' x, q x*test x)+(∑' x, (p x-c*q x)) := by
      rw [tsum_add,ENNReal.tsum_mul_left]
    _ ≤ _ := add_le_add le_rfl (hockeyStick_le p q hq c d hc h)

/-- Multiplying both laws by the same test weight multiplies the
    Rényi moment integrand by that weight, including at zero weight. -/
private theorem weightedRenyiMoment (p q w : ℝ≥0∞) (a : ℝ) (ha : 1 < a)
    (hp : p ≠ ∞) (hq : q ≠ ∞) (hw : w ≤ 1) :
    (p*w)^a*(q*w)^(1-a) = (p^a*q^(1-a))*w := by
  have hwf : w ≠ ∞ := ne_top_of_le_ne_top (by simp) hw
  have ha0 : 0 < a := by linarith
  by_cases hz : w = 0
  · simp [hz,ENNReal.zero_rpow_of_pos ha0]
  · rw [ENNReal.mul_rpow_of_ne_top hp hwf,ENNReal.mul_rpow_of_ne_top hq hwf]
    calc
      _ = (p^a*q^(1-a))*(w^a*w^(1-a)) := by ac_rfl
      _ = _ := by rw [← ENNReal.rpow_add _ _ hz hwf,show a+(1-a)=1 by ring,ENNReal.rpow_one]

/-- Data processing to a randomized binary test. Unlike a one-event
    Rényi bound, the two outcomes are retained in the same inequality. -/
theorem renyiMoment_test (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (test : A → ℝ≥0∞) (ht : ∀ x, test x ≤ 1) (a : ℝ) (ha : 1 < a) :
    (p.testMass test)^a*(q.testMass test)^(1-a)+
      (p.testMass (fun x => 1-test x))^a*(q.testMass (fun x => 1-test x))^(1-a) ≤
        ∑' x,p x^a*q x^(1-a) := by
  have hf (r : Law A) (hr : r.IsProbability) (x : A) : r x ≠ ∞ :=
    ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ∞)
      ((le_tsum r x).trans hr.le)
  have hterm (w : A → ℝ≥0∞) (hw : ∀ x,w x ≤ 1) :
      (p.testMass w)^a*(q.testMass w)^(1-a) ≤ ∑' x,(p x^a*q x^(1-a))*w x := by
    let u : Law A := fun x => p x*w x
    let v : Law A := fun x => q x*w x
    have hv : (∑' x,v x) ≠ ∞ :=
      ne_top_of_le_ne_top (by simp) (q.testMass_le_one hq w hw)
    have h := renyiMoment_coarsen u v a ha hv
    change (p.testMass w)^a*(q.testMass w)^(1-a) ≤ ∑' x,(u x)^a*(v x)^(1-a) at h
    have he (x : A) : (u x)^a*(v x)^(1-a) = (p x^a*q x^(1-a))*w x :=
      weightedRenyiMoment (p x) (q x) (w x) a ha (hf p hp x) (hf q hq x) (hw x)
    simpa only [he] using h
  calc
    _ ≤ (∑' x,(p x^a*q x^(1-a))*test x)+
        (∑' x,(p x^a*q x^(1-a))*(1-test x)) :=
      add_le_add (hterm test ht) (hterm (fun x => 1-test x) (fun _ => tsub_le_self))
    _ = _ := by
      rw [← tsum_add]
      apply tsum_congr
      intro x
      rw [← mul_add,add_comm (test x),tsub_add_cancel_of_le (ht x),mul_one]

/-- Affine randomized postprocessing of a binary test. -/
theorem Law.testMass_affine (p : Law A) (hp : p.IsProbability)
    (test : A → ℝ≥0∞) (ht : ∀ x, test x ≤ 1)
    (t b : ℝ) (ht0 : 0 ≤ t) (hb0 : 0 ≤ b) :
    (p.testMass (fun x => ENNReal.ofReal t*test x+ENNReal.ofReal b)).toReal =
      t*(p.testMass test).toReal+b := by
  have he : p.testMass (fun x => ENNReal.ofReal t*test x+ENNReal.ofReal b) =
      ENNReal.ofReal t*p.testMass test+ENNReal.ofReal b := by
    unfold Law.testMass
    calc
      _ = ∑' x, (ENNReal.ofReal t*(p x*test x)+p x*ENNReal.ofReal b) := by
        apply tsum_congr
        intro x
        rw [mul_add]
        ac_rfl
      _ = _ := by rw [tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,hp,one_mul]
  have hf : p.testMass test ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (p.testMass_le_one hp test ht)
  rw [he,ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) hf) (by simp),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal ht0,ENNReal.toReal_ofReal hb0]

/-- Any point strictly inside the rectangle between a test's two
    error probabilities and the diagonal is itself a randomized test.
    This avoids a separate calculus proof of Bernoulli monotonicity. -/
theorem Law.testMass_corner (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (test : A → ℝ≥0∞) (ht : ∀ x, test x ≤ 1)
    (u v : ℝ) (huv : u < v)
    (hu : (p.testMass test).toReal ≤ u) (hv : v ≤ (q.testMass test).toReal) :
    ∃ w : A → ℝ≥0∞, (∀ x, w x ≤ 1) ∧
      (p.testMass w).toReal = u ∧ (q.testMass w).toReal = v := by
  let P := (p.testMass test).toReal
  let Q := (q.testMass test).toReal
  have hP : 0 ≤ P := ENNReal.toReal_nonneg
  have hQ : Q ≤ 1 := by
    simpa [Q] using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞)
      (q.testMass_le_one hq test ht)
  have hd : 0 < Q-P := by dsimp [P,Q] at *; linarith
  let t := (v-u)/(Q-P)
  let b := u-t*P
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr huv.le) hd.le
  have htu : t ≤ 1 := by
    apply (div_le_iff₀ hd).2
    dsimp [P,Q] at *
    linarith
  have htp : t*P ≤ P := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right htu hP
  have hb0 : 0 ≤ b := by dsimp [b,P] at *; linarith
  have hdiff : t*(Q-P) = v-u := by
    dsimp [t]
    exact div_mul_cancel₀ _ hd.ne'
  have hp' : t*P+b = u := by dsimp [b]; ring
  have hq' : t*Q+b = v := by dsimp [b]; nlinarith only [hdiff]
  have htotal : t+b ≤ 1 := by
    have hh : t*(1-Q) ≤ 1-Q := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right htu (sub_nonneg.mpr hQ)
    change v ≤ Q at hv
    nlinarith only [hh,hq',hv]
  let w : A → ℝ≥0∞ := fun x => ENNReal.ofReal t*test x+ENNReal.ofReal b
  refine ⟨w,?_,?_,?_⟩
  · intro x
    change ENNReal.ofReal t*test x+ENNReal.ofReal b ≤ 1
    calc
      _ ≤ ENNReal.ofReal t*1+ENNReal.ofReal b :=
        add_le_add (mul_le_mul' le_rfl (ht x)) le_rfl
      _ ≤ 1 := by
        rw [mul_one,← ENNReal.ofReal_add ht0 hb0,← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal htotal
  · exact (p.testMass_affine hp test ht t b ht0 hb0).trans hp'
  · exact (q.testMass_affine hq test ht t b ht0 hb0).trans hq'

/-- The good component's weighted test probability is bounded by
    the probability of the same test on the mixture. -/
theorem Law.testMass_mixture_lower (d : Rat) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (test : A → ℝ≥0∞) (ht : ∀ x, test x ≤ 1) :
    (1-(d : ℝ))*(p.testMass test).toReal ≤
      ((Law.mixture d p q).testMass test).toReal := by
  have he : (Law.mixture d p q).testMass test =
      (1-slack d)*p.testMass test+slack d*q.testMass test := by
    unfold Law.testMass Law.mixture
    simp only [add_mul,mul_assoc,tsum_add,ENNReal.tsum_mul_left]
  have hdf : slack d ≠ ∞ := by simp [slack]
  have hd' : 0 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1' : (d : ℝ) ≤ 1 := by exact_mod_cast hd1
  have hcf : 1-slack d ≠ ∞ := ne_top_of_le_ne_top (by simp) tsub_le_self
  have hpf : p.testMass test ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (p.testMass_le_one hp test ht)
  have hqf : q.testMass test ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (q.testMass_le_one hq test ht)
  rw [he,ENNReal.toReal_add (ENNReal.mul_ne_top hcf hpf) (ENNReal.mul_ne_top hdf hqf),
    ENNReal.toReal_mul,ENNReal.toReal_mul]
  have hc : (1-slack d).toReal = 1-(d : ℝ) := by
    have hs : slack d ≤ 1 := by
      rw [slack,← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hd1'
    rw [ENNReal.toReal_sub_of_le hs (by simp),ENNReal.toReal_one]
    simp only [slack,ENNReal.toReal_ofReal hd']
  rw [hc]
  exact le_add_of_nonneg_right (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- A bound for a good pair transfers to the original pair by scaling
    both testing budgets, without requiring a common mixture across orders. -/
theorem WithMixture.tradeoff_lower (d : Rat) (p q : Law A)
    (H : Law A → Law A → Prop) (h : WithMixture d p q H)
    (u v alpha : Rat) (hu : alpha ≤ (1-d)*u) (hd : d < 1)
    (core : ∀ pg qg, pg.IsProbability → qg.IsProbability → H pg qg →
      ∀ test : A → ℝ≥0∞, (∀ x,test x ≤ 1) →
        (pg.testMass test).toReal ≤ (u : ℝ) →
        (v : ℝ) ≤ (qg.testMass (fun x => 1-test x)).toReal)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (test : A → ℝ≥0∞) (ht : ∀ x,test x ≤ 1)
    (ha : (p.testMass test).toReal ≤ (alpha : ℝ)) :
    (((1-d)*v : Rat) : ℝ) ≤ (q.testMass (fun x => 1-test x)).toReal := by
  by_cases hz : d = 0
  · subst d
    have hh : H p q := by simpa using h.2.2
    have hau : alpha ≤ u := by simpa using hu
    simpa using core p q hp hq hh test ht (ha.trans (by exact_mod_cast hau))
  have ho : d ≠ 1 := ne_of_lt hd
  obtain ⟨pg,qg,pb,qb,hpg,hqg,hpb,hqb,hp',hq',hg⟩ :
      ∃ (pg qg pb qb : Law A),
        pg.IsProbability ∧ qg.IsProbability ∧ pb.IsProbability ∧ qb.IsProbability ∧
        p = Law.mixture d pg pb ∧ q = Law.mixture d qg qb ∧ H pg qg := by
    simpa [hz,ho] using h.2.2
  have hdp : 0 < 1-(d : ℝ) := sub_pos.mpr (by exact_mod_cast hd)
  have hpl := Law.testMass_mixture_lower d h.1 h.2.1 pg pb hpg hpb test ht
  rw [← hp'] at hpl
  have huu : (alpha : ℝ) ≤ (1-(d : ℝ))*(u : ℝ) := by
    have hh := (Rat.cast_le (K := ℝ)).2 hu
    push_cast at hh
    exact hh
  have hag : (pg.testMass test).toReal ≤ (u : ℝ) :=
    le_of_mul_le_mul_left ((hpl.trans ha).trans huu) hdp
  have hcore := core pg qg hpg hqg hg test ht hag
  have hql := Law.testMass_mixture_lower d h.1 h.2.1 qg qb hqg hqb
    (fun x => 1-test x) (fun _ => tsub_le_self)
  rw [← hq'] at hql
  push_cast
  exact (mul_le_mul_of_nonneg_left hcore hdp.le).trans hql

/-- Reverse the ordered latent pair, without asserting that the forward
    and reverse certificates share witnesses. -/
theorem WithMixture.flip (d : Rat) (p q : Law A) (H : Law A → Law A → Prop)
    (h : WithMixture d q p H) : WithMixture d p q (fun u v => H v u) := by
  refine ⟨h.1,h.2.1,?_⟩
  by_cases hz : d = 0
  · simpa [hz] using h.2.2
  by_cases ho : d = 1
  · simp [ho]
  · obtain ⟨qg,pg,qb,pb,hqg,hpg,hqb,hpb,hq',hp',hg⟩ :
      ∃ (qg pg qb pb : Law A),
        qg.IsProbability ∧ pg.IsProbability ∧ qb.IsProbability ∧ pb.IsProbability ∧
        q = Law.mixture d qg qb ∧ p = Law.mixture d pg pb ∧ H qg pg := by
          simpa [hz,ho] using h.2.2
    simp only [hz,ho,ite_false]
    exact ⟨pg,qg,pb,qb,hpg,hqg,hpb,hqb,hp',hq',hg⟩

end OpenDP
