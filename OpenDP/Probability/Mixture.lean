module

public import OpenDP.Probability.Law
public meta import Mathlib.Tactic.Linarith
public meta import Mathlib.Tactic.Ring
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Push

@[expose] public section

open scoped ENNReal

set_option warningAsError true

namespace OpenDP

theorem WithMixture.push (d : Rat) (p q : Law A) (f : A → B)
    (H : Law A → Law A → Prop) (K : Law B → Law B → Prop)
    (h : WithMixture d p q H) (hp : p.IsProbability) (hq : q.IsProbability)
    (hpush : ∀ u v, u.IsProbability → v.IsProbability → H u v → K (u.push f) (v.push f)) :
    WithMixture d (p.push f) (q.push f) K := by
  refine ⟨h.1,h.2.1,?_⟩
  by_cases hz : d = 0
  · simp only [hz,ite_true] at h ⊢
    exact hpush p q hp hq h.2.2
  by_cases ho : d = 1
  · simp [ho]
  · obtain ⟨pg,qg,pb,qb,hpg,hqg,hpb,hqb,hp',hq',hg⟩ :
      ∃ (pg qg pb qb : Law A),
        pg.IsProbability ∧ qg.IsProbability ∧ pb.IsProbability ∧ qb.IsProbability ∧
        p = Law.mixture d pg pb ∧ q = Law.mixture d qg qb ∧ H pg qg := by
          simpa [hz,ho] using h.2.2
    simp only [hz,ho,ite_false]
    exact ⟨pg.push f,qg.push f,pb.push f,qb.push f,
      pg.push_probability hpg f,qg.push_probability hqg f,
      pb.push_probability hpb f,qb.push_probability hqb f,
      by rw [hp',Law.push_mixture],by rw [hq',Law.push_mixture],
      hpush pg qg hpg hqg hg⟩

/-- Recover the normalized residual law from a dominated good law. -/
private theorem Law.mixture_of_dominated (p g : Law A) (d : Rat)
    (hp : p.IsProbability) (hg : g.IsProbability) (hd : 0 < d) (hd1 : d ≤ 1)
    (h : ∀ x, (1-slack d)*g x ≤ p x) :
    ∃ b : Law A, b.IsProbability ∧ p = Law.mixture d g b := by
  let c := 1-slack d
  let residual : Law A := fun x => p x-c*g x
  let b : Law A := fun x => (slack d)⁻¹*residual x
  have hd0 : slack d ≠ 0 := by
    unfold slack
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by exact_mod_cast hd))
  have hdf : slack d ≠ ∞ := by simp [slack]
  have hdl : slack d ≤ 1 := by
    unfold slack
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hd1)
  have hc : (∑' x, c*g x) = c := by
    rw [ENNReal.tsum_mul_left,show (∑' x, g x) = 1 from hg,mul_one]
  have hcf : c ≠ ∞ := ne_top_of_le_ne_top (by simp) tsub_le_self
  have hres : (∑' x, residual x) = slack d := by
    change (∑' x, (p x-c*g x)) = slack d
    rw [sum_dominated_residual p (fun x => c*g x) (by rw [hc]; exact hcf) h,hc,hp]
    apply (ENNReal.add_right_inj hcf).mp
    calc
      c+(1-c) = 1 := by rw [add_comm]; exact tsub_add_cancel_of_le tsub_le_self
      _ = c+slack d := (tsub_add_cancel_of_le hdl).symm
  refine ⟨b,?_,?_⟩
  · unfold Law.IsProbability
    change (∑' x, (slack d)⁻¹*residual x) = 1
    rw [ENNReal.tsum_mul_left,hres,ENNReal.inv_mul_cancel hd0 hdf]
  · funext x
    change p x = c*g x+slack d*((slack d)⁻¹*residual x)
    rw [ENNReal.mul_inv_cancel_left hd0 hdf,add_comm]
    exact (tsub_add_cancel_of_le (h x)).symm

/-- Pointwise domination of probability laws with equal total mass is equality. -/
private theorem Law.eq_of_dominated (p g : Law A) (hp : p.IsProbability)
    (hg : g.IsProbability) (h : ∀ x, g x ≤ p x) : p = g := by
  have hz : (∑' x, (p x-g x)) = 0 := by
    rw [sum_dominated_residual p g (by rw [hg]; simp) h,hp,hg,tsub_self]
  funext x
  have hx := tsub_add_cancel_of_le (h x)
  rw [tsum_eq_zero_iff.mp hz x, zero_add] at hx
  exact hx.symm

/-- A common-weight mixture follows from pointwise lower bounds on the
    mass of two normalized good laws. This includes zero and unit slack. -/
theorem WithMixture.of_dominated (d : Rat) (p q pg qg : Law A)
    (H : Law A → Law A → Prop)
    (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hpg : pg.IsProbability) (hqg : qg.IsProbability)
    (hp' : ∀ x, (1-slack d)*pg x ≤ p x)
    (hq' : ∀ x, (1-slack d)*qg x ≤ q x)
    (hH : H pg qg) : WithMixture d p q H := by
  refine ⟨hd,hd1,?_⟩
  by_cases hz : d = 0
  · have he := Law.eq_of_dominated p pg hp hpg (by simpa [hz,slack] using hp')
    have hf := Law.eq_of_dominated q qg hq hqg (by simpa [hz,slack] using hq')
    simpa [hz,he,hf] using hH
  by_cases ho : d = 1
  · simp [ho]
  have hdpos := lt_of_le_of_ne hd (Ne.symm hz)
  obtain ⟨pb,hpb,hp''⟩ := Law.mixture_of_dominated p pg d hp hpg hdpos hd1 hp'
  obtain ⟨qb,hqb,hq''⟩ := Law.mixture_of_dominated q qg d hq hqg hdpos hd1 hq'
  simp only [hz,ho,ite_false]
  exact ⟨pg,qg,pb,qb,hpg,hqg,hpb,hqb,hp'',hq'',hH⟩

/-- Below unit slack the mixture can always be written explicitly.
    At zero slack the original laws serve as both components. -/
theorem WithMixture.components (d : Rat) (p q : Law A)
    (H : Law A → Law A → Prop) (h : WithMixture d p q H)
    (hp : p.IsProbability) (hq : q.IsProbability) (hd : d < 1) :
    ∃ pg qg pb qb : Law A, pg.IsProbability ∧ qg.IsProbability ∧
      pb.IsProbability ∧ qb.IsProbability ∧ p = Law.mixture d pg pb ∧
      q = Law.mixture d qg qb ∧ H pg qg := by
  by_cases hz : d = 0
  · subst d
    exact ⟨p,q,p,q,hp,hq,hp,hq,by funext a; simp [Law.mixture,slack],
      by funext a; simp [Law.mixture,slack],by simpa using h.2.2⟩
  · simpa [hz,ne_of_lt hd] using h.2.2

/-- A nonvacuous mixture exposes a common pair of normalized good laws. -/
theorem WithMixture.good (d : Rat) (p q : Law A)
    (H : Law A → Law A → Prop) (h : WithMixture d p q H)
    (hp : p.IsProbability) (hq : q.IsProbability) (hd : d < 1) :
    ∃ pg qg : Law A, pg.IsProbability ∧ qg.IsProbability ∧ H pg qg ∧
      (∀ x, (1-slack d)*pg x ≤ p x) ∧ (∀ x, (1-slack d)*qg x ≤ q x) := by
  obtain ⟨pg,qg,pb,qb,hpg,hqg,_,_,hp',hq',hg⟩ := WithMixture.components d p q H h hp hq hd
  refine ⟨pg,qg,hpg,hqg,hg,?_,?_⟩
  · intro x; rw [hp']; exact le_add_right le_rfl
  · intro x; rw [hq']; exact le_add_right le_rfl

/-- Increasing the mixture slack preserves the same good laws. -/
theorem WithMixture.weakenSlack (d e : Rat) (p q : Law A)
    (H : Law A → Law A → Prop) (h : WithMixture d p q H)
    (hp : p.IsProbability) (hq : q.IsProbability) (hle : d ≤ e) (he : e ≤ 1) :
    WithMixture e p q H := by
  by_cases hd : d = e
  · simpa [hd] using h
  have he0 : 0 < e := lt_of_le_of_lt h.1 (lt_of_le_of_ne hle hd)
  refine ⟨he0.le,he,?_⟩
  by_cases ho : e = 1
  · simp [ho]
  have hd1 : d < 1 := lt_of_le_of_lt hle (lt_of_le_of_ne he ho)
  obtain ⟨pg,qg,hpg,hqg,hH,hp',hq'⟩ := WithMixture.good d p q H h hp hq hd1
  have hw : 1-slack e ≤ 1-slack d := by
    apply tsub_le_tsub_left
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hle)
  obtain ⟨pb,hpb,hp''⟩ := Law.mixture_of_dominated p pg e hp hpg he0 he
    (fun x => (mul_le_mul' hw le_rfl).trans (hp' x))
  obtain ⟨qb,hqb,hq''⟩ := Law.mixture_of_dominated q qg e hq hqg he0 he
    (fun x => (mul_le_mul' hw le_rfl).trans (hq' x))
  simp only [ne_of_gt he0,ho,ite_false]
  exact ⟨pg,qg,pb,qb,hpg,hqg,hpb,hqb,hp'',hq'',hH⟩

/-- Independent good events multiply their weights. Keep the exact union
    probability rather than summing and clipping the mixture slacks. -/
def productSlack (d e : Rat) : Rat := 1-(1-d)*(1-e)

theorem productSlack_weight (d e : Rat) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (he : 0 ≤ e) (he1 : e ≤ 1) :
    1-slack (productSlack d e) = (1-slack d)*(1-slack e) := by
  have hD0 : 0 ≤ productSlack d e := by
    unfold productSlack
    nlinarith [mul_nonneg hd (sub_nonneg.mpr he1)]
  unfold slack
  have w (v : Rat) (hv : 0 ≤ v) :
      1-ENNReal.ofReal (v : ℝ) = ENNReal.ofReal (1-(v : ℝ)) := by
    rw [ENNReal.ofReal_sub _ (by exact_mod_cast hv),ENNReal.ofReal_one]
  rw [w _ hD0,w _ hd,w _ he]
  rw [← ENNReal.ofReal_mul (by exact_mod_cast (sub_nonneg.mpr hd1 : 0 ≤ 1-d))]
  congr 1
  unfold productSlack
  push_cast
  ring

theorem WithMixture.product (d e : Rat) (p q : Law A) (r s : Law B)
    (H : Law A → Law A → Prop) (K : Law B → Law B → Prop)
    (L : Law (A × B) → Law (A × B) → Prop)
    (h : WithMixture d p q H) (k : WithMixture e r s K)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hr : r.IsProbability) (hs : s.IsProbability)
    (core : ∀ pg qg rg sg, H pg qg → K rg sg → L (pg.product rg) (qg.product sg)) :
    WithMixture (productSlack d e) (p.product r) (q.product s) L := by
  have hd := h.1
  have hd1 := h.2.1
  have he := k.1
  have he1 := k.2.1
  have hprod0 : 0 ≤ (1-d)*(1-e) := mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr he1)
  have hprod1 : (1-d)*(1-e) ≤ 1 := by
    nlinarith [mul_le_mul (show 1-d ≤ 1 by linarith) (show 1-e ≤ 1 by linarith)
      (show 0 ≤ 1-e by linarith) (show (0 : Rat) ≤ 1 by norm_num)]
  have hD0 : 0 ≤ productSlack d e := by unfold productSlack; linarith
  have hD1 : productSlack d e ≤ 1 := by unfold productSlack; linarith
  refine ⟨hD0,hD1,?_⟩
  by_cases hz : productSlack d e = 0
  · have hd0 : d = 0 := by
      unfold productSlack at hz
      nlinarith [mul_nonneg hd (sub_nonneg.mpr he1)]
    have he0 : e = 0 := by
      unfold productSlack at hz
      nlinarith [mul_nonneg he (sub_nonneg.mpr hd1)]
    simp only [hz,ite_true]
    exact core p q r s (by simpa [hd0] using h.2.2) (by simpa [he0] using k.2.2)
  by_cases ho : productSlack d e = 1
  · simp [ho]
  · have hd' : d < 1 := by
      by_contra! hh
      have heq : d = 1 := le_antisymm hd1 hh
      exact ho (by simp [productSlack,heq])
    have he' : e < 1 := by
      by_contra! hh
      have heq : e = 1 := le_antisymm he1 hh
      exact ho (by simp [productSlack,heq])
    obtain ⟨pg,qg,hpg,hqg,hH,hp',hq'⟩ := WithMixture.good d p q H h hp hq hd'
    obtain ⟨rg,sg,hrg,hsg,hK,hr',hs'⟩ := WithMixture.good e r s K k hr hs he'
    have weight := productSlack_weight d e hd hd1 he he1
    have domp (x : A × B) : (1-slack (productSlack d e))*(pg.product rg) x ≤
        (p.product r) x := by
      rw [weight]
      change _*(pg x.1*rg x.2) ≤ p x.1*r x.2
      calc
        _ = ((1-slack d)*pg x.1)*((1-slack e)*rg x.2) := by ac_rfl
        _ ≤ _ := mul_le_mul' (hp' _) (hr' _)
    have domq (x : A × B) : (1-slack (productSlack d e))*(qg.product sg) x ≤
        (q.product s) x := by
      rw [weight]
      change _*(qg x.1*sg x.2) ≤ q x.1*s x.2
      calc
        _ = ((1-slack d)*qg x.1)*((1-slack e)*sg x.2) := by ac_rfl
        _ ≤ _ := mul_le_mul' (hq' _) (hs' _)
    have hdpos := lt_of_le_of_ne hD0 (Ne.symm hz)
    obtain ⟨pb,hpb,hp''⟩ := Law.mixture_of_dominated _ _ _ (p.product_probability r hp hr)
      (pg.product_probability rg hpg hrg) hdpos hD1 domp
    obtain ⟨qb,hqb,hq''⟩ := Law.mixture_of_dominated _ _ _ (q.product_probability s hq hs)
      (qg.product_probability sg hqg hsg) hdpos hD1 domq
    simp only [hz,ho,ite_false]
    exact ⟨pg.product rg,qg.product sg,pb,qb,pg.product_probability rg hpg hrg,
      qg.product_probability sg hqg hsg,hpb,hqb,hp'',hq'',core pg qg rg sg hH hK⟩

/-- Lift any hockey-stick bound on the common good distributions. The
    total slack is delta + (1-delta)*core, not delta + core. -/
theorem WithMixture.event_bound (delta : Rat) (p q : Law A)
    (holds : Law A → Law A → Prop) (h : WithMixture delta p q holds)
    (hp : ∀ event, p.mass event ≤ 1) (c k : ℝ≥0∞)
    (core : ∀ pg qg, holds pg qg → ∀ event, pg.mass event ≤ c*qg.mass event+k)
    (event : A → Bool) :
    p.mass event ≤ c*q.mass event + ((1-slack delta)*k+slack delta) := by
  by_cases hz : delta = 0
  · subst delta
    have hc : holds p q := by simpa using h.2.2
    simpa [slack] using core p q hc event
  by_cases ho : delta = 1
  · subst delta
    simpa [slack] using (hp event).trans
      (show (1 : ℝ≥0∞) ≤ c*q.mass event+1 from le_add_left le_rfl)
  · obtain ⟨pg,qg,pb,qb,_,_,hpb,_,hp',hq',hg⟩ :
      ∃ (pg qg pb qb : Law A),
       pg.IsProbability ∧ qg.IsProbability ∧ pb.IsProbability ∧ qb.IsProbability ∧
       p = Law.mixture delta pg pb ∧ q = Law.mixture delta qg qb ∧ holds pg qg := by
        simpa [hz,ho] using h.2.2
    rw [hp',hq',Law.mixture_mass,Law.mixture_mass]
    calc
      _ ≤ (1-slack delta)*(c*qg.mass event+k)+slack delta*1 :=
        add_le_add (mul_le_mul' le_rfl (core pg qg hg event))
          (mul_le_mul' le_rfl (pb.mass_le_one_of_probability hpb event))
      _ = c*((1-slack delta)*qg.mass event)+((1-slack delta)*k+slack delta) := by
        rw [mul_add,mul_one]
        ac_rfl
      _ ≤ _ := add_le_add (mul_le_mul' le_rfl (le_add_right le_rfl)) le_rfl

/-- Normalization of the mixture components is already available in the
    positive-slack case. At zero slack use normalization of the original laws. -/
theorem WithMixture.withProbability (d : Rat) (p q : Law A)
    (holds : Law A → Law A → Prop) (h : WithMixture d p q holds)
    (hp : p.IsProbability) (hq : q.IsProbability) :
    WithMixture d p q (fun pg qg => pg.IsProbability ∧ qg.IsProbability ∧ holds pg qg) := by
  refine ⟨h.1,h.2.1,?_⟩
  by_cases hz : d = 0
  · simpa [hz] using (show p.IsProbability ∧ q.IsProbability ∧ holds p q from
      ⟨hp,hq,by simpa [hz] using h.2.2⟩)
  by_cases ho : d = 1
  · simp [ho]
  · obtain ⟨pg,qg,pb,qb,hpg,hqg,hpb,hqb,hp',hq',hg⟩ :
      ∃ (pg qg pb qb : Law A),
        pg.IsProbability ∧ qg.IsProbability ∧ pb.IsProbability ∧ qb.IsProbability ∧
        p = Law.mixture d pg pb ∧ q = Law.mixture d qg qb ∧ holds pg qg := by
          simpa [hz,ho] using h.2.2
    simp only [hz,ho,ite_false]
    exact ⟨pg,qg,pb,qb,hpg,hqg,hpb,hqb,hp',hq',hpg,hqg,hg⟩

theorem productSlack_bounds (a b : Rat)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ productSlack a b ∧ productSlack a b ≤ 1 := by
  unfold productSlack
  have hm := mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)
  have hle : (1-a)*(1-b) ≤ 1 := by
    calc
      _ ≤ 1 * 1 := mul_le_mul (by linarith) (by linarith)
        (sub_nonneg.mpr hb1) (by norm_num)
      _ = 1 := by ring
  exact ⟨sub_nonneg.mpr hle, by linarith⟩

theorem productSlack_mono {a b u v : Rat}
    (ha : a ≤ u) (hb : b ≤ v) (hu : u ≤ 1) (hv : v ≤ 1) :
    productSlack a b ≤ productSlack u v := by
  unfold productSlack
  apply sub_le_sub_left
  exact mul_le_mul (sub_le_sub_left ha 1) (sub_le_sub_left hb 1)
    (sub_nonneg.mpr hv) (sub_nonneg.mpr (ha.trans hu))

/-- Changing the core relation does not change a mixture witness. -/
theorem WithMixture.imp (d : Rat) (p q : Law A)
    (H K : Law A → Law A → Prop) (h : WithMixture d p q H)
    (hk : ∀ pg qg, H pg qg → K pg qg) : WithMixture d p q K := by
  refine ⟨h.1,h.2.1,?_⟩
  by_cases hz : d = 0
  · simp only [hz,ite_true]
    exact hk p q (by simpa [hz] using h.2.2)
  by_cases ho : d = 1
  · simp [ho]
  · obtain ⟨pg,qg,pb,qb,hpg,hqg,hpb,hqb,hp,hq,hH⟩ :
      ∃ (pg qg pb qb : Law A), pg.IsProbability ∧ qg.IsProbability ∧
        pb.IsProbability ∧ qb.IsProbability ∧ p = Law.mixture d pg pb ∧
        q = Law.mixture d qg qb ∧ H pg qg := by simpa [hz,ho] using h.2.2
    simp only [hz,ho,ite_false]
    exact ⟨pg,qg,pb,qb,hpg,hqg,hpb,hqb,hp,hq,hk pg qg hH⟩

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
  obtain ⟨hD0,hD1⟩ := productSlack_bounds d e hd hd1 he he1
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

end OpenDP
