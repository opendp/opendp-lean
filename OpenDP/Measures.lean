module

public import OpenDP.Samplers
public import OpenDP.Numerics
public meta import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public meta import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

open scoped ENNReal

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange

noncomputable def Law.product (p : Law A) (q : Law B) : Law (A × B) :=
  fun ab => p ab.1 * q ab.2

/-- Epsilon is an executable binary64 bound on a real divergence.
    At +infinity the bound is vacuous, including when the two laws have
    disjoint supports. NaN and negative epsilon never certify anything. -/
def MaxDivergence.Holds (eps : Numerics.Binary64) (p q : Law A) : Prop :=
  Model.isNaN eps = false ∧ 0 ≤ Model.toEReal eps ∧
    ∀ e : ℝ, Model.toEReal eps ≤ (e : EReal) →
      ∀ event, p.mass event ≤ ENNReal.ofReal (Real.exp e) * q.mass event

/-- One arithmetic certificate, with the exact rational ratio retained until
    the final upward conversion. The ratio-one case is exactly zero. -/
def epsilonOfRatio (r : Rat) : Numerics.Binary64 :=
  if r = 1 then Model.posZero FloatFormat.binary64 else
    Numerics.upper (FloatLib.Numerics.Enclosure.logInterval
      (FloatLib.Numerics.RationalInterval.point r) 80)

theorem epsilonOfRatio_notNaN (r : Rat) : Model.isNaN (epsilonOfRatio r) = false := by
  unfold epsilonOfRatio
  split
  · exact Model.isNaN_eq_false_of_isFinite_eq_true _ (Model.isFinite_posZero _)
  · exact Model.isNaN_ofRat_up_eq_false _ _ (by decide)

theorem epsilonOfRatio_sound (r : Rat) (hr : 1 ≤ r) :
    ((Real.log (r : ℝ)) : EReal) ≤ Model.toEReal (epsilonOfRatio r) := by
  unfold epsilonOfRatio
  split
  next h =>
    subst r
    rw [Model.toEReal_eq_coe_toReal_of_isFinite _ (Model.isFinite_posZero _), Model.toReal_posZero]
    simp
  next =>
    exact Numerics.upper_sound _
      (FloatLib.Numerics.Enclosure.contains_logInterval (by linarith : 0 < r)
        (FloatLib.Numerics.RationalInterval.contains_point r) 80)

/-- Mechanisms can prove a likelihood-ratio inequality in the numerically
    most convenient representation, then expose a certified epsilon. -/
theorem MaxDivergence.of_ratio (r : Rat) (hr : 1 ≤ r) (p q : Law A)
    (h : ∀ event, p.mass event ≤ ENNReal.ofReal (r : ℝ) * q.mass event) :
    MaxDivergence.Holds (epsilonOfRatio r) p q := by
  have hlog := epsilonOfRatio_sound r hr
  have hrreal : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hnonneg : (0 : EReal) ≤ ((Real.log (r : ℝ)) : EReal) := by
    exact_mod_cast Real.log_nonneg hrreal
  refine ⟨epsilonOfRatio_notNaN r, hnonneg.trans hlog, ?_⟩
  intro e he event
  have hle : Real.log (r : ℝ) ≤ e := by exact_mod_cast hlog.trans he
  have hpos : 0 < (r : ℝ) := by linarith
  have hexp : (r : ℝ) ≤ Real.exp e := by
    calc
      _ = Real.exp (Real.log (r : ℝ)) := (Real.exp_log hpos).symm
      _ ≤ _ := Real.exp_le_exp.mpr hle
  exact (h event).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hexp) le_rfl)

/-- The same definition handles budget weakening without executing privacy
    proofs or computing a divergence. -/
theorem MaxDivergence.weaken (p q : Law A) (a b : Numerics.Binary64)
    (h : MaxDivergence.Holds a p q) (hn : Model.isNaN b = false)
    (hle : Model.toEReal a ≤ Model.toEReal b) : MaxDivergence.Holds b p q :=
  ⟨hn, h.2.1.trans hle, fun e he => h.2.2 e (hle.trans he)⟩

theorem MaxDivergence.infinite (p q : Law A) :
    MaxDivergence.Holds (Model.posInf FloatFormat.binary64) p q := by
  refine ⟨Model.isNaN_posInf _, ?_, ?_⟩
  · rw [Model.toEReal_posInf _ (by decide)]
    exact le_top
  · intro e he
    rw [Model.toEReal_posInf _ (by decide)] at he
    simp at he

/-- Equality of input laws always gives the zero privacy guarantee.
    Keep the proof independent of the sampler and the public parameters. -/
theorem MaxDivergence.reflexive (p : Law A) :
    MaxDivergence.Holds (Model.posZero FloatFormat.binary64) p p := by
  have hz : Model.toEReal (Model.posZero FloatFormat.binary64) = 0 := by
    rw [Model.toEReal_eq_coe_toReal_of_isFinite _ (Model.isFinite_posZero _), Model.toReal_posZero]
    rfl
  refine ⟨Model.isNaN_eq_false_of_isFinite_eq_true _ (Model.isFinite_posZero _), by rw [hz], ?_⟩
  intro e he event
  rw [hz] at he
  have he' : (0 : ℝ) ≤ e := by exact_mod_cast he
  have h : 1 ≤ ENNReal.ofReal (Real.exp e) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by simpa using Real.exp_le_exp.mpr he')
  calc
    _ = 1 * p.mass event := (one_mul _).symm
    _ ≤ _ := mul_le_mul' h le_rfl

/-- Executable approximate-DP certificates. Pure DP is the zero-slack
    case; its likelihood-ratio proof need not use floating arithmetic. -/
structure ApproxDP where
  epsilon : Numerics.Binary64
  delta : Rat

/-- Finite point masses and the unlogged Rényi moment. With alpha > 1,
    positive mass over zero mass contributes infinity, while zero mass
    contributes zero (including at a common zero). No logarithm or division
    by alpha-1 is required in the specification. -/
def ZCDP.Holds (rho : Rat) (p q : Law A) : Prop :=
  0 ≤ rho ∧ (∀ a, p a ≠ ∞ ∧ q a ≠ ∞) ∧
  ∀ alpha : ℝ, 1 < alpha →
    (∑' a, p a ^ alpha * q a ^ (1-alpha)) ≤
      ENNReal.ofReal (Real.exp ((rho : ℝ)*alpha*(alpha-1)))

theorem ZCDP.weaken (rho r : Rat) (p q : Law A)
    (h : ZCDP.Holds rho p q) (hle : rho ≤ r) : ZCDP.Holds r p q := by
  refine ⟨h.1.trans hle,h.2.1,?_⟩
  intro alpha ha
  apply (h.2.2 alpha ha).trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by linarith)) (by linarith)

theorem renyiMoment_product (p q : Law A) (r s : Law B) (a : ℝ)
    (hp : ∀ x, p x ≠ ∞ ∧ q x ≠ ∞) (hr : ∀ x, r x ≠ ∞ ∧ s x ≠ ∞) :
    (∑' ab, (p.product r) ab^a*(q.product s) ab^(1-a)) =
      (∑' x, p x^a*q x^(1-a))*(∑' x, r x^a*s x^(1-a)) := by
  calc
    _ = ∑' ab : A × B, (p ab.1^a*q ab.1^(1-a))*(r ab.2^a*s ab.2^(1-a)) := by
      apply tsum_congr
      intro ab
      change (p ab.1*r ab.2)^a*(q ab.1*s ab.2)^(1-a) = _
      rw [ENNReal.mul_rpow_of_ne_top (hp ab.1).1 (hr ab.2).1,
        ENNReal.mul_rpow_of_ne_top (hp ab.1).2 (hr ab.2).2]
      ac_rfl
    _ = _ := by rw [tsum_prod']; simp only [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]

theorem ZCDP.product (rho tau : Rat) (p q : Law A) (r s : Law B)
    (hp : ZCDP.Holds rho p q) (hr : ZCDP.Holds tau r s) :
    ZCDP.Holds (rho+tau) (p.product r) (q.product s) := by
  refine ⟨add_nonneg hp.1 hr.1,?_,?_⟩
  · intro ab
    exact ⟨ENNReal.mul_ne_top (hp.2.1 ab.1).1 (hr.2.1 ab.2).1,
      ENNReal.mul_ne_top (hp.2.1 ab.1).2 (hr.2.1 ab.2).2⟩
  · intro alpha ha
    rw [renyiMoment_product p q r s alpha hp.2.1 hr.2.1]
    calc
      _ ≤ ENNReal.ofReal (Real.exp ((rho : ℝ)*alpha*(alpha-1))) *
          ENNReal.ofReal (Real.exp ((tau : ℝ)*alpha*(alpha-1))) :=
        mul_le_mul' (hp.2.2 alpha ha) (hr.2.2 alpha ha)
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,Rat.cast_add]
        congr 2
        ring

noncomputable def slack (d : Rat) : ℝ≥0∞ := ENNReal.ofReal (d : ℝ)

def ApproxDP.Holds (b : ApproxDP) (p q : Law A) : Prop :=
  Model.isNaN b.epsilon = false ∧ 0 ≤ Model.toEReal b.epsilon ∧
  0 ≤ b.delta ∧ b.delta ≤ 1 ∧
  ∀ e : ℝ, Model.toEReal b.epsilon ≤ (e : EReal) →
    ∀ event, p.mass event ≤ ENNReal.ofReal (Real.exp e) * q.mass event + slack b.delta


/-- A batch may exploit all queries jointly. The dependent output length
    prevents mismatched results; failure is explicit. -/
abbrev Curve := (xs : Array Numerics.Binary64) → Option (Vector Numerics.Binary64 xs.size)

structure Profile where
  logDelta : Curve
  deltaSlack : Rat

structure RenyiRepresentation where
  curve : Curve
  delta : Rat
  /-- Optional order grid for reporting. Every sampled value is still
      certified by the curve's own semantics. -/
  reportGrid : Option (Array Numerics.Binary64) := none

structure ZCDPRepresentation where
  rho : Rat
  delta : Rat := 0

/-- A law of total mass one. Mixture components are probability laws,
    not subprobabilities or restrictions to observable events. -/
def Law.IsProbability (p : Law A) : Prop := (∑' x, p x) = 1

noncomputable def Law.mixture (delta : Rat) (good bad : Law A) : Law A :=
  fun x => (1 - slack delta)*good x + slack delta*bad x

/-- Approximate Rényi bounds use a common-weight mixture decomposition.
    The same pair of good laws witnesses the entire Rényi curve, and the
    bad laws may overlap the support of the good laws. At delta zero the
    original laws are used, and at delta one the bound is vacuous. -/
def WithMixture (delta : Rat) (p q : Law A) (holds : Law A → Law A → Prop) : Prop :=
  0 ≤ delta ∧ delta ≤ 1 ∧
    (if delta = 0 then holds p q
     else if delta = 1 then True
     else ∃ (pg qg pb qb : Law A),
       pg.IsProbability ∧ qg.IsProbability ∧ pb.IsProbability ∧ qb.IsProbability ∧
       p = Law.mixture delta pg pb ∧ q = Law.mixture delta qg qb ∧ holds pg qg)

/-- Mixture weights distribute through event mass. -/
theorem Law.mixture_mass (delta : Rat) (good bad : Law A) (event : A → Bool) :
    (Law.mixture delta good bad).mass event =
      (1 - slack delta)*good.mass event + slack delta*bad.mass event := by
  unfold Law.mass
  calc
    _ = ∑' x, ((1 - slack delta)*(if event x then good x else 0) +
        slack delta*(if event x then bad x else 0)) := by
      apply tsum_congr
      intro x
      cases hx : event x <;> simp [Law.mixture,hx]
    _ = _ := by rw [tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left]

theorem Law.mass_le_one_of_probability (p : Law A) (hp : p.IsProbability) (event : A → Bool) :
    p.mass event ≤ 1 := by
  rw [← hp]
  unfold Law.mass
  apply tsum_le_tsum
  intro x
  cases hx : event x <;> simp [hx]

theorem Law.product_probability (p : Law A) (r : Law B)
    (hp : p.IsProbability) (hr : r.IsProbability) : (p.product r).IsProbability := by
  unfold Law.IsProbability Law.product
  rw [tsum_prod']
  simp only [ENNReal.tsum_mul_left]
  change (∑' a, p a * (∑' b, r b)) = 1
  rw [show (∑' b, r b) = 1 from hr]
  simpa only [mul_one] using (show (∑' a, p a) = 1 from hp)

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
  have hsum : c+(∑' x, residual x) = 1 := by
    calc
      _ = ∑' x, (c*g x+residual x) := by
        rw [tsum_add,ENNReal.tsum_mul_left,show (∑' x, g x)=1 from hg,mul_one]
      _ = ∑' x, p x := by
        apply tsum_congr
        intro x
        rw [add_comm]
        exact tsub_add_cancel_of_le (h x)
      _ = 1 := hp
  have hcs : c+slack d = 1 := tsub_add_cancel_of_le hdl
  have hcf : c ≠ ∞ := ne_top_of_le_ne_top (by simp) (tsub_le_self)
  have hres : (∑' x, residual x) = slack d :=
    (ENNReal.add_right_inj hcf).mp (hsum.trans hcs.symm)
  refine ⟨b,?_,?_⟩
  · unfold Law.IsProbability
    change (∑' x, (slack d)⁻¹*residual x) = 1
    rw [ENNReal.tsum_mul_left,hres,ENNReal.inv_mul_cancel hd0 hdf]
  · funext x
    change p x = c*g x+slack d*((slack d)⁻¹*residual x)
    rw [ENNReal.mul_inv_cancel_left hd0 hdf,add_comm]
    exact (tsub_add_cancel_of_le (h x)).symm

/-- A nonvacuous mixture exposes a common pair of normalized good laws. -/
private theorem WithMixture.good (d : Rat) (p q : Law A)
    (H : Law A → Law A → Prop) (h : WithMixture d p q H)
    (hp : p.IsProbability) (hq : q.IsProbability) (hd : d < 1) :
    ∃ pg qg : Law A, pg.IsProbability ∧ qg.IsProbability ∧ H pg qg ∧
      (∀ x, (1-slack d)*pg x ≤ p x) ∧ (∀ x, (1-slack d)*qg x ≤ q x) := by
  by_cases hz : d = 0
  · subst d
    refine ⟨p,q,hp,hq,by simpa using h.2.2,?_,?_⟩
    · intro x; simp [slack]
    · intro x; simp [slack]
  · obtain ⟨pg,qg,pb,qb,hpg,hqg,_,_,hp',hq',hg⟩ :
      ∃ (pg qg pb qb : Law A), pg.IsProbability ∧ qg.IsProbability ∧
        pb.IsProbability ∧ qb.IsProbability ∧ p = Law.mixture d pg pb ∧
        q = Law.mixture d qg qb ∧ H pg qg := by
          simpa [hz,ne_of_lt hd] using h.2.2
    refine ⟨pg,qg,hpg,hqg,hg,?_,?_⟩
    · intro x; rw [hp']; exact le_add_right le_rfl
    · intro x; rw [hq']; exact le_add_right le_rfl

/-- Independent good events multiply their weights. Keep the exact union
    probability rather than summing and clipping the mixture slacks. -/
def productSlack (d e : Rat) : Rat := 1-(1-d)*(1-e)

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
  · simp [hz,ho]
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
    have weight : 1-slack (productSlack d e) = (1-slack d)*(1-slack e) := by
      unfold slack
      have w (v : Rat) (hv : 0 ≤ v) :
          1-ENNReal.ofReal (v : ℝ) = ENNReal.ofReal (1-(v : ℝ)) := by
        rw [ENNReal.ofReal_sub _ (by exact_mod_cast hv),ENNReal.ofReal_one]
      rw [w _ hD0,w _ hd,w _ he]
      rw [← ENNReal.ofReal_mul (by exact_mod_cast (sub_nonneg.mpr hd1 : 0 ≤ 1-d))]
      congr 1
      push_cast
      unfold productSlack
      push_cast
      ring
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
  · simp [hz,ho]
  · obtain ⟨pg,qg,pb,qb,hpg,hqg,hpb,hqb,hp',hq',hg⟩ :
      ∃ (pg qg pb qb : Law A),
        pg.IsProbability ∧ qg.IsProbability ∧ pb.IsProbability ∧ qb.IsProbability ∧
        p = Law.mixture d pg pb ∧ q = Law.mixture d qg qb ∧ holds pg qg := by
          simpa [hz,ho] using h.2.2
    simp only [hz,ho,ite_false]
    exact ⟨pg,qg,pb,qb,hpg,hqg,hpb,hqb,hp',hq',hpg,hqg,hg⟩

def ZCDPRepresentation.Holds (b : ZCDPRepresentation) (p q : Law A) : Prop :=
  0 ≤ b.rho ∧ WithMixture b.delta p q (ZCDP.Holds b.rho)

def RenyiCoreHolds (curve : Curve) (p q : Law A) : Prop :=
  (∀ a, p a ≠ ∞ ∧ q a ≠ ∞) ∧
  ∀ xs ys, curve xs = some ys → ∀ (i : Fin xs.size) (a : Rat),
    Model.toRat? xs[i] = some a → 1 < a →
    let y := ys[i.val]
    Model.isNaN y = false ∧ 0 ≤ Model.toEReal y ∧
    ∀ g : ℝ, Model.toEReal y ≤ (g : EReal) →
      (∑' x, p x ^ (a : ℝ) * q x ^ (1-(a : ℝ))) ≤
        ENNReal.ofReal (Real.exp (((a : ℝ)-1)*g))

def RenyiRepresentation.Holds (b : RenyiRepresentation) (p q : Law A) : Prop :=
  WithMixture b.delta p q (RenyiCoreHolds b.curve)

/-- Profile slack is additive, unlike approximate Rényi mixture slack.
    A negative-infinite log bound is interpreted through all finite upper
    bounds, hence certifies zero core delta. -/
def Profile.Holds (b : Profile) (p q : Law A) : Prop :=
  0 ≤ b.deltaSlack ∧ b.deltaSlack ≤ 1 ∧
  ∀ xs ys, b.logDelta xs = some ys → ∀ (i : Fin xs.size),
    Model.isNaN xs[i] = false → 0 ≤ Model.toEReal xs[i] →
    let y := ys[i]
    Model.isNaN y = false ∧ Model.toEReal y ≤ 0 ∧
    ∀ l : ℝ, Model.toEReal y ≤ (l : EReal) →
      (∀ eps : ℝ, Model.toEReal xs[i] ≤ (eps : EReal) → ∀ event,
        p.mass event ≤ ENNReal.ofReal (Real.exp eps)*q.mass event +
          (slack b.deltaSlack + ENNReal.ofReal (Real.exp l))) ∧
      (∀ event, q.mass event = 0 →
        p.mass event ≤ slack b.deltaSlack + ENNReal.ofReal (Real.exp l))

/-- GDP is defined by the Gaussian testing tradeoff. Parameterizing the
    type-I error by a normal quantile avoids an inverse CDF in the semantics. -/
noncomputable def normalCDF (t : ℝ) : ℝ≥0∞ :=
  ProbabilityTheory.gaussianReal 0 1 (Set.Iic t)

def GDP.Holds (mu : Rat) (p q : Law A) : Prop :=
  0 ≤ mu ∧ ∀ test : A → ℝ≥0∞, (∀ x, test x ≤ 1) → ∀ t : ℝ,
    (∑' x, p x * test x) ≤ normalCDF t →
    normalCDF (-t-(mu : ℝ)) ≤ ∑' x, q x * (1-test x)

/-- Each present representation is a simultaneous certified upper bound.
    A missing field provides no information. -/
structure DirectionalGuarantee where
  approxDP : Option ApproxDP := none
  profile : Option Profile := none
  renyi : Option RenyiRepresentation := none
  zcdp : Option ZCDPRepresentation := none
  gaussian : Option Rat := none

def OptionalHolds (o : Option T) (holds : T → Prop) : Prop :=
  ∀ b, o = some b → holds b

def DirectionalGuarantee.Holds (g : DirectionalGuarantee) (p q : Law A) : Prop :=
  OptionalHolds g.approxDP (fun b => b.Holds p q) ∧
  OptionalHolds g.profile (fun b => b.Holds p q) ∧
  OptionalHolds g.renyi (fun b => b.Holds p q) ∧
  OptionalHolds g.zcdp (fun b => b.Holds p q) ∧
  OptionalHolds g.gaussian (fun mu => GDP.Holds mu p q)

def DirectionalGuarantee.pureDP (eps : Numerics.Binary64) : DirectionalGuarantee :=
  { approxDP := some ⟨eps,0⟩ }

def DirectionalGuarantee.zCDP (rho : Rat) : DirectionalGuarantee :=
  { zcdp := some ⟨rho,0⟩ }

theorem DirectionalGuarantee.pureDP_sound (eps : Numerics.Binary64) (p q : Law A)
    (h : MaxDivergence.Holds eps p q) :
    (DirectionalGuarantee.pureDP eps).Holds p q := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro b hb
    have he : b = ⟨eps,0⟩ := (Option.some.inj hb).symm
    subst b
    exact ⟨h.1, h.2.1, le_rfl, (by change (0 : Rat) ≤ 1; decide), fun e he event => by
      simpa [slack] using h.2.2 e he event⟩
  all_goals intro b hb; contradiction

theorem DirectionalGuarantee.zCDP_sound (rho : Rat) (p q : Law A)
    (h : ZCDP.Holds rho p q) : (DirectionalGuarantee.zCDP rho).Holds p q := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro b hb; contradiction
  · intro b hb; contradiction
  · intro b hb; contradiction
  · intro b hb
    have he : b = ⟨rho,0⟩ := (Option.some.inj hb).symm
    subst b
    change 0 ≤ rho ∧ WithMixture 0 p q (ZCDP.Holds rho)
    exact ⟨h.1,le_rfl,by decide,by simpa using h⟩
  · intro b hb; contradiction

theorem decode_epsilon (eps : Numerics.Binary64) (r : Rat)
    (h : Model.toRat? eps = some r) : Model.toEReal eps = ((r : ℝ) : EReal) := by
  rw [Model.toEReal_eq_coe_toReal_of_isFinite _ (Model.Algebraic.isFinite_of_toRat?_eq_some h),
    Model.Algebraic.toReal_of_toRat?_eq_some h]


def ApproxDP.allows (b : ApproxDP) (g : DirectionalGuarantee) : Bool :=
  match Model.toRat? b.epsilon, g.approxDP with
  | some e, some c =>
    match Model.toRat? c.epsilon with
    | some e' => decide (0 ≤ e ∧ 0 ≤ b.delta ∧ b.delta ≤ 1 ∧ e' ≤ e ∧ c.delta ≤ b.delta)
    | none => false
  | _, _ => false

theorem ApproxDP.allows_sound (b : ApproxDP) (g : DirectionalGuarantee)
    (p q : Law A) (hg : g.Holds p q) (h : b.allows g = true) : b.Holds p q := by
  cases hb : Model.toRat? b.epsilon with
  | none => simp [ApproxDP.allows,hb] at h
  | some e =>
    cases hc : g.approxDP with
    | none => simp [ApproxDP.allows,hb,hc] at h
    | some c =>
      cases hce : Model.toRat? c.epsilon with
      | none => simp [ApproxDP.allows,hb,hc,hce] at h
      | some e' =>
        have hv : 0 ≤ e ∧ 0 ≤ b.delta ∧ b.delta ≤ 1 ∧ e' ≤ e ∧ c.delta ≤ b.delta :=
          of_decide_eq_true (by simpa only [ApproxDP.allows,hb,hc,hce] using h)
        have he : Model.toEReal c.epsilon ≤ Model.toEReal b.epsilon := by
          rw [decode_epsilon _ _ hb,decode_epsilon _ _ hce]
          exact_mod_cast hv.2.2.2.1
        have hnonneg : 0 ≤ Model.toEReal b.epsilon := by
          rw [decode_epsilon _ _ hb]
          exact_mod_cast hv.1
        have hp := hg.1 c hc
        refine ⟨Model.isNaN_eq_false_of_isFinite_eq_true _
          (Model.Algebraic.isFinite_of_toRat?_eq_some hb), hnonneg,hv.2.1,hv.2.2.1,?_⟩
        intro e0 he0 event
        exact (hp.2.2.2.2 e0 (he.trans he0) event).trans
          (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by exact_mod_cast hv.2.2.2.2)))

def DirectionalGuarantee.pureBound (g : DirectionalGuarantee) : Option Rat := do
  let b ← g.approxDP
  if b.delta = 0 then Model.toRat? b.epsilon else none

theorem DirectionalGuarantee.pureBound_sound (g : DirectionalGuarantee) (p q : Law A)
    (hg : g.Holds p q) (e : Rat) (he : g.pureBound = some e) :
    0 ≤ e ∧ ∀ event, p.mass event ≤ ENNReal.ofReal (Real.exp (e : ℝ)) * q.mass event := by
  cases hb : g.approxDP with
  | none => simp [DirectionalGuarantee.pureBound,hb] at he
  | some b =>
    by_cases hd : b.delta = 0
    · have hr : Model.toRat? b.epsilon = some e := by
        simpa [DirectionalGuarantee.pureBound,hb,hd] using he
      have h := hg.1 b hb
      have hreal := decode_epsilon _ _ hr
      refine ⟨?_,?_⟩
      · have hn := h.2.1
        rw [hreal] at hn
        exact_mod_cast hn
      · intro event
        simpa [hd,slack] using h.2.2.2.2 (e : ℝ) hreal.le event
    · simp [DirectionalGuarantee.pureBound,hb,hd] at he

def DirectionalGuarantee.zCDPBound (g : DirectionalGuarantee) : Option Rat := do
  let b ← g.zcdp
  if b.delta = 0 then some b.rho else none

theorem DirectionalGuarantee.zCDPBound_sound (g : DirectionalGuarantee) (p q : Law A)
    (hg : g.Holds p q) (rho : Rat) (h : g.zCDPBound = some rho) :
    ZCDP.Holds rho p q := by
  cases hb : g.zcdp with
  | none => simp [DirectionalGuarantee.zCDPBound,hb] at h
  | some b =>
    by_cases hd : b.delta = 0
    · have hr : b.rho = rho := by simpa [DirectionalGuarantee.zCDPBound,hb,hd] using h
      have hz := (hg.2.2.2.1 b hb).2.2.2
      simpa [hd,hr] using hz
    · simp [DirectionalGuarantee.zCDPBound,hb,hd] at h

/-- A direct rational budget check; no unproved conversion is attempted. -/
def DirectionalGuarantee.allowsZCDP (g : DirectionalGuarantee) (rho : Rat) : Bool :=
  match g.zCDPBound with
  | some r => decide (0 ≤ rho ∧ r ≤ rho)
  | none => false

theorem DirectionalGuarantee.allowsZCDP_sound (g : DirectionalGuarantee) (rho : Rat)
    (p q : Law A) (hg : g.Holds p q) (h : g.allowsZCDP rho = true) :
    ZCDP.Holds rho p q := by
  cases he : g.zCDPBound with
  | none => simp [DirectionalGuarantee.allowsZCDP,he] at h
  | some r =>
    have hv : 0 ≤ rho ∧ r ≤ rho := of_decide_eq_true (by
      simpa only [DirectionalGuarantee.allowsZCDP,he] using h)
    exact ZCDP.weaken r rho p q (g.zCDPBound_sound p q hg r he) hv.2

theorem MaxDivergence.of_exp_bound (e : Rat) (he : 0 ≤ e) (p q : Law A)
    (h : ∀ event, p.mass event ≤ ENNReal.ofReal (Real.exp (e : ℝ)) * q.mass event) :
    MaxDivergence.Holds (Numerics.roundUp e) p q := by
  have hupper := Numerics.roundUp_sound e
  refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide), ?_, ?_⟩
  · exact (show (0 : EReal) ≤ ((e : ℝ) : EReal) by exact_mod_cast he).trans hupper
  · intro e' he' event
    have hle : (e : ℝ) ≤ e' := by exact_mod_cast hupper.trans he'
    exact (h event).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hle)) le_rfl)


/-- A normalized law has finite point masses. -/
theorem Law.point_ne_top (p : Law A) (h : p.IsProbability) (x : A) : p x ≠ ∞ := by
  apply ne_top_of_le_ne_top (show (1 : ℝ≥0∞) ≠ ∞ by simp)
  rw [← h]
  exact le_tsum p x

/-- Pure directional DP bounds every Rényi order by epsilon. No reverse
    likelihood-ratio inequality is assumed. -/
theorem pureRenyiMoment (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (e : Rat) (h : ∀ event, p.mass event ≤ ENNReal.ofReal (Real.exp (e : ℝ))*q.mass event)
    (a : ℝ) (ha : 1 < a) :
    (∑' x, p x^a*q x^(1-a)) ≤ ENNReal.ofReal (Real.exp ((a-1)*(e : ℝ))) := by
  let c := ENNReal.ofReal (Real.exp (e : ℝ))
  have hcf : c ≠ ∞ := by simp [c]
  have ht : 0 < a-1 := sub_pos.mpr ha
  have hpoint : ∀ x, p x^a*q x^(1-a) ≤
      ENNReal.ofReal (Real.exp ((a-1)*(e : ℝ)))*p x := by
    intro x
    by_cases hz : p x = 0
    · simp [hz,ENNReal.zero_rpow_of_pos (by linarith : 0 < a)]
    have hqz : q x ≠ 0 := by
      intro hzero
      have hh := Law.point_le_mul p q c h x
      rw [hzero,mul_zero] at hh
      exact hz (le_antisymm hh bot_le)
    have hqf := q.point_ne_top hq x
    have hpf := p.point_ne_top hp x
    have hpow := ENNReal.rpow_le_rpow (Law.point_le_mul p q c h x) ht.le
    have hcancel : q x^(a-1)*q x^(1-a) = 1 := by
      rw [← ENNReal.rpow_add _ _ hqz hqf,show a-1+(1-a)=0 by ring,ENNReal.rpow_zero]
    have hsplit : p x^a = p x^(a-1)*p x := by
      calc
        p x^a = p x^(a-1+1) := by congr 1 <;> ring
        _ = _ := by rw [ENNReal.rpow_add _ _ hz hpf,ENNReal.rpow_one]
    calc
      _ = p x^(a-1)* (p x*q x^(1-a)) := by rw [hsplit]; ac_rfl
      _ ≤ (c*q x)^(a-1)*(p x*q x^(1-a)) := mul_le_mul' hpow le_rfl
      _ = c^(a-1)*p x := by
        rw [ENNReal.mul_rpow_of_ne_top hcf hqf]
        calc
          _ = c^(a-1)*p x*(q x^(a-1)*q x^(1-a)) := by ac_rfl
          _ = _ := by rw [hcancel,mul_one]
      _ = _ := by
        dsimp [c]
        rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),← Real.exp_mul,mul_comm (e : ℝ)]
  calc
    _ ≤ ∑' x, ENNReal.ofReal (Real.exp ((a-1)*(e : ℝ)))*p x := tsum_le_tsum hpoint
    _ = _ := by rw [ENNReal.tsum_mul_left,hp,mul_one]

/-- The same exact arithmetic is used to embed constant pure-DP and
    linear zCDP bounds into the batched Rényi interface. -/
def linearRenyi (intercept slope : Rat) : Curve := fun xs =>
  some (Vector.ofFn fun i =>
    match Model.toRat? xs[i.val] with
    | some a => Numerics.roundUp (intercept+slope*a)
    | none => Model.posInf FloatFormat.binary64)

theorem linearRenyi_sound (p q : Law A) (intercept slope : Rat)
    (hi : 0 ≤ intercept) (hs : 0 ≤ slope)
    (hf : ∀ x, p x ≠ ∞ ∧ q x ≠ ∞)
    (h : ∀ a : ℝ, 1 < a →
      (∑' x, p x^a*q x^(1-a)) ≤
        ENNReal.ofReal (Real.exp ((a-1)*((intercept : ℝ)+(slope : ℝ)*a)))) :
    RenyiCoreHolds (linearRenyi intercept slope) p q := by
  refine ⟨hf,?_⟩
  intro xs ys hy i a ha ha1
  have hys : (Vector.ofFn fun j : Fin xs.size =>
      match Model.toRat? xs[j.val] with
      | some a => Numerics.roundUp (intercept+slope*a)
      | none => Model.posInf FloatFormat.binary64) = ys := Option.some.inj hy
  have hyi : ys[i.val] = Numerics.roundUp (intercept+slope*a) := by
    rw [← hys,Vector.getElem_ofFn]
    rw [show Model.toRat? xs[i.val] = some a from ha]
  dsimp only
  rw [hyi]
  refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),
    (show (0 : EReal) ≤ (((intercept+slope*a : Rat) : ℝ) : EReal) by
      exact_mod_cast add_nonneg hi (mul_nonneg hs (by linarith : 0 ≤ a))).trans
        (Numerics.roundUp_sound _),?_⟩
  intro g hg
  have hle : ((intercept+slope*a : Rat) : ℝ) ≤ g := by
    exact_mod_cast (Numerics.roundUp_sound (intercept+slope*a)).trans hg
  push_cast at hle
  have ha' : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  exact (h a ha').trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr ha'.le))))

/-- Intersect certificates about the same laws, retaining a successful
    callback when the other cannot evaluate the batch. -/
def intersectRenyi (f g : Curve) : Curve := fun xs =>
  match f xs, g xs with
  | some u, some v => some (Vector.ofFn fun i =>
      if Numerics.toFloat u[i.val] ≤ Numerics.toFloat v[i.val] then u[i.val] else v[i.val])
  | some u, none => some u
  | none, w => w

theorem intersectRenyi_sound (f g : Curve) (p q : Law A)
    (hf : RenyiCoreHolds f p q) (hg : RenyiCoreHolds g p q) :
    RenyiCoreHolds (intersectRenyi f g) p q := by
  refine ⟨hf.1,?_⟩
  intro xs ys hy i a ha ha1
  unfold intersectRenyi at hy
  cases hu : f xs with
  | none =>
    have hv : g xs = some ys := by simpa [hu] using hy
    exact hg.2 xs ys hv i a ha ha1
  | some u =>
    cases hv : g xs with
    | none =>
      have he : u = ys := by simpa [hu,hv] using hy
      subst ys
      exact hf.2 xs u hu i a ha ha1
    | some v =>
      have hys : (Vector.ofFn fun j : Fin xs.size =>
          if Numerics.toFloat u[j.val] ≤ Numerics.toFloat v[j.val] then u[j.val] else v[j.val]) = ys := by
        simpa [hu,hv] using hy
      have hyi : ys[i.val] =
          (if Numerics.toFloat u[i.val] ≤ Numerics.toFloat v[i.val] then u[i.val] else v[i.val]) := by
        rw [← hys,Vector.getElem_ofFn]
      dsimp only
      rw [hyi]
      split
      · exact hf.2 xs u hu i a ha ha1
      · exact hg.2 xs v hv i a ha ha1

def intersectOptionalRenyi (f g : Option Curve) : Option Curve :=
  match f,g with
  | some c,some d => some (intersectRenyi c d)
  | some c,none => some c
  | none,g => g

theorem intersectOptionalRenyi_sound (f g : Option Curve) (p q : Law A)
    (hf : ∀ c, f = some c → RenyiCoreHolds c p q)
    (hg : ∀ c, g = some c → RenyiCoreHolds c p q)
    (c : Curve) (hc : intersectOptionalRenyi f g = some c) : RenyiCoreHolds c p q := by
  cases f with
  | none => exact hg c (by simpa [intersectOptionalRenyi] using hc)
  | some u =>
    cases g with
    | none =>
      have he : u = c := by simpa [intersectOptionalRenyi] using hc
      subst c
      exact hf u rfl
    | some v =>
      have he : intersectRenyi u v = c := by simpa [intersectOptionalRenyi] using hc
      subst c
      exact intersectRenyi_sound u v p q (hf u rfl) (hg v rfl)

/-- Intersect the exact curves only: approximate certificates may
    concern different pairs of good distributions. -/
def DirectionalGuarantee.exactRenyi (g : DirectionalGuarantee) : Option Curve :=
  intersectOptionalRenyi
    (g.renyi.bind fun b => if b.delta = 0 then some b.curve else none)
    (intersectOptionalRenyi (g.pureBound.map fun e => linearRenyi e 0)
      (g.zCDPBound.map (linearRenyi 0)))

theorem DirectionalGuarantee.exactRenyi_sound (g : DirectionalGuarantee) (p q : Law A)
    (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (c : Curve) (hc : g.exactRenyi = some c) : RenyiCoreHolds c p q := by
  apply intersectOptionalRenyi_sound _ _ p q ?_ ?_ c hc
  · intro u hu
    cases hr : g.renyi with
    | none => simp [hr] at hu
    | some b =>
      by_cases hd : b.delta = 0
      · have he : b.curve = u := by simpa [hr,hd] using hu
        subst u
        simpa [RenyiRepresentation.Holds,WithMixture,hd] using hg.2.2.1 b hr
      · simp [hr,hd] at hu
  · intro u hu
    apply intersectOptionalRenyi_sound _ _ p q ?_ ?_ u hu
    · intro v hv
      cases he : g.pureBound with
      | none => simp [he] at hv
      | some e =>
        have hh : linearRenyi e 0 = v := by simpa [he] using hv
        subst v
        obtain ⟨he0,hevent⟩ := g.pureBound_sound p q hg e he
        apply linearRenyi_sound p q e 0 he0 le_rfl
          (fun x => ⟨p.point_ne_top hp x,q.point_ne_top hq x⟩)
        intro a ha
        simpa using pureRenyiMoment p q hp hq e hevent a ha
    · intro v hv
      cases hr : g.zCDPBound with
      | none => simp [hr] at hv
      | some rho =>
        have hh : linearRenyi 0 rho = v := by simpa [hr] using hv
        subst v
        have hz := g.zCDPBound_sound p q hg rho hr
        apply linearRenyi_sound p q 0 rho le_rfl hz.1 hz.2.1
        intro a ha
        simpa only [Rat.cast_zero,zero_add] using
          (show (∑' x, p x^a*q x^(1-a)) ≤
            ENNReal.ofReal (Real.exp ((a-1)*((rho : ℝ)*a))) from by
              rw [show (a-1)*((rho : ℝ)*a) = (rho : ℝ)*a*(a-1) by ring]
              exact hz.2.2 a ha)

/-- Add two nonnegative finite certified values, or report a vacuous
    bound on overflow or an unavailable finite value. -/
def addRenyi (x y : Numerics.Binary64) : Numerics.Binary64 :=
  match Model.toRat? x, Model.toRat? y with
  | some e, some f => Numerics.roundUp (e+f)
  | _, _ => Model.posInf FloatFormat.binary64

def productRenyi (f g : Curve) : Curve := fun xs => do
  let u ← f xs
  let v ← g xs
  return Vector.ofFn fun i => addRenyi u[i.val] v[i.val]

theorem productRenyi_sound (f g : Curve) (p q : Law A) (r s : Law B)
    (hf : RenyiCoreHolds f p q) (hg : RenyiCoreHolds g r s) :
    RenyiCoreHolds (productRenyi f g) (p.product r) (q.product s) := by
  refine ⟨fun ab => ⟨ENNReal.mul_ne_top (hf.1 ab.1).1 (hg.1 ab.2).1,
    ENNReal.mul_ne_top (hf.1 ab.1).2 (hg.1 ab.2).2⟩,?_⟩
  intro xs ys hy i a ha ha1
  unfold productRenyi at hy
  cases hu : f xs with
  | none => simp [hu] at hy
  | some u =>
    cases hv : g xs with
    | none => simp [hu,hv] at hy
    | some v =>
      have hys : (Vector.ofFn fun j : Fin xs.size => addRenyi u[j.val] v[j.val]) = ys := by
        simpa [hu,hv] using hy
      have hyi : ys[i.val] = addRenyi u[i.val] v[i.val] := by
        rw [← hys,Vector.getElem_ofFn]
      dsimp only
      rw [hyi]
      have h1 := hf.2 xs u hu i a ha ha1
      have h2 := hg.2 xs v hv i a ha ha1
      unfold addRenyi
      cases he : Model.toRat? u[i.val] with
      | none =>
        refine ⟨Model.isNaN_posInf _,?_ ,?_⟩
        · rw [Model.toEReal_posInf _ (by decide)]
          exact le_top
        · intro b hb
          rw [Model.toEReal_posInf _ (by decide)] at hb
          simp at hb
      | some e =>
        cases hd : Model.toRat? v[i.val] with
        | none =>
          refine ⟨Model.isNaN_posInf _,?_ ,?_⟩
          · rw [Model.toEReal_posInf _ (by decide)]
            exact le_top
          · intro b hb
            rw [Model.toEReal_posInf _ (by decide)] at hb
            simp at hb
        | some d =>
          have hE := decode_epsilon _ _ he
          have hD := decode_epsilon _ _ hd
          have he0 : 0 ≤ e := by
            have hh := h1.2.1
            rw [hE] at hh
            exact_mod_cast hh
          have hd0 : 0 ≤ d := by
            have hh := h2.2.1
            rw [hD] at hh
            exact_mod_cast hh
          refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),
            (show (0 : EReal) ≤ (((e+d : Rat) : ℝ) : EReal) by
              exact_mod_cast add_nonneg he0 hd0).trans (Numerics.roundUp_sound _),?_⟩
          intro b hb
          have hle : ((e+d : Rat) : ℝ) ≤ b := by
            exact_mod_cast (Numerics.roundUp_sound (e+d)).trans hb
          have ha' : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
          rw [renyiMoment_product p q r s a hf.1 hg.1]
          calc
            _ ≤ ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(e : ℝ))) *
                ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(d : ℝ))) :=
              mul_le_mul' (h1.2.2 e hE.le) (h2.2.2 d hD.le)
            _ = ENNReal.ofReal (Real.exp (((a : ℝ)-1)*((e+d : Rat) : ℝ))) := by
              rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
              congr 2
              push_cast
              ring
            _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr ha'.le)))

/-- The total positive part of the signed likelihood-ratio difference is
    bounded by the approximate-DP slack, by choosing its positive support. -/
private theorem hockeyStick_le (p q : Law A) (hq : q.IsProbability)
    (c k : ℝ≥0∞) (hc : c ≠ ∞)
    (h : ∀ event, p.mass event ≤ c*q.mass event+k) :
    (∑' x, (p x-c*q x)) ≤ k := by
  classical
  let event : A → Bool := fun x => decide (c*q x < p x)
  have hmass : p.mass event = (∑' x, (p x-c*q x))+c*q.mass event := by
    unfold Law.mass
    rw [← ENNReal.tsum_mul_left,← tsum_add]
    apply tsum_congr
    intro x
    by_cases hx : c*q x < p x
    · simp only [event,decide_eq_true hx,if_true]
      exact (tsub_add_cancel_of_le hx.le).symm
    · simp [event,hx,tsub_eq_zero_of_le (le_of_not_gt hx)]
  have hqfin : q.mass event ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (q.mass_le_one_of_probability hq event)
  have hh := h event
  rw [hmass,add_comm (c*q.mass event) k] at hh
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top hc hqfin)).mp hh

/-- Independent products retain the clipped good mass in the cross terms. -/
private theorem hockeyStick_product (p q : Law A) (r s : Law B)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hr : r.IsProbability) (hs : s.IsProbability)
    (c d k l : ℝ≥0∞) (hc : c ≠ ∞) (hd : d ≠ ∞)
    (hk : k ≤ 1) (hl : l ≤ 1)
    (h1 : ∀ event, p.mass event ≤ c*q.mass event+k)
    (h2 : ∀ event, r.mass event ≤ d*s.mass event+l) (event : A × B → Bool) :
    (p.product r).mass event ≤ (c*d)*(q.product s).mass event+(k+(1-k)*l) := by
  let u (x : A) := min (p x) (c*q x)
  let v (y : B) := min (r y) (d*s y)
  let ep (x : A) := p x-c*q x
  let er (y : B) := r y-d*s y
  have splitMin (a b : ℝ≥0∞) : a = min a b+(a-b) := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab,tsub_eq_zero_of_le hab,add_zero]
    · rw [min_eq_right hba,add_comm,tsub_add_cancel_of_le hba]
  have point (x : A) (y : B) : p x*r y ≤
      (c*d)*(q x*s y)+(ep x*r y+u x*er y) := by
    calc
      _ = (u x+ep x)*r y := by rw [← show p x = u x+ep x from splitMin _ _]
      _ = u x*v y+(ep x*r y+u x*er y) := by
        rw [add_mul,show u x*r y = u x*v y+u x*er y from by
          rw [← mul_add,← show r y = v y+er y from splitMin _ _]]
        ac_rfl
      _ ≤ (c*q x)*(d*s y)+(ep x*r y+u x*er y) :=
        add_le_add (mul_le_mul' (min_le_right _ _) (min_le_right _ _))
          le_rfl
      _ = _ := by ac_rfl
  have hsum : (∑' x, ep x)+(∑' x, u x) = 1 := by
    calc
      _ = ∑' x, p x := by
        rw [← tsum_add]
        apply tsum_congr
        intro x
        exact (add_comm _ _).trans (splitMin _ _).symm
      _ = 1 := hp
  have hk' : k+(1-k) = 1 := by rw [add_comm,tsub_add_cancel_of_le hk]
  have hl' : (1-l)+l = 1 := tsub_add_cancel_of_le hl
  have hres : (∑' x, ep x)+(∑' x, u x)*(∑' y, er y) ≤ k+(1-k)*l := by
    calc
      _ ≤ (∑' x, ep x)+(∑' x, u x)*l :=
        add_le_add le_rfl (mul_le_mul' le_rfl (hockeyStick_le r s hs d l hd h2))
      _ = (∑' x, ep x)*(1-l)+l := by
        calc
          _ = (∑' x, ep x)*(1-l)+((∑' x, ep x)+(∑' x, u x))*l := by
            rw [add_mul,← add_assoc,← mul_add,hl',mul_one]
          _ = _ := by rw [hsum,one_mul]
      _ ≤ k*(1-l)+l :=
        add_le_add (mul_le_mul' (hockeyStick_le p q hq c k hc h1) le_rfl) le_rfl
      _ = k+(1-k)*l := by
        calc
          _ = k*(1-l)+(k+(1-k))*l := by rw [hk',one_mul]
          _ = _ := by rw [add_mul,← add_assoc,← mul_add,hl',mul_one]
  calc
    _ ≤ ∑' ab : A × B, ((c*d)*(if event ab then q ab.1*s ab.2 else 0)+
        (ep ab.1*r ab.2+u ab.1*er ab.2)) := by
      unfold Law.mass
      apply tsum_le_tsum
      intro ab
      cases he : event ab
      · simp [he]
      · simpa [he,Law.product] using point ab.1 ab.2
    _ = (c*d)*(q.product s).mass event+
        ((∑' x, ep x)*(∑' y, r y)+(∑' x, u x)*(∑' y, er y)) := by
      rw [tsum_add,ENNReal.tsum_mul_left,tsum_add]
      congr 1
      congr 1 <;> rw [tsum_prod'] <;>
        simp only [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
    _ ≤ _ := by
      rw [hr,mul_one]
      exact add_le_add le_rfl hres

def ApproxDP.product (b c : ApproxDP) : Option ApproxDP := do
  let e ← Model.toRat? b.epsilon
  let f ← Model.toRat? c.epsilon
  return ⟨Numerics.roundUp (e+f),productSlack b.delta c.delta⟩

theorem ApproxDP.product_sound (b c out : ApproxDP) (p q : Law A) (r s : Law B)
    (hb : b.Holds p q) (hc : c.Holds r s)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hr : r.IsProbability) (hs : s.IsProbability)
    (ho : b.product c = some out) : out.Holds (p.product r) (q.product s) := by
  unfold ApproxDP.product at ho
  cases he : Model.toRat? b.epsilon with
  | none => simp [he] at ho
  | some e =>
    cases hf : Model.toRat? c.epsilon with
    | none => simp [he,hf] at ho
    | some f =>
      have hout : ⟨Numerics.roundUp (e+f),productSlack b.delta c.delta⟩ = out := by
        simpa [he,hf] using ho
      subst out
      have hE := decode_epsilon _ _ he
      have hF := decode_epsilon _ _ hf
      have he0 : 0 ≤ e := by
        have h := hb.2.1
        rw [hE] at h
        exact_mod_cast h
      have hf0 : 0 ≤ f := by
        have h := hc.2.1
        rw [hF] at h
        exact_mod_cast h
      have hb0 : 0 ≤ b.delta := hb.2.2.1
      have hb1 : b.delta ≤ 1 := hb.2.2.2.1
      have hc0 : 0 ≤ c.delta := hc.2.2.1
      have hc1 : c.delta ≤ 1 := hc.2.2.2.1
      have hd0 : 0 ≤ productSlack b.delta c.delta := by
        unfold productSlack
        nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hc1)]
      have hd1 : productSlack b.delta c.delta ≤ 1 := by
        unfold productSlack
        nlinarith [mul_nonneg (sub_nonneg.mpr hb1) (sub_nonneg.mpr hc1)]
      refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),
        (show (0 : EReal) ≤ (((e+f : Rat) : ℝ) : EReal) by
          exact_mod_cast add_nonneg he0 hf0).trans (Numerics.roundUp_sound _),
        hd0,hd1,?_⟩
      intro t ht event
      have ht' : ((e+f : Rat) : ℝ) ≤ t := by
        exact_mod_cast (Numerics.roundUp_sound (e+f)).trans ht
      have h := hockeyStick_product p q r s hp hq hr hs
        (ENNReal.ofReal (Real.exp (e : ℝ))) (ENNReal.ofReal (Real.exp (f : ℝ)))
        (slack b.delta) (slack c.delta) (by simp) (by simp)
        (by simpa [slack] using ENNReal.ofReal_le_ofReal (show (b.delta : ℝ) ≤ 1 by exact_mod_cast hb1))
        (by simpa [slack] using ENNReal.ofReal_le_ofReal (show (c.delta : ℝ) ≤ 1 by exact_mod_cast hc1))
        (hb.2.2.2.2 e hE.le) (hc.2.2.2.2 f hF.le) event
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add] at h
      have hexp : Real.exp ((e : ℝ)+(f : ℝ)) ≤ Real.exp t :=
        Real.exp_le_exp.mpr (by exact_mod_cast ht')
      have hslack : slack b.delta+(1-slack b.delta)*slack c.delta =
          slack (productSlack b.delta c.delta) := by
        unfold slack
        have hb' : 0 ≤ (b.delta : ℝ) := by exact_mod_cast hb0
        have hc' : 0 ≤ (c.delta : ℝ) := by exact_mod_cast hc0
        have hb1' : (b.delta : ℝ) ≤ 1 := by exact_mod_cast hb1
        have hsub : 1-ENNReal.ofReal (b.delta : ℝ) = ENNReal.ofReal (1-(b.delta : ℝ)) := by
          rw [ENNReal.ofReal_sub _ hb',ENNReal.ofReal_one]
        rw [hsub,← ENNReal.ofReal_mul (sub_nonneg.mpr hb1'),
          ← ENNReal.ofReal_add hb' (mul_nonneg (sub_nonneg.mpr hb1') hc')]
        congr 1
        unfold productSlack
        push_cast
        ring
      rw [hslack] at h
      exact h.trans (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hexp) le_rfl) le_rfl)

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

/-- Reuse an exact representation when present, then native approximate
    Rényi or a linear curve with the same zCDP mixture slack. -/
def DirectionalGuarantee.compositionRenyi (g : DirectionalGuarantee) : Option RenyiRepresentation :=
  match g.exactRenyi with
  | some c => some ⟨c,0,none⟩
  | none => g.renyi.orElse (fun _ => g.zcdp.map fun z => ⟨linearRenyi 0 z.rho,z.delta,none⟩)

theorem DirectionalGuarantee.compositionRenyi_sound (g : DirectionalGuarantee) (p q : Law A)
    (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability)
    (b : RenyiRepresentation) (hb : g.compositionRenyi = some b) : b.Holds p q := by
  unfold DirectionalGuarantee.compositionRenyi at hb
  cases he : g.exactRenyi with
  | some c =>
    have hh : b = ⟨c,0,none⟩ := by simpa [he] using hb.symm
    subst b
    change WithMixture 0 p q (RenyiCoreHolds c)
    exact ⟨le_rfl,by decide,by simpa using g.exactRenyi_sound p q hg hp hq c he⟩
  | none =>
    cases hr : g.renyi with
    | some c =>
      have hh : b = c := by simpa [he,hr] using hb.symm
      subst b
      exact hg.2.2.1 c hr
    | none =>
      cases hz : g.zcdp with
      | none => simp [he,hr,hz] at hb
      | some z =>
        have hh : b = ⟨linearRenyi 0 z.rho,z.delta,none⟩ := by simpa [he,hr,hz] using hb.symm
        subst b
        have h := hg.2.2.2.1 z hz
        apply WithMixture.imp z.delta p q (ZCDP.Holds z.rho) _ h.2
        intro pg qg hz
        apply linearRenyi_sound pg qg 0 z.rho le_rfl hz.1 hz.2.1
        intro a ha
        simpa only [Rat.cast_zero,zero_add] using
          (show (∑' x, pg x^a*qg x^(1-a)) ≤
            ENNReal.ofReal (Real.exp ((a-1)*((z.rho : ℝ)*a))) from by
              rw [show (a-1)*((z.rho : ℝ)*a) = (z.rho : ℝ)*a*(a-1) by ring]
              exact hz.2.2 a ha)

/-- Compose common representations, embedding pure DP and zCDP in Rényi
    curves without discarding positive mixture slack. -/
def DirectionalGuarantee.product (g h : DirectionalGuarantee) : DirectionalGuarantee :=
  { approxDP := do
      let b ← g.approxDP
      let c ← h.approxDP
      b.product c
    renyi :=
      -- When neither input has a pure-DP or native Rényi certificate,
      -- the direct zCDP sum already represents their entire Rényi bound.
      if g.approxDP.isNone && h.approxDP.isNone && g.renyi.isNone && h.renyi.isNone then none
      else do
        let f ← g.compositionRenyi
        let k ← h.compositionRenyi
        some ⟨productRenyi f.curve k.curve,productSlack f.delta k.delta,none⟩
    zcdp := do
      let a ← g.zcdp
      let b ← h.zcdp
      some ⟨a.rho+b.rho,productSlack a.delta b.delta⟩ }

theorem DirectionalGuarantee.product_sound (p q : Law A) (r s : Law B)
    (g h : DirectionalGuarantee) (hg : g.Holds p q) (hh : h.Holds r s)
    (hp : p.IsProbability) (hq : q.IsProbability) (hr : r.IsProbability) (hs : s.IsProbability) :
    (g.product h).Holds (p.product r) (q.product s) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro b hb
    cases he : g.approxDP with
    | none => simp [DirectionalGuarantee.product,he] at hb
    | some c =>
      cases hf : h.approxDP with
      | none => simp [DirectionalGuarantee.product,he,hf] at hb
      | some d =>
        exact ApproxDP.product_sound c d b p q r s (hg.1 c he) (hh.1 d hf)
          hp hq hr hs (by simpa [DirectionalGuarantee.product,he,hf] using hb)
  · intro b hb; contradiction
  · intro b hb
    by_cases hredundant : (g.approxDP.isNone && h.approxDP.isNone && g.renyi.isNone && h.renyi.isNone) = true
    · simp [DirectionalGuarantee.product,hredundant] at hb
    · cases hf : g.compositionRenyi with
      | none => simp [DirectionalGuarantee.product,hredundant,hf] at hb
      | some f =>
        cases hk : h.compositionRenyi with
        | none => simp [DirectionalGuarantee.product,hredundant,hf,hk] at hb
        | some k =>
          have he : b = ⟨productRenyi f.curve k.curve,productSlack f.delta k.delta,none⟩ := by
            simpa [DirectionalGuarantee.product,hredundant,hf,hk] using hb.symm
          subst b
          exact WithMixture.product _ _ p q r s _ _ _
            (g.compositionRenyi_sound p q hg hp hq f hf)
            (h.compositionRenyi_sound r s hh hr hs k hk) hp hq hr hs
            (fun pg qg rg sg h1 h2 => productRenyi_sound f.curve k.curve pg qg rg sg h1 h2)
  · intro b hb
    cases he : g.zcdp with
    | none => simp [DirectionalGuarantee.product,he] at hb
    | some u =>
      cases hf : h.zcdp with
      | none => simp [DirectionalGuarantee.product,he,hf] at hb
      | some v =>
        have hbe : b = ⟨u.rho+v.rho,productSlack u.delta v.delta⟩ := by
          simpa [DirectionalGuarantee.product,he,hf] using hb.symm
        subst b
        have hu := hg.2.2.2.1 u he
        have hv := hh.2.2.2.1 v hf
        exact ⟨add_nonneg hu.1 hv.1, WithMixture.product _ _ p q r s _ _ _ hu.2 hv.2 hp hq hr hs
          (fun pg qg rg sg h1 h2 => ZCDP.product u.rho v.rho pg qg rg sg h1 h2)⟩
  · intro b hb; contradiction

/-- A privacy map supplies both ordered bounds at the same input distance.
    Each direction retains its own approximate-Rényi mixture witness. -/
structure PrivacyGuarantee where
  forward : DirectionalGuarantee
  reverse : DirectionalGuarantee

def PrivacyGuarantee.Holds (g : PrivacyGuarantee) (p q : Law A) : Prop :=
  g.forward.Holds p q ∧ g.reverse.Holds q p

def PrivacyGuarantee.symmetric (g : DirectionalGuarantee) : PrivacyGuarantee := ⟨g,g⟩

def PrivacyGuarantee.pureDP (eps : Numerics.Binary64) : PrivacyGuarantee :=
  .symmetric (DirectionalGuarantee.pureDP eps)

def PrivacyGuarantee.zCDP (rho : Rat) : PrivacyGuarantee :=
  .symmetric (DirectionalGuarantee.zCDP rho)

theorem PrivacyGuarantee.pureDP_sound (eps : Numerics.Binary64) (p q : Law A)
    (h : MaxDivergence.Holds eps p q) (hr : MaxDivergence.Holds eps q p) :
    (PrivacyGuarantee.pureDP eps).Holds p q :=
  ⟨DirectionalGuarantee.pureDP_sound _ _ _ h,DirectionalGuarantee.pureDP_sound _ _ _ hr⟩

theorem PrivacyGuarantee.zCDP_sound (rho : Rat) (p q : Law A)
    (h : ZCDP.Holds rho p q) (hr : ZCDP.Holds rho q p) :
    (PrivacyGuarantee.zCDP rho).Holds p q :=
  ⟨DirectionalGuarantee.zCDP_sound _ _ _ h,DirectionalGuarantee.zCDP_sound _ _ _ hr⟩

def PrivacyGuarantee.product (g h : PrivacyGuarantee) : PrivacyGuarantee :=
  ⟨g.forward.product h.forward,g.reverse.product h.reverse⟩

theorem PrivacyGuarantee.product_sound (p q : Law A) (r s : Law B)
    (g h : PrivacyGuarantee) (hg : g.Holds p q) (hh : h.Holds r s)
    (hp : p.IsProbability) (hq : q.IsProbability) (hr : r.IsProbability) (hs : s.IsProbability) :
    (g.product h).Holds (p.product r) (q.product s) :=
  ⟨DirectionalGuarantee.product_sound p q r s _ _ hg.1 hh.1 hp hq hr hs,
    DirectionalGuarantee.product_sound q p s r _ _ hg.2 hh.2 hq hp hs hr⟩

def PrivacyGuarantee.allowsZCDP (g : PrivacyGuarantee) (rho : Rat) : Bool :=
  g.forward.allowsZCDP rho && g.reverse.allowsZCDP rho

theorem PrivacyGuarantee.allowsZCDP_sound (g : PrivacyGuarantee) (rho : Rat) (p q : Law A)
    (hg : g.Holds p q) (h : g.allowsZCDP rho = true) :
    ZCDP.Holds rho p q ∧ ZCDP.Holds rho q p := by
  have h' : g.forward.allowsZCDP rho = true ∧ g.reverse.allowsZCDP rho = true := by
    simpa [PrivacyGuarantee.allowsZCDP] using h
  obtain ⟨hf,hr⟩ := h'
  exact ⟨g.forward.allowsZCDP_sound rho p q hg.1 hf,
    g.reverse.allowsZCDP_sound rho q p hg.2 hr⟩


/-- An accountant retains one certified batch at a fixed, public order grid.
    Its size is independent of the number of products composed. -/
structure RenyiTable (orders : Array Numerics.Binary64) where
  values : Vector Numerics.Binary64 orders.size
  delta : Rat

/-- A table certifies exactly the sampled batch, not unsampled orders. -/
def tableCurve (orders : Array Numerics.Binary64)
    (values : Vector Numerics.Binary64 orders.size) : Curve := fun xs =>
  if h : orders = xs then some (h ▸ values) else none

def RenyiTable.representation {orders : Array Numerics.Binary64}
    (t : RenyiTable orders) : RenyiRepresentation :=
  ⟨tableCurve orders t.values,t.delta,some orders⟩

def RenyiTable.Holds {orders : Array Numerics.Binary64}
    (t : RenyiTable orders) (p q : Law A) : Prop :=
  t.representation.Holds p q

def RenyiRepresentation.tabulate (b : RenyiRepresentation)
    (orders : Array Numerics.Binary64) : Option (RenyiTable orders) := do
  let ys ← b.curve orders
  return ⟨ys,b.delta⟩

theorem RenyiRepresentation.tabulate_sound (b : RenyiRepresentation)
    (orders : Array Numerics.Binary64) (t : RenyiTable orders)
    (p q : Law A) (hb : b.Holds p q) (ht : b.tabulate orders = some t) :
    t.Holds p q := by
  cases hy : b.curve orders with
  | none => simp [RenyiRepresentation.tabulate,hy] at ht
  | some ys =>
    have he : (⟨ys,b.delta⟩ : RenyiTable orders) = t := by
      simpa [RenyiRepresentation.tabulate,hy] using ht
    subst t
    apply WithMixture.imp _ p q _ _ hb
    intro pg qg hg
    refine ⟨hg.1,?_⟩
    intro xs vs hv i a ha ha1
    by_cases hx : orders = xs
    · subst xs
      have hvs : ys = vs := by simpa [RenyiTable.representation,tableCurve] using hv
      subst vs
      exact hg.2 orders ys hy i a ha ha1
    · simp [RenyiTable.representation,tableCurve,hx] at hv

/-- Independent composition state: direct certificates remain in their
    native representation, while an RDP curve is retained only as a table.
    An unavailable table provides no certificate. -/
structure DirectionalAccountant (orders : Array Numerics.Binary64) where
  approxDP : Option ApproxDP := none
  zcdp : Option ZCDPRepresentation := none
  renyi : Option (RenyiTable orders) := none

def DirectionalAccountant.direct {orders : Array Numerics.Binary64}
    (a : DirectionalAccountant orders) : DirectionalGuarantee :=
  { approxDP := a.approxDP, zcdp := a.zcdp }

def DirectionalAccountant.representation {orders : Array Numerics.Binary64}
    (a : DirectionalAccountant orders) : DirectionalGuarantee :=
  { a.direct with renyi := a.renyi.map RenyiTable.representation }

def DirectionalAccountant.Holds {orders : Array Numerics.Binary64}
    (a : DirectionalAccountant orders) (p q : Law A) : Prop :=
  a.representation.Holds p q

/-- Preserve the native direct certificates, tabulate only native RDP.
    If a callback rejects the grid, discard that certificate. -/
def DirectionalGuarantee.accountant (g : DirectionalGuarantee)
    (orders : Array Numerics.Binary64) : DirectionalAccountant orders :=
  ⟨g.approxDP,g.zcdp,g.renyi.bind (·.tabulate orders)⟩

theorem DirectionalGuarantee.accountant_sound (g : DirectionalGuarantee)
    (orders : Array Numerics.Binary64) (p q : Law A) (hg : g.Holds p q) :
    (g.accountant orders).Holds p q := by
  refine ⟨hg.1,?_,?_,hg.2.2.2.1,?_⟩
  · intro b hb; contradiction
  · intro b hb
    cases hr : g.renyi with
    | none =>
      simp [DirectionalAccountant.representation,DirectionalGuarantee.accountant,hr] at hb
    | some r =>
      cases ht : r.tabulate orders with
      | none =>
        simp [DirectionalAccountant.representation,DirectionalGuarantee.accountant,hr,ht] at hb
      | some t =>
        have he : t.representation = b := by
          simpa [DirectionalAccountant.representation,DirectionalGuarantee.accountant,hr,ht] using hb
        subst b
        exact r.tabulate_sound orders t p q (hg.2.2.1 r hr) ht
  · intro b hb; contradiction

/-- Compose and immediately discard the temporary callback. Its inputs
    consist of at most one stored table and the incoming guarantee. -/
def DirectionalAccountant.add {orders : Array Numerics.Binary64}
    (a : DirectionalAccountant orders) (g : DirectionalGuarantee) :
    DirectionalAccountant orders :=
  (a.representation.product g).accountant orders

theorem DirectionalAccountant.add_sound {orders : Array Numerics.Binary64}
    (a : DirectionalAccountant orders) (g : DirectionalGuarantee)
    (p q : Law A) (r s : Law B) (ha : a.Holds p q) (hg : g.Holds r s)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hr : r.IsProbability) (hs : s.IsProbability) :
    (a.add g).Holds (p.product r) (q.product s) :=
  (a.representation.product g).accountant_sound orders _ _
    (DirectionalGuarantee.product_sound p q r s _ _ ha hg hp hq hr hs)

structure MultiDPAccountant (orders : Array Numerics.Binary64) where
  forward : DirectionalAccountant orders
  reverse : DirectionalAccountant orders

def MultiDPAccountant.Holds {orders : Array Numerics.Binary64}
    (a : MultiDPAccountant orders) (p q : Law A) : Prop :=
  a.forward.Holds p q ∧ a.reverse.Holds q p

def PrivacyGuarantee.accountant (g : PrivacyGuarantee)
    (orders : Array Numerics.Binary64) : MultiDPAccountant orders :=
  ⟨g.forward.accountant orders,g.reverse.accountant orders⟩

theorem PrivacyGuarantee.accountant_sound (g : PrivacyGuarantee)
    (orders : Array Numerics.Binary64) (p q : Law A) (hg : g.Holds p q) :
    (g.accountant orders).Holds p q :=
  ⟨g.forward.accountant_sound orders p q hg.1,g.reverse.accountant_sound orders q p hg.2⟩

def MultiDPAccountant.add {orders : Array Numerics.Binary64}
    (a : MultiDPAccountant orders) (g : PrivacyGuarantee) : MultiDPAccountant orders :=
  ⟨a.forward.add g.forward,a.reverse.add g.reverse⟩

theorem MultiDPAccountant.add_sound {orders : Array Numerics.Binary64}
    (a : MultiDPAccountant orders) (g : PrivacyGuarantee)
    (p q : Law A) (r s : Law B) (ha : a.Holds p q) (hg : g.Holds r s)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hr : r.IsProbability) (hs : s.IsProbability) :
    (a.add g).Holds (p.product r) (q.product s) :=
  ⟨a.forward.add_sound g.forward p q r s ha.1 hg.1 hp hq hr hs,
    a.reverse.add_sound g.reverse q p s r ha.2 hg.2 hq hp hs hr⟩

def MultiDPAccountant.representation {orders : Array Numerics.Binary64}
    (a : MultiDPAccountant orders) : PrivacyGuarantee :=
  ⟨a.forward.representation,a.reverse.representation⟩

def MultiDPAccountant.product {orders : Array Numerics.Binary64}
    (a b : MultiDPAccountant orders) : MultiDPAccountant orders :=
  a.add b.representation

theorem MultiDPAccountant.product_sound {orders : Array Numerics.Binary64}
    (a b : MultiDPAccountant orders) (p q : Law A) (r s : Law B)
    (ha : a.Holds p q) (hb : b.Holds r s)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hr : r.IsProbability) (hs : s.IsProbability) :
    (a.product b).Holds (p.product r) (q.product s) :=
  a.add_sound b.representation p q r s ha hb hp hq hr hs

end OpenDP
