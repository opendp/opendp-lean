module

public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Addition
public import Mathlib.Analysis.MeanInequalities
public import OpenDP.Samplers
public import OpenDP.Numerics
public meta import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public meta import Mathlib.Probability.Distributions.Gaussian.Real
public meta import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public meta import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public meta import Mathlib.Analysis.Convex.SpecificFunctions.Basic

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

/-- Hölder on a fiber of a deterministic map. Extended nonnegative reals
    handle singular likelihood ratios without dividing by zero. -/
theorem renyiMoment_coarsen (p q : Law A) (a : ℝ) (ha : 1 < a)
    (hq : (∑' x,q x) ≠ ∞) :
    (∑' x,p x)^a*(∑' x,q x)^(1-a) ≤ ∑' x,p x^a*q x^(1-a) := by
  let Q := ∑' x,q x
  let M := ∑' x,p x^a*q x^(1-a)
  change (∑' x,p x)^a*Q^(1-a) ≤ M
  by_cases hm : M = ∞
  · rw [hm]
    exact le_top
  have ha0 : 0 < a := by linarith
  have ha1 : 1-a < 0 := by linarith
  have habs (x : A) (hx : q x = 0) : p x = 0 := by
    by_contra hp
    have hn : p x^a ≠ 0 := by
      intro hz
      rcases ENNReal.rpow_eq_zero_iff.mp hz with h | h
      · exact hp h.1
      · linarith [h.2]
    have hh : p x^a*q x^(1-a) = ∞ := by
      rw [hx,ENNReal.zero_rpow_of_neg ha1]
      simp [hn]
    exact hm (top_unique (hh ▸ (le_tsum (fun x => p x^a*q x^(1-a)) x)))
  by_cases hz : Q = 0
  · have hzero (x : A) : p x = 0 :=
      habs x (tsum_eq_zero_iff.mp hz x)
    simp [hzero,ENNReal.zero_rpow_of_pos ha0]
  let b : ℝ := a/(a-1)
  have hab : a.HolderConjugate b := .conjExponent ha
  let u (x : A) := (p x^a*q x^(1-a))^(1/a)
  let v (x : A) := q x^(1/b)
  have hpoint (x : A) : p x = u x*v x := by
    by_cases hqz : q x = 0
    · have hpz := habs x hqz
      simp [u,v,hqz,hpz,ha0]
    · have hqf : q x ≠ ∞ := ne_top_of_le_ne_top hq (le_tsum q x)
      have hpf : p x^a ≠ ∞ := by
        intro hp
        have hqpow : q x^(1-a) ≠ 0 := by
          intro he
          rcases ENNReal.rpow_eq_zero_iff.mp he with h | h
          · linarith [h.2]
          · exact hqf h.1
        have hh : p x^a*q x^(1-a) = ∞ := by rw [hp]; simp [hqpow]
        exact hm (top_unique (hh ▸ (le_tsum (fun x => p x^a*q x^(1-a)) x)))
      dsimp [u,v]
      rw [ENNReal.mul_rpow_of_ne_top hpf (ENNReal.rpow_ne_top_of_ne_zero hqz hqf),
        ← ENNReal.rpow_mul,← ENNReal.rpow_mul,
        show a*(1/a) = 1 by field_simp,
        ENNReal.rpow_one,mul_assoc,← ENNReal.rpow_add _ _ hqz hqf,
        show (1-a)*(1/a)+1/b = 0 by dsimp [b]; field_simp; ring,
        ENNReal.rpow_zero,mul_one]
  have hu (x : A) : u x^a = p x^a*q x^(1-a) := by
    dsimp [u]
    rw [← ENNReal.rpow_mul,one_div_mul_cancel (ne_of_gt ha0),ENNReal.rpow_one]
  have hv (x : A) : v x^b = q x := by
    dsimp [v]
    rw [← ENNReal.rpow_mul,one_div_mul_cancel hab.symm.ne_zero,ENNReal.rpow_one]
  have hsum : (∑' x,p x) ≤ M^(1/a)*Q^(1/b) := by
    rw [tsum_eq_iSup_sum]
    apply iSup_le
    intro t
    calc
      _ = ∑ x ∈ t,u x*v x := Finset.sum_congr rfl (fun x _ => hpoint x)
      _ ≤ (∑ x ∈ t,u x^a)^(1/a)*(∑ x ∈ t,v x^b)^(1/b) :=
        ENNReal.inner_le_Lp_mul_Lq t u v hab
      _ ≤ _ := by
        simp only [hu,hv]
        exact mul_le_mul' (ENNReal.rpow_le_rpow (sum_le_tsum t) (by positivity))
          (ENNReal.rpow_le_rpow (sum_le_tsum t) (by positivity : 0 ≤ 1/b))
  have hh := ENNReal.rpow_le_rpow hsum ha0.le
  rw [ENNReal.mul_rpow_of_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hm)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hq),
    ← ENNReal.rpow_mul,← ENNReal.rpow_mul,
    one_div_mul_cancel (ne_of_gt ha0),ENNReal.rpow_one,
    show (1/b)*a = a-1 by dsimp [b]; field_simp] at hh
  calc
    _ ≤ (M*Q^(a-1))*Q^(1-a) := mul_le_mul' hh le_rfl
    _ = M := by
      rw [mul_assoc,← ENNReal.rpow_add _ _ hz hq,show a-1+(1-a)=0 by ring,
        ENNReal.rpow_zero,mul_one]


/-- Pushforward is defined on mathematical laws, including mixture witnesses
    that need not have executable samplers. -/
noncomputable def Law.push (p : Law A) (f : A → B) : Law B :=
  fun b => by
    classical
    exact ∑' x, if f x = b then p x else 0

theorem Law.push_expectation (p : Law A) (f : A → B) (w : B → ℝ≥0∞) :
    (∑' b, p.push f b*w b) = ∑' x,p x*w (f x) := by
  classical
  unfold Law.push
  simp only [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  apply tsum_congr
  intro x
  rw [tsum_eq_single (f x)]
  · simp
  · intro b hb
    simp [Ne.symm hb]

theorem Law.push_probability (p : Law A) (hp : p.IsProbability) (f : A → B) :
    (p.push f).IsProbability := by
  simpa only [Law.IsProbability,mul_one] using
    (p.push_expectation f (fun _ => 1)).trans (by simpa only [mul_one] using (show (∑' x,p x) = 1 from hp))

theorem Law.push_mixture (d : Rat) (p q : Law A) (f : A → B) :
    (Law.mixture d p q).push f = Law.mixture d (p.push f) (q.push f) := by
  classical
  funext b
  unfold Law.push Law.mixture
  rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← tsum_add]
  apply tsum_congr
  intro x
  by_cases h : f x = b <;> simp [h]

theorem Law.push_mass_le_one (p : Law A) (hp : p.IsProbability) (f : A → B) (b : B) :
    p.push f b ≤ 1 :=
  (le_tsum (p.push f) b).trans (p.push_probability hp f).le

theorem renyiMoment_push_subprobability (p q : Law A) (hq : (∑' x,q x) ≤ 1)
    (f : A → B) (a : ℝ) (ha : 1 < a) :
    (∑' b, p.push f b^a*q.push f b^(1-a)) ≤ ∑' x,p x^a*q x^(1-a) := by
  classical
  have hfiber (b : B) :
      p.push f b^a*q.push f b^(1-a) ≤
        ∑' x, if f x = b then p x^a*q x^(1-a) else 0 := by
    let u : Law A := fun x => if f x = b then p x else 0
    let v : Law A := fun x => if f x = b then q x else 0
    have hv : (∑' x,v x) ≠ ∞ :=
      ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ∞)
        ((tsum_le_tsum (fun x => by dsimp [v]; split <;> simp)).trans hq)
    have he (x : A) : u x^a*v x^(1-a) =
        if f x = b then p x^a*q x^(1-a) else 0 := by
      by_cases h : f x = b <;> simp [u,v,h,show 0 < a by linarith]
    change (∑' x,u x)^a*(∑' x,v x)^(1-a) ≤ _
    simpa only [he] using renyiMoment_coarsen u v a ha hv
  calc
    _ ≤ ∑' b, ∑' x, if f x = b then p x^a*q x^(1-a) else 0 := tsum_le_tsum hfiber
    _ = _ := by
      rw [tsum_comm]
      apply tsum_congr
      intro x
      rw [tsum_eq_single (f x)]
      · simp
      · intro b hb
        simp [Ne.symm hb]

theorem renyiMoment_push (p q : Law A) (_hp : p.IsProbability) (hq : q.IsProbability)
    (f : A → B) (a : ℝ) (ha : 1 < a) :
    (∑' b, p.push f b^a*q.push f b^(1-a)) ≤ ∑' x,p x^a*q x^(1-a) :=
  renyiMoment_push_subprobability p q hq.le f a ha

/-- Pointwise multiplicative domination is preserved by deterministic postprocessing. -/
theorem Law.push_le_mul (p q : Law A) (f : A → B) (c : ℝ≥0∞)
    (h : ∀ a, p a ≤ c*q a) (b : B) :
    p.push f b ≤ c*q.push f b := by
  classical
  unfold Law.push
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro a
  by_cases he : f a = b
  · simpa only [he,ite_true] using h a
  · simp [he]

/-- Postprocessing also preserves the certificate for subprobability laws. -/
theorem ZCDP.push_subprobability (rho : Rat) (p q : Law A)
    (hp : (∑' x,p x) ≤ 1) (hq : (∑' x,q x) ≤ 1)
    (f : A → B) (h : ZCDP.Holds rho p q) :
    ZCDP.Holds rho (p.push f) (q.push f) := by
  have finite (r : Law A) (hr : (∑' x,r x) ≤ 1) (b : B) : r.push f b ≠ ∞ := by
    classical
    apply ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ∞)
    unfold Law.push
    exact (tsum_le_tsum (fun x => by split <;> simp)).trans hr
  exact ⟨h.1,fun b => ⟨finite p hp b,finite q hq b⟩,fun a ha =>
    (renyiMoment_push_subprobability p q hq f a ha).trans (h.2.2 a ha)⟩

theorem ZCDP.push (rho : Rat) (p q : Law A) (hp : p.IsProbability)
    (hq : q.IsProbability) (f : A → B) (h : ZCDP.Holds rho p q) :
    ZCDP.Holds rho (p.push f) (q.push f) :=
  ZCDP.push_subprobability rho p q hp.le hq.le f h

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
  · simp [hz,ho]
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

/-- Summation commutes with subtracting a dominated finite-mass function.
    Cancel the common finite mass rather than subtracting infinite sums. -/
theorem sum_dominated_residual (p g : A → ℝ≥0∞) (hg : (∑' a, g a) ≠ ∞)
    (h : ∀ a, g a ≤ p a) :
    (∑' a, (p a - g a)) = (∑' a, p a) - ∑' a, g a := by
  have he : (∑' a, g a) + (∑' a, (p a-g a)) = ∑' a, p a := by
    rw [← tsum_add]
    apply tsum_congr
    intro a
    rw [add_comm]
    exact tsub_add_cancel_of_le (h a)
  have hl : (∑' a, g a) ≤ ∑' a, p a := tsum_le_tsum h
  apply (ENNReal.add_right_inj hg).mp
  rw [he,add_comm (∑' a, g a),tsub_add_cancel_of_le hl]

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
  · simp [hz,ho]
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
  push_cast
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


theorem RenyiRepresentation.push (b : RenyiRepresentation) (p q : Law A)
    (hp : p.IsProbability) (hq : q.IsProbability) (f : A → B) (h : b.Holds p q) :
    b.Holds (p.push f) (q.push f) := by
  apply WithMixture.push b.delta p q f _ _ h hp hq
  intro u v hu hv hc
  refine ⟨fun z => ⟨ne_top_of_le_ne_top (by simp) (u.push_mass_le_one hu f z),
    ne_top_of_le_ne_top (by simp) (v.push_mass_le_one hv f z)⟩,?_⟩
  intro xs ys hy i a ha ha1
  have hh := hc.2 xs ys hy i a ha ha1
  refine ⟨hh.1,hh.2.1,?_⟩
  intro g hg
  exact (renyiMoment_push u v hu hv f (a : ℝ) (by exact_mod_cast ha1)).trans (hh.2.2 g hg)

theorem ZCDPRepresentation.push (b : ZCDPRepresentation) (p q : Law A)
    (hp : p.IsProbability) (hq : q.IsProbability) (f : A → B) (h : b.Holds p q) :
    b.Holds (p.push f) (q.push f) := by
  refine ⟨h.1,?_⟩
  apply WithMixture.push b.delta p q f _ _ h.2 hp hq
  exact fun u v hu hv hc => ZCDP.push _ u v hu hv f hc

theorem GDP.push (mu : Rat) (p q : Law A) (f : A → B) (h : GDP.Holds mu p q) :
    GDP.Holds mu (p.push f) (q.push f) := by
  refine ⟨h.1,?_⟩
  intro test ht t hp
  rw [Law.push_expectation] at hp ⊢
  exact h.2 (test ∘ f) (fun x => ht (f x)) t hp

theorem Compact.Sampler.map_law_push (p : Compact.Sampler A) (f : A → B) :
    (Compact.Sampler.map f p).law = Law.push p.law f := by
  classical
  funext b
  rw [Compact.Sampler.map,Compact.Sampler.law_bind]
  unfold Law.push
  apply tsum_congr
  intro x
  rw [Compact.Sampler.law_pure]
  by_cases h : f x = b <;> simp [h,Ne.symm]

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


/-- Round independent-event slack upward after each combination, keeping
    its rational representation bounded by binary64 precision. -/
def productSlackUpper (a b : Rat) : Rat :=
  min 1 ((Model.toRat? (Numerics.roundUp (productSlack a b))).getD 1)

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

theorem productSlackUpper_sound (a b : Rat)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    productSlack a b ≤ productSlackUpper a b ∧ productSlackUpper a b ≤ 1 := by
  have h := productSlack_bounds a b ha ha1 hb hb1
  unfold productSlackUpper
  refine ⟨le_min h.2 ?_, min_le_left _ _⟩
  cases he : Model.toRat? (Numerics.roundUp (productSlack a b)) with
  | none => simpa [he] using h.2
  | some v =>
    have hv := Numerics.roundUp_sound (productSlack a b)
    rw [decode_epsilon _ _ he] at hv
    have hv' : productSlack a b ≤ v := by exact_mod_cast hv
    simpa [he] using hv'

/-- Binary doubling avoids cancellation and rational denominator growth
    even for very small probabilities and large partition counts. -/
def repeatedSlackUpper (p : Rat) (n : Nat) : Rat :=
  if n = 0 then 0
  else
    let h := repeatedSlackUpper p (n/2)
    let d := productSlackUpper h h
    if n % 2 = 0 then d else productSlackUpper d p
termination_by n
decreasing_by omega

theorem repeatedSlackUpper_sound (p : Rat) (n : Nat) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    1-(1-p)^n ≤ repeatedSlackUpper p n ∧ repeatedSlackUpper p n ≤ 1 := by
  rw [repeatedSlackUpper]
  split
  next hn => simp [hn]
  next hn =>
    let e : Rat := 1-(1-p)^(n/2)
    let h := repeatedSlackUpper p (n/2)
    let d := productSlackUpper h h
    have hi : e ≤ h ∧ h ≤ 1 := repeatedSlackUpper_sound p (n/2) hp hp1
    have he : 0 ≤ e := sub_nonneg.mpr
      (pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith))
    have he1 : e ≤ 1 := by
      dsimp [e]
      have := pow_nonneg (sub_nonneg.mpr hp1) (n/2)
      linarith
    have hh : 0 ≤ h := he.trans hi.1
    have hd := productSlackUpper_sound h h hh hi.2 hh hi.2
    have hmono : productSlack e e ≤ d :=
      (productSlack_mono hi.1 hi.1 hi.2 hi.2).trans hd.1
    have hde : 0 ≤ d := (productSlack_bounds h h hh hi.2 hh hi.2).1.trans hd.1
    change 1-(1-p)^n ≤ (if n % 2 = 0 then d else productSlackUpper d p) ∧
      (if n % 2 = 0 then d else productSlackUpper d p) ≤ 1
    split
    next hm =>
      have hpow : (1-p)^n = (1-p)^(n/2)*(1-p)^(n/2) := by
        calc
          _ = (1-p)^(n/2+n/2) := by congr 1; omega
          _ = _ := pow_add _ _ _
      have heq : 1-(1-p)^n = productSlack e e := by
        rw [hpow]
        simp only [e,productSlack]
        ring
      exact ⟨heq.le.trans hmono,hd.2⟩
    next hm =>
      have hpow : (1-p)^n = (1-p)^(n/2)*(1-p)^(n/2)*(1-p) := by
        calc
          _ = (1-p)^(n/2+n/2+1) := by congr 1; omega
          _ = _ := by rw [pow_succ,pow_add]
      have heq : 1-(1-p)^n = productSlack (productSlack e e) p := by
        rw [hpow]
        simp only [e,productSlack]
        ring
      have hlast := productSlackUpper_sound d p hde hd.2 hp hp1
      exact ⟨heq.le.trans ((productSlack_mono hmono le_rfl hd.2 hp1).trans hlast.1),hlast.2⟩
termination_by n
decreasing_by omega

def ApproxDP.allows (b : ApproxDP) (g : DirectionalGuarantee) : Bool :=
  match Model.toRat? b.epsilon, g.approxDP with
  | some e, some c =>
    match Model.toRat? c.epsilon with
    | some e' => decide (0 ≤ e ∧ 0 ≤ b.delta ∧ b.delta ≤ 1 ∧ e' ≤ e ∧ c.delta ≤ b.delta)
    | none => false
  | _, _ => false

/-- Conservative log encoding of a delta bound. Only a successfully
    decoded nonpositive finite candidate can improve on log(1). -/
def profileLogBound (d : Rat) : Numerics.Binary64 :=
  if d ≤ 0 then Model.negInf FloatFormat.binary64
  else
    let v := Numerics.roundUp (Numerics.logUpper d)
    match Model.toRat? v with
    | some l => if l ≤ 0 then v else Model.posZero FloatFormat.binary64
    | none => Model.posZero FloatFormat.binary64

private theorem profileLogZero_sound (d : Rat) :
    Model.isNaN (Model.posZero FloatFormat.binary64) = false ∧
    Model.toEReal (Model.posZero FloatFormat.binary64) ≤ 0 ∧
    ∀ l : ℝ, Model.toEReal (Model.posZero FloatFormat.binary64) ≤ (l : EReal) →
      min 1 (slack d) ≤ ENNReal.ofReal (Real.exp l) := by
  have hz : Model.toEReal (Model.posZero FloatFormat.binary64) = 0 := by
    rw [Model.toEReal_eq_coe_toReal_of_isFinite _ (Model.isFinite_posZero _),Model.toReal_posZero]
    rfl
  refine ⟨by decide,hz.le,?_⟩
  intro l hl
  rw [hz] at hl
  have h : 0 ≤ l := by exact_mod_cast hl
  exact (min_le_left _ _).trans (by
    rw [← ENNReal.ofReal_one,← Real.exp_zero]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h))

theorem profileLogBound_sound (d : Rat) :
    Model.isNaN (profileLogBound d) = false ∧
    Model.toEReal (profileLogBound d) ≤ 0 ∧
    ∀ l : ℝ, Model.toEReal (profileLogBound d) ≤ (l : EReal) →
      min 1 (slack d) ≤ ENNReal.ofReal (Real.exp l) := by
  unfold profileLogBound
  split
  · rename_i h
    refine ⟨by decide,?_,?_⟩
    · rw [Model.toEReal_negInf _ (by decide)]
      exact bot_le
    · intro l _
      have h' : (d : ℝ) ≤ 0 := by exact_mod_cast h
      simp [slack,ENNReal.ofReal_eq_zero.mpr h']
  · rename_i h
    dsimp only
    split
    · rename_i l hl
      split
      · rename_i hle
        refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),?_,?_⟩
        · rw [decode_epsilon _ _ hl]
          exact_mod_cast hle
        · intro v hv
          have hlog : (Numerics.logUpper d : ℝ) ≤ v := by
            exact_mod_cast (Numerics.roundUp_sound _).trans hv
          exact (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal
            ((Numerics.logUpper_sound d (lt_of_not_ge h)).trans (Real.exp_le_exp.mpr hlog)))
      · exact profileLogZero_sound d
    · exact profileLogZero_sound d

/-- Construct a profile from certified bounds on the additive core, retaining
    the exact common slack rather than rounding it through a logarithm. -/
def Profile.ofDeltaWithSlack (d : Rat) (bound : Rat → Rat) : Profile :=
  ⟨fun xs => some (Vector.ofFn fun i =>
    match Model.toRat? xs[i.val] with
    | some e => profileLogBound (bound e)
    | none => Model.posZero FloatFormat.binary64),d⟩

set_option maxHeartbeats 1000000 in
theorem Profile.ofDeltaWithSlack_sound (d : Rat) (hd : 0 ≤ d) (hd1 : d ≤ 1) (bound : Rat → Rat) (p q : Law A)
    (hp : p.IsProbability)
    (hbound : ∀ e : Rat, 0 ≤ e → ∀ event,
      p.mass event ≤ ENNReal.ofReal (Real.exp (e : ℝ))*q.mass event+(slack d+slack (bound e))) :
    (Profile.ofDeltaWithSlack d bound).Holds p q := by
  unfold Profile.ofDeltaWithSlack Profile.Holds
  refine ⟨hd,hd1,?_⟩
  intro xs ys hys i _ hnonneg
  have hv := Option.some.inj hys
  subst ys
  let v : Numerics.Binary64 := match Model.toRat? xs[i.val] with
    | some e => profileLogBound (bound e)
    | none => Model.posZero FloatFormat.binary64
  change 0 ≤ Model.toEReal xs[i.val] at hnonneg
  have hv' : (Vector.ofFn (fun j : Fin xs.size => match Model.toRat? xs[j.val] with
    | some e => profileLogBound (bound e)
    | none => Model.posZero FloatFormat.binary64))[i] = v := by
      change (Vector.ofFn (fun j : Fin xs.size => match Model.toRat? xs[j.val] with
        | some e => profileLogBound (bound e)
        | none => Model.posZero FloatFormat.binary64))[i.val] = v
      rw [Vector.getElem_ofFn]
  rw [hv']
  change Model.isNaN v = false ∧ Model.toEReal v ≤ 0 ∧
    ∀ l : ℝ, Model.toEReal v ≤ (l : EReal) →
      (∀ eps : ℝ, Model.toEReal xs[i.val] ≤ (eps : EReal) → ∀ event,
        p.mass event ≤ ENNReal.ofReal (Real.exp eps)*q.mass event+
          (slack d+ENNReal.ofReal (Real.exp l))) ∧
      (∀ event, q.mass event = 0 → p.mass event ≤ slack d+ENNReal.ofReal (Real.exp l))
  cases he : Model.toRat? xs[i.val] with
  | none =>
    simp only [v,he]
    have hb := profileLogZero_sound 1
    refine ⟨hb.1,hb.2.1,?_⟩
    intro l hl
    constructor
    · intro eps _ event
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp l) := by
        simpa [slack] using hb.2.2 l hl
      exact (p.mass_le_one_of_probability hp event).trans (by
        exact h1.trans ((le_add_left le_rfl : ENNReal.ofReal (Real.exp l) ≤ slack d+ENNReal.ofReal (Real.exp l)).trans (le_add_left le_rfl)))
    · intro event h
      change q.mass event = 0 at h
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp l) := by
        simpa [slack] using hb.2.2 l hl
      exact (p.mass_le_one_of_probability hp event).trans (by
        exact h1.trans (le_add_left le_rfl))
  | some e =>
    simp only [v,he]
    have hE := decode_epsilon _ _ he
    have he0 : 0 ≤ e := by
      rw [hE] at hnonneg
      exact_mod_cast hnonneg
    let delta := bound e
    have hb := profileLogBound_sound delta
    refine ⟨hb.1,hb.2.1,?_⟩
    intro l hl
    constructor
    · intro eps hle event
      have heps : (e : ℝ) ≤ eps := by rw [hE] at hle; exact_mod_cast hle
      have hbound := hbound e he0 event
      change p.mass event ≤ ENNReal.ofReal (Real.exp (e : ℝ))*q.mass event+(slack d+slack delta) at hbound
      have hmin : p.mass event ≤ ENNReal.ofReal (Real.exp (e : ℝ))*q.mass event+(slack d+min 1 (slack delta)) := by
        rcases le_total (1 : ℝ≥0∞) (slack delta) with hh | hh
        · rw [min_eq_left hh]
          exact (p.mass_le_one_of_probability hp event).trans ((le_add_left le_rfl : (1 : ℝ≥0∞) ≤ slack d+1).trans (le_add_left le_rfl))
        · rw [min_eq_right hh]
          exact hbound
      change p.mass event ≤ ENNReal.ofReal (Real.exp eps)*q.mass event+
        (slack d+ENNReal.ofReal (Real.exp l))
      exact hmin.trans (add_le_add
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr heps)) le_rfl)
        (add_le_add le_rfl (hb.2.2 l hl)))
    · intro event h
      change q.mass event = 0 at h
      have hdelta : p.mass event ≤ slack d+slack delta := by
        simpa [h] using hbound e he0 event
      have hh : p.mass event ≤ slack d+min 1 (slack delta) := by
        rcases le_total (1 : ℝ≥0∞) (slack delta) with hh | hh
        · rw [min_eq_left hh]
          exact (p.mass_le_one_of_probability hp event).trans (le_add_left le_rfl)
        · rw [min_eq_right hh]
          exact hdelta
      exact hh.trans (add_le_add le_rfl (hb.2.2 l hl))


/-- Zero-slack specialization of the shared profile constructor. -/
def Profile.ofDelta (bound : Rat → Rat) : Profile :=
  Profile.ofDeltaWithSlack 0 bound

theorem Profile.ofDelta_sound (bound : Rat → Rat) (p q : Law A)
    (hp : p.IsProbability)
    (hbound : ∀ e : Rat, 0 ≤ e → ∀ event,
      p.mass event ≤ ENNReal.ofReal (Real.exp (e : ℝ))*q.mass event+slack (bound e)) :
    (Profile.ofDelta bound).Holds p q := by
  apply Profile.ofDeltaWithSlack_sound 0 (by decide) (by decide) bound p q hp
  intro e he event
  simpa [slack] using hbound e he event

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


/-- Lift an exact rational pointwise bound to the rounded public certificate. -/
theorem MaxDivergence.of_point_bound (e : Rat) (he : 0 ≤ e) (p q : Law A)
    (h : ∀ z, p z ≤ ENNReal.ofReal (Real.exp (e : ℝ)) * q z) :
    MaxDivergence.Holds (Numerics.roundUp e) p q := by
  apply MaxDivergence.of_exp_bound e he
  intro event
  apply Law.mass_le_mul
  exact h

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


/-- The logarithm of the cosh ratio is bounded by the corresponding
    quadratic difference. -/
private theorem coshRatio_le (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh b / Real.cosh a ≤ Real.exp ((b^2-a^2)/2) := by
  let f (x : ℝ) := x * Real.cosh x - Real.sinh x
  have hf (x : ℝ) : HasDerivAt f (x * Real.sinh x) x := by
    convert ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub
      (Real.hasDerivAt_sinh x) using 1
    all_goals first | rfl | (change x * Real.sinh x = 1 * Real.cosh x + x * Real.sinh x - Real.cosh x; ring)
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).hasDerivWithinAt)
      (fun x hx => mul_nonneg (Set.mem_Ici.mp (interior_subset hx))
        (Real.sinh_nonneg_iff.mpr (Set.mem_Ici.mp (interior_subset hx))))
  have hnonneg (x : ℝ) (hx : 0 ≤ x) : Real.sinh x ≤ x*Real.cosh x := by
    have h := hm (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
    simpa [f,sub_nonneg] using h
  let g (x : ℝ) := x^2/2 - Real.log (Real.cosh x)
  have hg (x : ℝ) : HasDerivAt g (x-Real.sinh x/Real.cosh x) x := by
    convert (((hasDerivAt_id x).pow 2).div_const 2).sub
      ((Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne') using 1
    all_goals first | rfl | (change x - Real.sinh x / Real.cosh x = (2 : ℝ) * x ^ (2 - 1 : Nat) * 1 / 2 - Real.sinh x / Real.cosh x; norm_num <;> ring)
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hg x).continuousAt.continuousWithinAt)
      (fun x _ => (hg x).hasDerivWithinAt)
      (fun x hx => sub_nonneg.mpr ((div_le_iff₀ (Real.cosh_pos x)).mpr
        (hnonneg x (Set.mem_Ici.mp (interior_subset hx)))))
  have h := hmono ha (ha.trans hab) hab
  change a^2/2-Real.log (Real.cosh a) ≤ b^2/2-Real.log (Real.cosh b) at h
  have hl : Real.log (Real.cosh b / Real.cosh a) ≤ (b^2-a^2)/2 := by
    rw [Real.log_div (Real.cosh_pos b).ne' (Real.cosh_pos a).ne']
    linarith
  rw [← Real.exp_log (div_pos (Real.cosh_pos b) (Real.cosh_pos a))]
  exact Real.exp_le_exp.mpr hl

/-- A two-sided pure-DP certificate implies zCDP with rho = epsilon²/2.
    Convexity of the power function bounds the moment by the two-point
    likelihood ratio with endpoints exp(-epsilon) and exp(epsilon). -/
theorem pureDP_zCDP (p q : Law A) (hp : p.IsProbability) (hq : q.IsProbability)
    (e : Rat) (he : 0 ≤ e)
    (h : ∀ event, p.mass event ≤ ENNReal.ofReal (Real.exp (e : ℝ))*q.mass event)
    (hr : ∀ event, q.mass event ≤ ENNReal.ofReal (Real.exp (e : ℝ))*p.mass event) :
    ZCDP.Holds (e^2/2) p q := by
  refine ⟨by positivity,fun x => ⟨p.point_ne_top hp x,q.point_ne_top hq x⟩,?_⟩
  intro a ha
  by_cases hz : e = 0
  · simpa [hz] using pureRenyiMoment p q hp hq e h a ha
  have he' : 0 < (e : ℝ) := by exact_mod_cast lt_of_le_of_ne he (Ne.symm hz)
  let c := Real.exp (e : ℝ)
  let l := Real.exp (-(e : ℝ))
  let u := Real.exp ((e : ℝ)*a)
  let v := Real.exp (-(e : ℝ)*a)
  let d := (u-v)/(c-l)
  let k := l*d-v
  have hc : 0 < c := Real.exp_pos _
  have hl : 0 < l := Real.exp_pos _
  have hcl : c*l = 1 := by dsimp [c,l]; rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hdif : 0 < c-l := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have huc : c^a = u := by
    dsimp [c,u]
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  have hvl : l^a = v := by
    dsimp [l,v]
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  have hd : 0 ≤ d := by
    apply div_nonneg _ hdif.le
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [he',ha]))
  have hk : 0 ≤ k := by
    have hmul : c*v ≤ l*u := by
      dsimp [c,v,l,u]
      rw [← Real.exp_add,← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [he',ha])
    dsimp [k,d]
    rw [← mul_div_assoc,sub_nonneg,le_div_iff₀ hdif]
    nlinarith only [hmul]
  have secant (r : ℝ) (hlo : l ≤ r) (hhi : r ≤ c) : r^a+k ≤ d*r := by
    let w := (c-r)/(c-l)
    let z := (r-l)/(c-l)
    have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hhi) hdif.le
    have hz' : 0 ≤ z := div_nonneg (sub_nonneg.mpr hlo) hdif.le
    have hsum : w+z = 1 := by dsimp [w,z]; field_simp; ring
    have hmix : w*l+z*c = r := by dsimp [w,z]; field_simp; ring
    have hcv := (convexOn_rpow ha.le).2
      (show l ∈ Set.Ici 0 from hl.le) (show c ∈ Set.Ici 0 from hc.le) hw hz' hsum
    change (w*l+z*c)^a ≤ w*l^a+z*c^a at hcv
    rw [hmix,hvl,huc] at hcv
    have hline : w*v+z*u = d*r-k := by
      dsimp [w,z,d,k]
      field_simp
      ring
    linarith only [hcv,hline]
  have hpoint (x : A) : p x^a*q x^(1-a)+ENNReal.ofReal k*q x ≤ ENNReal.ofReal d*p x := by
    have hpfin := p.point_ne_top hp x
    have hqfin := q.point_ne_top hq x
    have hpq := Law.point_le_mul p q (ENNReal.ofReal c) h x
    have hqp := Law.point_le_mul q p (ENNReal.ofReal c) hr x
    by_cases hq0 : q x = 0
    · have hp0 : p x = 0 := by
        rw [hq0,mul_zero] at hpq
        exact le_antisymm hpq bot_le
      simp [hp0,hq0,ENNReal.zero_rpow_of_pos (show 0 < a by linarith)]
    have hp0 : p x ≠ 0 := by
      intro hz'
      rw [hz',mul_zero] at hqp
      exact hq0 (le_antisymm hqp bot_le)
    have hp' := ENNReal.toReal_pos hp0 hpfin
    have hq' := ENNReal.toReal_pos hq0 hqfin
    have hpq' : (p x).toReal ≤ c*(q x).toReal := by
      simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hqfin) hpq
    have hqp' : (q x).toReal ≤ c*(p x).toReal := by
      simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hpfin) hqp
    let r := (p x).toReal/(q x).toReal
    have hlo : l ≤ r := (le_div_iff₀ hq').mpr (by
      calc
        _ ≤ l*(c*(p x).toReal) := mul_le_mul_of_nonneg_left hqp' hl.le
        _ = _ := by rw [← mul_assoc,mul_comm l c,hcl,one_mul])
    have hhi : r ≤ c := (div_le_iff₀ hq').mpr hpq'
    have hreal := mul_le_mul_of_nonneg_right (secant r hlo hhi) hq'.le
    have hmoment : r^a*(q x).toReal = (p x).toReal^a*(q x).toReal^(1-a) := by
      dsimp [r]
      rw [Real.div_rpow hp'.le hq'.le,Real.rpow_sub hq',Real.rpow_one]
      ring
    have hrq : r*(q x).toReal = (p x).toReal := by dsimp [r]; field_simp
    rw [add_mul,hmoment,mul_assoc d r,hrq] at hreal
    have hh := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (p x).toReal^a),
      ← ENNReal.ofReal_rpow_of_pos hp',← ENNReal.ofReal_rpow_of_pos hq',
      ENNReal.ofReal_toReal hpfin,ENNReal.ofReal_toReal hqfin,
      ENNReal.ofReal_mul hk,ENNReal.ofReal_toReal hqfin,
      ENNReal.ofReal_mul hd,ENNReal.ofReal_toReal hpfin] at hh
    exact hh
  have hsum : (∑' x, p x^a*q x^(1-a))+ENNReal.ofReal k ≤ ENNReal.ofReal d := by
    calc
      _ = ∑' x, (p x^a*q x^(1-a)+ENNReal.ofReal k*q x) := by
        rw [tsum_add,ENNReal.tsum_mul_left,hq,mul_one]
      _ ≤ ∑' x, ENNReal.ofReal d*p x := tsum_le_tsum hpoint
      _ = _ := by rw [ENNReal.tsum_mul_left,hp,mul_one]
  have hratio : d-k = (u+c*v)/(c+1) := by
    apply (eq_div_iff (show c+1 ≠ 0 by positivity)).2
    have hrel : (1-l)*(c+1) = c-l := by nlinarith only [hcl]
    have hdc : d*(c-l) = u-v := div_mul_cancel₀ _ hdif.ne'
    calc
      _ = d*((1-l)*(c+1))+v*(c+1) := by dsimp [k]; ring
      _ = _ := by rw [hrel,hdc]; ring
  let z := Real.exp ((e : ℝ)/2)
  have hzpos : 0 < z := Real.exp_pos _
  have hcz : c = z*z := by
    dsimp [c,z]; rw [← Real.exp_add]; congr 1 <;> ring
  have huz : u = Real.exp ((a-1/2)*(e : ℝ))*z := by
    dsimp [u,z]; rw [← Real.exp_add]; congr 1 <;> ring
  have hvz : c*v = Real.exp (-((a-1/2)*(e : ℝ)))*z := by
    dsimp [c,v,z]; rw [← Real.exp_add,← Real.exp_add]; congr 1 <;> ring
  have hcRatio : (u+c*v)/(c+1) =
      Real.cosh ((a-1/2)*(e : ℝ))/Real.cosh ((e : ℝ)/2) := by
    rw [huz,hvz,hcz,Real.cosh_eq,Real.cosh_eq,Real.exp_neg,Real.exp_neg]
    change _ = (_+_)/2 / ((z+z⁻¹)/2)
    field_simp [hzpos.ne',show z+z⁻¹ ≠ 0 by positivity,show z*z+1 ≠ 0 by positivity] <;> ring
  have hbound : d-k ≤ Real.exp (((e^2/2 : Rat) : ℝ)*a*(a-1)) := by
    rw [hratio,hcRatio]
    have hb := coshRatio_le ((e : ℝ)/2) ((a-1/2)*(e : ℝ))
      (by positivity) (by nlinarith)
    convert hb using 2 <;> push_cast <;> ring
  have hD : ENNReal.ofReal d ≤
      ENNReal.ofReal (Real.exp (((e^2/2 : Rat) : ℝ)*a*(a-1)))+ENNReal.ofReal k := by
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) hk]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact (ENNReal.add_le_add_iff_right (by simp)).mp (hsum.trans hD)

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

/-- Directed binary64 addition uses FloatLib's executable dyadic kernel.
    Nonfinite inputs and any NaN result conservatively return infinity. -/
def addRenyi (x y : Numerics.Binary64) : Numerics.Binary64 :=
  if Model.isFinite x && Model.isFinite y then
    let z := Model.add x y (mode := .up)
    if Model.isNaN z then Model.posInf FloatFormat.binary64 else z
  else Model.posInf FloatFormat.binary64

theorem addRenyi_finite (x y : Numerics.Binary64)
    (hx : Model.isFinite x = true) (hy : Model.isFinite y = true) :
    ((Model.toReal x+Model.toReal y : ℝ) : EReal) ≤ Model.toEReal (addRenyi x y) := by
  unfold addRenyi
  simp only [hx,hy,Bool.and_self,ite_true]
  split
  · rw [Model.toEReal_posInf _ (by decide)]
    exact le_top
  · exact Model.le_toEReal_add_up x y (by decide) hx hy

private theorem addRenyi_notNaN (x y : Numerics.Binary64) :
    Model.isNaN (addRenyi x y) = false := by
  unfold addRenyi
  split
  · dsimp only
    split
    · exact Model.isNaN_posInf _
    · rename_i h
      simpa using h
  · exact Model.isNaN_posInf _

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
      by_cases hfin : Model.isFinite u[i.val] = true ∧ Model.isFinite v[i.val] = true
      · obtain ⟨he,hd⟩ := hfin
        have hE := Model.toEReal_eq_coe_toReal_of_isFinite _ he
        have hD := Model.toEReal_eq_coe_toReal_of_isFinite _ hd
        have he0 : 0 ≤ Model.toReal u[i.val] := by
          have hh := h1.2.1
          rw [hE] at hh
          exact_mod_cast hh
        have hd0 : 0 ≤ Model.toReal v[i.val] := by
          have hh := h2.2.1
          rw [hD] at hh
          exact_mod_cast hh
        have hsum := addRenyi_finite u[i.val] v[i.val] he hd
        refine ⟨addRenyi_notNaN _ _,
          (show (0 : EReal) ≤ ((Model.toReal u[i.val]+Model.toReal v[i.val] : ℝ) : EReal) by
            exact_mod_cast add_nonneg he0 hd0).trans hsum,?_⟩
        intro b hb
        have hle : Model.toReal u[i.val]+Model.toReal v[i.val] ≤ b := by
          exact_mod_cast hsum.trans hb
        have ha' : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
        rw [renyiMoment_product p q r s a hf.1 hg.1]
        calc
          _ ≤ ENNReal.ofReal (Real.exp (((a : ℝ)-1)*Model.toReal u[i.val])) *
              ENNReal.ofReal (Real.exp (((a : ℝ)-1)*Model.toReal v[i.val])) :=
            mul_le_mul' (h1.2.2 _ hE.le) (h2.2.2 _ hD.le)
          _ = ENNReal.ofReal (Real.exp (((a : ℝ)-1)*
              (Model.toReal u[i.val]+Model.toReal v[i.val]))) := by
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
            congr 2
            ring
          _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr ha'.le)))
      · have hbad : (Model.isFinite u[i.val] && Model.isFinite v[i.val]) = false := by
          cases hu : Model.isFinite u[i.val] <;> cases hv : Model.isFinite v[i.val] <;> simp_all
        simp only [addRenyi,hbad,ite_false,Bool.false_eq_true]
        refine ⟨Model.isNaN_posInf _,?_ ,?_⟩
        · rw [Model.toEReal_posInf _ (by decide)]
          exact le_top
        · intro b hb
          rw [Model.toEReal_posInf _ (by decide)] at hb
          simp at hb

/-- The total positive part of the signed likelihood-ratio difference is
    bounded by the approximate-DP slack, by choosing its positive support. -/
theorem hockeyStick_le (p q : Law A) (hq : q.IsProbability)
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

/-- A dominating pair bounds the original hockey-stick curve at every
    finite likelihood-ratio threshold, including thresholds below one.
    This is the comparison needed for pessimistic PLD composition. -/
def Law.HockeyStickLE (p q : Law A) (u v : Law B) : Prop :=
  ∀ c : ℝ≥0∞, c ≠ ∞ →
    (∑' x, (p x-c*q x)) ≤ ∑' y, (u y-c*v y)

theorem Law.HockeyStickLE.scaled (p q : Law A) (u v : Law B)
    (h : Law.HockeyStickLE p q u v) (a b : ℝ≥0∞) (ha : a ≠ ∞) (hb : b ≠ ∞) :
    (∑' x, (a*p x-b*q x)) ≤ ∑' y, (a*u y-b*v y) := by
  by_cases hzero : a = 0
  · simp [hzero]
  have hc : b/a ≠ ∞ := ENNReal.div_ne_top hb hzero
  have hfactor : a*(b/a) = b := by
    rw [div_eq_mul_inv,← mul_assoc,mul_comm a b,mul_assoc,
      ENNReal.mul_inv_cancel hzero ha,mul_one]
  have hpoint (x y : ℝ≥0∞) :
      a*x-b*y = a*(x-(b/a)*y) := by
    rw [ENNReal.mul_sub (fun _ _ => ha),← mul_assoc,hfactor]
  simp only [hpoint,ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl (h _ hc)

/-- Hockey-stick domination is preserved by independent products. The
    proof uses conditional likelihood-ratio thresholds and is independent
    of how the dominating pair was obtained or discretized. -/
theorem Law.HockeyStickLE.product (p q : Law A) (u v : Law B)
    (r s : Law C) (w z : Law D)
    (h₁ : Law.HockeyStickLE p q u v) (h₂ : Law.HockeyStickLE r s w z)
    (hu : u.IsProbability) (hv : v.IsProbability)
    (hr : r.IsProbability) (hs : s.IsProbability) :
    Law.HockeyStickLE (p.product r) (q.product s) (u.product w) (v.product z) := by
  intro c hc
  have finite (a : Law C) (ha : a.IsProbability) (x : C) : a x ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) ((le_tsum a x).trans_eq ha)
  have finite' (a : Law B) (ha : a.IsProbability) (x : B) : a x ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) ((le_tsum a x).trans_eq ha)
  have hstep₁ (y : C) :
      (∑' x : A,(p x*r y-c*(q x*s y))) ≤
        ∑' x : B,(u x*r y-c*(v x*s y)) := by
    have h := Law.HockeyStickLE.scaled p q u v h₁ (r y) (c*s y)
      (finite r hr y) (ENNReal.mul_ne_top hc (finite s hs y))
    simpa only [mul_comm (r y),mul_assoc,mul_comm (s y)] using h
  have hstep₂ (x : B) :
      (∑' y : C,(u x*r y-c*(v x*s y))) ≤
        ∑' y : D,(u x*w y-c*(v x*z y)) := by
    have h := Law.HockeyStickLE.scaled r s w z h₂ (u x) (c*v x)
      (finite' u hu x) (ENNReal.mul_ne_top hc (finite' v hv x))
    simpa only [mul_assoc] using h
  simp only [Law.product]
  calc
    _ = ∑' y : C,∑' x : A,(p x*r y-c*(q x*s y)) := by
      rw [tsum_prod',tsum_comm]
    _ ≤ ∑' y : C,∑' x : B,(u x*r y-c*(v x*s y)) :=
      tsum_le_tsum hstep₁
    _ = ∑' x : B,∑' y : C,(u x*r y-c*(v x*s y)) := by rw [tsum_comm]
    _ ≤ ∑' x : B,∑' y : D,(u x*w y-c*(v x*z y)) :=
      tsum_le_tsum hstep₂
    _ = _ := by rw [tsum_prod']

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

/-- Convert only when both ordered pure-DP bounds are finite.
    Keep existing zCDP certificates, which may concern different mixtures. -/
def PrivacyGuarantee.withPureZCDP (g : PrivacyGuarantee) : PrivacyGuarantee :=
  match g.forward.pureBound,g.reverse.pureBound with
  | some e,some f =>
    let z : ZCDPRepresentation := ⟨(max e f)^2/2,0⟩
    ⟨{ g.forward with zcdp := g.forward.zcdp.orElse (fun _ => some z) },
      { g.reverse with zcdp := g.reverse.zcdp.orElse (fun _ => some z) }⟩
  | _,_ => g

theorem PrivacyGuarantee.withPureZCDP_sound (g : PrivacyGuarantee) (p q : Law A)
    (hg : g.Holds p q) (hp : p.IsProbability) (hq : q.IsProbability) :
    g.withPureZCDP.Holds p q := by
  cases hf : g.forward.pureBound with
  | none => simpa [PrivacyGuarantee.withPureZCDP,hf] using hg
  | some e =>
    cases hr : g.reverse.pureBound with
    | none => simpa [PrivacyGuarantee.withPureZCDP,hf,hr] using hg
    | some f =>
      obtain ⟨he,hevent⟩ := g.forward.pureBound_sound p q hg.1 e hf
      obtain ⟨hf0,hrevent⟩ := g.reverse.pureBound_sound q p hg.2 f hr
      let r := max e f
      have hr0 : 0 ≤ r := he.trans (le_max_left _ _)
      have h1 (event : A → Bool) :
          p.mass event ≤ ENNReal.ofReal (Real.exp (r : ℝ))*q.mass event :=
        (hevent event).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.mpr (by exact_mod_cast le_max_left e f))) le_rfl)
      have h2 (event : A → Bool) :
          q.mass event ≤ ENNReal.ofReal (Real.exp (r : ℝ))*p.mass event :=
        (hrevent event).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.mpr (by exact_mod_cast le_max_right e f))) le_rfl)
      have hfz := pureDP_zCDP p q hp hq r hr0 h1 h2
      have hrz := pureDP_zCDP q p hq hp r hr0 h2 h1
      have addCert (d : DirectionalGuarantee) (u v : Law A)
          (hd : d.Holds u v) (hz : ZCDP.Holds (r^2/2) u v) :
          ({ d with zcdp := d.zcdp.orElse (fun _ => some ⟨r^2/2,0⟩) } :
            DirectionalGuarantee).Holds u v := by
        cases h : d.zcdp with
        | some z =>
          refine ⟨hd.1,hd.2.1,hd.2.2.1,?_,hd.2.2.2.2⟩
          intro b hb
          exact hd.2.2.2.1 b (by simpa [h] using hb)
        | none =>
          refine ⟨hd.1,hd.2.1,hd.2.2.1,?_,hd.2.2.2.2⟩
          intro b hb
          have hb' : (⟨r^2/2,0⟩ : ZCDPRepresentation) = b := by simpa [h] using hb
          subst b
          exact (DirectionalGuarantee.zCDP_sound _ _ _ hz).2.2.2.1 _ rfl
      simpa [PrivacyGuarantee.withPureZCDP,hf,hr,PrivacyGuarantee.Holds,r] using
        And.intro (addCert g.forward p q hg.1 hfz) (addCert g.reverse q p hg.2 hrz)

/-- Ordinary products and stateful accounting derive the same certificates
    before composition. The accountant only changes the Rényi storage strategy. -/
def PrivacyGuarantee.product (g h : PrivacyGuarantee) : PrivacyGuarantee :=
  let g := g.withPureZCDP
  let h := h.withPureZCDP
  ⟨g.forward.product h.forward,g.reverse.product h.reverse⟩

theorem PrivacyGuarantee.product_sound (p q : Law A) (r s : Law B)
    (g h : PrivacyGuarantee) (hg : g.Holds p q) (hh : h.Holds r s)
    (hp : p.IsProbability) (hq : q.IsProbability) (hr : r.IsProbability) (hs : s.IsProbability) :
    (g.product h).Holds (p.product r) (q.product s) :=
  let hg := g.withPureZCDP_sound p q hg hp hq
  let hh := h.withPureZCDP_sound r s hh hr hs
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

end OpenDP
