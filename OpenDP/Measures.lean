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

theorem ZCDP.product (rho tau : Rat) (p q : Law A) (r s : Law B)
    (hp : ZCDP.Holds rho p q) (hr : ZCDP.Holds tau r s) :
    ZCDP.Holds (rho+tau) (p.product r) (q.product s) := by
  refine ⟨add_nonneg hp.1 hr.1,?_,?_⟩
  · intro ab
    exact ⟨ENNReal.mul_ne_top (hp.2.1 ab.1).1 (hr.2.1 ab.2).1,
      ENNReal.mul_ne_top (hp.2.1 ab.1).2 (hr.2.1 ab.2).2⟩
  · intro alpha ha
    calc
      _ = ∑' ab : A × B, (p ab.1 ^ alpha * q ab.1 ^ (1-alpha)) *
          (r ab.2 ^ alpha * s ab.2 ^ (1-alpha)) := by
        apply tsum_congr
        intro ab
        change (p ab.1 * r ab.2) ^ alpha * (q ab.1 * s ab.2) ^ (1-alpha) = _
        rw [ENNReal.mul_rpow_of_ne_top (hp.2.1 ab.1).1 (hr.2.1 ab.2).1,
          ENNReal.mul_rpow_of_ne_top (hp.2.1 ab.1).2 (hr.2.1 ab.2).2]
        ac_rfl
      _ = (∑' a, p a ^ alpha * q a ^ (1-alpha)) *
          (∑' b, r b ^ alpha * s b ^ (1-alpha)) := by
        rw [tsum_prod']
        simp only [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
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

def RenyiRepresentation.Holds (b : RenyiRepresentation) (p q : Law A) : Prop :=
  WithMixture b.delta p q fun p' q' =>
    (∀ a, p' a ≠ ∞ ∧ q' a ≠ ∞) ∧
    ∀ xs ys, b.curve xs = some ys → ∀ (i : Fin xs.size) (a : Rat),
      Model.toRat? xs[i] = some a → 1 < a →
      let y := ys[i]
      Model.isNaN y = false ∧ 0 ≤ Model.toEReal y ∧
      ∀ g : ℝ, Model.toEReal y ≤ (g : EReal) →
        (∑' x, p' x ^ (a : ℝ) * q' x ^ (1-(a : ℝ))) ≤
          ENNReal.ofReal (Real.exp (((a : ℝ)-1)*g))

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
structure PrivacyGuarantee where
  approxDP : Option ApproxDP := none
  profile : Option Profile := none
  renyi : Option RenyiRepresentation := none
  zcdp : Option ZCDPRepresentation := none
  gaussian : Option Rat := none

def OptionalHolds (o : Option T) (holds : T → Prop) : Prop :=
  ∀ b, o = some b → holds b

def PrivacyGuarantee.Holds (g : PrivacyGuarantee) (p q : Law A) : Prop :=
  OptionalHolds g.approxDP (fun b => b.Holds p q) ∧
  OptionalHolds g.profile (fun b => b.Holds p q) ∧
  OptionalHolds g.renyi (fun b => b.Holds p q) ∧
  OptionalHolds g.zcdp (fun b => b.Holds p q) ∧
  OptionalHolds g.gaussian (fun mu => GDP.Holds mu p q)

def PrivacyGuarantee.pureDP (eps : Numerics.Binary64) : PrivacyGuarantee :=
  { approxDP := some ⟨eps,0⟩ }

def PrivacyGuarantee.zCDP (rho : Rat) : PrivacyGuarantee :=
  { zcdp := some ⟨rho,0⟩ }

theorem PrivacyGuarantee.pureDP_sound (eps : Numerics.Binary64) (p q : Law A)
    (h : MaxDivergence.Holds eps p q) :
    (PrivacyGuarantee.pureDP eps).Holds p q := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro b hb
    have he : b = ⟨eps,0⟩ := (Option.some.inj hb).symm
    subst b
    exact ⟨h.1, h.2.1, le_rfl, (by change (0 : Rat) ≤ 1; decide), fun e he event => by
      simpa [slack] using h.2.2 e he event⟩
  all_goals intro b hb; contradiction

theorem PrivacyGuarantee.zCDP_sound (rho : Rat) (p q : Law A)
    (h : ZCDP.Holds rho p q) : (PrivacyGuarantee.zCDP rho).Holds p q := by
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


def ApproxDP.allows (b : ApproxDP) (g : PrivacyGuarantee) : Bool :=
  match Model.toRat? b.epsilon, g.approxDP with
  | some e, some c =>
    match Model.toRat? c.epsilon with
    | some e' => decide (0 ≤ e ∧ 0 ≤ b.delta ∧ b.delta ≤ 1 ∧ e' ≤ e ∧ c.delta ≤ b.delta)
    | none => false
  | _, _ => false

theorem ApproxDP.allows_sound (b : ApproxDP) (g : PrivacyGuarantee)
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

def PrivacyGuarantee.pureBound (g : PrivacyGuarantee) : Option Rat := do
  let b ← g.approxDP
  if b.delta = 0 then Model.toRat? b.epsilon else none

theorem PrivacyGuarantee.pureBound_sound (g : PrivacyGuarantee) (p q : Law A)
    (hg : g.Holds p q) (e : Rat) (he : g.pureBound = some e) :
    0 ≤ e ∧ ∀ event, p.mass event ≤ ENNReal.ofReal (Real.exp (e : ℝ)) * q.mass event := by
  cases hb : g.approxDP with
  | none => simp [PrivacyGuarantee.pureBound,hb] at he
  | some b =>
    by_cases hd : b.delta = 0
    · have hr : Model.toRat? b.epsilon = some e := by
        simpa [PrivacyGuarantee.pureBound,hb,hd] using he
      have h := hg.1 b hb
      have hreal := decode_epsilon _ _ hr
      refine ⟨?_,?_⟩
      · have hn := h.2.1
        rw [hreal] at hn
        exact_mod_cast hn
      · intro event
        simpa [hd,slack] using h.2.2.2.2 (e : ℝ) hreal.le event
    · simp [PrivacyGuarantee.pureBound,hb,hd] at he

def PrivacyGuarantee.zCDPBound (g : PrivacyGuarantee) : Option Rat := do
  let b ← g.zcdp
  if b.delta = 0 then some b.rho else none

theorem PrivacyGuarantee.zCDPBound_sound (g : PrivacyGuarantee) (p q : Law A)
    (hg : g.Holds p q) (rho : Rat) (h : g.zCDPBound = some rho) :
    ZCDP.Holds rho p q := by
  cases hb : g.zcdp with
  | none => simp [PrivacyGuarantee.zCDPBound,hb] at h
  | some b =>
    by_cases hd : b.delta = 0
    · have hr : b.rho = rho := by simpa [PrivacyGuarantee.zCDPBound,hb,hd] using h
      have hz := (hg.2.2.2.1 b hb).2.2.2
      simpa [hd,hr] using hz
    · simp [PrivacyGuarantee.zCDPBound,hb,hd] at h

/-- A direct rational budget check; no unproved conversion is attempted. -/
def PrivacyGuarantee.allowsZCDP (g : PrivacyGuarantee) (rho : Rat) : Bool :=
  match g.zCDPBound with
  | some r => decide (0 ≤ rho ∧ r ≤ rho)
  | none => false

theorem PrivacyGuarantee.allowsZCDP_sound (g : PrivacyGuarantee) (rho : Rat)
    (p q : Law A) (hg : g.Holds p q) (h : g.allowsZCDP rho = true) :
    ZCDP.Holds rho p q := by
  cases he : g.zCDPBound with
  | none => simp [PrivacyGuarantee.allowsZCDP,he] at h
  | some r =>
    have hv : 0 ≤ rho ∧ r ≤ rho := of_decide_eq_true (by
      simpa only [PrivacyGuarantee.allowsZCDP,he] using h)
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


/-- Initially compose only common exact pure-DP and zCDP certificates.
    Analytical curves and positive-slack composition are separate work. -/
def PrivacyGuarantee.product (g h : PrivacyGuarantee) : PrivacyGuarantee :=
  { approxDP := do
      let e ← g.pureBound
      let f ← h.pureBound
      some ⟨Numerics.roundUp (e+f),0⟩
    zcdp := do
      let rho ← g.zCDPBound
      let tau ← h.zCDPBound
      some ⟨rho+tau,0⟩ }

theorem PrivacyGuarantee.product_sound (p q : Law A) (r s : Law B)
    (g h : PrivacyGuarantee) (hg : g.Holds p q) (hh : h.Holds r s) :
    (g.product h).Holds (p.product r) (q.product s) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro b hb
    cases he : g.pureBound with
    | none => simp [PrivacyGuarantee.product,he] at hb
    | some e =>
      cases hf : h.pureBound with
      | none => simp [PrivacyGuarantee.product,he,hf] at hb
      | some f =>
        have hbe : b = ⟨Numerics.roundUp (e+f),0⟩ := by
          simpa [PrivacyGuarantee.product,he,hf] using hb.symm
        subst b
        apply (PrivacyGuarantee.pureDP_sound _ _ _ ?_).1 _ rfl
        obtain ⟨hne,hp⟩ := g.pureBound_sound p q hg e he
        obtain ⟨hnf,hr⟩ := h.pureBound_sound r s hh f hf
        apply MaxDivergence.of_exp_bound (e+f) (add_nonneg hne hnf)
        intro event
        apply Law.mass_le_mul _ _ _ _ event
        rintro ⟨a,b⟩
        have ha := Law.point_le_mul _ _ _ hp a
        have hb := Law.point_le_mul _ _ _ hr b
        change p a * r b ≤ _ * (q a * s b)
        calc
          _ ≤ (ENNReal.ofReal (Real.exp (e : ℝ)) * q a) *
              (ENNReal.ofReal (Real.exp (f : ℝ)) * s b) := mul_le_mul' ha hb
          _ = _ := by
            rw [Rat.cast_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
            ac_rfl
  · intro b hb; contradiction
  · intro b hb; contradiction
  · intro b hb
    cases he : g.zCDPBound with
    | none => simp [PrivacyGuarantee.product,he] at hb
    | some rho =>
      cases hf : h.zCDPBound with
      | none => simp [PrivacyGuarantee.product,he,hf] at hb
      | some tau =>
        have hbe : b = ⟨rho+tau,0⟩ := by
          simpa [PrivacyGuarantee.product,he,hf] using hb.symm
        subst b
        exact (PrivacyGuarantee.zCDP_sound _ _ _ (ZCDP.product rho tau p q r s
          (g.zCDPBound_sound p q hg rho he) (h.zCDPBound_sound r s hh tau hf))).2.2.2.1 _ rfl

  · intro b hb; contradiction

end OpenDP
