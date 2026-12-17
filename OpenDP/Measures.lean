module

public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Addition
public import Mathlib.Analysis.MeanInequalities
public import OpenDP.Measures.Certification
public import OpenDP.Probability.Divergence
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
    rw [renyiMoment_product p q r s alpha hp.2.1 hr.2.1]
    calc
      _ ≤ ENNReal.ofReal (Real.exp ((rho : ℝ)*alpha*(alpha-1))) *
          ENNReal.ofReal (Real.exp ((tau : ℝ)*alpha*(alpha-1))) :=
        mul_le_mul' (hp.2.2 alpha ha) (hr.2.2 alpha ha)
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,Rat.cast_add]
        congr 2
        ring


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

theorem DirectionalGuarantee.push_sound (g : DirectionalGuarantee)
    (p q : Law A) (f : A → B) (hg : g.Holds p q)
    (hp : p.IsProbability) (hq : q.IsProbability) :
    g.Holds (p.push f) (q.push f) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro b hb
    have h := hg.1 b hb
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
    intro e he event
    simpa only [Law.push_mass] using h.2.2.2.2 e he (event ∘ f)
  · intro b hb
    have h := hg.2.1 b hb
    refine ⟨h.1,h.2.1,?_⟩
    intro xs ys hy i hx hnonneg
    have hh := h.2.2 xs ys hy i hx hnonneg
    refine ⟨hh.1,hh.2.1,?_⟩
    intro l hl
    have hcert := hh.2.2 l hl
    constructor
    · intro e he event
      simpa only [Law.push_mass] using hcert.1 e he (event ∘ f)
    · intro event he
      have hz : Law.mass q (event ∘ f) = 0 := by
        simpa only [Law.push_mass] using he
      simpa only [Law.push_mass] using hcert.2 (event ∘ f) hz
  · intro b hb
    exact b.push p q hp hq f (hg.2.2.1 b hb)
  · intro b hb
    exact b.push p q hp hq f (hg.2.2.2.1 b hb)
  · intro b hb
    exact GDP.push b p q f (hg.2.2.2.2 b hb)

theorem PrivacyGuarantee.push_sound (g : PrivacyGuarantee)
    (p q : Law A) (f : A → B) (hg : g.Holds p q)
    (hp : p.IsProbability) (hq : q.IsProbability) :
    g.Holds (p.push f) (q.push f) :=
  ⟨g.forward.push_sound p q f hg.1 hp hq,g.reverse.push_sound q p f hg.2 hq hp⟩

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
  some (renyiOrderBatch xs fun _ a => Numerics.roundUp (intercept+slope*a))

theorem linearRenyi_sound (p q : Law A) (intercept slope : Rat)
    (hi : 0 ≤ intercept) (hs : 0 ≤ slope)
    (hf : ∀ x, p x ≠ ∞ ∧ q x ≠ ∞)
    (h : ∀ a : ℝ, 1 < a →
      (∑' x, p x^a*q x^(1-a)) ≤
        ENNReal.ofReal (Real.exp ((a-1)*((intercept : ℝ)+(slope : ℝ)*a)))) :
    RenyiCoreHolds (linearRenyi intercept slope) p q := by
  refine ⟨hf,?_⟩
  intro xs ys hy i a ha ha1
  have hys : renyiOrderBatch xs (fun _ a => Numerics.roundUp (intercept+slope*a)) = ys :=
    Option.some.inj hy
  have hyi : ys[i.val] = Numerics.roundUp (intercept+slope*a) :=
    hys ▸ renyiOrderBatch_get xs (fun _ a => Numerics.roundUp (intercept+slope*a)) i a ha
  dsimp only
  rw [hyi]
  apply renyiPointRoundUp_sound p q a (intercept+slope*a) ha1
    (add_nonneg hi (mul_nonneg hs (by linarith : 0 ≤ a)))
  have ha' : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  simpa only [Rat.cast_add,Rat.cast_mul] using h (a : ℝ) ha'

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

/-- Soundness of the shared rounded curve addition. The caller supplies the
    moment inequality for its execution (independent, conditional, or routed). -/
theorem productRenyi_core_sound (f g : Curve) (p q : Law A)
    (finite : ∀ x, p x ≠ ∞ ∧ q x ≠ ∞)
    (moment : ∀ xs us vs, f xs = some us → g xs = some vs →
      ∀ (i : Fin xs.size) (a : Rat), Model.toRat? xs[i] = some a → 1 < a →
      Model.isNaN us[i.val] = false ∧ 0 ≤ Model.toEReal us[i.val] ∧
      Model.isNaN vs[i.val] = false ∧ 0 ≤ Model.toEReal vs[i.val] ∧
      ∀ e t : ℝ, Model.toEReal us[i.val] ≤ (e : EReal) → Model.toEReal vs[i.val] ≤ (t : EReal) →
        (∑' x, p x ^ (a : ℝ) * q x ^ (1-(a : ℝ))) ≤
          ENNReal.ofReal (Real.exp (((a : ℝ)-1)*e)) * ENNReal.ofReal (Real.exp (((a : ℝ)-1)*t))) :
    RenyiCoreHolds (productRenyi f g) p q := by
  refine ⟨finite,?_⟩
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
      obtain ⟨_,h1,_,h2,hm⟩ := moment xs u v hu hv i a ha ha1
      by_cases hfin : Model.isFinite u[i.val] = true ∧ Model.isFinite v[i.val] = true
      · obtain ⟨he,hd⟩ := hfin
        have hE := Model.toEReal_eq_coe_toReal_of_isFinite _ he
        have hD := Model.toEReal_eq_coe_toReal_of_isFinite _ hd
        have he0 : 0 ≤ Model.toReal u[i.val] := by
          rw [hE] at h1
          exact_mod_cast h1
        have hd0 : 0 ≤ Model.toReal v[i.val] := by
          rw [hD] at h2
          exact_mod_cast h2
        have hsum := addRenyi_finite u[i.val] v[i.val] he hd
        refine ⟨addRenyi_notNaN _ _,
          (show (0 : EReal) ≤ ((Model.toReal u[i.val]+Model.toReal v[i.val] : ℝ) : EReal) by
            exact_mod_cast add_nonneg he0 hd0).trans hsum,?_⟩
        intro b hb
        have hle : Model.toReal u[i.val]+Model.toReal v[i.val] ≤ b := by
          exact_mod_cast hsum.trans hb
        have ha' : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
        calc
          _ ≤ ENNReal.ofReal (Real.exp (((a : ℝ)-1)*Model.toReal u[i.val])) *
              ENNReal.ofReal (Real.exp (((a : ℝ)-1)*Model.toReal v[i.val])) :=
            hm _ _ hE.le hD.le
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


theorem productRenyi_sound (f g : Curve) (p q : Law A) (r s : Law B)
    (hf : RenyiCoreHolds f p q) (hg : RenyiCoreHolds g r s) :
    RenyiCoreHolds (productRenyi f g) (p.product r) (q.product s) := by
  refine productRenyi_core_sound f g _ _ (fun ab =>
    ⟨ENNReal.mul_ne_top (hf.1 ab.1).1 (hg.1 ab.2).1,
      ENNReal.mul_ne_top (hf.1 ab.1).2 (hg.1 ab.2).2⟩) ?_
  intro xs us vs hu hv i a ha ha1
  obtain ⟨hnu,hu0,hm⟩ := hf.2 xs us hu i a ha ha1
  obtain ⟨hnv,hv0,hn⟩ := hg.2 xs vs hv i a ha ha1
  refine ⟨hnu,hu0,hnv,hv0,?_⟩
  intro e t he ht
  rw [renyiMoment_product p q r s a hf.1 hg.1]
  exact mul_le_mul' (hm e he) (hn t ht)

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
      obtain ⟨hd0,hd1⟩ := productSlack_bounds b.delta c.delta hb0 hb1 hc0 hc1
      refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),
        (show (0 : EReal) ≤ (((e+f : Rat) : ℝ) : EReal) by
          exact_mod_cast add_nonneg he0 hf0).trans (Numerics.roundUp_sound _),
        hd0,hd1,?_⟩
      intro t ht event
      have ht' : ((e+f : Rat) : ℝ) ≤ t := by
        exact_mod_cast (Numerics.roundUp_sound (e+f)).trans ht
      have h := hockeyStick_product p q r s hp hq hr hs
        (ENNReal.ofReal (Real.exp (e : ℝ))) (ENNReal.ofReal (Real.exp (f : ℝ)))
        b.delta c.delta (by simp) (by simp) hb0 hb1 hc0 hc1
        (hb.2.2.2.2 e hE.le) (hc.2.2.2.2 f hF.le) event
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add] at h
      have hexp : Real.exp ((e : ℝ)+(f : ℝ)) ≤ Real.exp t :=
        Real.exp_le_exp.mpr (by exact_mod_cast ht')
      exact h.trans (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hexp) le_rfl) le_rfl)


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


/-- An empty guarantee certifies no privacy bound and holds for any two laws. -/
theorem PrivacyGuarantee.empty_sound (p q : Law A) :
    (PrivacyGuarantee.symmetric {}).Holds p q := by
  constructor <;> repeat' first | constructor | intro b hb; contradiction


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
