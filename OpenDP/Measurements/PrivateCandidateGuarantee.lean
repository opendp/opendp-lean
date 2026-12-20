module

public import OpenDP.Measurements.PrivateCandidateAccounting
public import OpenDP.Measurements.PrivateCandidateAtRateRenyi

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

/-- A lower enclosure of gamma=1-exp(-rate) is computed once.
    It is also a valid public denominator for the reverse-moment bound. -/
def negativeBinomialGammaLower (rate : Rat) : Rat :=
  1-(Numerics.expNeg rate 128).hi

theorem negativeBinomialGammaLower_sound (rate : Rat) :
    (negativeBinomialGammaLower rate : ℝ) ≤ 1-Real.exp (-(rate : ℝ)) := by
  unfold negativeBinomialGammaLower
  rw [Rat.cast_sub,Rat.cast_one]
  simpa only [Rat.cast_neg] using sub_le_sub_left ((Numerics.expNeg_converges rate).contains 128).2 1

theorem negativeBinomialLogInv_sound (rate gamma : Rat)
    (hg : 0 < gamma) (h : gamma = negativeBinomialGammaLower rate) :
    (ENNReal.ofReal (1-Real.exp (-(rate : ℝ))))⁻¹ ≤
      ENNReal.ofReal (Real.exp (Numerics.logUpper (1/gamma) : ℝ)) := by
  have hg' : (0 : ℝ) < (gamma : ℝ) := by exact_mod_cast hg
  have hle : (gamma : ℝ) ≤ 1-Real.exp (-(rate : ℝ)) :=
    by rw [h]; exact negativeBinomialGammaLower_sound rate
  have hinv : (ENNReal.ofReal (gamma : ℝ))⁻¹ =
      ENNReal.ofReal ((1/gamma : Rat) : ℝ) := by
    rw [Rat.cast_div,Rat.cast_one,one_div,ENNReal.ofReal_inv_of_pos hg']
  calc
    _ ≤ (ENNReal.ofReal (gamma : ℝ))⁻¹ :=
      ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hle)
    _ = _ := hinv
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Numerics.logUpper_sound (1/gamma) (by positivity))

/-- Pure-DP bounds in each direction retain the directional shape. -/
def negativeBinomialPureGuarantee (g : PrivacyGuarantee) (eta : Rat) : PrivacyGuarantee :=
  match g.forward.pureBound,g.reverse.pureBound with
  | some e,some f =>
    ⟨DirectionalGuarantee.pureDP (Numerics.roundUp (e+(eta+1)*f)),
     DirectionalGuarantee.pureDP (Numerics.roundUp (f+(eta+1)*e))⟩
  | _,_ => .symmetric {}

theorem negativeBinomialPureGuarantee_sound (g : PrivacyGuarantee) (rate eta : Rat)
    (hr : 0 < rate) (he : -1 < eta ∧ eta ≤ 1)
    (p q : Law A) [LinearOrder S] (score : A → S)
    (hp : p.IsProbability) (hq : q.IsProbability) (hg : g.Holds p q) :
    let count := Sampler.negativeBinomialAtRate rate eta hr he
    (negativeBinomialPureGuarantee g eta).Holds
      (randomMaximumLaw count.law p score) (randomMaximumLaw count.law q score) := by
  dsimp only
  let count := Sampler.negativeBinomialAtRate rate eta hr he
  let r := Real.exp (-(rate : ℝ))
  let s := (eta : ℝ)+1
  let m := Sampler.negativeBinomialMeanReal rate eta
  have hr' : 0 < (rate : ℝ) := by exact_mod_cast hr
  have hr1 : r < 1 := by
    dsimp [r]
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hs0 : 0 ≤ s := by dsimp [s]; linarith [show -1 < (eta : ℝ) by exact_mod_cast he.1]
  have hsrat : 0 ≤ eta+1 := by linarith [he.1]
  have hmean := Sampler.negativeBinomialAtRate_expected rate eta hr he
  have hm0 : 0 ≤ m := by
    change 0 ≤ Sampler.negativeBinomialMeanReal rate eta
    rw [← hmean.tsum_eq]
    exact tsum_nonneg fun _ => by positivity
  have hdir (v w : Law A) (hv : v.IsProbability) (hw : w.IsProbability) (e f : Rat)
      (he0 : 0 ≤ e) (hf0 : 0 ≤ f)
      (hf : ∀ event, Law.mass v event ≤ ENNReal.ofReal (Real.exp (e : ℝ))*Law.mass w event)
      (hb : ∀ event, Law.mass w event ≤ ENNReal.ofReal (Real.exp (f : ℝ))*Law.mass v event) :
      MaxDivergence.Holds (Numerics.roundUp (e+(eta+1)*f))
        (randomMaximumLaw count.law v score) (randomMaximumLaw count.law w score) := by
    apply MaxDivergence.of_exp_bound _ (add_nonneg he0 (mul_nonneg hsrat hf0))
    have h := randomMaximum_pure count v w score hv hw r s m
      (Real.exp (e : ℝ)) (Real.exp (f : ℝ)) ⟨Real.exp_nonneg _,hr1⟩ hs0 hm0
      (by simpa using Real.exp_le_exp.mpr (show 0 ≤ (e : ℝ) by exact_mod_cast he0))
      (by simpa using Real.exp_le_exp.mpr (show 0 ≤ (f : ℝ) by exact_mod_cast hf0))
      (Law.point_le_mul _ _ _ hf) (Law.point_le_mul _ _ _ hb)
      (Sampler.negativeBinomialAtRate_derivative rate eta hr he)
    rw [← Real.exp_mul,← Real.exp_add,mul_comm (f : ℝ) s] at h
    have hcast : (e : ℝ)+s*(f : ℝ) = ((e+(eta+1)*f : Rat) : ℝ) := by
      simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_one,s]
    rw [hcast] at h
    exact Law.mass_le_mul _ _ _ h
  unfold negativeBinomialPureGuarantee
  cases hf : g.forward.pureBound <;> cases hb : g.reverse.pureBound
  case some.some e f =>
    obtain ⟨he0,hevent⟩ := g.forward.pureBound_sound p q hg.1 e hf
    obtain ⟨hf0,hfevent⟩ := g.reverse.pureBound_sound q p hg.2 f hb
    exact ⟨DirectionalGuarantee.pureDP_sound _ _ _ (hdir p q hp hq e f he0 hf0 hevent hfevent),
      DirectionalGuarantee.pureDP_sound _ _ _ (hdir q p hq hp f e hf0 he0 hfevent hevent)⟩
  all_goals
    constructor <;> repeat' first | constructor | intro b hb; contradiction

/-- The public constants are precomputed by the constructor. If a
    finite gamma enclosure is unavailable, retain only the pure bound. -/
def negativeBinomialGuarantee (g : PrivacyGuarantee) (mean eta : Rat)
    (Lg : Option Rat) : PrivacyGuarantee :=
  selectionPreserveZero g (
    let pure := negativeBinomialPureGuarantee g eta
    match Lg,g.forward.exactRenyi,g.reverse.exactRenyi with
    | some l,some f,some r =>
      let Lm := Numerics.logUpper mean
      ⟨{pure.forward with renyi := some ⟨selectionRenyiCurve f r Lm l (eta+1),0,none⟩},
       {pure.reverse with renyi := some ⟨selectionRenyiCurve r f Lm l (eta+1),0,none⟩}⟩
    | _,_,_ => pure)

def negativeBinomialLogInv (rate : Rat) : Option Rat :=
  let gamma := negativeBinomialGammaLower rate
  if 0 < gamma then some (Numerics.logUpper (1/gamma)) else none

theorem negativeBinomialGuarantee_sound {A : Type} (g : PrivacyGuarantee) (mean rate eta : Rat)
    (hr : 0 < rate) (he : -1 < eta ∧ eta ≤ 1)
    (hm : Sampler.certifyNegativeBinomialRate mean eta = some rate) (hmpos : 0 < mean)
    (p q : Law A) [LinearOrder S] (score : A → S)
    (hp : p.IsProbability) (hq : q.IsProbability) (hg : g.Holds p q) :
    let count := Sampler.negativeBinomialAtRate rate eta hr he
    (negativeBinomialGuarantee g mean eta (negativeBinomialLogInv rate)).Holds
      (randomMaximumLaw count.law p score) (randomMaximumLaw count.law q score) := by
  dsimp only
  let count := Sampler.negativeBinomialAtRate rate eta hr he
  have h := negativeBinomialPureGuarantee_sound g rate eta hr he p q score hp hq hg
  unfold negativeBinomialGuarantee
  apply selectionPreserveZero_law_sound g _ p q _ _ hp hq hg (congrArg fun v => randomMaximumLaw count.law v score)
  cases hl : negativeBinomialLogInv rate <;> cases hf : g.forward.exactRenyi <;>
    cases hb : g.reverse.exactRenyi
  case some.some.some Lg f r =>
    have hLg : (ENNReal.ofReal (1-Real.exp (-(rate : ℝ))))⁻¹ ≤
        ENNReal.ofReal (Real.exp (Lg : ℝ)) := by
      unfold negativeBinomialLogInv at hl
      dsimp only at hl
      split at hl
      next hg =>
        have hEq := Option.some.inj hl
        subst Lg
        exact negativeBinomialLogInv_sound rate _ hg rfl
      next => contradiction
    have hs : 0 ≤ eta+1 := by linarith [he.1]
    have hF := g.forward.exactRenyi_sound p q hg.1 hp hq f hf
    have hR := g.reverse.exactRenyi_sound q p hg.2 hq hp r hb
    have hpc := randomMaximumLaw_probability count.law p score
      (Sampler.negativeBinomialAtRate_normalized rate eta hr he) hp
    have hqc := randomMaximumLaw_probability count.law q score
      (Sampler.negativeBinomialAtRate_normalized rate eta hr he) hq
    have hcurve (v w : Law A) (hv : v.IsProbability) (hw : w.IsProbability)
        (hvc : (randomMaximumLaw count.law v score).IsProbability) (hwc : (randomMaximumLaw count.law w score).IsProbability)
        (forward reverse : Curve) (hforward : RenyiCoreHolds forward v w)
        (hreverse : RenyiCoreHolds reverse w v) :
        RenyiCoreHolds (selectionRenyiCurve forward reverse (Numerics.logUpper mean) Lg (eta+1))
          (randomMaximumLaw count.law v score) (randomMaximumLaw count.law w score) := by
      apply selectionRenyiCurve_sound forward reverse mean _ _ _ _ v w _ _
        hvc hwc (Numerics.logUpper_sound mean hmpos) hLg hs _ hforward hreverse
      intro a b ha hb F R hRf hF hR
      simpa only [Rat.cast_add,Rat.cast_one] using
        negativeBinomialAtRateMaximum_renyi v w score hv hw mean rate eta hr he hm
          a b ha hb F R hRf hF hR
    refine ⟨⟨h.1.1,h.1.2.1,?_,h.1.2.2.2.1,h.1.2.2.2.2⟩,
      ⟨h.2.1,h.2.2.1,?_,h.2.2.2.2.1,h.2.2.2.2.2⟩⟩
    · intro b hb'
      have he := Option.some.inj hb'
      subst b
      simpa [RenyiRepresentation.Holds,WithMixture] using hcurve p q hp hq hpc hqc f r hF hR
    · intro b hb'
      have he := Option.some.inj hb'
      subst b
      simpa [RenyiRepresentation.Holds,WithMixture] using hcurve q p hq hp hqc hpc r f hR hF
  all_goals exact h

end OpenDP
