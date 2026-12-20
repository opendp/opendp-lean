module

public import OpenDP.Measurements.PrivateCandidatePoissonTight

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

def poissonTailLogUpper (a er : Rat) : Rat :=
  (a-1)*(er+2*Numerics.logUpper ((a-1)/a))-Numerics.logLower a

theorem poissonTailLogUpper_sound (a er : Rat) (ha : 1 < a) :
    ((a : ℝ)-1)*((er : ℝ)+2*Real.log (((a : ℝ)-1)/a))-Real.log a ≤
      (poissonTailLogUpper a er : ℝ) := by
  have ha' : 1 < (a : ℝ) := by exact_mod_cast ha
  have hr : 0 < (a-1)/a := by positivity
  have hr' : 0 < (((a : ℝ)-1)/a) := by positivity
  have hlog := Real.exp_le_exp.mp
    ((Real.exp_log hr').trans_le (by simpa using Numerics.logUpper_sound ((a-1)/a) hr))
  have ha0 : 0 < a := by linarith
  have hlog' := Real.exp_le_exp.mp
    ((Numerics.logLower_sound a ha0).trans_eq (Real.exp_log (by positivity : 0 < (a : ℝ))).symm)
  unfold poissonTailLogUpper
  push_cast
  exact sub_le_sub (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (er : ℝ)) (mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 2))) (by linarith)) hlog'

/-- Include the empty atom in log space, avoiding exponential work at
    the full moment's scale. -/
def poissonTightCost (mean a ef er : Rat) : Rat :=
  max 0 (Numerics.logAddUpper (Numerics.logUpper mean+
    (a-1)*(ef+mean*Numerics.shiftedExpUpper (poissonTailLogUpper a er))) (-mean)/(a-1))

theorem poissonTightCost_sound (mean a ef er : Rat) (hm : 0 < mean) (ha : 1 < a) :
    let m : ℝ := mean
    let d := Real.exp (((a : ℝ)-1)*((er : ℝ)+2*Real.log (((a : ℝ)-1)/a))-Real.log a)
    m*Real.exp (m*((a : ℝ)-1)*d)*Real.exp (((a : ℝ)-1)*ef)+Real.exp (-m) ≤
      Real.exp (((a : ℝ)-1)*(poissonTightCost mean a ef er : ℝ)) := by
  dsimp only
  have hm' : 0 < (mean : ℝ) := by exact_mod_cast hm
  have ha' : 1 < (a : ℝ) := by exact_mod_cast ha
  let d := Numerics.shiftedExpUpper (poissonTailLogUpper a er)
  let l := Numerics.logUpper mean+(a-1)*(ef+mean*d)
  have hd := (Real.exp_le_exp.mpr (poissonTailLogUpper_sound a er ha)).trans
    (Numerics.shiftedExpUpper_sound (poissonTailLogUpper a er))
  have he : (mean : ℝ)*(((a : ℝ)-1)*
      Real.exp (((a : ℝ)-1)*((er : ℝ)+2*Real.log (((a : ℝ)-1)/a))-Real.log a)) ≤
        (mean : ℝ)*(((a : ℝ)-1)*(d : ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by linarith)) hm'.le
  have hlog : (mean : ℝ)*Real.exp ((mean : ℝ)*((a : ℝ)-1)*
      Real.exp (((a : ℝ)-1)*((er : ℝ)+2*Real.log (((a : ℝ)-1)/a))-Real.log a))*
      Real.exp (((a : ℝ)-1)*ef) ≤ Real.exp (l : ℝ) := by
    calc
      _ ≤ Real.exp (Numerics.logUpper mean : ℝ)*
          Real.exp ((mean : ℝ)*((a : ℝ)-1)*(d : ℝ))*
          Real.exp (((a : ℝ)-1)*ef) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        apply mul_le_mul (Numerics.logUpper_sound mean hm)
          (Real.exp_le_exp.mpr (by nlinarith only [he])) (Real.exp_nonneg _) (Real.exp_nonneg _)
      _ = _ := by
        rw [← Real.exp_add,← Real.exp_add]
        congr 1
        dsimp [l]
        push_cast
        ring
  have hh := (add_le_add hlog (le_refl (Real.exp (-(mean : ℝ))))).trans
    (by simpa using Numerics.logAddUpper_sound l (-mean))
  apply hh.trans
  apply Real.exp_le_exp.mpr
  have hcost : Numerics.logAddUpper l (-mean)/(a-1) ≤ poissonTightCost mean a ef er :=
    le_max_right _ _
  have hcost' : (Numerics.logAddUpper l (-mean) : ℝ)/((a : ℝ)-1) ≤
      (poissonTightCost mean a ef er : ℝ) := by exact_mod_cast hcost
  nlinarith only [(div_le_iff₀ (show 0 < (a : ℝ)-1 by linarith)).mp hcost']

def poissonTightCoordinate (mean : Rat) (a ef er : Option Rat) : Numerics.Binary64 :=
  match a,ef,er with
  | some a,some ef,some er =>
    if 0 < mean ∧ 1 < a ∧ poissonTailLogUpper a er ≤ 2048 then
      Numerics.roundUp (poissonTightCost mean a ef er)
    else Model.posInf FloatFormat.binary64
  | _,_,_ => Model.posInf FloatFormat.binary64

def poissonTightCurve (f r : Curve) (mean : Rat) : Curve := fun xs => do
  let fs ← f xs
  let rs ← r xs
  return Vector.ofFn fun i => poissonTightCoordinate mean (Model.toRat? xs[i.val])
    (Model.toRat? fs[i.val]) (Model.toRat? rs[i.val])

theorem poissonTightCurve_sound {A : Type} [LinearOrder S] (f r : Curve)
    (num den : Nat) (hd : 0 < den) (p q : Law A) (score : A → S)
    (hp : p.IsProbability) (hq : q.IsProbability)
    (hf : RenyiCoreHolds f p q) (hr : RenyiCoreHolds r q p) :
    let count := Sampler.poissonCount num den hd
    RenyiCoreHolds (poissonTightCurve f r ((num : Rat)/den))
      (randomMaximumLaw count.law p score) (randomMaximumLaw count.law q score) := by
  dsimp only
  let count := Sampler.poissonCount num den hd
  let mean : Rat := (num : Rat)/den
  have hc : count.Normalized := Sampler.poissonCount_normalized num den hd
  have hP := randomMaximumLaw_probability count.law p score hc hp
  have hQ := randomMaximumLaw_probability count.law q score hc hq
  refine ⟨fun z => ⟨Law.point_ne_top _ hP z,Law.point_ne_top _ hQ z⟩,?_⟩
  intro xs ys hy i a ha ha1
  unfold poissonTightCurve at hy
  cases hfs : f xs with
  | none => simp [hfs] at hy
  | some fs =>
    cases hrs : r xs with
    | none => simp [hfs,hrs] at hy
    | some rs =>
      have hys : (Vector.ofFn fun j : Fin xs.size =>
          poissonTightCoordinate mean (Model.toRat? xs[j.val])
            (Model.toRat? fs[j.val]) (Model.toRat? rs[j.val])) = ys := by
        simpa [hfs,hrs,mean] using hy
      have hi : ys[i.val] = poissonTightCoordinate mean (some a)
          (Model.toRat? fs[i.val]) (Model.toRat? rs[i.val]) := by
        rw [← hys,Vector.getElem_ofFn,show Model.toRat? xs[i.val] = some a from ha]
      dsimp only
      rw [hi]
      have hInf : Model.isNaN (Model.posInf FloatFormat.binary64) = false ∧
          0 ≤ Model.toEReal (Model.posInf FloatFormat.binary64) ∧
          ∀ g : ℝ, Model.toEReal (Model.posInf FloatFormat.binary64) ≤ g →
            (∑' z,(randomMaximumLaw count.law p score) z^(a : ℝ) *
              (randomMaximumLaw count.law q score) z^(1-(a : ℝ))) ≤
              ENNReal.ofReal (Real.exp (((a : ℝ)-1)*g)) := by
        refine ⟨Model.isNaN_posInf _,?_,?_⟩
        · rw [Model.toEReal_posInf _ (by decide)]; exact le_top
        · intro g hg
          rw [Model.toEReal_posInf _ (by decide)] at hg
          simp at hg
      cases he : Model.toRat? fs[i.val] with
      | none => exact hInf
      | some ef =>
        cases he' : Model.toRat? rs[i.val] with
        | none => exact hInf
        | some er =>
          simp only [poissonTightCoordinate]
          by_cases h : 0 < mean ∧ 1 < a ∧ poissonTailLogUpper a er ≤ 2048
          · rw [ite_eq_left h]
            let cost := poissonTightCost mean a ef er
            refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),?_,?_⟩
            · exact (show (0 : EReal) ≤ ((cost : ℝ) : EReal) by
                  exact_mod_cast (show 0 ≤ cost from le_max_left _ _)).trans (Numerics.roundUp_sound cost)
            · intro g hg
              have hcost : (cost : ℝ) ≤ g := by exact_mod_cast (Numerics.roundUp_sound cost).trans hg
              have hn : 0 < num := by
                by_contra! hz
                have hz' : num = 0 := Nat.eq_zero_of_le_zero hz
                simp [mean,hz'] at h
              have ha' : 1 < (a : ℝ) := by exact_mod_cast ha1
              have hF := (hf.2 xs fs hfs i a ha ha1).2.2 (ef : ℝ) (decode_epsilon _ _ he).le
              have hR := (hr.2 xs rs hrs i a ha ha1).2.2 (er : ℝ) (decode_epsilon _ _ he').le
              have hb := poissonMaximum_renyiTailMoment num den hd hn p q score hp hq a er ha' hR
              apply hb.trans
              apply (add_le_add (mul_le_mul' le_rfl hF) le_rfl).trans
              rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (Real.exp_nonneg _)]
              apply ENNReal.ofReal_le_ofReal
              have hbound := poissonTightCost_sound mean a ef er h.1 ha1
              dsimp only at hbound
              rw [show (mean : ℝ) = (num : ℝ)/den by simp [mean]] at hbound
              apply hbound.trans
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcost (by linarith))
          · rw [ite_eq_right h]
            exact hInf

/-- Retain generic composition whenever the reverse curve is unavailable,
    and intersect both valid bounds when it is available. -/
def poissonCombinedCurve (f : Curve) (r : Option Curve) (mean : Rat) : Curve :=
  match r with
  | none => poissonSelectionCurve f mean
  | some rev => intersectRenyi (poissonSelectionCurve f mean) (poissonTightCurve f rev mean)

def poissonTightSelectionGuarantee (g : PrivacyGuarantee) (mean : Rat) : PrivacyGuarantee :=
  selectionPreserveZero g
    ⟨{renyi := g.forward.exactRenyi.map fun f => ⟨poissonCombinedCurve f g.reverse.exactRenyi mean,0,none⟩},
      {renyi := g.reverse.exactRenyi.map fun f => ⟨poissonCombinedCurve f g.forward.exactRenyi mean,0,none⟩}⟩

theorem poissonTightSelectionGuarantee_sound {A : Type} [LinearOrder S] (g : PrivacyGuarantee)
    (num den : Nat) (hd : 0 < den) (p q : Law A) (score : A → S)
    (hp : p.IsProbability) (hq : q.IsProbability) (hg : g.Holds p q) :
    let count := Sampler.poissonCount num den hd
    (poissonTightSelectionGuarantee g ((num : Rat)/den)).Holds
      (randomMaximumLaw count.law p score) (randomMaximumLaw count.law q score) := by
  dsimp only
  unfold poissonTightSelectionGuarantee
  apply selectionPreserveZero_law_sound g _ p q _ _ hp hq hg
    (congrArg fun v => randomMaximumLaw (Sampler.poissonCount num den hd).law v score)
  have hdir (f r : DirectionalGuarantee) (p q : Law A)
      (hp : p.IsProbability) (hq : q.IsProbability) (hf : f.Holds p q)
      (hr : r.Holds q p) :
      (show DirectionalGuarantee from
        {renyi := f.exactRenyi.map fun c => ⟨poissonCombinedCurve c r.exactRenyi ((num : Rat)/den),0,none⟩}).Holds
      (randomMaximumLaw (Sampler.poissonCount num den hd).law p score)
      (randomMaximumLaw (Sampler.poissonCount num den hd).law q score) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals try (intro b hb; contradiction)
    intro b hb
    cases he : f.exactRenyi with
    | none => simp [he] at hb
    | some c =>
      have hc := f.exactRenyi_sound p q hf hp hq c he
      have hb' : ⟨poissonCombinedCurve c r.exactRenyi ((num : Rat)/den),0,none⟩ = b := by
        simpa [he] using hb
      subst b
      have hgeneric := poissonSelectionCurve_sound c num den hd p q score hp hq hc
      cases hrev : r.exactRenyi with
      | none => simpa [RenyiRepresentation.Holds,WithMixture,poissonCombinedCurve,hrev] using hgeneric
      | some rev =>
        have hreverse := r.exactRenyi_sound q p hr hq hp rev hrev
        have htight := poissonTightCurve_sound c rev num den hd p q score hp hq hc hreverse
        simpa [RenyiRepresentation.Holds,WithMixture,poissonCombinedCurve,hrev] using
          intersectRenyi_sound _ _ _ _ hgeneric htight
  exact ⟨hdir g.forward g.reverse p q hp hq hg.1 hg.2,
    hdir g.reverse g.forward q p hq hp hg.2 hg.1⟩

end OpenDP
