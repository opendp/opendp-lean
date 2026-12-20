module

public import OpenDP.Measurements.PrivateCandidateCountMoment
public import OpenDP.Samplers.PoissonCount
public import OpenDP.Reporting

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- The generic Poisson bound follows from independent-count composition,
    not from an approximation to the implemented count distribution. -/
theorem poissonMaximum_renyiMoment [LinearOrder S] (num den : Nat) (hd : 0 < den)
    (p q : Law A) (score : A → S) (hp : p.IsProbability) (hq : q.IsProbability)
    (a : ℝ) (ha : 1 < a) (e : ℝ)
    (hF : (∑' z,p z^a*q z^(1-a)) ≤ ENNReal.ofReal (Real.exp ((a-1)*e))) :
    let count := Sampler.poissonCount num den hd
    (∑' z,(randomMaximumLaw count.law p score) z^a*
      (randomMaximumLaw count.law q score) z^(1-a)) ≤
      ENNReal.ofReal (Real.exp (((num : ℝ)/den)*(Real.exp ((a-1)*e)-1))) := by
  dsimp only
  let count := Sampler.poissonCount num den hd
  let t := Real.exp ((a-1)*e)
  apply (randomMaximum_renyiCountMoment count p q score
    (Sampler.poissonCount_normalized num den hd) hp hq a ha (ENNReal.ofReal t) hF).trans
  have ht := Real.exp_nonneg ((a-1)*e)
  have hsum := Sampler.poissonCount_pgf num den hd t
  rw [← hsum.tsum_eq,ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg ht n)) hsum.summable]
  apply le_of_eq
  apply tsum_congr
  intro n
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) (Sampler.law_le_one count n)),
    ENNReal.ofReal_pow ht]

/-- Rational arithmetic with a certified exponential enclosure. A zero
    input epsilon remains zero exactly. -/
def poissonSelectionCost (mean a e : Rat) : Rat :=
  if e = 0 then 0 else max 0 (mean*(Numerics.shiftedExpUpper ((a-1)*e)-1)/(a-1))

theorem poissonSelectionCost_nonneg (mean a e : Rat) :
    0 ≤ poissonSelectionCost mean a e := by
  unfold poissonSelectionCost
  split
  · exact le_rfl
  · exact le_max_left _ _

theorem poissonSelectionCost_sound (mean a e : Rat) (hm : 0 ≤ mean) (ha : 1 < a) :
    (mean : ℝ)*(Real.exp (((a : ℝ)-1)*(e : ℝ))-1) ≤
      ((a : ℝ)-1)*(poissonSelectionCost mean a e : ℝ) := by
  unfold poissonSelectionCost
  split
  next he => simp [he]
  next he =>
    have ha' : 1 < (a : ℝ) := by exact_mod_cast ha
    have hm' : 0 ≤ (mean : ℝ) := by exact_mod_cast hm
    have he' := Numerics.shiftedExpUpper_sound ((a-1)*e)
    push_cast at he' ⊢
    have hle : (mean : ℝ)*(Real.exp (((a : ℝ)-1)*(e : ℝ))-1) ≤
        (mean : ℝ)*((Numerics.shiftedExpUpper ((a-1)*e) : ℝ)-1) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right he' 1) hm'
    apply hle.trans
    calc
      _ = ((a : ℝ)-1)*((mean : ℝ)*((Numerics.shiftedExpUpper ((a-1)*e) : ℝ)-1)/((a : ℝ)-1)) := by
        field_simp [ne_of_gt (sub_pos.mpr ha')]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)

def poissonSelectionCoordinate (mean : Rat) (a e : Option Rat) : Numerics.Binary64 :=
  match a,e with
  | some a,some e =>
    -- Bound work independently of untrusted order/cost coordinates.
    if (a-1)*e ≤ 2048 then Numerics.roundUp (poissonSelectionCost mean a e)
    else Model.posInf FloatFormat.binary64
  | _,_ => Model.posInf FloatFormat.binary64

def poissonSelectionCurve (f : Curve) (mean : Rat) : Curve := fun xs => do
  let ys ← f xs
  return Vector.ofFn fun i =>
    poissonSelectionCoordinate mean (Model.toRat? xs[i.val]) (Model.toRat? ys[i.val])

theorem poissonSelectionCurve_sound [LinearOrder S] (f : Curve)
    (num den : Nat) (hd : 0 < den) (p q : Law A) (score : A → S)
    (hp : p.IsProbability) (hq : q.IsProbability) (hf : RenyiCoreHolds f p q) :
    let count := Sampler.poissonCount num den hd
    RenyiCoreHolds (poissonSelectionCurve f ((num : Rat)/den))
      (randomMaximumLaw count.law p score) (randomMaximumLaw count.law q score) := by
  dsimp only
  let count := Sampler.poissonCount num den hd
  let mean : Rat := (num : Rat)/den
  have hc : count.Normalized := Sampler.poissonCount_normalized num den hd
  have hP := randomMaximumLaw_probability count.law p score hc hp
  have hQ := randomMaximumLaw_probability count.law q score hc hq
  refine ⟨fun z => ⟨Law.point_ne_top _ hP z,Law.point_ne_top _ hQ z⟩,?_⟩
  intro xs ys hy i a ha ha1
  unfold poissonSelectionCurve at hy
  cases hfs : f xs with
  | none => simp [hfs] at hy
  | some fs =>
    have hys : (Vector.ofFn fun j : Fin xs.size =>
        poissonSelectionCoordinate mean (Model.toRat? xs[j.val]) (Model.toRat? fs[j.val])) = ys := by
      simpa [hfs,mean] using hy
    have hi : ys[i.val] = poissonSelectionCoordinate mean (some a) (Model.toRat? fs[i.val]) := by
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
      · rw [Model.toEReal_posInf _ (by decide)]
        exact le_top
      · intro g hg
        rw [Model.toEReal_posInf _ (by decide)] at hg
        simp at hg
    cases he : Model.toRat? fs[i.val] with
    | none => exact hInf
    | some e =>
      simp only [poissonSelectionCoordinate]
      by_cases h : (a-1)*e ≤ 2048
      · rw [ite_eq_left h]
        let cost := poissonSelectionCost mean a e
        refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),?_,?_⟩
        · exact (show (0 : EReal) ≤ ((cost : ℝ) : EReal) by
              exact_mod_cast poissonSelectionCost_nonneg mean a e).trans (Numerics.roundUp_sound cost)
        · intro g hg
          have hcost : (cost : ℝ) ≤ g := by
            exact_mod_cast (Numerics.roundUp_sound cost).trans hg
          have ha' : 1 < (a : ℝ) := by exact_mod_cast ha1
          have hF := (hf.2 xs fs hfs i a ha ha1).2.2 (e : ℝ)
            (decode_epsilon _ _ he).le
          apply (poissonMaximum_renyiMoment num den hd p q score hp hq _ ha' _ hF).trans
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          have hbound := poissonSelectionCost_sound mean a e (by dsimp [mean]; positivity) ha1
          change (mean : ℝ)*(Real.exp (((a : ℝ)-1)*(e : ℝ))-1) ≤ _ at hbound
          rw [show (mean : ℝ) = (num : ℝ)/den by simp [mean]] at hbound
          exact hbound.trans (mul_le_mul_of_nonneg_left hcost (by linarith))
      · rw [ite_eq_right h]
        exact hInf

/-- Poisson count selection has no finite general pure-DP guarantee;
    retain the certified exact Rényi bounds direction by direction. -/
def poissonSelectionGuarantee (g : PrivacyGuarantee) (mean : Rat) : PrivacyGuarantee :=
  ⟨{renyi := g.forward.exactRenyi.map fun f => ⟨poissonSelectionCurve f mean,0,none⟩},
    {renyi := g.reverse.exactRenyi.map fun f => ⟨poissonSelectionCurve f mean,0,none⟩}⟩

theorem poissonSelectionGuarantee_sound [LinearOrder S] (g : PrivacyGuarantee)
    (num den : Nat) (hd : 0 < den) (p q : Law A) (score : A → S)
    (hp : p.IsProbability) (hq : q.IsProbability) (hg : g.Holds p q) :
    let count := Sampler.poissonCount num den hd
    (poissonSelectionGuarantee g ((num : Rat)/den)).Holds
      (randomMaximumLaw count.law p score) (randomMaximumLaw count.law q score) := by
  dsimp only
  have hdir (g : DirectionalGuarantee) (p q : Law A)
      (hp : p.IsProbability) (hq : q.IsProbability) (hg : g.Holds p q) :
      (show DirectionalGuarantee from
        {renyi := g.exactRenyi.map fun f => ⟨poissonSelectionCurve f ((num : Rat)/den),0,none⟩}).Holds
      (randomMaximumLaw (Sampler.poissonCount num den hd).law p score)
      (randomMaximumLaw (Sampler.poissonCount num den hd).law q score) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals try (intro b hb; contradiction)
    intro b hb
    cases he : g.exactRenyi with
    | none => simp [he] at hb
    | some f =>
      have h := g.exactRenyi_sound p q hg hp hq f he
      have hb' : ⟨poissonSelectionCurve f ((num : Rat)/den),0,none⟩ = b := by
        simpa [he] using hb
      subst b
      simpa [RenyiRepresentation.Holds,WithMixture] using
        poissonSelectionCurve_sound f num den hd p q score hp hq h
  exact ⟨hdir g.forward p q hp hq hg.1,hdir g.reverse q p hq hp hg.2⟩

end OpenDP
