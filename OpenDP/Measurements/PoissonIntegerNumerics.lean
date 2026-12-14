module

public import OpenDP.Measurements.PoissonIntegerRenyi
public meta import Mathlib.Tactic.Ring
public meta import Mathlib.Tactic.Linarith

@[expose] public section

open scoped ENNReal BigOperators
open FloatLib.Floats.Formats.BinaryInterchange
open Compact (Sampler)

namespace OpenDP

set_option warningAsError true

def poissonZCDPLogMoment (rho : Rat) (j : Nat) : Rat :=
  rho*(j : Rat)*((j : Rat)-1)

theorem poissonZCDPLogMoment_nonneg (rho : Rat) (j : Nat) (hr : 0 ≤ rho) :
    0 ≤ poissonZCDPLogMoment rho j := by
  cases j with
  | zero => simp [poissonZCDPLogMoment]
  | succ j =>
    unfold poissonZCDPLogMoment
    push_cast
    exact mul_nonneg (mul_nonneg hr (by positivity)) (by linarith : 0 ≤ (j : Rat)+1-1)

theorem poissonBinomialWeight_sum (q : Rat) (n : Nat) :
    (∑ j ∈ Finset.range (n+1), poissonBinomialWeight q n j) = 1 := by
  calc
    _ = ∑ j ∈ Finset.range (n+1), q^j*(1-q)^(n-j)*(n.choose j : Rat) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold poissonBinomialWeight
      ring
    _ = (q+(1-q))^n := (add_pow q (1-q) n).symm
    _ = 1 := by rw [show q+(1-q)=1 by ring,one_pow]

/-- Avoid cancellation at low rates by summing only moment excesses.
    The exact zeroth and first moments add no excess. -/
def poissonZCDPExcess (q rho : Rat) (n : Nat) : Rat :=
  ∑ j ∈ Finset.range (n+1), poissonBinomialWeight q n j*
    (if j ≤ 1 then 0 else Numerics.shiftedExpUpper (poissonZCDPLogMoment rho j)-1)

private theorem poissonZCDPExcess_sound (q rho : Rat) (n : Nat)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hr : 0 ≤ rho) :
    0 ≤ poissonZCDPExcess q rho n ∧
      (∑ j ∈ Finset.range (n+1), (poissonBinomialWeight q n j : ℝ)*
        Real.exp (poissonZCDPLogMoment rho j : ℝ)) ≤ 1+(poissonZCDPExcess q rho n : ℝ) := by
  let v (j : Nat) := if j ≤ 1 then (0 : Rat)
    else Numerics.shiftedExpUpper (poissonZCDPLogMoment rho j)-1
  have hv (j : Nat) : Real.exp (poissonZCDPLogMoment rho j : ℝ)-1 ≤ (v j : ℝ) := by
    unfold v
    split
    next hj =>
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hj' with rfl | rfl <;> simp [poissonZCDPLogMoment]
    next _ =>
      push_cast
      exact sub_le_sub_right (Numerics.shiftedExpUpper_sound _) _
  have hv0 (j : Nat) : 0 ≤ v j := by
    have he : 1 ≤ Real.exp (poissonZCDPLogMoment rho j : ℝ) := by
      simpa using Real.exp_le_exp.mpr (show 0 ≤ (poissonZCDPLogMoment rho j : ℝ) by
        exact_mod_cast poissonZCDPLogMoment_nonneg rho j hr)
    exact_mod_cast (sub_nonneg.mpr he).trans (hv j)
  have hw (j : Nat) : 0 ≤ (poissonBinomialWeight q n j : ℝ) := by
    exact_mod_cast poissonBinomialWeight_nonneg q n j hq hq1
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (poissonBinomialWeight_nonneg q n j hq hq1) (hv0 j)
  · have hsum : (∑ j ∈ Finset.range (n+1), (poissonBinomialWeight q n j : ℝ)) = 1 := by
      exact_mod_cast poissonBinomialWeight_sum q n
    calc
      _ ≤ ∑ j ∈ Finset.range (n+1), (poissonBinomialWeight q n j : ℝ)*(1+(v j : ℝ)) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (by linarith [hv j]) (hw j)
      _ = _ := by
        simp only [mul_add,mul_one,Finset.sum_add_distrib,hsum,poissonZCDPExcess]
        push_cast
        rfl

/-- Above the bounded direct-exponential regime, factor out the largest
    exponent. All executable exponentials then have nonpositive inputs. -/
def poissonZCDPScaledSum (q rho : Rat) (n : Nat) : Rat :=
  ∑ j ∈ Finset.range (n+1), poissonBinomialWeight q n j*
    Numerics.shiftedExpUpper (poissonZCDPLogMoment rho j-poissonZCDPLogMoment rho n)

private theorem poissonZCDPScaledSum_sound (q rho : Rat) (n : Nat)
    (hq : 0 ≤ q) (hq1 : q < 1) :
    0 < poissonZCDPScaledSum q rho n ∧
      (∑ j ∈ Finset.range (n+1), (poissonBinomialWeight q n j : ℝ)*
        Real.exp (poissonZCDPLogMoment rho j : ℝ)) ≤
        Real.exp (poissonZCDPLogMoment rho n : ℝ)*(poissonZCDPScaledSum q rho n : ℝ) := by
  let m := poissonZCDPLogMoment rho n
  let e (j : Nat) := Numerics.shiftedExpUpper (poissonZCDPLogMoment rho j-m)
  have he (j : Nat) : 0 < e j := by
    exact_mod_cast (Real.exp_pos _).trans_le (Numerics.shiftedExpUpper_sound (poissonZCDPLogMoment rho j-m))
  have hw (j : Nat) : 0 ≤ poissonBinomialWeight q n j :=
    poissonBinomialWeight_nonneg q n j hq hq1.le
  have hw0 : 0 < poissonBinomialWeight q n 0 := by
    unfold poissonBinomialWeight
    simp
    exact pow_pos (sub_pos.mpr hq1) _
  constructor
  · exact (mul_pos hw0 (he 0)).trans_le
      (Finset.single_le_sum (fun j _ => mul_nonneg (hw j) (he j).le) (by simp))
  · have hs :
        (∑ j ∈ Finset.range (n+1), (poissonBinomialWeight q n j : ℝ)*
          Real.exp ((poissonZCDPLogMoment rho j-m : Rat) : ℝ)) ≤
          (poissonZCDPScaledSum q rho n : ℝ) := by
      unfold poissonZCDPScaledSum
      push_cast
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hw j)
      simpa only [Rat.cast_sub] using Numerics.shiftedExpUpper_sound (poissonZCDPLogMoment rho j-m)
    calc
      _ = Real.exp (m : ℝ)*∑ j ∈ Finset.range (n+1), (poissonBinomialWeight q n j : ℝ)*
          Real.exp ((poissonZCDPLogMoment rho j-m : Rat) : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [← mul_assoc,mul_comm (Real.exp (m : ℝ)),mul_assoc,← Real.exp_add]
        push_cast
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (Real.exp_nonneg _)

def poissonZCDPForwardLogUpper (q rho : Rat) (n : Nat) : Rat :=
  if poissonZCDPLogMoment rho n ≤ 80 then
    let t := poissonZCDPExcess q rho n
    min t (Numerics.logUpper (1+t))
  else max 0 (poissonZCDPLogMoment rho n+Numerics.logUpper (poissonZCDPScaledSum q rho n))

theorem poissonZCDPForwardLogUpper_sound (q rho : Rat) (n : Nat)
    (hq : 0 ≤ q) (hq1 : q < 1) (hr : 0 ≤ rho) :
    0 ≤ poissonZCDPForwardLogUpper q rho n ∧
      (∑ j ∈ Finset.range (n+1), (poissonBinomialWeight q n j : ℝ)*
        Real.exp (poissonZCDPLogMoment rho j : ℝ)) ≤
        Real.exp (poissonZCDPForwardLogUpper q rho n : ℝ) := by
  unfold poissonZCDPForwardLogUpper
  split
  · let t := poissonZCDPExcess q rho n
    have h := poissonZCDPExcess_sound q rho n hq hq1.le hr
    have ht : 0 ≤ t := h.1
    have hl := Numerics.logUpper_sound (1+t) (by linarith : 0 < 1+t)
    have hlog : 0 ≤ Numerics.logUpper (1+t) := by
      have he : Real.exp 0 ≤ Real.exp (Numerics.logUpper (1+t) : ℝ) := by
        rw [Real.exp_zero]
        have ht' : (1 : ℝ) ≤ ((1+t : Rat) : ℝ) := by exact_mod_cast (show (1 : Rat) ≤ 1+t by linarith)
        exact ht'.trans hl
      exact_mod_cast Real.exp_le_exp.mp he
    refine ⟨le_min ht hlog,?_⟩
    change _ ≤ Real.exp ((min t (Numerics.logUpper (1+t)) : Rat) : ℝ)
    by_cases hle : t ≤ Numerics.logUpper (1+t)
    · rw [min_eq_left hle]
      exact h.2.trans (by simpa only [add_comm] using Real.add_one_le_exp (t : ℝ))
    · rw [min_eq_right (le_of_not_ge hle)]
      exact h.2.trans (by simpa only [Rat.cast_add,Rat.cast_one] using hl)
  · have h := poissonZCDPScaledSum_sound q rho n hq hq1
    refine ⟨le_max_left _ _,h.2.trans ?_⟩
    apply (mul_le_mul_of_nonneg_left (Numerics.logUpper_sound _ h.1) (Real.exp_nonneg _)).trans
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    exact_mod_cast le_max_right 0 (poissonZCDPLogMoment rho n+
      Numerics.logUpper (poissonZCDPScaledSum q rho n))

def poissonZCDPReverseWeight (q : Rat) (k : Nat) : Rat :=
  (k : Rat)^2*q^2/(1-q)^k

def poissonZCDPIntegerLogUpper (q rho : Rat) (k : Nat) : Rat :=
  max (poissonZCDPForwardLogUpper q rho (k+1))
    (poissonEpsilonUpper (poissonZCDPReverseWeight q k) (2*rho))

theorem poissonZCDPIntegerLogUpper_sound (q rho : Rat) (k : Nat) (p r : Law B)
    (hq : 0 ≤ q) (hq1 : q < 1) (hk : 0 < k)
    (hK : poissonZCDPReverseWeight q k ≤ 1)
    (hp : p.IsProbability) (hr : r.IsProbability) (hz : ZCDP.Holds rho r p) :
    let a := ((k+1 : Nat) : ℝ)
    let w := Law.mixture q p r
    let L := poissonZCDPIntegerLogUpper q rho k
    0 ≤ L ∧ (∑' y, w y^a*p y^(1-a)) ≤ ENNReal.ofReal (Real.exp (L : ℝ)) ∧
      (∑' y, p y^a*w y^(1-a)) ≤ ENNReal.ofReal (Real.exp (L : ℝ)) := by
  dsimp only
  have hrho := hz.1
  have h2 : (∑' y, r y^(2 : ℝ)*p y^(1-(2 : ℝ))) ≤
      ENNReal.ofReal (Real.exp ((2*rho : Rat) : ℝ)) := by
    have h := hz.2.2 2 (by norm_num)
    convert h using 2
    push_cast
    ring
  have hK0 : 0 ≤ poissonZCDPReverseWeight q k := by
    unfold poissonZCDPReverseWeight
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_nonneg (sub_nonneg.mpr hq1.le) _)
  have hf := poissonZCDPForwardLogUpper_sound q rho (k+1) hq hq1 hz.1
  have hrev := poissonEpsilonUpper_sound (poissonZCDPReverseWeight q k) (2*rho)
    hK0 hK (by positivity)
  refine ⟨le_trans hf.1 (le_max_left _ _),?_,?_⟩
  · have hfin : (∑' y, r y^(2 : ℝ)*p y^(1-(2 : ℝ))) ≠ ∞ :=
      ne_top_of_le_ne_top (by simp) h2
    apply (poissonMomentInteger_forward q (k+1) p r hq hq1.le (by omega) hp hfin).trans
    have hmoment (j : Nat) : (∑' y, r y^(j : ℝ)*p y^(1-(j : ℝ))) ≤
        ENNReal.ofReal (Real.exp (poissonZCDPLogMoment rho j : ℝ)) := by
      by_cases hj : 1 < j
      · simpa only [poissonZCDPLogMoment,Rat.cast_mul,Rat.cast_natCast,Rat.cast_sub,Rat.cast_one] using
          hz.2.2 (j : ℝ) (by exact_mod_cast hj)
      · have hj' : j = 0 ∨ j = 1 := by omega
        rcases hj' with rfl | rfl
        · simpa [poissonZCDPLogMoment,ENNReal.rpow_zero,ENNReal.rpow_one] using le_of_eq hp
        · simpa [poissonZCDPLogMoment,ENNReal.rpow_zero,ENNReal.rpow_one] using le_of_eq hr
    calc
      _ ≤ ∑ j ∈ Finset.range (k+2), slack (poissonBinomialWeight q (k+1) j)*
          ENNReal.ofReal (Real.exp (poissonZCDPLogMoment rho j : ℝ)) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul' le_rfl (hmoment j)
      _ = ENNReal.ofReal (∑ j ∈ Finset.range (k+2), (poissonBinomialWeight q (k+1) j : ℝ)*
          Real.exp (poissonZCDPLogMoment rho j : ℝ)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg
          (by exact_mod_cast poissonBinomialWeight_nonneg q (k+1) j hq hq1.le) (Real.exp_nonneg _))]
        apply Finset.sum_congr rfl
        intro j _
        unfold slack
        rw [ENNReal.ofReal_mul (by exact_mod_cast poissonBinomialWeight_nonneg q (k+1) j hq hq1.le)]
      _ ≤ ENNReal.ofReal (Real.exp (poissonZCDPForwardLogUpper q rho (k+1) : ℝ)) :=
        ENNReal.ofReal_le_ofReal hf.2
      _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
        exact_mod_cast le_max_left (poissonZCDPForwardLogUpper q rho (k+1))
          (poissonEpsilonUpper (poissonZCDPReverseWeight q k) (2*rho))))
  · have hM : 1 ≤ Real.exp ((2*rho : Rat) : ℝ) := by
      simpa using Real.exp_le_exp.mpr (show 0 ≤ ((2*rho : Rat) : ℝ) by exact_mod_cast (show 0 ≤ 2*rho by positivity))
    apply (poissonMomentInteger_reverse q k p r hq hq1 hp hr _ hM h2).trans
    apply (ENNReal.ofReal_le_ofReal ?_).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
        exact_mod_cast le_max_right (poissonZCDPForwardLogUpper q rho (k+1))
          (poissonEpsilonUpper (poissonZCDPReverseWeight q k) (2*rho)))))
    simpa only [poissonZCDPReverseWeight,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_sub,Rat.cast_one] using hrev.2

/-- Restrict the binomial evaluation to a small public integer order grid.
    The generic Renyi curve remains available outside this grid. -/
def poissonZCDPOrderUpper (q rho a : Rat) : Option Rat :=
  let k := a.num.toNat-1
  if a = ((k+1 : Nat) : Rat) ∧ 0 < k ∧ k < 64 ∧
      0 ≤ q ∧ q < 1 ∧ 0 ≤ rho ∧ poissonZCDPReverseWeight q k ≤ 1 then
    some (poissonZCDPIntegerLogUpper q rho k/(k : Rat))
  else none

theorem poissonZCDPOrderUpper_sound [Domain D]
    (m : VerifiedMeasurement (VectorDomain D) SymmetricDistance B)
    (hsize : m.inputDomain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (hzero : (m.map (0 : Nat)).forward.zeroBound = true)
    (rho : Rat) (hz : (m.map (1 : Nat)).forward.zCDPBound = some rho)
    (a b : Rat) (hb : poissonZCDPOrderUpper ((num : Rat)/den) rho a = some b)
    (xs ys : List (Domain.Carrier D))
    (hx : Domain.member m.inputDomain xs) (hy : Domain.member m.inputDomain ys)
    (hxy : SymmetricClose xs ys 1) :
    0 ≤ b ∧
      (∑' z, ((poissonSample num den hd hn xs).bind m.eval).law z^(a : ℝ)*
        ((poissonSample num den hd hn ys).bind m.eval).law z^(1-(a : ℝ))) ≤
        ENNReal.ofReal (Real.exp (((a : ℝ)-1)*(b : ℝ))) := by
  let q : Rat := (num : Rat)/den
  let k := a.num.toNat-1
  change poissonZCDPOrderUpper q rho a = some b at hb
  unfold poissonZCDPOrderUpper at hb
  dsimp only at hb
  split at hb
  next h =>
    obtain ⟨ha,hk,_,hq,hq1,hr,hK⟩ := h
    have hb' := Option.some.inj hb
    change a = ((k+1 : Nat) : Rat) at ha
    change poissonZCDPIntegerLogUpper q rho k/(k : Rat) = b at hb'
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    have hL : 0 ≤ poissonZCDPIntegerLogUpper q rho k :=
      (poissonZCDPForwardLogUpper_sound q rho (k+1) hq hq1 hr).1.trans (le_max_left _ _)
    have he : ((a : ℝ)-1)*(b : ℝ) = (poissonZCDPIntegerLogUpper q rho k : ℝ) := by
      rw [← hb',ha]
      push_cast
      field_simp [ne_of_gt hk']
      <;> ring
    refine ⟨hb' ▸ div_nonneg hL (by positivity),?_⟩
    rw [he]
    have ha' : (a : ℝ) = ((k+1 : Nat) : ℝ) := by exact_mod_cast ha
    rw [ha']
    apply poissonRelease_unit_relation m hsize num den hd hn hzero
      (fun p r => (∑' z, p z^((k+1 : Nat) : ℝ)*r z^(1-((k+1 : Nat) : ℝ))) ≤
        ENNReal.ofReal (Real.exp (poissonZCDPIntegerLogUpper q rho k : ℝ))) ?_ ?_ xs ys hx hy hxy
    · intro p hp
      rw [poissonMoment_refl p hp _ (by exact_mod_cast (show 1 < k+1 by omega))]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by simpa using Real.exp_le_exp.mpr
        (show 0 ≤ (poissonZCDPIntegerLogUpper q rho k : ℝ) by exact_mod_cast hL))
    · intro x us hxu hus
      let p : Law B := ((poissonSample num den hd hn us).bind m.eval).law
      let r : Law B := ((poissonSample num den hd hn us).bind (fun u => m.eval (x::u))).law
      obtain ⟨hp,hrp,hparts⟩ := poissonRelease_neighbor_parts m hsize num den hd hn x us hxu hus
      have hzr : ZCDP.Holds rho r p := by
        refine ⟨hr,fun z => ⟨r.point_ne_top hrp z,p.point_ne_top hp z⟩,?_⟩
        intro t ht
        apply (hparts t ht _ ?_).1
        intro u v hu hv huv
        exact ((m.map (1 : Nat)).forward.zCDPBound_sound _ _
          (m.private' u v (1 : Nat) hu hv huv).1 rho hz).2.2 t ht
      dsimp only
      rw [poissonRelease_cons_mixture]
      exact (poissonZCDPIntegerLogUpper_sound q rho k p r hq hq1 hk hK hp hrp hzr).2
  next _ => contradiction

def poissonZCDPIntegerPoint (q rho : Rat) (x : Numerics.Binary64) : Numerics.Binary64 :=
  match Model.toRat? x >>= poissonZCDPOrderUpper q rho with
  | some b => Numerics.roundUp b
  | none => Model.posInf FloatFormat.binary64

def poissonZCDPIntegerCurve (q rho : Rat) : Curve := fun xs =>
  some (Vector.ofFn fun i => poissonZCDPIntegerPoint q rho xs[i.val])

theorem poissonZCDPIntegerCurve_sound [Domain D]
    (m : VerifiedMeasurement (VectorDomain D) SymmetricDistance B)
    (hsize : m.inputDomain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (hzero : (m.map (0 : Nat)).forward.zeroBound = true)
    (rho : Rat) (hz : (m.map (1 : Nat)).forward.zCDPBound = some rho)
    (xs ys : List (Domain.Carrier D))
    (hx : Domain.member m.inputDomain xs) (hy : Domain.member m.inputDomain ys)
    (hxy : SymmetricClose xs ys 1) :
    RenyiCoreHolds (poissonZCDPIntegerCurve ((num : Rat)/den) rho)
      ((poissonSample num den hd hn xs).bind m.eval).law
      ((poissonSample num den hd hn ys).bind m.eval).law := by
  let q : Rat := (num : Rat)/den
  let p : Law B := ((poissonSample num den hd hn xs).bind m.eval).law
  let r : Law B := ((poissonSample num den hd hn ys).bind m.eval).law
  have hp : p.IsProbability := poissonRelease_normalized _ hsize _ _ hd hn xs m.eval hx m.normalized
  have hr : r.IsProbability := poissonRelease_normalized _ hsize _ _ hd hn ys m.eval hy m.normalized
  refine ⟨fun z => ⟨p.point_ne_top hp z,r.point_ne_top hr z⟩,?_⟩
  intro inputs outputs hout i a ha ha1
  have he : (Vector.ofFn fun j : Fin inputs.size =>
      poissonZCDPIntegerPoint q rho inputs[j.val]) = outputs := Option.some.inj hout
  have hi : outputs[i.val] = poissonZCDPIntegerPoint q rho inputs[i.val] := by
    rw [← he,Vector.getElem_ofFn]
  dsimp only
  rw [hi]
  unfold poissonZCDPIntegerPoint
  rw [ha]
  simp only [Option.some_bind]
  cases hb : poissonZCDPOrderUpper q rho a with
  | none =>
    refine ⟨Model.isNaN_posInf _,?_,?_⟩
    · rw [Model.toEReal_posInf _ (by decide)]
      exact le_top
    · intro g hg
      rw [Model.toEReal_posInf _ (by decide)] at hg
      simp at hg
  | some b =>
    have hs := poissonZCDPOrderUpper_sound m hsize num den hd hn hzero rho hz a b hb xs ys hx hy hxy
    refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),?_,?_⟩
    · exact (show (0 : EReal) ≤ ((b : ℝ) : EReal) by exact_mod_cast hs.1).trans
        (Numerics.roundUp_sound b)
    · intro g hg
      have hb' : (b : ℝ) ≤ g := by exact_mod_cast (Numerics.roundUp_sound b).trans hg
      have ha' : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
      exact hs.2.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr ha'.le))))

/-- Intersect the specialized bound with the general one. -/
def poissonExactRenyiCurve (g : DirectionalGuarantee) (q : Rat) (c : Curve) : Curve :=
  match g.zCDPBound with
  | some rho => intersectRenyi (poissonRenyiCurve q c) (poissonZCDPIntegerCurve q rho)
  | none => poissonRenyiCurve q c

theorem poissonExactRenyiCurve_sound [Domain D]
    (m : VerifiedMeasurement (VectorDomain D) SymmetricDistance B)
    (hsize : m.inputDomain.size = none)
    (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (hzero : (m.map (0 : Nat)).forward.zeroBound = true)
    (c : Curve) (hc : (m.map (1 : Nat)).forward.exactRenyi = some c)
    (xs ys : List (Domain.Carrier D))
    (hx : Domain.member m.inputDomain xs) (hy : Domain.member m.inputDomain ys)
    (hxy : SymmetricClose xs ys 1) :
    RenyiCoreHolds (poissonExactRenyiCurve (m.map (1 : Nat)).forward ((num : Rat)/den) c)
      ((poissonSample num den hd hn xs).bind m.eval).law
      ((poissonSample num den hd hn ys).bind m.eval).law := by
  have h := poissonRenyiCurve_sound m hsize num den hd hn hzero c hc xs ys hx hy hxy
  unfold poissonExactRenyiCurve
  cases hz : (m.map (1 : Nat)).forward.zCDPBound with
  | none => exact h
  | some rho =>
    exact intersectRenyi_sound _ _ _ _ h
      (poissonZCDPIntegerCurve_sound m hsize num den hd hn hzero rho hz xs ys hx hy hxy)

end OpenDP
