module

public import OpenDP.Measurements.StaircaseContinuousL1

@[expose] public section

open scoped ENNReal BigOperators
open MeasureTheory
open FloatLib.Floats.Formats.BinaryInterchange

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

private theorem realShell_fin {n : Nat} (delta r : Nat) (u : Fin n → ℝ) :
    Sampler.realShell n delta r (List.ofFn u) =
      (⌊(∑ i, |u i|)/n+((delta-r : Nat) : ℝ)/delta⌋ : Int).toNat := by
  unfold Sampler.realShell
  rw [List.map_ofFn,List.sum_ofFn]
  rfl

private theorem realShell_shift {n : Nat} (delta r g : Nat) (hn : 0 < n)
    (u v : Fin n → ℝ) (h : ∑ i, |v i| ≤ (n : ℝ)*g) :
    Sampler.realShell n delta r (List.ofFn (u+v)) ≤
      Sampler.realShell n delta r (List.ofFn u)+g := by
  rw [realShell_fin,realShell_fin]
  let t : ℝ := (∑ i, |u i|)/n+((delta-r : Nat) : ℝ)/delta
  let s : ℝ := (∑ i, |(u+v) i|)/n+((delta-r : Nat) : ℝ)/delta
  have ht : 0 ≤ t := by
    dsimp [t]
    positivity
  have hsum : (∑ i, |(u+v) i|) ≤ (∑ i, |u i|) + (n : ℝ)*g := by
    calc
      _ ≤ ∑ i, (|u i|+|v i|) := by
        apply Finset.sum_le_sum
        intro i _
        exact abs_add_le _ _
      _ = _ + ∑ i, |v i| := Finset.sum_add_distrib
      _ ≤ _ := add_le_add_left h _
  have hn' : 0 < (n : ℝ) := by positivity
  have hst : s ≤ t+g := by
    dsimp [s,t]
    have hb := div_le_div_of_nonneg_right hsum hn'.le
    rw [add_div,mul_comm (n : ℝ),mul_div_cancel_right₀ _ hn'.ne'] at hb
    linarith
  have hf := Int.floor_mono hst
  rw [Int.floor_add_natCast] at hf
  have hft : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr ht
  change ⌊s⌋.toNat ≤ ⌊t⌋.toNat + g
  omega

private theorem floatL1Observation_shift [FloatCarrier A] (scale : Rat) (hs : scale ≠ 0)
    (a b : A) (hc : (floatCoordinateRadius a b).isSome = true)
    (z : Model (FloatCarrier.format (A := A)).val) (u : ℝ) :
    floatL1Observation scale a z u =
      floatL1Observation scale b z (u+((floatScoreChange a b / scale : Rat) : ℝ)) := by
  unfold floatCoordinateRadius at hc
  cases ha : decodeLocation a <;> cases hb : decodeLocation b
  · simp only [ha,hb] at hc
    split at hc
    next he => simp [floatL1Observation,ha,hb,he]
    next => contradiction
  · simp [ha,hb] at hc
  · simp [ha,hb] at hc
  · rename_i x y
    simp only [floatL1Observation,floatScoreChange,ha,hb]
    congr 1
    push_cast
    have hs' : (scale : ℝ) ≠ 0 := by exact_mod_cast hs
    field_simp
    ring

private theorem scoreCost_abs [FloatCarrier A] (a b : A)
    (hc : (floatCoordinateRadius a b).isSome = true) :
    |floatScoreChange a b| = floatCoordinateCost a b := by
  unfold floatCoordinateRadius at hc
  unfold floatScoreChange floatCoordinateCost floatCoordinateRadius
  cases ha : decodeLocation a <;> cases hb : decodeLocation b
  · simp only [ha,hb] at hc
    split at hc
    next he => simp [ha,hb,he]
    next => contradiction
  · simp [ha,hb] at hc
  · simp [ha,hb] at hc
  · simp [ha,hb]

private theorem vectorCost_fin [FloatCarrier A] {n : Nat} (x y : Fin n → A) :
    floatVectorCost 1 (List.ofFn x) (List.ofFn y) =
      ∑ i, floatCoordinateCost (x i) (y i) := by
  induction n with
  | zero => simp [floatVectorCost]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,Fin.sum_univ_succ]
    change floatCoordinateCost (x 0) (y 0)^1 + floatVectorCost 1
      (List.ofFn fun i => x i.succ) (List.ofFn fun i => y i.succ) = _
    rw [pow_one,ih]

private theorem realShell_measurable {n : Nat} (delta r : Nat) :
    Measurable (fun u : Fin n → ℝ => Sampler.realShell n delta r (List.ofFn u)) := by
  have h : Measurable (fun u : Fin n → ℝ => (∑ i, |u i|)/n+((delta-r : Nat) : ℝ)/delta) := by
    apply Measurable.add _ measurable_const
    apply Measurable.div_const
    exact Finset.measurable_fun_sum _ (fun i _ => continuous_abs.measurable.comp (measurable_pi_apply i))
  simp_rw [realShell_fin]
  exact (measurable_of_countable Int.toNat).comp h.floor

theorem continuousL1Staircase_point_fin [FloatCarrier A] (delta r rd en ed n g : Nat)
    (hn : 0 < n) (hd : 0 < delta) (hrd : 0 < rd) (he : 0 < en) (hed : 0 < ed)
    (x y : Fin n → A)
    (hc : ∀ i, (floatCoordinateRadius (x i) (y i)).isSome = true)
    (hb : ∑ i, floatCoordinateCost (x i) (y i) ≤ (delta : Rat)*g/rd)
    (z : Fin n → Model (FloatCarrier.format (A := A)).val) :
    (continuousL1Staircase delta r rd en ed he hed (List.ofFn x)).law (List.ofFn z) ≤
      ENNReal.ofReal (Real.exp ((en : ℝ)*g/ed)) *
        (continuousL1Staircase delta r rd en ed he hed (List.ofFn y)).law (List.ofFn z) := by
  obtain ⟨c,hc'⟩ := continuousL1Staircase_integral (A := A) delta r rd en ed n hn hd hrd he hed
  rw [hc',hc']
  let scale := continuousL1Scale delta rd n
  let v : Fin n → ℝ := fun i => ((floatScoreChange (x i) (y i) / scale : Rat) : ℝ)
  let E := ENNReal.ofReal (Real.exp ((en : ℝ)*g/ed))
  let D (u : Fin n → ℝ) := c*ENNReal.ofReal (Real.exp (-(en : ℝ)*
      (Sampler.realShell n delta r (List.ofFn u) : ℝ)/ed))
  let Gx := floatL1ObservationFin scale x z
  let Gy := floatL1ObservationFin scale y z
  have hs := continuousL1Scale_pos delta rd n hd hrd hn
  have hsv : (0 : ℝ) < scale := by exact_mod_cast hs
  have hv : ∑ i, |v i| ≤ (n : ℝ)*g := by
    have heq (i : Fin n) : |v i| = ((floatCoordinateCost (x i) (y i) : Rat) : ℝ)/(scale : ℝ) := by
      dsimp [v]
      push_cast
      rw [abs_div,abs_of_pos hsv]
      exact congrArg (fun t : ℝ => t/(scale : ℝ))
        (by exact_mod_cast scoreCost_abs (x i) (y i) (hc i))
    simp_rw [heq]
    rw [← Finset.sum_div]
    apply (div_le_iff₀ hsv).mpr
    have hh : (∑ i, (floatCoordinateCost (x i) (y i) : ℝ)) ≤ (delta : ℝ)*g/rd := by
      exact_mod_cast hb
    convert hh using 1
    dsimp [scale,continuousL1Scale]
    push_cast
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have hrd' : (rd : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hG (u : Fin n → ℝ) : Gx u = Gy (u+v) := by
    unfold Gx Gy floatL1ObservationFin
    apply Finset.prod_congr rfl
    intro i _
    exact floatL1Observation_shift scale hs.ne' (x i) (y i) (hc i) (z i) (u i)
  have hD (u : Fin n → ℝ) : D u ≤ E*D (u+v) := by
    have hb' := realShell_shift delta r g hn u v hv
    have hb'' : (Sampler.realShell n delta r (List.ofFn (u+v)) : ℝ) ≤
        (Sampler.realShell n delta r (List.ofFn u) : ℝ)+g := by exact_mod_cast hb'
    have hcoef : 0 ≤ (en : ℝ)/ed := by positivity
    have hmul := mul_le_mul_of_nonneg_left hb'' hcoef
    have hh : -(en : ℝ)*(Sampler.realShell n delta r (List.ofFn u) : ℝ)/ed ≤
        (en : ℝ)*g/ed - (en : ℝ)*(Sampler.realShell n delta r (List.ofFn (u+v)) : ℝ)/ed := by
      linarith [show (en : ℝ)/ed * ((Sampler.realShell n delta r (List.ofFn u) : ℝ)+g) =
        (en : ℝ)*(Sampler.realShell n delta r (List.ofFn u) : ℝ)/ed+(en : ℝ)*g/ed by ring,
        show (en : ℝ)/ed*(Sampler.realShell n delta r (List.ofFn (u+v)) : ℝ) =
          (en : ℝ)*(Sampler.realShell n delta r (List.ofFn (u+v)) : ℝ)/ed by ring]
    unfold D E
    rw [← mul_assoc,mul_comm (ENNReal.ofReal (Real.exp ((en : ℝ)*g/ed))) c,mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    apply mul_le_mul_left'
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    simpa only [sub_eq_add_neg,neg_mul,neg_div] using hh
  have hDmeas : Measurable D := by
    apply measurable_const.mul
    apply (measurable_of_countable (fun k : Nat => ENNReal.ofReal (Real.exp (-(en : ℝ)*(k : ℝ)/ed)))).comp
    exact realShell_measurable delta r
  have hGy := floatL1ObservationFin_measurable scale y z
  have hp : MeasurePreserving (fun u : Fin n → ℝ => u+v) volume volume := by
    exact volume_preserving_pi (fun i => measurePreserving_add_right volume (v i))
  change (∫⁻ u, D u * Gx u) ≤ E * ∫⁻ u, D u * Gy u
  rw [← lintegral_const_mul _ (hDmeas.mul hGy)]
  calc
    _ ≤ ∫⁻ u, E*(D (u+v)*Gy (u+v)) := by
      apply lintegral_mono
      intro u
      rw [hG,← mul_assoc]
      exact mul_le_mul' (hD u) le_rfl
    _ = _ := hp.lintegral_comp (measurable_const.mul (hDmeas.mul hGy))

theorem continuousL1Staircase_point [FloatCarrier A] (delta r rd en ed g : Nat)
    (hd : 0 < delta) (hrd : 0 < rd) (he : 0 < en) (hed : 0 < ed)
    (x y : List A) (hlen : x.length = y.length)
    (hc : floatVectorCompatible x y) (hb : floatVectorCost 1 x y ≤ (delta : Rat)*g/rd)
    (z : List (Model (FloatCarrier.format (A := A)).val)) :
    (continuousL1Staircase delta r rd en ed he hed x).law z ≤
      ENNReal.ofReal (Real.exp ((en : ℝ)*g/ed)) *
        (continuousL1Staircase delta r rd en ed he hed y).law z := by
  classical
  by_cases hz : x.length = z.length
  · cases x with
    | nil =>
      have hy : y = [] := List.length_eq_zero_iff.mp hlen.symm
      have hz' : z = [] := List.length_eq_zero_iff.mp hz.symm
      subst y
      subst z
      simp [continuousL1Staircase,Sampler.law_pure]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
    | cons a xs =>
      let x := a::xs
      let n := x.length
      have hn : 0 < n := by simp [n,x]
      let xf : Fin n → A := fun i => x.get i
      let yf : Fin n → A := fun i => y.get (Fin.cast hlen i)
      let zf : Fin n → Model (FloatCarrier.format (A := A)).val := fun i => z.get (Fin.cast hz i)
      have hx : List.ofFn xf = x := by simp [xf,List.ofFn_get]
      have hy : List.ofFn yf = y := by
        apply List.ext_get
        · simp [n,hlen]
        · intro i hi hi'
          simp [yf,List.get_ofFn]
      have hzf : List.ofFn zf = z := by
        apply List.ext_get
        · simp [n,hz]
        · intro i hi hi'
          simp [zf,List.get_ofFn]
      have hcf (i : Fin n) : (floatCoordinateRadius (xf i) (yf i)).isSome = true := by
        apply hc
        rw [← hx,← hy,zip_ofFn]
        exact List.mem_ofFn.mpr ⟨i,rfl⟩
      have hbf : ∑ i, floatCoordinateCost (xf i) (yf i) ≤ (delta : Rat)*g/rd := by
        rw [← vectorCost_fin,hx,hy]
        exact hb
      have h := continuousL1Staircase_point_fin delta r rd en ed n g hn hd hrd he hed xf yf hcf hbf zf
      rwa [hx,hy,hzf] at h
  · rw [continuousL1Staircase_length_zero delta r rd en ed he hed x z hz]
    exact bot_le

theorem continuousL1Staircase_sound [FloatCarrier A] [ExactRatCast Q]
    (delta r rd en ed : Nat) (hd : 0 < delta) (hrd : 0 < rd)
    (he : 0 < en) (hed : 0 < ed) (x y : List A) (d : Q)
    (h : floatVectorClose 1 x y d) :
    (continuousStaircaseMap delta rd en ed d).Holds
      (continuousL1Staircase delta r rd en ed he hed x).law
      (continuousL1Staircase delta r rd en ed he hed y).law := by
  cases hq : ExactRatCast.toRat? d with
  | none =>
    simp only [continuousStaircaseMap,hq]
    constructor <;> repeat' first | constructor | intro b hb; contradiction
  | some q =>
    rw [floatVectorClose,hq] at h
    obtain ⟨hn,hlen,hc,hb⟩ := h
    simp only [continuousStaircaseMap,hq]
    let g := continuousStaircaseGroups delta rd q
    have hcover := continuousStaircaseGroups_covers delta rd q hd hrd hn
    have hb' : floatVectorCost 1 x y ≤ (delta : Rat)*g/rd := (by simpa only [pow_one] using hb : floatVectorCost 1 x y ≤ q).trans hcover
    have bound (u v : List A) (hl : u.length = v.length)
        (hc' : floatVectorCompatible u v)
        (hb'' : floatVectorCost 1 u v ≤ (delta : Rat)*g/rd) :
        MaxDivergence.Holds (Numerics.roundUp ((en : Rat)*(g : Rat)/ed))
          (continuousL1Staircase delta r rd en ed he hed u).law
          (continuousL1Staircase delta r rd en ed he hed v).law := by
      apply MaxDivergence.of_exp_bound
      · positivity
      · intro event
        apply Law.mass_le_mul
        intro z
        have hp := continuousL1Staircase_point delta r rd en ed g hd hrd he hed u v hl hc' hb'' z
        push_cast
        exact hp
    exact PrivacyGuarantee.pureDP_sound _ _ _
      (bound x y hlen hc hb')
      (bound y x hlen.symm (floatVectorCompatible_comm hc) (by rwa [floatVectorCost_comm]))

def makeFloatListL1Staircase [LE A] [FloatCarrier A] [ExactRatCast Q]
    (domain : VectorDomain (FloatDomain A)) (metric : L1Distance Q)
    (hc : domain.elementDomain.nan = false)
    (delta r rd en ed : Nat) (hd : 0 < delta) (_hr : 0 < r ∧ r ≤ delta)
    (hrd : 0 < rd) (he : 0 < en) (hed : 0 < ed) :
    VerifiedMeasurement (VectorDomain (FloatDomain A)) (L1Distance Q) (List A) :=
  let m : VerifiedMeasurement (VectorDomain (FloatDomain A)) (L1Distance Q)
      (List (Model (FloatCarrier.format (A := A)).val)) := {
    inputDomain := domain
    inputMetric := metric
    inputCompatible := hc
    eval := continuousL1Staircase delta r rd en ed he hed
    map := continuousStaircaseMap delta rd en ed
    normalized x _ := continuousL1Staircase_normalized delta r rd en ed hd hrd he hed x
    private' x y d _ _ h := continuousL1Staircase_sound delta r rd en ed hd hrd he hed x y d h
  }
  m.postprocess (List.map FloatCarrier.decode)

def makeFloatVectorL1Staircase [ExactRatCast Q]
    (domain : FloatArrayDomain) (metric : L1Distance Q)
    (hc : domain.elementDomain.nan = false)
    (delta r rd en ed : Nat) (hd : 0 < delta) (_hr : 0 < r ∧ r ≤ delta)
    (hrd : 0 < rd) (he : 0 < en) (hed : 0 < ed) :
    VerifiedMeasurement FloatArrayDomain (L1Distance Q) FloatArray :=
  let m : VerifiedMeasurement FloatArrayDomain (L1Distance Q) (List (Model FloatFormat.binary64)) := {
    inputDomain := domain
    inputMetric := metric
    inputCompatible := hc
    eval x := continuousL1Staircase delta r rd en ed he hed x.data.toList
    map := continuousStaircaseMap delta rd en ed
    normalized x _ := continuousL1Staircase_normalized delta r rd en ed hd hrd he hed x.data.toList
    private' x y d _ _ h := continuousL1Staircase_sound delta r rd en ed hd hrd he hed x.data.toList y.data.toList d h
  }
  m.postprocess (fun zs => (zs.map Numerics.toFloat).toFloatArray)

#print axioms makeFloatListL1Staircase
#print axioms makeFloatVectorL1Staircase

end OpenDP
