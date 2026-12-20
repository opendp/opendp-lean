module

public import OpenDP.Measurements.StaircaseContinuous
public import OpenDP.Samplers.StaircaseContinuousL1

@[expose] public section

open scoped ENNReal BigOperators
open OpenDP.Numerics
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

namespace OpenDP

open Compact (Sampler)
open Compact.Sampler
open MeasureTheory

/-- Retain the full dimension even when some locations are exceptional.
    The corresponding latent coordinates are discarded after sampling. -/
def simplexLocation [FloatCarrier A] (a : A) : Rat :=
  (decodeLocation a).getD 0

def simplexOverride [FloatCarrier A] (a : A) :
    Option (Model (FloatCarrier.format (A := A)).val) :=
  match decodeLocation a with
  | some _ => none
  | none => some (FloatCarrier.encode a)

def simplexRestore {fmt : ReleaseFormat} (mask : List (Option (Model fmt.val)))
    (zs : List (Model fmt.val)) : List (Model fmt.val) :=
  mask.zipWith (fun m z => m.getD z) zs

def floatSimplexBall [FloatCarrier A] (R : Rat) (xs : List A) :
    Sampler (List (Model (FloatCarrier.format (A := A)).val)) :=
  if xs.isEmpty then Sampler.pure [] else
    Sampler.map (simplexRestore (xs.map simplexOverride))
      (simplexBallReleaseFast (FloatCarrier.format (A := A)) R (xs.map simplexLocation))

theorem simplex_compatible_coordinate [FloatCarrier A] (a b : A)
    (hc : (floatCoordinateRadius a b).isSome = true) :
    simplexOverride a = simplexOverride b ∧
      |simplexLocation a-simplexLocation b| = floatCoordinateCost a b := by
  rw [floatCoordinateRadius_eq] at hc
  unfold simplexOverride simplexLocation floatCoordinateCost
  rw [floatCoordinateRadius_eq]
  cases ha : decodeLocation a <;> cases hb : decodeLocation b
  · simp only [ha,hb] at hc
    split at hc
    next he => simp [he]
    next => contradiction
  · simp [ha,hb] at hc
  · simp [ha,hb] at hc
  · simp

theorem floatSimplexBall_normalized [FloatCarrier A] (R : Rat) (hR : 0 < R)
    (xs : List A) : (floatSimplexBall R xs).Normalized := by
  cases xs with
  | nil => simpa [floatSimplexBall] using Sampler.pure_normalized ([] : List (Model (FloatCarrier.format (A := A)).val))
  | cons a as =>
    let x : Fin (as.length+1) → A := fun i => (a::as).get i
    have hx : List.ofFn x = a::as := List.ofFn_get (a::as)
    have h := simplexBallReleaseFast_normalized (FloatCarrier.format (A := A)) R hR.ne'
      (fun i => simplexLocation (x i))
    have hm : List.ofFn (fun i => simplexLocation (x i)) = (a::as).map simplexLocation := by
      simpa only [List.map_ofFn, Function.comp_def] using congrArg (List.map simplexLocation) hx
    rw [hm] at h
    simp only [floatSimplexBall,List.isEmpty_cons,Bool.false_eq_true,ite_false]
    exact Sampler.map_normalized _ _ h

theorem floatSimplexBall_point_fin [FloatCarrier A] {n : Nat} (R S : Rat)
    (hR : 0 < R) (hS : 0 < S) (x y : Fin (n+1) → A)
    (hc : ∀ i, (floatCoordinateRadius (x i) (y i)).isSome = true)
    (hb : ∑ i, floatCoordinateCost (x i) (y i) ≤ S-R)
    (zs : List (Model (FloatCarrier.format (A := A)).val)) :
    (floatSimplexBall R (List.ofFn x)).law zs ≤
      (ENNReal.ofReal ((S : ℝ)/(R : ℝ)))^(n+1) *
        (floatSimplexBall S (List.ofFn y)).law zs := by
  have hm : (List.ofFn x).map simplexOverride = (List.ofFn y).map simplexOverride := by
    rw [List.map_ofFn,List.map_ofFn]
    congr 1
    funext i
    exact (simplex_compatible_coordinate _ _ (hc i)).1
  have hcost : ∑ i, |((simplexLocation (x i)) : ℝ)-((simplexLocation (y i)) : ℝ)| ≤
      (S : ℝ)-(R : ℝ) := by
    have h (i : Fin (n+1)) : |((simplexLocation (x i)) : ℝ)-((simplexLocation (y i)) : ℝ)| =
        (floatCoordinateCost (x i) (y i) : ℝ) := by
      exact_mod_cast (simplex_compatible_coordinate _ _ (hc i)).2
    simp_rw [h]
    exact_mod_cast hb
  have hx : (List.ofFn x).isEmpty = false := by rw [List.ofFn_succ]; rfl
  have hy : (List.ofFn y).isEmpty = false := by rw [List.ofFn_succ]; rfl
  simp only [floatSimplexBall,hx,hy,Bool.false_eq_true,ite_false,hm,List.map_ofFn]
  simp only [Sampler.map_law_push]
  apply Law.push_le_mul
  intro z
  exact simplexBallReleaseFast_point _ R S hR hS _ _ hcost z

/-- Draw one shared radius, then sample and round a uniform L1 ball.
    Radius weights and privacy accounting are shared with the L-infinity mechanism. -/
def continuousL1Staircase [FloatCarrier A] (delta r rd en ed : Nat)
    (hd : 0 < delta) (he : 0 < en) (hed : 0 < ed) (xs : List A) :
    Sampler (List (Model (FloatCarrier.format (A := A)).val)) :=
  if xs.isEmpty then Sampler.pure [] else
    (Sampler.radiusIndex xs.length ((xs.length+1)*r) ((xs.length+1)*delta)
      en ed (by positivity) he hed).bind fun k =>
        floatSimplexBall (continuousStaircaseRadius delta r rd k) xs

theorem continuousL1Staircase_normalized [FloatCarrier A] (delta r rd en ed : Nat)
    (hd : 0 < delta) (hr : 0 < r) (hrd : 0 < rd) (he : 0 < en) (hed : 0 < ed)
    (xs : List A) : (continuousL1Staircase delta r rd en ed hd he hed xs).Normalized := by
  unfold continuousL1Staircase
  split
  · exact Sampler.pure_normalized _
  · apply Sampler.normalized_bind
    · exact Sampler.radiusIndex_normalized _ _ _ _ _ (by positivity) (by positivity) he hed
    · intro k
      exact floatSimplexBall_normalized _ (continuousStaircaseRadius_pos delta r rd k hr hrd) xs

theorem continuousL1Staircase_point_fin [FloatCarrier A] {n : Nat}
    (delta r rd en ed g : Nat) (hd : 0 < delta) (hr : 0 < r)
    (hrd : 0 < rd) (he : 0 < en) (hed : 0 < ed)
    (x y : Fin (n+1) → A)
    (hc : ∀ i, (floatCoordinateRadius (x i) (y i)).isSome = true)
    (hb : ∑ i, floatCoordinateCost (x i) (y i) ≤ (delta : Rat)*g/rd)
    (zs : List (Model (FloatCarrier.format (A := A)).val)) :
    (continuousL1Staircase delta r rd en ed hd he hed (List.ofFn x)).law zs ≤
      ENNReal.ofReal (Real.exp ((en : ℝ)*g/ed)) *
        (continuousL1Staircase delta r rd en ed hd he hed (List.ofFn y)).law zs := by
  have hx : (List.ofFn x).isEmpty = false := by rw [List.ofFn_succ]; rfl
  have hy : (List.ofFn y).isEmpty = false := by rw [List.ofFn_succ]; rfl
  simp only [continuousL1Staircase,hx,hy,Bool.false_eq_true,ite_false,List.length_ofFn]
  apply continuousStaircaseMixture_point delta r rd en ed (n+1) g hd hr hrd he hed
    (fun R => floatSimplexBall R (List.ofFn x))
    (fun R => floatSimplexBall R (List.ofFn y)) zs
  intro k
  apply floatSimplexBall_point_fin _ _
    (continuousStaircaseRadius_pos delta r rd k hr hrd)
    (continuousStaircaseRadius_pos delta r rd (k+g) hr hrd) x y hc _ zs
  rw [continuousStaircaseRadius_shift,add_sub_cancel_left]
  exact hb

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


theorem continuousL1Staircase_point [FloatCarrier A] (delta r rd en ed g : Nat)
    (hd : 0 < delta) (hr : 0 < r) (hrd : 0 < rd) (he : 0 < en) (hed : 0 < ed)
    (x y : List A) (hlen : x.length = y.length)
    (hc : floatVectorCompatible x y) (hb : floatVectorCost 1 x y ≤ (delta : Rat)*g/rd)
    (z : List (Model (FloatCarrier.format (A := A)).val)) :
    (continuousL1Staircase delta r rd en ed hd he hed x).law z ≤
      ENNReal.ofReal (Real.exp ((en : ℝ)*g/ed)) *
        (continuousL1Staircase delta r rd en ed hd he hed y).law z := by
  classical
  cases x with
  | nil =>
    have hy : y = [] := List.length_eq_zero_iff.mp hlen.symm
    subst y
    simp only [continuousL1Staircase,List.isEmpty_nil,ite_true]
    by_cases hz : z = []
    · subst z
      simp [Sampler.law_pure]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    · simp [Sampler.law_pure,hz]
  | cons a xs =>
    let x := a::xs
    let xf : Fin (xs.length+1) → A := fun i => x.get i
    let yf : Fin (xs.length+1) → A := fun i => y.get (Fin.cast hlen i)
    have hx : List.ofFn xf = a::xs := List.ofFn_get x
    have ofFn_cast_get {B : Type} (w : List B) (m : Nat) (h : m = w.length) :
        List.ofFn (fun i : Fin m => w.get (Fin.cast h i)) = w := by
      subst m
      exact List.ofFn_get w
    have hy : List.ofFn yf = y := ofFn_cast_get y (xs.length+1) hlen
    have hcf (i : Fin (xs.length+1)) : (floatCoordinateRadius (xf i) (yf i)).isSome = true := by
      apply hc
      rw [← hx,← hy,simplex_zip_ofFn]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    have hbf : ∑ i, floatCoordinateCost (xf i) (yf i) ≤ (delta : Rat)*g/rd := by
      rw [← vectorCost_fin,hx,hy]
      exact hb
    have h := continuousL1Staircase_point_fin delta r rd en ed g hd hr hrd he hed xf yf hcf hbf z
    rwa [hx,hy] at h

theorem continuousL1Staircase_sound [FloatCarrier A] [ExactRatCast Q]
    (delta r rd en ed : Nat) (hd : 0 < delta) (hr : 0 < r) (hrd : 0 < rd)
    (he : 0 < en) (hed : 0 < ed) (x y : List A) (d : Q)
    (h : floatVectorClose 1 x y d) :
    (continuousStaircaseMap delta rd en ed d).Holds
      (continuousL1Staircase delta r rd en ed hd he hed x).law
      (continuousL1Staircase delta r rd en ed hd he hed y).law := by
  cases hq : ExactRatCast.toRat? d with
  | none =>
    simp only [continuousStaircaseMap,hq]
    exact PrivacyGuarantee.empty_sound _ _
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
          (continuousL1Staircase delta r rd en ed hd he hed u).law
          (continuousL1Staircase delta r rd en ed hd he hed v).law := by
      apply MaxDivergence.of_point_bound
      · positivity
      · intro z
        have hp := continuousL1Staircase_point delta r rd en ed g hd hr hrd he hed u v hl hc' hb'' z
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
    Measurement (VectorDomain (FloatDomain A)) (L1Distance Q) (List A) Id Compact.Sampler :=
  makeCoordinateRelease domain metric hc id (List.map FloatCarrier.decode)
    id (floatVectorClose 1) (fun _ _ _ h => h)
    (continuousL1Staircase delta r rd en ed hd he hed) (continuousStaircaseMap delta rd en ed)
    (continuousL1Staircase_normalized delta r rd en ed hd _hr.1 hrd he hed)
    (continuousL1Staircase_sound delta r rd en ed hd _hr.1 hrd he hed)

def makeFloatVectorL1Staircase [ExactRatCast Q]
    (domain : FloatArrayDomain) (metric : L1Distance Q)
    (hc : domain.elementDomain.nan = false)
    (delta r rd en ed : Nat) (hd : 0 < delta) (_hr : 0 < r ∧ r ≤ delta)
    (hrd : 0 < rd) (he : 0 < en) (hed : 0 < ed) :
    Measurement FloatArrayDomain (L1Distance Q) FloatArray Id Compact.Sampler :=
  makeCoordinateRelease domain metric hc (fun x => x.data.toList)
    (fun zs => (zs.map Numerics.toFloat).toFloatArray)
    id (floatVectorClose 1) (fun _ _ _ h => h)
    (continuousL1Staircase delta r rd en ed hd he hed) (continuousStaircaseMap delta rd en ed)
    (continuousL1Staircase_normalized delta r rd en ed hd _hr.1 hrd he hed)
    (continuousL1Staircase_sound delta r rd en ed hd _hr.1 hrd he hed)


#print axioms makeFloatListL1Staircase
#print axioms makeFloatVectorL1Staircase

end OpenDP
