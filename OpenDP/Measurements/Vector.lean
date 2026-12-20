module

public import OpenDP.Measurements.Laplace
public import OpenDP.Measurements.Gaussian
public import OpenDP.Measurements.Continuous
public import OpenDP.Measurements.Independent
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open scoped ENNReal BigOperators

namespace OpenDP

open Compact (Sampler)
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

theorem coordinateDistance_comm [IntegerCarrier A] (power : Nat) (x y : List A) :
    coordinateDistance power x y = coordinateDistance power y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => rfl
    | cons b ys =>
      have hab : (IntegerCarrier.embed a-IntegerCarrier.embed b).natAbs =
          (IntegerCarrier.embed b-IntegerCarrier.embed a).natAbs := by omega
      simp only [coordinateDistance,List.zipWith,List.sum_cons]
      rw [hab]
      exact congrArg ((IntegerCarrier.embed b-IntegerCarrier.embed a).natAbs ^ power + ·) (ih ys)

private theorem coordinate_bound (x y : Int) :
    x ≤ y+((x-y).natAbs : Int) ∧ y ≤ x+((x-y).natAbs : Int) := by
  omega

private theorem vectorLaplace_point [IntegerCarrier A] (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x y : List A) (h : x.length = y.length) (z : List Int) :
    (vectorNoise (fun a : A => laplaceAt num den hn hd (IntegerCarrier.embed a)) x).law z ≤
      ENNReal.ofReal (Real.exp ((den : ℝ)*(coordinateDistance 1 x y : ℝ)/num)) *
        (vectorNoise (fun a : A => laplaceAt num den hn hd (IntegerCarrier.embed a)) y).law z := by
  let cost (a b : A) : ℝ := (den : ℝ)*((IntegerCarrier.embed a-IntegerCarrier.embed b).natAbs : ℝ)/num
  have he (u v : List A) : (List.zipWith cost u v).sum =
      (den : ℝ)*(coordinateDistance 1 u v : ℝ)/num := by
    induction u generalizing v with
    | nil => simp [coordinateDistance]
    | cons a us ih =>
      cases v with
      | nil => simp [coordinateDistance]
      | cons b vs =>
        rw [show coordinateDistance 1 (a::us) (b::vs) =
            (IntegerCarrier.embed a-IntegerCarrier.embed b).natAbs + coordinateDistance 1 us vs by simp [coordinateDistance],
          List.zipWith,List.sum_cons,ih vs,Nat.cast_add]
        dsimp [cost]
        ring
  rw [← he x y]
  refine vectorPointBound (fun a : A => laplaceAt num den hn hd (IntegerCarrier.embed a)) cost x y h ?_ z
  intro a b _ c
  have hb := coordinate_bound (IntegerCarrier.embed a) (IntegerCarrier.embed b)
  exact Law.point_le_mul _ _ _
    (laplaceAt_bound num den hn hd (IntegerCarrier.embed a) (IntegerCarrier.embed b) (IntegerCarrier.embed a-IntegerCarrier.embed b).natAbs hb.1 hb.2) c

private theorem vectorGaussian_zCDP [IntegerCarrier A] (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x y : List A) (h : x.length = y.length) :
    ZCDP.Holds ((coordinateDistance 2 x y : Rat)*den*den/(2*(num : Rat)*num))
      (vectorNoise (fun a : A => gaussianAt num den hn hd (IntegerCarrier.embed a)) x).law
      (vectorNoise (fun a : A => gaussianAt num den hn hd (IntegerCarrier.embed a)) y).law := by
  refine vectorZCDP (fun a : A => gaussianAt num den hn hd (IntegerCarrier.embed a))
    (fun a b => gaussianRho num den (IntegerCarrier.embed a-IntegerCarrier.embed b).natAbs)
    (fun u v => (coordinateDistance 2 u v : Rat)*den*den/(2*(num : Rat)*num)) ?_ ?_ x y h ?_
  · simp [coordinateDistance]
  · intro a b xs ys
    simp only [coordinateDistance,List.zipWith,List.sum_cons,gaussianRho,gaussianSquaredCost,Nat.cast_add,Nat.cast_pow]
    ring
  · intro a b _
    have hb := coordinate_bound (IntegerCarrier.embed a) (IntegerCarrier.embed b)
    exact gaussianAt_zCDP num den hn hd (IntegerCarrier.embed a) (IntegerCarrier.embed b) (IntegerCarrier.embed a-IntegerCarrier.embed b).natAbs hb.1 hb.2

/-- The canonical release map depends only on the machine carrier. -/
def vectorReleaseFinish [IntegerCarrier A] (domain : VectorDomain (IntDomain A)) : List Int → List A :=
  List.map (IntegerCarrier.release domain.elementDomain.carrierBounds)

def makeVectorLaplace [LE A] [IntegerCarrier A] [ExactRatCast Q] (domain : VectorDomain (IntDomain A))
    (metric : L1Distance Q) (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    Measurement (VectorDomain (IntDomain A)) (L1Distance Q) (List A) Id Compact.Sampler :=
  let m : Measurement (VectorDomain (IntDomain A)) L1Distance (List Int) Id Compact.Sampler := {
    inputDomain := domain
    inputMetric := .unit
    inputCompatible := True.intro
    eval := vectorNoise (fun a => laplaceAt num den hn hd (IntegerCarrier.embed a))
    map d := PrivacyGuarantee.pureDP (Numerics.roundUp ((den : Rat)*(d : Rat)/num))
    checked := fun _ _ => {
      normalized x _ := vectorNoise_normalized _ (fun a => laplaceAt_normalized num den hn hd (IntegerCarrier.embed a)) x
      private' x y d _ _ h := by
        have h := (integralRadiusClose_nat d (fun r => x.length = y.length ∧ coordinateDistance 1 x y ≤ r)).mp h
        have bound (u v : List A) (hlen : u.length = v.length)
            (hdist : coordinateDistance 1 u v ≤ d) :
            MaxDivergence.Holds (Numerics.roundUp ((den : Rat)*(d : Rat)/num))
              (vectorNoise (fun a : A => laplaceAt num den hn hd (IntegerCarrier.embed a)) u).law
              (vectorNoise (fun a : A => laplaceAt num den hn hd (IntegerCarrier.embed a)) v).law := by
          apply MaxDivergence.of_point_bound
          · positivity
          · intro z
            apply (vectorLaplace_point num den hn hd u v hlen z).trans
            apply mul_le_mul' _ le_rfl
            apply ENNReal.ofReal_le_ofReal
            apply Real.exp_le_exp.mpr
            push_cast
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by exact_mod_cast hdist) (by positivity)) (by positivity)
        exact PrivacyGuarantee.pureDP_sound _ _ _ (bound x y h.1 h.2)
          (bound y x h.1.symm (by rw [coordinateDistance_comm 1 y x]; exact h.2))
    }
  }
  (m.postprocess (vectorReleaseFinish domain)).withDistance metric integralRadius True.intro
    (by
      intro x y d r hr h
      exact integralRadiusClose_rebase (close := (fun n => x.length = y.length ∧ coordinateDistance 1 x y ≤ n)) hr h)

def makeVectorGaussian [LE A] [IntegerCarrier A] [ExactRatCast Q] (domain : VectorDomain (IntDomain A))
    (metric : L2Distance Q) (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    Measurement (VectorDomain (IntDomain A)) (L2Distance Q) (List A) Id Compact.Sampler :=
  let m : Measurement (VectorDomain (IntDomain A)) (L2Distance Rat) (List Int) Id Compact.Sampler := {
    inputDomain := domain
    inputMetric := .unit
    inputCompatible := True.intro
    eval := vectorNoise (fun a => gaussianAt num den hn hd (IntegerCarrier.embed a))
    map (q : Rat) := PrivacyGuarantee.zCDP (gaussianSquaredCost num den (q*q))
    checked := fun _ _ => {
      normalized x _ := vectorNoise_normalized _ (fun a =>
        Sampler.map_normalized _ _ (Sampler.discreteGaussian_normalized num den hn hd)) x
      private' x y (q : Rat) _ _ h := by
        have bound (u v : List A) (hlen : u.length = v.length)
            (hdist : (coordinateDistance 2 u v : Rat) ≤ q*q) :
            ZCDP.Holds (gaussianSquaredCost num den (q*q))
              (vectorNoise (fun a : A => gaussianAt num den hn hd (IntegerCarrier.embed a)) u).law
              (vectorNoise (fun a : A => gaussianAt num den hn hd (IntegerCarrier.embed a)) v).law := by
          apply ZCDP.weaken _ _ _ _ (vectorGaussian_zCDP num den hn hd u v hlen)
          unfold gaussianSquaredCost
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdist (by positivity)) (by positivity))
            (by positivity)
        exact PrivacyGuarantee.zCDP_sound _ _ _ (bound x y h.2.1 h.2.2)
          (bound y x h.2.1.symm (by rw [coordinateDistance_comm 2 y x]; exact h.2.2))
    }
  }
  (m.postprocess (vectorReleaseFinish domain)).withDistance metric ExactRatCast.toRat?
    True.intro (by
      intro x y d q hr h
      change (match ExactRatCast.toRat? d with
        | none => ExactRatCast.isPosInf d = true
        | some r => 0 ≤ r ∧ x.length = y.length ∧ (coordinateDistance 2 x y : Rat) ≤ r*r) at h
      rwa [hr] at h)

def makeVectorLaplaceFloat [LE A] [IntegerCarrier A] [ExactRatCast Q] (domain : VectorDomain (IntDomain A))
    (metric : L1Distance Q) (scale : Float) :
    Option (Measurement (VectorDomain (IntDomain A)) (L1Distance Q) (List A) Id Compact.Sampler) :=
  match decodeFloat scale with
  | none => none
  | some s =>
    integerNoiseAtScale s (fun _ => makeZeroVectorLaplace domain metric)
      (makeVectorLaplace domain metric)

def makeVectorGaussianFloat [LE A] [IntegerCarrier A] [ExactRatCast Q] (domain : VectorDomain (IntDomain A)) (metric : L2Distance Q)
    (scale : Float) :
    Option (Measurement (VectorDomain (IntDomain A)) (L2Distance Q) (List A) Id Compact.Sampler) :=
  match decodeFloat scale with
  | none => none
  | some s =>
    integerNoiseAtScale s (fun _ => makeZeroVectorGaussian domain metric)
      (makeVectorGaussian domain metric)

private theorem vectorFloatLaplace_bound [FloatCarrier A] (scale : Rat) (hs : 0 < scale)
    (x y : List A) (d : Rat) (hd : 0 ≤ d)
    (hlen : x.length = y.length) (hc : floatVectorCompatible x y)
    (h : floatVectorCost 1 x y ≤ d) :
    MaxDivergence.Holds (Numerics.roundUp (d/scale))
      (vectorNoise (floatRelease false scale) x).law
      (vectorNoise (floatRelease false scale) y).law := by
  apply MaxDivergence.of_point_bound (d/scale) (div_nonneg hd hs.le)
  intro z
  let cost (a b : A) : ℝ := ((floatCoordinateCost a b / scale : Rat) : ℝ)
  have he (u v : List A) : (List.zipWith cost u v).sum =
      ((floatVectorCost 1 u v / scale : Rat) : ℝ) := by
    induction u generalizing v with
    | nil => simp [floatVectorCost]
    | cons a us ih =>
      cases v with
      | nil => simp [floatVectorCost]
      | cons b vs =>
        rw [show floatVectorCost 1 (a::us) (b::vs) =
            floatCoordinateCost a b + floatVectorCost 1 us vs by simp [floatVectorCost],
          List.zipWith,List.sum_cons,ih vs]
        dsimp [cost]
        push_cast
        ring
  apply (vectorPointBound (floatRelease false scale) cost x y hlen
    (fun a b hab => floatCoordinate_point scale hs a b (hc a b hab)) z).trans
  rw [he]
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact_mod_cast (div_le_div_of_nonneg_right h hs.le)

private theorem vectorFloatGaussian_bound [FloatCarrier A] (scale : Rat) (hs : 0 < scale)
    (x y : List A) (d : Rat) (hlen : x.length = y.length)
    (hc : floatVectorCompatible x y) (h : floatVectorCost 2 x y ≤ d*d) :
    ZCDP.Holds (d^2/(2*scale^2))
      (vectorNoise (floatRelease true scale) x).law
      (vectorNoise (floatRelease true scale) y).law := by
  apply ZCDP.weaken _ _ _ _ (vectorZCDP (floatRelease true scale)
    (fun a b => floatCoordinateCost a b ^ 2 / (2*scale^2))
    (fun u v => floatVectorCost 2 u v / (2*scale^2)) _ _ x y hlen
    (fun a b hab => floatCoordinate_zCDP scale hs a b (hc a b hab)))
  · simpa only [pow_two] using div_le_div_of_nonneg_right h
      (show 0 ≤ 2*scale^2 by positivity)
  · simp [floatVectorCost]
  · intro a b xs ys
    simp only [floatVectorCost,List.zipWith,List.sum_cons]
    ring

/-- Round each coordinate once, then pack the resulting list. -/
def floatCoordinatesRelease [FloatCarrier A] (gaussian : Bool) (scale : Rat)
    (finish : List A → B) (xs : List A) : Sampler B :=
  Sampler.map (finish ∘ List.map FloatCarrier.decode) (vectorNoise (floatRelease gaussian scale) xs)

theorem floatCoordinatesRelease_normalized [FloatCarrier A] (gaussian : Bool) (scale : Rat)
    (hs : 0 < scale) (finish : List A → B) (xs : List A) :
    (floatCoordinatesRelease gaussian scale finish xs).Normalized :=
  Sampler.map_normalized _ _ (vectorNoise_normalized _ (floatRelease_normalized gaussian scale hs) xs)

def floatVectorRelease (gaussian : Bool) (scale : Rat) (x : FloatArray) : Sampler FloatArray :=
  floatCoordinatesRelease gaussian scale List.toFloatArray x.data.toList

theorem floatVectorRelease_normalized (gaussian : Bool) (scale : Rat)
    (hs : 0 < scale) (x : FloatArray) : (floatVectorRelease gaussian scale x).Normalized :=
  floatCoordinatesRelease_normalized gaussian scale hs _ _

theorem floatVectorKernel_sound [FloatCarrier A] [ExactRatCast Q] (gaussian : Bool) (scale : Rat) (hs : 0 < scale)
    (x y : List A) (d : Q)
    (h : floatVectorClose (if gaussian then 2 else 1) x y d) :
    (continuousFloatMap gaussian scale d).Holds
      (vectorNoise (floatRelease gaussian scale) x).law
      (vectorNoise (floatRelease gaussian scale) y).law := by
  cases hd : ExactRatCast.toRat? d with
  | none =>
    simp only [continuousFloatMap,hd]
    exact PrivacyGuarantee.empty_sound _ _
  | some q =>
    rw [floatVectorClose,hd] at h
    obtain ⟨hq,hlen,hc,hcost⟩ := h
    cases gaussian
    · simp only [Bool.false_eq_true,ite_false,pow_one] at hcost
      simp only [continuousFloatMap,hd,Bool.false_eq_true,ite_false]
      exact PrivacyGuarantee.pureDP_sound _ _ _
        (vectorFloatLaplace_bound scale hs _ _ q hq hlen hc hcost)
        (vectorFloatLaplace_bound scale hs _ _ q hq hlen.symm
          (floatVectorCompatible_comm hc) (by rwa [floatVectorCost_comm]))
    · simp only [ite_true,pow_two] at hcost
      simp only [continuousFloatMap,hd,ite_true]
      exact PrivacyGuarantee.zCDP_sound _ _ _
        (vectorFloatGaussian_bound scale hs _ _ q hlen hc hcost)
        (vectorFloatGaussian_bound scale hs _ _ q hlen.symm
          (floatVectorCompatible_comm hc) (by rwa [floatVectorCost_comm]))

/-- Construct a release from a verified coordinate kernel, regardless of
    independence of the sampled coordinates or the input container. -/
def makeCoordinateRelease [Domain D] [Metric M] [MetricSpace D M]
    (domain : D) (metric : M) (hc : MetricSpace.compatible domain metric)
    (coords : Domain.Carrier D → List A) (finish : B → C)
    (dist : Metric.Distance M → Q) (close : List A → List A → Q → Prop)
    (hclose : ∀ x y d, MetricSpace.close domain metric x y d →
      close (coords x) (coords y) (dist d))
    (kernel : List A → Sampler B) (cost : Q → PrivacyGuarantee)
    (hn : ∀ xs, (kernel xs).Normalized)
    (hp : ∀ xs ys d, close xs ys d → (cost d).Holds (kernel xs).law (kernel ys).law) :
    Measurement D M C Id Compact.Sampler :=
  let m : Measurement D M B Id Compact.Sampler := {
    inputDomain := domain
    inputMetric := metric
    inputCompatible := hc
    eval x := kernel (coords x)
    map d := cost (dist d)
    checked := fun _ _ => {
      normalized x _ := hn (coords x)
      private' x y d _ _ h := hp (coords x) (coords y) (dist d) (hclose x y d h)
    }
  }
  m.postprocess finish

def floatListRelease [FloatCarrier A] (gaussian : Bool) (scale : Rat) (xs : List A) :
    Sampler (List A) :=
  floatCoordinatesRelease gaussian scale id xs

theorem floatListRelease_normalized [FloatCarrier A] (gaussian : Bool) (scale : Rat)
    (hs : 0 < scale) (xs : List A) : (floatListRelease gaussian scale xs).Normalized :=
  floatCoordinatesRelease_normalized gaussian scale hs _ _

/-- A common constructor for dense floating-point releases, independent of
    the coordinate container and the metric's radius representation. -/
def makeFloatVectorNoise [Domain D] [Metric M] [MetricSpace D M]
    [FloatCarrier A] [ExactRatCast Q] (gaussian : Bool)
    (domain : D) (metric : M) (hc : MetricSpace.compatible domain metric)
    (coords : Domain.Carrier D → List A) (finish : List A → B)
    (dist : Metric.Distance M → Q)
    (sound : ∀ x y d, MetricSpace.close domain metric x y d →
      floatVectorClose (if gaussian then 2 else 1) (coords x) (coords y) (dist d))
    (scale : Rat) (hs : 0 < scale) : Measurement D M B Id Compact.Sampler :=
  makeCoordinateRelease domain metric hc coords (finish ∘ List.map FloatCarrier.decode)
    dist (floatVectorClose (if gaussian then 2 else 1)) sound
    (vectorNoise (floatRelease gaussian scale)) (continuousFloatMap gaussian scale)
    (vectorNoise_normalized _ (floatRelease_normalized gaussian scale hs))
    (floatVectorKernel_sound gaussian scale hs)

/-- Decode the scale once and use the same coordinate and metric adapters
    for both deterministic and positive-scale releases. -/
def makeFloatVectorNoiseFromFloat [Domain D] [Metric M] [MetricSpace D M]
    [FloatCarrier A] [ExactRatCast Q] (gaussian : Bool)
    (domain : D) (metric : M) (hc : MetricSpace.compatible domain metric)
    (coords : Domain.Carrier D → List A) (finish : List A → B)
    (dist : Metric.Distance M → Q)
    (sound : ∀ x y d, MetricSpace.close domain metric x y d →
      floatVectorClose (if gaussian then 2 else 1) (coords x) (coords y) (dist d))
    (scale : Float) : Option (Measurement D M B Id Compact.Sampler) :=
  match decodeFloat scale with
  | none => none
  | some s => noiseAtScale s
      (fun _ => makeZeroFloatVector domain metric hc coords finish
        (if gaussian then 2 else 1) (by cases gaussian <;> decide) dist sound)
      (makeFloatVectorNoise gaussian domain metric hc coords finish dist sound s)

def makeFloatListLaplace [LE A] [FloatCarrier A] [ExactRatCast Q] (domain : VectorDomain (FloatDomain A))
    (metric : L1Distance Q) (hc : domain.elementDomain.nan = false)
    (scale : Rat) (hs : 0 < scale) :
    Measurement (VectorDomain (FloatDomain A)) (L1Distance Q) (List A) Id Compact.Sampler :=
  makeFloatVectorNoise (Q := Q) false domain metric hc id id id
    (fun _ _ _ h => h) scale hs

def makeFloatListGaussian [LE A] [FloatCarrier A] [ExactRatCast Q] (domain : VectorDomain (FloatDomain A))
    (metric : L2Distance Q) (hc : domain.elementDomain.nan = false)
    (scale : Rat) (hs : 0 < scale) :
    Measurement (VectorDomain (FloatDomain A)) (L2Distance Q) (List A) Id Compact.Sampler :=
  makeFloatVectorNoise (Q := Q) true domain metric hc id id id
    (fun _ _ _ h => h) scale hs

def makeFloatVectorLaplace [ExactRatCast Q] (domain : FloatArrayDomain) (metric : L1Distance Q)
    (hc : domain.elementDomain.nan = false) (scale : Rat) (hs : 0 < scale) :
    Measurement FloatArrayDomain (L1Distance Q) FloatArray Id Compact.Sampler :=
  makeFloatVectorNoise (Q := Q) false domain metric hc (fun x => x.data.toList) List.toFloatArray id
    (fun _ _ _ h => h) scale hs

def makeFloatVectorGaussian [ExactRatCast Q] (domain : FloatArrayDomain) (metric : L2Distance Q)
    (hc : domain.elementDomain.nan = false) (scale : Rat) (hs : 0 < scale) :
    Measurement FloatArrayDomain (L2Distance Q) FloatArray Id Compact.Sampler :=
  makeFloatVectorNoise (Q := Q) true domain metric hc (fun x => x.data.toList) List.toFloatArray id
    (fun _ _ _ h => h) scale hs

end OpenDP

