module

public import OpenDP.Metrics

@[expose] public section

namespace OpenDP

open Compact (Sampler)
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- Select the deterministic release before constructing a positive-scale sampler. -/
def noiseAtScale {B : Type u} (scale : Rat) (zero : Unit → B)
    (positive : 0 < scale → B) : Option B :=
  if h : 0 < scale then some (positive h)
  else if scale = 0 then some (zero ()) else none

def integerNoiseAtScale {B : Type u} (scale : Rat) (zero : Unit → B)
    (positive : (num den : Nat) → 0 < num → 0 < den → B) : Option B :=
  noiseAtScale scale zero (fun hs =>
    have hn : 0 < scale.num.toNat := by
      have h : 0 < scale.num := Rat.num_pos.mpr hs
      omega
    positive scale.num.toNat scale.den hn scale.den_pos)

/-- A deterministic release has zero privacy cost when the distance certifies
    identical releases; otherwise it has no finite certificate. -/
def makeZeroScale [Domain D] [Metric M] [MetricSpace D M]
    (domain : D) (metric : M) (hc : MetricSpace.compatible domain metric)
    (release : Domain.Carrier D → B) (zero : Metric.Distance M → Bool)
    (sound : ∀ x y d, zero d = true → MetricSpace.close domain metric x y d →
      release x = release y) : VerifiedMeasurement D M B where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := hc
  eval x := Sampler.pure (release x)
  map d := if zero d then PrivacyGuarantee.pureDP (Model.posZero FloatFormat.binary64)
    else .symmetric {}
  normalized x _ := Sampler.pure_normalized _
  private' x y d _ _ h := by
    change (if zero d then PrivacyGuarantee.pureDP (Model.posZero FloatFormat.binary64)
      else .symmetric {}).Holds (Sampler.pure (release x)).law (Sampler.pure (release y)).law
    split
    next hz =>
      have he := sound x y d hz h
      rw [he]
      exact PrivacyGuarantee.pureDP_sound _ _ _
        (MaxDivergence.reflexive _) (MaxDivergence.reflexive _)
    next =>
      constructor <;> repeat' first | constructor | intro b hb; contradiction

def makeZeroInteger [LE A] [IntegerCarrier A] [ExactRatCast Q] (domain : IntDomain A)
    (metric : AbsoluteDistance Q) : VerifiedMeasurement (IntDomain A) (AbsoluteDistance Q) A :=
  makeZeroScale domain metric True.intro
    (fun x => IntegerCarrier.release domain.carrierBounds (IntegerCarrier.embed x))
    (fun d => integralRadius d == some 0) (by
      intro x y d hz h
      have hd : integralRadius d = some 0 := by simpa using hz
      have h := integralRadiusClose_of_some (close := integerAbsoluteClose x y) hd h
      have he : IntegerCarrier.embed x = IntegerCarrier.embed y := by
        unfold integerAbsoluteClose at h
        omega
      rw [he])

def makeZeroRat (domain : RatDomain) (metric : RatAbsoluteDistance) :
    VerifiedMeasurement RatDomain RatAbsoluteDistance Numerics.Binary64 :=
  makeZeroScale domain metric True.intro (Numerics.roundRelease Numerics.release64)
    (fun (d : Rat) => d == 0) (by
      intro x y d hz h
      change Rat at x y d
      have hd : d = 0 := by simpa using hz
      change |x-y| ≤ d at h
      have he : x = y := by
        rw [hd,abs_le] at h
        linarith [h.1,h.2]
      rw [he])

/-- Use the existing release rounding at finite locations, and leave
    non-finite encodings fixed. In particular, both signed zeros agree. -/
def zeroFloatRelease [FloatCarrier A] (x : A) : A :=
  FloatCarrier.decode (match decodeLocation x with
    | some q => Numerics.roundRelease (FloatCarrier.format (A := A)) q
    | none => FloatCarrier.encode x)

theorem zeroFloatRelease_eq [FloatCarrier A] (x y : A)
    (hc : (floatCoordinateRadius x y).isSome = true) (h : floatCoordinateCost x y ≤ 0) :
    zeroFloatRelease x = zeroFloatRelease y := by
  unfold floatCoordinateRadius at hc
  cases hx : decodeLocation x <;> cases hy : decodeLocation y
  · simp only [hx,hy] at hc
    split at hc
    next he => simp [zeroFloatRelease,hx,hy,he]
    next => contradiction
  · simp [hx,hy] at hc
  · simp [hx,hy] at hc
  · rename_i a b
    simp only [floatCoordinateCost,floatCoordinateRadius,hx,hy,Option.getD_some] at h
    have he : a = b := by
      rw [abs_le] at h
      linarith [h.1,h.2]
    simp [zeroFloatRelease,hx,hy,he]

def makeZeroFloat [LE A] [FloatCarrier A] [ExactRatCast Q] (domain : FloatDomain A)
    (metric : AbsoluteDistance Q) (hc : domain.nan = false) :
    VerifiedMeasurement (FloatDomain A) (AbsoluteDistance Q) A :=
  makeZeroScale domain metric hc zeroFloatRelease
    (fun d => ExactRatCast.toRat? d == some 0) (by
      intro x y d hz h
      have hd : ExactRatCast.toRat? d = some 0 := by simpa using hz
      change floatAbsoluteClose x y d at h
      rw [floatAbsoluteClose,hd] at h
      exact zeroFloatRelease_eq x y h.2.1 h.2.2)

private theorem integerVectorZero [IntegerCarrier A] (power : Nat)
    (x y : List A) (hlen : x.length = y.length) (h : coordinateDistance power x y = 0) :
    x.map IntegerCarrier.embed = y.map IntegerCarrier.embed := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a xs ih =>
    cases y with
    | nil => simp at hlen
    | cons b ys =>
      simp only [coordinateDistance,List.zipWith,List.sum_cons] at h
      have hab : (IntegerCarrier.embed a-IntegerCarrier.embed b).natAbs = 0 := by
        by_contra hn
        have hh : 0 < (IntegerCarrier.embed a-IntegerCarrier.embed b).natAbs ^ power :=
          Nat.pow_pos (Nat.pos_of_ne_zero hn)
        omega
      have he : IntegerCarrier.embed a = IntegerCarrier.embed b := by omega
      have ht : coordinateDistance power xs ys = 0 := by
        unfold coordinateDistance
        omega
      simp only [List.map_cons,he]
      rw [ih ys (by simpa using hlen) ht]

def makeZeroVectorLaplace [LE A] [IntegerCarrier A] [ExactRatCast Q] (domain : VectorDomain (IntDomain A))
    (metric : L1Distance Q) : VerifiedMeasurement (VectorDomain (IntDomain A)) (L1Distance Q) (List A) :=
  makeZeroScale domain metric True.intro
    (fun xs => (xs.map IntegerCarrier.embed).map (IntegerCarrier.release domain.elementDomain.carrierBounds))
    (fun d => integralRadius d == some 0) (by
      intro x y d hz h
      change List A at x y
      have hd : integralRadius d = some 0 := by simpa using hz
      have h := integralRadiusClose_of_some
        (close := fun r => x.length = y.length ∧ coordinateDistance 1 x y ≤ r) hd h
      rw [integerVectorZero 1 x y h.1 (Nat.eq_zero_of_le_zero h.2)])

def makeZeroVectorGaussian [LE A] [IntegerCarrier A] [ExactRatCast Q] (domain : VectorDomain (IntDomain A))
    (metric : L2Distance Q) : VerifiedMeasurement (VectorDomain (IntDomain A)) (L2Distance Q) (List A) :=
  makeZeroScale domain metric True.intro
    (fun xs => (xs.map IntegerCarrier.embed).map (IntegerCarrier.release domain.elementDomain.carrierBounds))
    (fun d => ExactRatCast.toRat? d == some 0) (by
      intro x y d hz h
      change List A at x y
      change Q at d
      have hd : ExactRatCast.toRat? d = some 0 := by simpa using hz
      change (match ExactRatCast.toRat? d with
        | none => ExactRatCast.isPosInf d = true
        | some q => 0 ≤ q ∧ x.length = y.length ∧ (coordinateDistance 2 x y : Rat) ≤ q*q) at h
      rw [hd] at h
      have hcost : coordinateDistance 2 x y = 0 := by
        have hle : (coordinateDistance 2 x y : Rat) ≤ 0 := by simpa using h.2.2
        exact Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
      rw [integerVectorZero 2 x y h.2.1 hcost])

private theorem floatCoordinateCost_nonneg [FloatCarrier A] (a b : A) :
    0 ≤ floatCoordinateCost a b := by
  unfold floatCoordinateCost floatCoordinateRadius
  cases decodeLocation a <;> cases decodeLocation b <;> simp
  split <;> simp

private theorem floatVectorCost_nonneg [FloatCarrier A] (power : Nat) (x y : List A) :
    0 ≤ floatVectorCost power x y := by
  induction x generalizing y with
  | nil => simp [floatVectorCost]
  | cons a xs ih =>
    cases y with
    | nil => simp [floatVectorCost]
    | cons b ys =>
      change 0 ≤ floatCoordinateCost a b ^ power + floatVectorCost power xs ys
      exact add_nonneg (pow_nonneg (floatCoordinateCost_nonneg a b) _) (ih ys)

theorem zeroFloatVector_eq [FloatCarrier A] [ExactRatCast Q] (power : Nat) (hp : 0 < power)
    (x y : List A) (d : Q) (hd : ExactRatCast.toRat? d = some 0)
    (h : floatVectorClose power x y d) :
    x.map zeroFloatRelease = y.map zeroFloatRelease := by
  rw [floatVectorClose,hd] at h
  obtain ⟨_,hlen,hc,hcost⟩ := h
  rw [zero_pow (Nat.ne_of_gt hp)] at hcost
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a xs ih =>
    cases y with
    | nil => simp at hlen
    | cons b ys =>
      change floatCoordinateCost a b ^ power + floatVectorCost power xs ys ≤ 0 at hcost
      have hn := floatCoordinateCost_nonneg a b
      have ht := floatVectorCost_nonneg power xs ys
      have hz : floatCoordinateCost a b ≤ 0 := by
        by_contra hn'
        have hh : 0 < floatCoordinateCost a b ^ power := pow_pos (lt_of_not_ge hn') _
        linarith
      have he := zeroFloatRelease_eq a b (hc a b (by simp)) hz
      have htail : floatVectorCost power xs ys ≤ 0 := by
        have hh := pow_nonneg hn power
        linarith
      simp only [List.map_cons,he]
      rw [ih ys (by simpa using hlen)
        (fun c e hm => hc c e (List.mem_cons_of_mem _ hm)) htail]

def makeZeroFloatVector [Domain D] [Metric M] [MetricSpace D M] [FloatCarrier A] [ExactRatCast Q]
    (domain : D) (metric : M) (hc : MetricSpace.compatible domain metric)
    (coords : Domain.Carrier D → List A) (finish : List A → B)
    (power : Nat) (hp : 0 < power) (dist : Metric.Distance M → Q)
    (sound : ∀ x y d, MetricSpace.close domain metric x y d →
      floatVectorClose power (coords x) (coords y) (dist d)) :
    VerifiedMeasurement D M B :=
  makeZeroScale domain metric hc (fun x => finish ((coords x).map zeroFloatRelease))
    (fun d => ExactRatCast.toRat? (dist d) == some 0) (by
      intro x y d hz h
      have hd : ExactRatCast.toRat? (dist d) = some 0 := by simpa using hz
      rw [zeroFloatVector_eq power hp _ _ _ hd (sound x y d h)])


end OpenDP
