module

public import OpenDP.Metrics

@[expose] public section

namespace OpenDP

open Compact (Sampler)
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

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

def makeZeroInteger [LE A] [IntegerCarrier A] (domain : IntDomain A)
    (metric : AbsoluteDistance Nat) : VerifiedMeasurement (IntDomain A) (AbsoluteDistance Nat) A :=
  makeZeroScale domain metric True.intro
    (fun x => IntegerCarrier.release domain.carrierBounds (IntegerCarrier.embed x))
    (fun (d : Nat) => d == 0) (by
      intro x y d hz h
      change Nat at d
      have hd : d = 0 := by simpa using hz
      change integerAbsoluteClose x y d at h
      have he : IntegerCarrier.embed x = IntegerCarrier.embed y := by
        unfold integerAbsoluteClose at h
        rw [hd] at h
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

def makeZeroFloat [LE A] [FloatCarrier A] (domain : FloatDomain A)
    (metric : AbsoluteDistance Float) (hc : domain.nan = false) :
    VerifiedMeasurement (FloatDomain A) (AbsoluteDistance Float) A :=
  makeZeroScale domain metric hc zeroFloatRelease
    (fun d => decodeFloat d == some 0) (by
      intro x y d hz h
      have hd : decodeFloat d = some 0 := by simpa using hz
      change floatAbsoluteClose x y d at h
      rw [floatAbsoluteClose,hd] at h
      exact zeroFloatRelease_eq x y h.2.1 h.2.2)

end OpenDP
