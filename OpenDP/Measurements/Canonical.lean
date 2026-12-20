module

public import OpenDP.Measurements.CanonicalPrivacy
public import OpenDP.Samplers.CanonicalFast
public import OpenDP.Measurements.CanonicalSpecification
public import OpenDP.Measurements.ZeroScale

@[expose] public section

namespace OpenDP

open Compact (Sampler)
open Canonical Numerics
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- Finite locations are exact, and infinities are saturated before
    adding noise, as in the canonical Rust mechanism. -/
def canonicalLocation [FloatCarrier A] (x : A) : Rat :=
  (decodeLocation x).getD
    (if FloatCarrier.encode x = Model.negInf (FloatCarrier.format (A := A)).val
     then -maxFiniteRat (FloatCarrier.format (A := A))
     else maxFiniteRat (FloatCarrier.format (A := A)))

theorem canonicalLocation_close [FloatCarrier A] [ExactRatCast Q] (x y : A) (d : Q)
    (q : Rat) (hd : ExactRatCast.toRat? d = some q)
    (h : floatAbsoluteClose x y d) : |canonicalLocation x-canonicalLocation y| ≤ q := by
  rw [floatAbsoluteClose,hd] at h
  obtain ⟨hq,hc,hr⟩ := h
  rw [floatCoordinateRadius_eq] at hc
  cases hx : decodeLocation x <;> cases hy : decodeLocation y
  · simp only [hx,hy] at hc
    split at hc
    next he => simpa [canonicalLocation,hx,hy,he] using hq
    next => contradiction
  · simp [hx,hy] at hc
  · simp [hx,hy] at hc
  · simpa [canonicalLocation,hx,hy,floatCoordinateCost,floatCoordinateRadius_eq] using hr

def canonicalMap (profile : Profile) (scale d : Rat) : PrivacyGuarantee :=
  if d = 0 then .pureDP (Model.posZero FloatFormat.binary64)
  else if 0 < d ∧ d ≤ scale then .symmetric { profile := some profile }
  else .symmetric {}

theorem canonicalMap_sound (fmt : ReleaseFormat) (s : Constraints Rat)
    (hs : s.Valid) (hc0 : 0 < s.fixed) (hc : s.fixed < 1/2)
    (scale : Rat) (hscale : 0 < scale) (x y d : Rat) (hd : |x-y| ≤ d) :
    (canonicalMap (compiledProfile s) scale d).Holds
      (Sampler.canonicalRelease fmt s x scale).law
      (Sampler.canonicalRelease fmt s y scale).law := by
  unfold canonicalMap
  split
  next h =>
    have he : x = y := by
      rw [h,abs_le] at hd
      linarith [hd.1,hd.2]
    rw [he]
    exact PrivacyGuarantee.pureDP_sound _ _ _
      (MaxDivergence.reflexive _) (MaxDivergence.reflexive _)
  next =>
    split
    next h =>
      have hf := compiledProfile_release_sound fmt s hs hc0 hc x y scale hscale (hd.trans h.2)
      have hr := compiledProfile_release_sound fmt s hs hc0 hc y x scale hscale
        (by rw [abs_sub_comm]; exact hd.trans h.2)
      constructor
      · refine ⟨?_,?_,?_,?_,?_⟩
        · intro b hb; contradiction
        · intro b hb
          have he := (Option.some.inj hb).symm
          subst b
          exact hf
        all_goals intro b hb; contradiction
      · refine ⟨?_,?_,?_,?_,?_⟩
        · intro b hb; contradiction
        · intro b hb
          have he := (Option.some.inj hb).symm
          subst b
          exact hr
        all_goals intro b hb; contradiction
    next => exact PrivacyGuarantee.empty_sound _ _

def makeCanonicalPositive [LE A] [FloatCarrier A] [ExactRatCast Q]
    (domain : FloatDomain A) (metric : AbsoluteDistance Q) (hn : domain.nan = false)
    (s : Constraints Rat) (hs : s.Valid) (hc0 : 0 < s.fixed) (hc : s.fixed < 1/2)
    (scale : Rat) (hscale : 0 < scale) :
    Measurement (FloatDomain A) (AbsoluteDistance Q) A Id Compact.Sampler :=
  let fmt := FloatCarrier.format (A := A)
  let profile := compiledProfile s
  let t := prune s
  have ht := prune_valid s hs hc0
  have htc : t.fixed < 1/2 := by simpa only [t,prune_fixed s hs hc0] using hc
  let m : Measurement (FloatDomain A) (AbsoluteDistance Q) (Model fmt.val) Id Compact.Sampler :=
    { inputDomain := domain
      inputMetric := metric
      inputCompatible := hn
      eval x := Sampler.fastCanonicalRelease fmt t (canonicalLocation x) scale
      map d := match ExactRatCast.toRat? d with
        | some q => canonicalMap profile scale q
        | none => .symmetric {}
      checked := fun _ _ => {
        normalized x _ := Sampler.fastCanonicalRelease_normalized fmt t ht htc _ scale hscale
        private' x y d _ _ h := by
          change floatAbsoluteClose x y d at h
          change (match ExactRatCast.toRat? d with
            | some q => canonicalMap profile scale q
            | none => .symmetric {}).Holds _ _
          cases hd : ExactRatCast.toRat? d with
          | none =>
            exact PrivacyGuarantee.empty_sound _ _
          | some q =>
            rw [Sampler.fastCanonicalRelease_law fmt t ht htc _ scale hscale,
              Sampler.fastCanonicalRelease_law fmt t ht htc _ scale hscale,
              Sampler.canonicalRelease_prune fmt s hs hc0 hc,
              Sampler.canonicalRelease_prune fmt s hs hc0 hc]
            exact canonicalMap_sound fmt s hs hc0 hc scale hscale _ _ q
              (canonicalLocation_close x y d q hd h)
      } }
  m.postprocess FloatCarrier.decode

def canonicalZeroRelease [FloatCarrier A] (x : A) : A :=
  FloatCarrier.decode (roundRelease (FloatCarrier.format (A := A)) (canonicalLocation x))

def makeCanonicalZero [LE A] [FloatCarrier A] [ExactRatCast Q]
    (domain : FloatDomain A) (metric : AbsoluteDistance Q) (hn : domain.nan = false) :
    Measurement (FloatDomain A) (AbsoluteDistance Q) A Id Compact.Sampler :=
  makeZeroScale domain metric hn canonicalZeroRelease
    (fun d => ExactRatCast.toRat? d == some 0) (by
      intro x y d hz h
      have hd : ExactRatCast.toRat? d = some 0 := by simpa using hz
      have hh := canonicalLocation_close x y d 0 hd h
      rw [abs_le] at hh
      have he : canonicalLocation x = canonicalLocation y := by linarith [hh.1,hh.2]
      simp [canonicalZeroRelease,he])

/-- The input guarantee is a specification, not a trusted certificate.
    Only the compiled profile is reported. Degenerate tradeoffs are
    rejected even at zero sensitivity. -/
def makeCanonicalNoise [LE A] [FloatCarrier A] [ExactRatCast Q]
    (domain : FloatDomain A) (metric : AbsoluteDistance Q) (scale : Rat)
    (specification : PrivacyGuarantee) :
    Option (Measurement (FloatDomain A) (AbsoluteDistance Q) A Id Compact.Sampler) :=
  match constraintsFromSpecification specification with
  | none => none
  | some s =>
    if hn : domain.nan = false then
      if hv : validConstraints s = true then
        if hc0 : 0 < s.fixed then
          if hc : s.fixed < 1/2 then
            noiseAtScale scale (fun _ => makeCanonicalZero domain metric hn)
              (makeCanonicalPositive domain metric hn s ((validConstraints_iff s).mp hv) hc0 hc scale)
          else none
        else none
      else none
    else none

/-- Decode the public binary64 sensitivity exactly, rejecting negative
    encodings (including negative zero) and nonfinite values. -/
def makeCanonicalNoiseFloat [LE A] [FloatCarrier A] [ExactRatCast Q]
    (domain : FloatDomain A) (metric : AbsoluteDistance Q) (scale : Float)
    (specification : PrivacyGuarantee) :
    Option (Measurement (FloatDomain A) (AbsoluteDistance Q) A Id Compact.Sampler) :=
  if scale.toBits ≥ 0x8000000000000000 then none else
    match decodeFloat scale with
    | none => none
    | some q => makeCanonicalNoise domain metric q specification

#print axioms makeCanonicalPositive
#print axioms makeCanonicalNoise

end OpenDP
