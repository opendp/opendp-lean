module

public import OpenDP.Transformations.MomentMetric
import FloatLib.Floats.Formats.IEEE754.Native.Model
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.LeanModel.Compare

@[expose] public section

namespace OpenDP

set_option warningAsError true

open FloatLib.Floats.Formats.BinaryInterchange
open scoped BigOperators

private theorem decodedFloat_not_nan (x : Float) (q : Rat)
    (h : decodeFloat x = some q) : x.isNaN = false := by
  have hf := (nativeFloat_decode_real x q h).1
  have hn := Model.isNaN_eq_false_of_isFinite_eq_true _ hf
  have hmodel : Numerics.ofFloat x = Model.ofFloatModel x.toModel := by
    change Model.ofNatBits (Model.toNatBits (Model.ofFloatModel x.toModel)) = _
    exact Model.ofNatBits_toNatBits _
  rw [hmodel, ← Model.isNaN_toModel (by decide), Model.toModel_ofFloatModel] at hn
  exact hn

/-- Lift the coordinate certificates to a single Euclidean error budget.
    The ideal vector and all error analysis live in proofs. -/
theorem nativeMoments_error {A : Type} {k : Nat}
    (row : A → Fin k → Float) (ideal : A → EuclideanSpace ℝ (Fin k))
    (xs : List A) (n : Nat) (B : Fin k → Rat) (e : Fin k → ℝ) (E : ℝ)
    (hs : xs.length ≤ n) (hB : ∀ i, 0 ≤ B i) (he : ∀ i, 0 ≤ e i)
    (hE : 0 ≤ E)
    (hb : ∀ x ∈ xs, ∀ i, ∃ q : Rat, decodeFloat (row x i) = some q ∧
      |q| ≤ B i ∧ |(q : ℝ) - ideal x i| ≤ e i)
    (hsmall : 2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest ≤ 1)
    (hlimit : ∀ i, (1 + 2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest) *
      ((n : ℝ) + 1) * (B i : ℝ) ≤ (Model.posMaxFinite FloatFormat.binary64).toReal)
    (hbudget : ∑ i, (2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest *
      ((n : ℝ) + 1) * (B i : ℝ) + (n : ℝ) * e i)^2 ≤ E^2) :
    ∃ q : Fin k → Rat,
      (∀ i, decodeFloat (nativeMomentCoordinate (fun x => row x i) xs) = some (q i)) ∧
      ‖(WithLp.toLp 2 (fun i => (q i : ℝ)) : EuclideanSpace ℝ (Fin k)) -
        (xs.map ideal).sum‖ ≤ E := by
  have hc (i : Fin k) := nativeMomentCoordinate_totalError
    (fun x => row x i) (fun x => ideal x i) xs n (B i) (e i)
    (hB i) (he i) hs (fun x hx => hb x hx i) hsmall (hlimit i)
  choose q hq herror using hc
  refine ⟨q,hq,?_⟩
  apply momentError_norm _ _ (fun i => 2 * (n : ℝ) *
    Model.unitRoundoffIn FloatFormat.binary64 .nearest * ((n : ℝ) + 1) *
    (B i : ℝ) + (n : ℝ) * e i) E hE _ hbudget
  intro i
  have hsum (zs : List A) : ((zs.map ideal).sum : EuclideanSpace ℝ (Fin k)) i =
      (zs.map (fun x => ideal x i)).sum := by
    induction zs with
    | nil => simp
    | cons x zs ih => simp [ih]
  change |(q i : ℝ) - ((xs.map ideal).sum : EuclideanSpace ℝ (Fin k)) i| ≤ _
  rw [hsum]
  exact herror i

/-- The common verified row-moment transformation. The supplied proof
    establishes a bounded ideal contribution and uniform end-to-end error
    on the public domain. Neither is a runtime callback or a trusted claim. -/
def makeCertifiedMoments {D : Type} [Domain D] {k : Nat}
    (domain : VectorDomain D) (row : Domain.Carrier D → Fin k → Float)
    (C E : Rat) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (cert : ∃ ideal : Domain.Carrier D → EuclideanSpace ℝ (Fin k),
      (∀ x, Domain.member domain.elementDomain x → ‖ideal x‖ ≤ (C : ℝ)) ∧
      ∀ xs : List (Domain.Carrier D), Domain.member domain xs →
        ∃ q : Fin k → Rat,
          (∀ i, decodeFloat (nativeMomentCoordinate (fun x => row x i) xs) = some (q i)) ∧
          ‖(WithLp.toLp 2 (fun i => (q i : ℝ)) : EuclideanSpace ℝ (Fin k)) -
            (xs.map ideal).sum‖ ≤ (E : ℝ)) :
    VerifiedTransformation (VectorDomain D) SymmetricDistance
      (VectorDomain (FloatDomain Float)) (L2Distance Rat) where
  inputDomain := domain
  inputMetric := .unit
  outputDomain := ⟨{},some k⟩
  outputMetric := .unit
  eval xs := List.ofFn (fun i => nativeMomentCoordinate (fun x => row x i) xs)
  map d := (d : Rat) * C + 2 * E
  inputCompatible := True.intro
  outputCompatible := rfl
  valid xs hx := by
    obtain ⟨ideal,_,herr⟩ := cert
    obtain ⟨q,hq,_⟩ := herr xs hx
    refine ⟨by simp,?_⟩
    intro x hm
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    change (if (nativeMomentCoordinate (fun x => row x i) xs).isNaN
      then false = true else True ∧ True)
    simp [decodedFloat_not_nan _ _ (hq i)]
  stable xs ys d hx hy hxy := by
    obtain ⟨ideal,hrow,herr⟩ := cert
    obtain ⟨a,ha,hax⟩ := herr xs hx
    obtain ⟨b,hb,hby⟩ := herr ys hy
    have hnC : 0 ≤ (C : ℝ) := by exact_mod_cast hC
    have h := boundedApproxVectorSum ideal (C : ℝ) (E : ℝ) hnC xs ys d
      (WithLp.toLp 2 (fun i => (a i : ℝ)))
      (WithLp.toLp 2 (fun i => (b i : ℝ)))
      (fun r hr => hrow r (hx.2 r hr)) (fun r hr => hrow r (hy.2 r hr))
      hxy hax hby
    apply finiteMomentVector_close _ _ a b
    · positivity
    · exact ha
    · exact hb
    · simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] using h

end OpenDP
