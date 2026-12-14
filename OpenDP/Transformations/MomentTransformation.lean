module

public import OpenDP.Transformations.MomentMetric
import FloatLib.Floats.Formats.IEEE754.Native.Model
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.LeanModel.Compare
import all Init.Data.FloatArray.Basic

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

/-- A public upper bound on the number of rows, independent of whether
    the exact row count is public. This restricts the existing vector
    domain and retains its multiset adjacency. -/
structure MomentDatasetDomain (D : Type) where
  vector : VectorDomain D
  maxRows : Nat
  deriving DecidableEq

@[reducible]
instance [Domain D] : Domain (MomentDatasetDomain D) where
  Carrier := List (Domain.Carrier D)
  member d xs := Domain.member d.vector xs ∧ xs.length ≤ d.maxRows

def MomentDatasetDomain.memberDecidable [Domain D] (d : MomentDatasetDomain D)
    (dec : DecidablePred (Domain.member d.vector.elementDomain))
    (xs : List (Domain.Carrier D)) : Decidable (Domain.member d xs) := by
  change Decidable (Domain.member d.vector xs ∧ xs.length ≤ d.maxRows)
  letI := VectorDomain.memberDecidable d.vector dec xs
  infer_instance

instance [Domain D] : MetricSpace (MomentDatasetDomain D) SymmetricDistance where
  close _ _ xs ys d := SymmetricClose xs ys d
  covers (a b : Nat) := ⟨decide (a ≤ b), fun h _ _ _ _ hc =>
    SymmetricClose.weaken hc (of_decide_eq_true h)⟩

def momentDatasetDomain (domain : D) (n : Nat) (fixed : Bool) : MomentDatasetDomain D :=
  ⟨⟨domain, if fixed then some n else none⟩,n⟩

/-- The common verified row-moment transformation. The supplied proof
    establishes a bounded ideal contribution and uniform end-to-end error
    on the public domain. Neither is a runtime callback or a trusted claim. -/
def makeCertifiedMoments {D : Type} [Domain D] {k : Nat}
    (domain : MomentDatasetDomain D) (row : Domain.Carrier D → Fin k → Float)
    (C Dmax E : Rat) (hC : 0 ≤ C) (hD : 0 ≤ Dmax) (hE : 0 ≤ E)
    (cert : ∃ ideal : Domain.Carrier D → EuclideanSpace ℝ (Fin k),
      (∀ x, Domain.member domain.vector.elementDomain x → ‖ideal x‖ ≤ (C : ℝ)) ∧
      (∀ x y, Domain.member domain.vector.elementDomain x → Domain.member domain.vector.elementDomain y →
        ‖ideal x - ideal y‖ ≤ (Dmax : ℝ)) ∧
      ∀ xs : List (Domain.Carrier D), Domain.member domain xs →
        ∃ q : Fin k → Rat,
          (∀ i, decodeFloat (nativeMomentCoordinate (fun x => row x i) xs) = some (q i)) ∧
          ‖(WithLp.toLp 2 (fun i => (q i : ℝ)) : EuclideanSpace ℝ (Fin k)) -
            (xs.map ideal).sum‖ ≤ (E : ℝ)) :
    VerifiedTransformation (MomentDatasetDomain D) SymmetricDistance
      FloatArrayDomain (L2Distance Rat) where
  inputDomain := domain
  inputMetric := .unit
  outputDomain := ⟨{},some k⟩
  outputMetric := .unit
  eval xs := ⟨nativeMoments row xs⟩
  map (d : Nat) := (match domain.vector.size with
    | none => (d : Rat) * C
    | some _ => ((d / 2 : Nat) : Rat) * Dmax) + 2 * E
  inputCompatible := True.intro
  outputCompatible := rfl
  valid xs hx := by
    obtain ⟨ideal,_,_,herr⟩ := cert
    obtain ⟨q,hq,_⟩ := herr xs hx
    have hsize : (nativeMoments row xs).size = k := by
      simp [nativeMoments]
    change (nativeMoments row xs).size = k ∧
      ∀ i : Fin (nativeMoments row xs).size,
        Domain.member ({} : FloatDomain Float) ((nativeMoments row xs)[i.val]'i.isLt)
    refine ⟨hsize,?_⟩
    intro i
    let j : Fin k := ⟨i.val, by simpa only [hsize] using i.isLt⟩
    have hget : (nativeMoments row xs)[i.val]'i.isLt =
        nativeMomentCoordinate (fun x => row x j) xs := by
      simp [nativeMoments,j]
    rw [hget]
    change (if (nativeMomentCoordinate (fun x => row x j) xs).isNaN
      then false = true else True ∧ True)
    simp [decodedFloat_not_nan _ _ (hq j)]
  stable xs ys (d : Nat) hx hy hxy := by
    obtain ⟨ideal,hrow,hpair,herr⟩ := cert
    obtain ⟨a,ha,hax⟩ := herr xs hx
    obtain ⟨b,hb,hby⟩ := herr ys hy
    let u : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun i => (a i : ℝ))
    let v : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun i => (b i : ℝ))
    have hnC : 0 ≤ (C : ℝ) := by exact_mod_cast hC
    have hnD : 0 ≤ (Dmax : ℝ) := by exact_mod_cast hD
    change floatVectorClose (Q := Rat) 2 (nativeMoments row xs).toList
      (nativeMoments row ys).toList _
    simp only [nativeMoments, Array.toList_ofFn]
    apply finiteMomentVector_close _ _ a b
    · change 0 ≤ (match domain.vector.size with
          | none => (d : Rat) * C
          | some _ => ((d / 2 : Nat) : Rat) * Dmax) + 2 * E
      cases domain.vector.size <;> positivity
    · exact ha
    · exact hb
    · change ‖u-v‖ ≤ (↑((match domain.vector.size with
          | none => (d : Rat) * C
          | some _ => ((d / 2 : Nat) : Rat) * Dmax) + 2 * E) : ℝ)
      cases hs : domain.vector.size with
      | none =>
        have h := boundedApproxVectorSum ideal (C : ℝ) (E : ℝ) hnC xs ys d u v
          (fun r hr => hrow r (hx.1.2 r hr)) (fun r hr => hrow r (hy.1.2 r hr))
          hxy hax hby
        simpa only [hs, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] using h
      | some n =>
        have hlenx := hx.1.1
        have hleny := hy.1.1
        change (match domain.vector.size with | none => True | some n => xs.length = n) at hlenx
        change (match domain.vector.size with | none => True | some n => ys.length = n) at hleny
        rw [hs] at hlenx hleny
        have hlen : xs.length = ys.length := hlenx.trans hleny.symm
        have h := boundedApproxReplacementVectorSum ideal (Dmax : ℝ) (E : ℝ) hnD
          xs ys d u v hlen
          (fun x hx' y hy' => hpair x y (hx.1.2 x hx') (hy.1.2 y hy'))
          hxy hax hby
        simpa only [hs, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] using h

end OpenDP
