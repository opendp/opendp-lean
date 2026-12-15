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

/-- Nested units reuse the bounded dataset domain at both levels.
    The flattened root has a public bound on its number of observations. -/
theorem MomentDatasetDomain.flatten_length_le {D : Type} [Domain D]
    (d : MomentDatasetDomain (MomentDatasetDomain D))
    (xs : List (List (Domain.Carrier D))) (hx : Domain.member d xs) :
    xs.flatten.length ≤ d.maxRows*d.vector.elementDomain.maxRows := by
  let n := d.vector.elementDomain.maxRows
  have hleaf (ys : List (Domain.Carrier D)) (hy : ys ∈ xs) : ys.length ≤ n :=
    (hx.1.2 ys hy).2
  have h (ys : List (List (Domain.Carrier D)))
      (hy : ∀ z ∈ ys, z.length ≤ n) : ys.flatten.length ≤ ys.length*n := by
    induction ys with
    | nil => simp
    | cons z zs ih =>
      simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
      have hz := hy z (by simp)
      have hs := ih (fun y hm => hy y (by simp [hm]))
      omega
  exact (h xs hleaf).trans (Nat.mul_le_mul_right n hx.2)

/-- Flattening a valid nested unit preserves the innermost row domain.
    This says nothing about the privacy metric on the flattened rows. -/
theorem MomentDatasetDomain.flatten_row_member {D : Type} [Domain D]
    (d : MomentDatasetDomain (MomentDatasetDomain D))
    (xs : List (List (Domain.Carrier D))) (hx : Domain.member d xs)
    (x : Domain.Carrier D) (hm : x ∈ xs.flatten) :
    Domain.member d.vector.elementDomain.vector.elementDomain x := by
  obtain ⟨ys,hy,hxy⟩ := List.mem_flatten.mp hm
  exact (hx.1.2 ys hy).1.2 x hxy

/-- One backend invocation returns a fixed-width array, not a function
    which may rerun the backend once per coordinate. -/
abbrev MomentOutput (k : Nat) := {v : Array Float // v.size = k}

def momentOutputAt (v : MomentOutput k) (i : Fin k) : Float :=
  v.val[i.val]'(by rw [v.property]; exact i.isLt)

theorem momentOutput_toList (v : MomentOutput k) :
    v.val.toList = List.ofFn (momentOutputAt v) := by
  apply List.ext_getElem
  · simp [v.property]
  · intro i hi hj
    simp [momentOutputAt]

/-- Transfer one ideal dataset-level stability certificate through the
    uniform decoded numerical error. The ideal statistic is proof-only;
    the same executable evaluator serves every supported adjacency bound. -/
def makeApproxMoments {D : Type} [Domain D] {k : Nat}
    (domain : MomentDatasetDomain D) (compute : List (Domain.Carrier D) → MomentOutput k)
    (radius : Nat → Rat) (hradius : ∀ d, 0 ≤ radius d) (E : Rat) (hE : 0 ≤ E)
    (cert : ∃ ideal : List (Domain.Carrier D) → EuclideanSpace ℝ (Fin k),
      (∀ xs ys d, Domain.member domain xs → Domain.member domain ys →
        SymmetricClose xs ys d → ‖ideal xs - ideal ys‖ ≤ (radius d : ℝ)) ∧
      ∀ xs : List (Domain.Carrier D), Domain.member domain xs →
        ∃ q : Fin k → Rat,
          (∀ i, decodeFloat (momentOutputAt (compute xs) i) = some (q i)) ∧
          ‖(WithLp.toLp 2 (fun i => (q i : ℝ)) : EuclideanSpace ℝ (Fin k)) -
            ideal xs‖ ≤ (E : ℝ)) :
    VerifiedTransformation (MomentDatasetDomain D) SymmetricDistance
      FloatArrayDomain (L2Distance Rat) where
  inputDomain := domain
  inputMetric := .unit
  outputDomain := ⟨{},some k⟩
  outputMetric := .unit
  eval xs := ⟨(compute xs).val⟩
  map d := radius d + 2*E
  inputCompatible := True.intro
  outputCompatible := rfl
  valid xs hx := by
    obtain ⟨_,_,herr⟩ := cert
    obtain ⟨q,hq,_⟩ := herr xs hx
    have hsize : (compute xs).val.size = k := (compute xs).property
    change (compute xs).val.size = k ∧
      ∀ i : Fin (compute xs).val.size,
        Domain.member ({} : FloatDomain Float) ((compute xs).val[i.val]'i.isLt)
    refine ⟨hsize,?_⟩
    intro i
    let j : Fin k := ⟨i.val, by simpa only [hsize] using i.isLt⟩
    change (if (momentOutputAt (compute xs) j).isNaN then false = true else True ∧ True)
    simp [decodedFloat_not_nan _ _ (hq j)]
  stable xs ys d hx hy hxy := by
    obtain ⟨ideal,hstable,herr⟩ := cert
    obtain ⟨a,ha,hax⟩ := herr xs hx
    obtain ⟨b,hb,hby⟩ := herr ys hy
    change floatVectorClose (Q := Rat) 2 (compute xs).val.toList
      (compute ys).val.toList (radius d + 2*E)
    rw [momentOutput_toList,momentOutput_toList]
    apply finiteMomentVector_close _ _ a b
    · exact add_nonneg (hradius d) (mul_nonneg (by decide) hE)
    · exact ha
    · exact hb
    · have h := approxVectorDistance (ideal xs) (ideal ys) _ _ (radius d : ℝ) (E : ℝ)
        (hstable xs ys d hx hy hxy) hax hby
      simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat] using h

/-- Ordinary additive moments use the existing insertion or replacement
    bound as their ideal dataset-level certificate. -/
def makeCertifiedMoments {D : Type} [Domain D] {k : Nat}
    (domain : MomentDatasetDomain D) (compute : List (Domain.Carrier D) → MomentOutput k)
    (C Dmax E : Rat) (hC : 0 ≤ C) (hD : 0 ≤ Dmax) (hE : 0 ≤ E)
    (cert : ∃ ideal : Domain.Carrier D → EuclideanSpace ℝ (Fin k),
      (∀ x, Domain.member domain.vector.elementDomain x → ‖ideal x‖ ≤ (C : ℝ)) ∧
      (∀ x y, Domain.member domain.vector.elementDomain x → Domain.member domain.vector.elementDomain y →
        ‖ideal x - ideal y‖ ≤ (Dmax : ℝ)) ∧
      ∀ xs : List (Domain.Carrier D), Domain.member domain xs →
        ∃ q : Fin k → Rat,
          (∀ i, decodeFloat (momentOutputAt (compute xs) i) = some (q i)) ∧
          ‖(WithLp.toLp 2 (fun i => (q i : ℝ)) : EuclideanSpace ℝ (Fin k)) -
            (xs.map ideal).sum‖ ≤ (E : ℝ)) :
    VerifiedTransformation (MomentDatasetDomain D) SymmetricDistance
      FloatArrayDomain (L2Distance Rat) :=
  let radius (d : Nat) := match domain.vector.size with
    | none => (d : Rat)*C
    | some _ => ((d/2 : Nat) : Rat)*Dmax
  makeApproxMoments domain compute radius (fun d => by
    unfold radius
    cases domain.vector.size <;> positivity) E hE (by
    obtain ⟨ideal,hrow,hpair,herr⟩ := cert
    refine ⟨fun xs => (xs.map ideal).sum,?_,herr⟩
    intro xs ys d hx hy hxy
    have hnC : 0 ≤ (C : ℝ) := by exact_mod_cast hC
    have hnD : 0 ≤ (Dmax : ℝ) := by exact_mod_cast hD
    cases hs : domain.vector.size with
    | none =>
      have h := boundedVectorSum ideal (C : ℝ) hnC xs ys d
        (fun r hr => hrow r (hx.1.2 r hr)) (fun r hr => hrow r (hy.1.2 r hr)) hxy
      simpa only [radius,hs,Rat.cast_mul,Rat.cast_natCast] using h
    | some n =>
      have hlenx := hx.1.1
      have hleny := hy.1.1
      change (match domain.vector.size with | none => True | some n => xs.length = n) at hlenx
      change (match domain.vector.size with | none => True | some n => ys.length = n) at hleny
      rw [hs] at hlenx hleny
      have hlen : xs.length = ys.length := hlenx.trans hleny.symm
      have h := boundedReplacementVectorSum ideal (Dmax : ℝ) hnD xs ys d hlen
        (fun x hx' y hy' => hpair x y (hx.1.2 x hx') (hy.1.2 y hy')) hxy
      simpa only [radius,hs,Rat.cast_mul,Rat.cast_natCast] using h)

end OpenDP
