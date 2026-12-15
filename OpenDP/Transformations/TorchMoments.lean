module

public import OpenDP.Transformations.MomentTransformation
public import TorchLean.Tensor.Contract

@[expose] public section

namespace OpenDP

open TorchLean
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- Tensor backend, using the same explicit sequential reduction schedule
    as the numerical certificate. Convert the row list to an array once,
    then feed each column into TorchLean's typed tensor reduction. -/
def torchMoments {A : Type} {k : Nat} (row : A → Fin k → Float)
    (xs : List A) : Array Float :=
  let rows := xs.toArray
  Array.ofFn fun i =>
    (Tensor.ofFn (fun j : Fin rows.size => row rows[j.val] i)).sum

theorem torchMomentColumn_eq {A : Type} (row : A → Float) (xs : List A) :
    (Tensor.ofFn (fun j : Fin xs.toArray.size => row xs.toArray[j.val])).sum =
      nativeMomentCoordinate row xs := by
  rw [Tensor.sum_eq_foldl,Tensor.foldl_ofFn,← List.foldl_map]
  have h : (List.finRange xs.toArray.size).map
      (fun j => row xs.toArray[j.val]) = xs.map row := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [h,List.foldl_map]
  rfl

/-- The theorem compares executable definitions, not just sample
    outputs or the well-formedness of a captured graph. -/
theorem torchMoments_eq {A : Type} {k : Nat} (row : A → Fin k → Float)
    (xs : List A) : torchMoments row xs = nativeMoments row xs := by
  change Array.ofFn (fun i : Fin k => (Tensor.ofFn (fun j : Fin xs.toArray.size => row xs.toArray[j.val] i)).sum) =
    Array.ofFn (fun i : Fin k => nativeMomentCoordinate (fun x => row x i) xs)
  exact congrArg Array.ofFn (funext (fun i => torchMomentColumn_eq (fun x => row x i) xs))

/-- A complete cross-product workload is one tensor contraction. Put
    weights and public scaling in the left operand, preserving the
    product's specified floating-point evaluation order. This is the
    TorchLean CPU kernel, not a claim about a foreign BLAS kernel. -/
def torchCrossMoments {A : Type} {p q : Nat}
    (left : A → Fin p → Float) (right : A → Fin q → Float)
    (xs : List A) : Tensor Float [p,q] :=
  let rows := xs.toArray
  let L : Tensor Float [p,rows.size] := Tensor.ofCoordFn fun c => left rows[c.2.1.val] c.1
  let R : Tensor Float [rows.size,q] := Tensor.ofCoordFn fun c => right rows[c.1.val] c.2.1
  Tensor.matmul L R

/-- The actual typed contraction has the same operation schedule as
    the already certified scalar moment: multiply, then add, in row
    order. Consequently geometry certificates do not need to know
    which of these two evaluation forms the compiler selects. -/
theorem torchCrossMoments_get {A : Type} {p q : Nat}
    (left : A → Fin p → Float) (right : A → Fin q → Float)
    (xs : List A) (i : Fin p) (j : Fin q) :
    Tensor.get2 (torchCrossMoments left right xs) i j =
      nativeMomentCoordinate (fun x => left x i * right x j) xs := by
  unfold torchCrossMoments
  rw [Tensor.get2_matmul]
  simp only [Tensor.get2_eq_apply,Tensor.get_ofCoordFn]
  rw [← List.foldl_map]
  have h : (List.finRange xs.toArray.size).map
      (fun k => left xs.toArray[k.val] i * right xs.toArray[k.val] j) =
      xs.map (fun x => left x i * right x j) := by
    apply List.ext_getElem
    · simp
    · intro a ha hb
      simp
  rw [h,List.foldl_map]
  rfl

/-- The contraction's finite-precision certificate is the existing
    row-contribution certificate followed by the common reduction
    certificate. This permits bounded, preprocessed tensor operands
    without introducing a model-specific numerical proof. -/
theorem torchCrossMoments_error {A : Type} {p q : Nat}
    (left : A → Fin p → Float) (right : A → Fin q → Float)
    (ideal : A → Fin p → Fin q → ℝ) (xs : List A)
    (i : Fin p) (j : Fin q) (n : Nat) (C : Rat) (e : ℝ)
    (hC : 0 ≤ C) (he : 0 ≤ e) (hs : xs.length ≤ n)
    (hb : ∀ x ∈ xs, ∃ a : Rat, decodeFloat (left x i * right x j) = some a ∧
      |a| ≤ C ∧ |(a : ℝ) - ideal x i j| ≤ e)
    (hsmall : 2 * (n : ℝ) *
      Model.unitRoundoffIn
        FloatFormat.binary64 .nearest ≤ 1)
    (hlimit : (1 + 2 * (n : ℝ) *
      Model.unitRoundoffIn
        FloatFormat.binary64 .nearest) *
      ((n : ℝ) + 1) * (C : ℝ) ≤
      (Model.posMaxFinite
        FloatFormat.binary64).toReal) :
    ∃ a : Rat, decodeFloat (Tensor.get2 (torchCrossMoments left right xs) i j) = some a ∧
      |(a : ℝ) - (xs.map (fun x => ideal x i j)).sum| ≤
        2 * (n : ℝ) * Model.unitRoundoffIn
          FloatFormat.binary64 .nearest *
          ((n : ℝ) + 1) * (C : ℝ) + (n : ℝ) * e := by
  rw [torchCrossMoments_get]
  exact nativeMomentCoordinate_totalError _ _ xs n C e hC he hs hb hsmall hlimit

end OpenDP
