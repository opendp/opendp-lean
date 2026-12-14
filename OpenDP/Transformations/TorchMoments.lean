module

public import OpenDP.Transformations.MomentTransformation
public import TorchLean.Tensor.Reduce

@[expose] public section

namespace OpenDP

open TorchLean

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

end OpenDP
