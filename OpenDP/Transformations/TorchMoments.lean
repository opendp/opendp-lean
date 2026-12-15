module

public import OpenDP.Transformations.MomentTerms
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

/-- Execution may share tensor operands but must preserve the physical
    coordinate order and the certified floating-point schedule. -/
structure MomentProgram (A : Type) {I : Type} (terms : List (MomentCoordinate I)) where
  run : (A → I → Float) → List A → List Float
  sound : ∀ (coordinate : A → I → Float) (xs : List A),
    run coordinate xs = terms.map (fun t => nativeMomentCoordinate
      (fun x => t.eval (coordinate x)) xs)

set_option maxHeartbeats 1000000 in
def MomentProgram.scalar {A : Type} (terms : List (MomentCoordinate I)) : MomentProgram A terms :=
  { run := fun coordinate xs => terms.map (fun t => nativeMomentCoordinate
      (fun x => t.eval (coordinate x)) xs)
    sound := by intros; rfl }

def MomentProgram.concat {A B I : Type} (bs : List B)
    (terms : B → List (MomentCoordinate I))
    (program : ∀ b, MomentProgram A (terms b)) :
    MomentProgram A (bs.flatMap terms) :=
  ⟨fun coordinate xs => bs.flatMap (fun b => (program b).run coordinate xs),
    fun coordinate xs => by
      induction bs with
      | nil => rfl
      | cons b bs ih =>
        simp only [List.flatMap_cons,List.map_append,(program b).sound,ih]⟩

/-- A rectangular contraction uses weighted or higher-order prefixes
    as its left operands and the last factor as its right operand.
    No floating-point multiplication is reassociated. -/
def momentCrossTerms (left : List (MomentTerm I)) (right : List I) :
    List (MomentCoordinate I) :=
  left.flatMap (fun t => right.map (fun j => .term ⟨t.scale,t.factors ++ [j]⟩))

def MomentProgram.cross {A : Type} (left : List (MomentTerm I)) (right : List I) :
    MomentProgram A (momentCrossTerms left right) where
  run coordinate xs :=
    let gram := torchCrossMoments
      (fun x (i : Fin left.length) => (left[i.val]'i.isLt).eval (coordinate x))
      (fun x (j : Fin right.length) => coordinate x (right[j.val]'j.isLt)) xs
    (List.finRange left.length).flatMap fun i =>
      (List.finRange right.length).map fun j => Tensor.get2 gram i j
  sound coordinate xs := by
    have hl : (List.finRange left.length).map (fun i => left[i.val]'i.isLt) = left := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        simp
    have hr : (List.finRange right.length).map (fun i => right[i.val]'i.isLt) = right := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        simp
    simp only [torchCrossMoments_get,momentCrossTerms,List.map_flatMap,List.map_map,Function.comp_def]
    conv_rhs => rw [← hl,← hr]
    simp only [List.flatMap_map,List.map_map,Function.comp_def,MomentCoordinate.eval,
      MomentTerm.eval,List.foldl_append,List.foldl_cons,List.foldl_nil]

/-- The array-valued contract of the shared verified transformation. -/
def MomentProgram.array {I A : Type} (terms : Array (MomentCoordinate I))
    (program : MomentProgram A terms.toList) (coordinate : A → I → Float) :
    {f : List A → Array Float // ∀ xs, f xs =
      nativeMoments (fun x (i : Fin terms.size) => (terms[i.val]'i.isLt).eval (coordinate x)) xs} :=
  ⟨fun xs => (program.run coordinate xs).toArray,fun xs => by
    change (program.run coordinate xs).toArray = _
    rw [program.sound]
    apply Array.ext
    · simp [nativeMoments]
    · intro i hi hj
      simp [nativeMoments]⟩

end OpenDP
