module

public import OpenDP.Transformations.MomentTerms
public import TorchLean.Tensor.Contract
public import TorchLean.Tensor.Reduce.Order

@[expose] public section

namespace OpenDP

open TorchLean
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

private theorem columnSize (m : Nat) : Shape.size [m] = m := by simp [Shape.size]

/-- Read a rank-one tensor directly from its packed storage, without the
    generic axis bookkeeping of a reduction over arbitrary shapes. -/
private def pairwiseColumnSum {m : Nat} (column : Tensor Float [m]) : Float :=
  Tensor.ReduceOrder.pairwise.fold (Shape.size [m]) (· + ·) 0 column.getFlat

private theorem pairwiseColumnSum_eq {m : Nat} (column : Tensor Float [m]) :
    pairwiseColumnSum column = column.sum .pairwise := by
  symm
  rw [Tensor.sum, Tensor.item, Tensor.castShape_apply, Tensor.reduce_sum_apply_eq_fold, pairwiseColumnSum]
  apply momentPairwiseFold_congr (congrArg Shape.size (Shape.selectAxes_finRange [m]))
  intro i
  rw [Tensor.getFlat_eq_get]
  apply congrArg column.get
  apply Shape.Coord.ext_index
  intro k hk
  rw [Shape.index_reduceSource, dite_eq_left hk, ite_eq_left (List.mem_finRange _),
    Shape.sortedAxes_finRange, List.idxOf_finRange]
  have h : k = 0 := by change k < 1 at hk; omega
  subst k
  simp only [Shape.Coord.unlinearize_eq_unlinearizeFast]
  rfl

/-- Tensor columns use the same zero-seeded pairwise order as the scalar
    moment program. The conversion to an array is shared across columns. -/
@[no_expose] def torchMoments {A : Type} {k : Nat} (row : A → Fin k → Float)
    (xs : List A) : Array Float :=
  let rows := xs.toArray
  Array.ofFn fun i => pairwiseColumnSum (Tensor.ofFn (fun j : Fin rows.size => row rows[j.val] i))

private theorem pairwiseColumnSum_ofFn {m : Nat} (f : Fin m → Float) :
    pairwiseColumnSum (Tensor.ofFn f) = Tensor.ReduceOrder.pairwise.fold m (· + ·) 0 f := by
  unfold pairwiseColumnSum
  apply momentPairwiseFold_congr (columnSize m)
  intro i
  rw [Tensor.getFlat_eq_get, Tensor.ofFn_apply]
  apply congrArg f
  apply Fin.ext
  rw [Shape.Coord.unlinearize_eq_unlinearizeFast]
  exact Nat.div_one _

theorem torchMomentColumn_eq {A : Type} (row : A → Float) (xs : List A) :
    (Tensor.ofFn (fun j : Fin xs.toArray.size => row xs.toArray[j.val])).sum .pairwise =
      nativeMomentCoordinate row xs := by
  rw [← pairwiseColumnSum_eq, pairwiseColumnSum_ofFn]
  rfl

theorem torchMoments_eq {A : Type} {k : Nat} (row : A → Fin k → Float)
    (xs : List A) : torchMoments row xs = nativeMoments row xs :=
  congrArg Array.ofFn (funext fun i =>
    (pairwiseColumnSum_eq _).trans (torchMomentColumn_eq (fun x => row x i) xs))

private theorem pairwiseMatmul_get {p m q : Nat} (L : Tensor Float [p,m]) (R : Tensor Float [m,q])
    (i : Fin p) (j : Fin q) :
    Tensor.get2 (Tensor.matmul L R .pairwise) i j =
      Tensor.ReduceOrder.pairwise.fold m (· + ·) 0 (fun k => Tensor.get2 L i k * Tensor.get2 R k j) := by
  rw [Tensor.matmul_eq_contract, Tensor.get2_eq_apply, Tensor.contract_apply_eq_fold]
  have hm := columnSize m
  apply momentPairwiseFold_congr hm
  intro k
  rw [Shape.Coord.unlinearize_eq_unlinearizeFast]
  have hk : k.val / 1 < m := by rw [Nat.div_one]; exact Nat.lt_of_lt_of_eq k.isLt hm
  change Tensor.get2 L i ⟨k.val / 1, hk⟩ * Tensor.get2 R ⟨k.val / 1, hk⟩ j = _
  have he : (⟨k.val / 1, hk⟩ : Fin m) = k.cast hm := Fin.ext (Nat.div_one _)
  rw [he]

private theorem matrixRowOffset_lt {p m : Nat} (i : Fin p) (k : Fin m) :
    m * i.val + k.val < Shape.size [p,m] := by
  rw [show Shape.size [p,m] = m * p by simp [Shape.size, Nat.mul_comm]]
  calc
    _ < m * i.val + m := Nat.add_lt_add_left k.isLt _
    _ = m * (i.val + 1) := by rw [Nat.mul_succ]
    _ ≤ m * p := Nat.mul_le_mul_left m i.isLt

private theorem matrix_getFlat {p m : Nat} (x : Tensor Float [p,m]) (i : Fin p) (k : Fin m) :
    x.getFlat ⟨m * i.val + k.val, matrixRowOffset_lt i k⟩ = Tensor.get2 x i k := by
  change x.getFlat _ = x.getFlat (Shape.Coord.linearize (s := [p,m]) (i, k, PUnit.unit))
  congr 1
  apply Fin.ext
  rw [Shape.Coord.linearize_cons_val (s := [m]), Shape.Coord.linearize_cons_val (s := [])]
  change m * i.val + k.val = 0 + 1 * k.val + (m * 1) * i.val
  simp [Nat.add_comm]

/-- Like TorchLean's specialized left-fold matmul, read both operands
    contiguously. Only indexing is specialized: each dot product still
    uses TorchLean's compiled pairwise fold. -/
private def pairwiseMatmulLoop {p m q : Nat} (L : Tensor Float [p,m]) (R : Tensor Float [m,q]) :
    Tensor Float [p,q] :=
  let Rt : Tensor Float [q,m] := Tensor.ofCoordFn fun c => Tensor.get2 R c.2.1 c.1
  Tensor.ofCoordFn fun c =>
    let l := m * c.1.val
    let r := m * c.2.1.val
    Tensor.ReduceOrder.pairwise.fold m (· + ·) 0 fun k =>
      L.getFlat ⟨l + k.val, matrixRowOffset_lt c.1 k⟩ *
        Rt.getFlat ⟨r + k.val, matrixRowOffset_lt c.2.1 k⟩

private theorem pairwiseMatmulLoop_eq {p m q : Nat} (L : Tensor Float [p,m]) (R : Tensor Float [m,q]) :
    pairwiseMatmulLoop L R = Tensor.matmul L R .pairwise := by
  symm
  apply Tensor.ext
  rintro ⟨i, j, ⟨⟩⟩
  change Tensor.get2 (Tensor.matmul L R .pairwise) i j = (pairwiseMatmulLoop L R) (i, j, PUnit.unit)
  rw [pairwiseMatmul_get, pairwiseMatmulLoop, Tensor.get_ofCoordFn]
  simp only [matrix_getFlat, Tensor.get2_eq_apply, Tensor.get_ofCoordFn]

/-- A cross-product workload is one pairwise tensor contraction.
    Any weighting or scaling stays in its original operand. -/
@[no_expose] def torchCrossMomentsIndexed {n p q : Nat}
    (left : Fin n → Fin p → Float) (right : Fin n → Fin q → Float) : Tensor Float [p,q] :=
  let L : Tensor Float [p,n] := Tensor.ofCoordFn fun c => left c.2.1 c.1
  let R : Tensor Float [n,q] := Tensor.ofCoordFn fun c => right c.1 c.2.1
  pairwiseMatmulLoop L R

theorem torchCrossMomentsIndexed_get {n p q : Nat}
    (left : Fin n → Fin p → Float) (right : Fin n → Fin q → Float) (i : Fin p) (j : Fin q) :
    Tensor.get2 (torchCrossMomentsIndexed left right) i j =
      Tensor.ReduceOrder.pairwise.fold n (· + ·) 0 (fun r => left r i * right r j) := by
  dsimp only [torchCrossMomentsIndexed]
  rw [pairwiseMatmulLoop_eq, pairwiseMatmul_get]
  simp only [Tensor.get2_eq_apply, Tensor.get_ofCoordFn]

@[no_expose] def torchCrossMoments {A : Type} {p q : Nat}
    (left : A → Fin p → Float) (right : A → Fin q → Float)
    (xs : List A) : Tensor Float [p,q] :=
  let rows := xs.toArray
  torchCrossMomentsIndexed (n := rows.size) (fun i => left rows[i.val]) (fun i => right rows[i.val])

/-- The typed contraction multiplies in the original operand order and
    then executes the same zero-seeded addition tree as the scalar moment. -/
theorem torchCrossMoments_get {A : Type} {p q : Nat}
    (left : A → Fin p → Float) (right : A → Fin q → Float)
    (xs : List A) (i : Fin p) (j : Fin q) :
    Tensor.get2 (torchCrossMoments left right xs) i j =
      nativeMomentCoordinate (fun x => left x i * right x j) xs := by
  dsimp only [torchCrossMoments, nativeMomentCoordinate, nativeMomentCoordinateArray]
  rw [torchCrossMomentsIndexed_get]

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
    (hsmall : 2 * (Nat.clog 2 (n + 1) : ℝ) *
      Model.unitRoundoffIn FloatFormat.binary64 .nearest ≤ 1)
    (hlimit : (1 + 2 * (Nat.clog 2 (n + 1) : ℝ) *
      Model.unitRoundoffIn FloatFormat.binary64 .nearest) * ((n : ℝ) * C) ≤
      (Model.posMaxFinite FloatFormat.binary64).toReal) :
    ∃ a : Rat, decodeFloat (Tensor.get2 (torchCrossMoments left right xs) i j) = some a ∧
      |(a : ℝ) - (xs.map (fun x => ideal x i j)).sum| ≤
        2 * (Nat.clog 2 (n + 1) : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest *
          ((n : ℝ) * C) + (n : ℝ) * e := by
  rw [torchCrossMoments_get]
  exact nativeMomentCoordinate_totalError _ _ xs n C e hC he hs hb hsmall hlimit

/-- Execution may share tensor operands but must preserve the physical
    coordinate order and the certified floating-point schedule. -/
structure MomentProgram {I : Type} (terms : List (MomentCoordinate I)) where
  runIndexed : {n : Nat} → (Fin n → I → Float) → List Float
  soundIndexed : ∀ {n : Nat} (coordinate : Fin n → I → Float),
    runIndexed coordinate = terms.map (fun t =>
      Tensor.ReduceOrder.pairwise.fold n (· + ·) 0 (fun i => t.eval (coordinate i)))

def MomentProgram.run {A : Type} {terms : List (MomentCoordinate I)}
    (p : MomentProgram terms) (coordinate : A → I → Float) (xs : List A) : List Float :=
  let rows := xs.toArray
  p.runIndexed (n := rows.size) (fun i => coordinate rows[i.val])

theorem MomentProgram.sound {A : Type} {terms : List (MomentCoordinate I)}
    (p : MomentProgram terms) (coordinate : A → I → Float) (xs : List A) :
    p.run coordinate xs = terms.map (fun t => nativeMomentCoordinate
      (fun x => t.eval (coordinate x)) xs) := by
  unfold run
  rw [p.soundIndexed]
  rfl

def MomentProgram.scalar (terms : List (MomentCoordinate I)) : MomentProgram terms :=
  ⟨fun coordinate => terms.map (fun t => Tensor.ReduceOrder.pairwise.fold _ (· + ·) 0
    (fun i => t.eval (coordinate i))), fun _ => rfl⟩

def MomentProgram.concat {B I : Type} (bs : List B)
    (terms : B → List (MomentCoordinate I))
    (program : ∀ b, MomentProgram (terms b)) :
    MomentProgram (bs.flatMap terms) :=
  ⟨fun coordinate => bs.flatMap (fun b => (program b).runIndexed coordinate),
    fun coordinate => by
      induction bs with
      | nil => rfl
      | cons b bs ih =>
        simp only [List.flatMap_cons,List.map_append,(program b).soundIndexed,ih]⟩

/-- A rectangular contraction uses weighted or higher-order prefixes
    as its left operands and the last factor as its right operand.
    No floating-point multiplication is reassociated. -/
def momentCrossTerms (left : List (MomentTerm I)) (right : List I) :
    List (MomentCoordinate I) :=
  left.flatMap (fun t => right.map (fun j => .term ⟨t.scale,t.factors ++ [j]⟩))

def MomentProgram.cross (left : List (MomentTerm I)) (right : List I) :
    MomentProgram (momentCrossTerms left right) where
  runIndexed coordinate :=
    let gram := torchCrossMomentsIndexed
      (fun x (i : Fin left.length) => (left[i.val]'i.isLt).eval (coordinate x))
      (fun x (j : Fin right.length) => coordinate x (right[j.val]'j.isLt))
    (List.finRange left.length).flatMap fun i =>
      (List.finRange right.length).map fun j => Tensor.get2 gram i j
  soundIndexed coordinate := by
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
    simp only [torchCrossMomentsIndexed_get,momentCrossTerms,List.map_flatMap,List.map_map,Function.comp_def]
    conv_rhs => rw [← hl,← hr]
    simp only [List.flatMap_map,List.map_map,Function.comp_def,MomentCoordinate.eval,
      MomentTerm.eval,List.foldl_append,List.foldl_cons,List.foldl_nil]

/-- The array-valued contract of the shared verified transformation. -/
def MomentProgram.array {I A : Type} (terms : Array (MomentCoordinate I))
    (program : MomentProgram terms.toList) (coordinate : A → I → Float) :
    {f : List A → Array Float // ∀ xs, f xs =
      nativeMoments (fun x (i : Fin terms.size) => (terms[i.val]'i.isLt).eval (coordinate x)) xs} :=
  ⟨fun xs => (program.run coordinate xs).toArray,fun xs => by
    change (program.run coordinate xs).toArray = _
    rw [program.sound]
    apply Array.ext
    · simp [nativeMoments]
    · intro i hi hj
      simp [nativeMoments, nativeMomentCoordinate]⟩

end OpenDP
