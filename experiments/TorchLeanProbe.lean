import OpenDP.Metrics
import TorchLean.Tensor.Reduce
import TorchLean.Verify.Floats.IEEE754.Order
import FloatLib.Floats.Formats.BinaryInterchange.Reduction.Tree

open TorchLean

/-- Reinterpret existing packed data with a runtime shape, without copying. -/
def asTensor (xs : FloatArray) : Tensor Float [xs.size] :=
  ⟨xs, by simp [Storage.size, Shape.size, instStorageFloat]⟩

def main : IO Unit := do
  let xs := (FloatArray.emptyWithCapacity 3).push 1.5 |>.push (-0.5) |>.push 2.0
  let t := asTensor xs
  unless t.sum (order := .pairwise) == 3.0 do
    throw (IO.userError "packed tensor reduction")
  let q := Tensor.ofFlatFn (s := [3]) (fun i => (i.val : Rat) / 3)
  unless q.sum (order := .pairwise) == 1 do
    throw (IO.userError "exact tensor reduction")

open FloatLib.Floats.Formats.BinaryInterchange (Model FloatFormat)
open FloatLib.Numerics (ReductionTree)
open scoped BigOperators

/-- Public magnitude and depth bounds suffice to rule out overflow.
    The order is the one used by the executable pairwise fold. -/
theorem pairwiseRange {fmt : FloatFormat} (n D : Nat) (A : ℝ)
    (start : Model fmt) (value : Fin n → Model fmt)
    (hf : fmt.isIEEE = true)
    (hstart : Model.isFinite start = true)
    (hvalue : ∀ i, Model.isFinite (value i) = true)
    (hd : Nat.clog 2 (n+1) ≤ D)
    (ha : |start.toReal| + ∑ i, |(value i).toReal| ≤ A)
    (hlimit : (1 + Model.unitRoundoffAt fmt)^D * A ≤ (Model.posMaxFinite fmt).toReal) :
    let t := (Tensor.ReduceOrder.pairwise.tree n).map (fun o => o.elim start value)
    Model.ReductionTree.FiniteEval t := by
  dsimp only
  let t := (Tensor.ReduceOrder.pairwise.tree n).map (fun o => o.elim start value)
  have hp : t.leaves.Perm (start :: (List.finRange n).map value) := by
    simpa [t, ReductionTree.leaves_map, List.map_map, Function.comp_def] using
      (Tensor.ReduceOrder.covers_pairwise n).map (fun o : Option (Fin n) => o.elim start value)
  have hs : t.sumAbs Model.toReal ≤ A := by
    rw [ReductionTree.sumAbs, ReductionTree.eval_add_eq_sum, (hp.map _).sum_eq]
    simpa [List.map_map, Fin.sum_univ_def, Function.comp_def] using ha
  have hdep : t.depth ≤ D := by
    simpa only [t, ReductionTree.depth_map] using
      (Tensor.ReduceOrder.depth_pairwise_le n).trans hd
  have hu := (Model.unitRoundoffAt_pos fmt).le
  have hpow : (1 + Model.unitRoundoffAt fmt)^t.depth ≤ (1 + Model.unitRoundoffAt fmt)^D :=
    pow_le_pow_right₀ (le_add_of_nonneg_right hu) hdep
  have hw : t.weight Model.toReal (Model.unitRoundoffAt fmt) ≤ (Model.posMaxFinite fmt).toReal :=
    (t.weight_le_pow_depth Model.toReal _ hu).trans
      ((mul_le_mul_of_nonneg_right hpow (t.sumAbs_nonneg Model.toReal)).trans
        ((mul_le_mul_of_nonneg_left hs (by positivity)).trans hlimit))
  have hleaf : ∀ x ∈ t.leaves, Model.isFinite x = true := by
    intro x hx
    rcases List.mem_cons.mp (hp.mem_iff.mp hx) with he | he
    · simpa [he] using hstart
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      exact hvalue i
  have hr : Model.ReductionTree.InRange .nearest t :=
    Model.ReductionTree.inRange_of_weight_le hf hleaf (by simpa using hw)
  exact hr.finiteEval hf
