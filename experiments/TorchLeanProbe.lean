import OpenDP.Metrics
import TorchLean.Tensor.Reduce
import TorchLean.Verify.Floats.IEEE754.Order
import FloatLib.Floats.Formats.BinaryInterchange.Reduction.Tree
import FloatLib.Floats.Formats.BinaryInterchange.Reduction.State.Proof

open TorchLean

/-- Reinterpret existing packed data with a runtime shape, without copying. -/
def asTensor (xs : FloatArray) : Tensor Float [xs.size] :=
  ⟨xs, by simp [Storage.size, Shape.size]⟩

open FloatLib.Floats.Formats.BinaryInterchange (Model FloatFormat)


/-- The finite contribution is decoded without error. Exceptional inputs
    contribute zero in this experiment; a bounded-sum constructor must
    separately specify its input domain and exceptional-value semantics. -/
private def contribution (x : Float) : FloatLib.Numerics.Dyadic :=
  (Model.toDyadic? (OpenDP.Numerics.ofFloat x)).getD .zero

/-- Packed tensor traversal, with no rational arithmetic until the end. -/
def exactTensorSum {s : Shape} (t : Tensor Float s) : Rat :=
  (t.foldl (fun acc x => acc.add (contribution x)) FloatLib.Numerics.Dyadic.zero).toRat

private theorem foldExact (xs : List Float) (init : FloatLib.Numerics.Dyadic) :
    (xs.foldl (fun acc x => acc.add (contribution x)) init).toRat =
      init.toRat + (xs.map (fun x => (contribution x).toRat)).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, FloatLib.Numerics.Dyadic.add_toRat]
    simp only [List.map_cons, List.sum_cons, add_assoc]

theorem exactTensorSum_eq {s : Shape} (t : Tensor Float s) :
    exactTensorSum t = (t.toArray.toList.map (fun x =>
      Model.Reduction.Semantics.finiteContribution (OpenDP.Numerics.ofFloat x))).sum := by
  rw [exactTensorSum, Tensor.foldl_eq_toArray_foldl, ← Array.foldl_toList, foldExact]
  have hz : FloatLib.Numerics.Dyadic.zero.toRat = 0 :=
    FloatLib.Numerics.Dyadic.toRat_mk_zero false 0
  rw [hz, zero_add]
  congr 1
  apply List.map_congr_left
  intro x _
  unfold contribution Model.Reduction.Semantics.finiteContribution
  cases Model.toDyadic? (OpenDP.Numerics.ofFloat x) <;> simp [hz]

/-- Manual microbenchmark, not part of routine CI. Compare reductions on the
    same packed input, with allocation outside the timed interval. -/
def benchmark : IO Unit := do
  let n := 100000
  let mut xs := FloatArray.emptyWithCapacity n
  for i in [:n] do
    let exponent := 1003 + i % 41
    let bits := (UInt64.ofNat exponent <<< 52) ||| UInt64.ofNat ((i * 11400714819323198485) % 2^52)
    let x := Float.ofBits bits
    xs := xs.push (if i % 3 == 0 then -x else x)
  let t := asTensor xs
  let start ← IO.monoNanosNow
  let left := t.sum
  IO.println s!"left fold: {((← IO.monoNanosNow) - start)/1000} us; {left}"
  let start ← IO.monoNanosNow
  let pairwise := t.sum (order := .pairwise)
  IO.println s!"pairwise: {((← IO.monoNanosNow) - start)/1000} us; {pairwise}"
  let start ← IO.monoNanosNow
  let exact := exactTensorSum t
  IO.println s!"dyadic: {((← IO.monoNanosNow) - start)/1000} us; numerator bits {exact.num.natAbs.log2 + 1}"
  let start ← IO.monoNanosNow
  let reference := t.foldl (fun q x => q + (contribution x).toRat) (0 : Rat)
  IO.println s!"rational: {((← IO.monoNanosNow) - start)/1000} us"
  unless exact == reference do
    throw (IO.userError "exact reduction mismatch")

def main (args : List String) : IO Unit := do
  let xs := (FloatArray.emptyWithCapacity 3).push 1.5 |>.push (-0.5) |>.push 2.0
  let t := asTensor xs
  unless t.sum (order := .pairwise) == 3.0 do
    throw (IO.userError "packed tensor reduction")
  let q := Tensor.ofFlatFn (s := [3]) (fun i => (i.val : Rat) / 3)
  unless q.sum (order := .pairwise) == 1 do
    throw (IO.userError "exact tensor reduction")
  let big := Float.ofBits 0x7fefffffffffffff
  let tiny := Float.ofBits 1
  let xs := (FloatArray.emptyWithCapacity 4).push big |>.push big |>.push (-big) |>.push (-big) |>.push tiny
  unless exactTensorSum (asTensor xs) == (1 : Rat) / (2^1074) do
    throw (IO.userError "dyadic cancellation across the binary64 range")
  if args.contains "--bench" then benchmark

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
