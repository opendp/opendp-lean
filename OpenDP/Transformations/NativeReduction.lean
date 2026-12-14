module

public import OpenDP.Transformations.FloatReduction
public import OpenDP.Transformations.FloatBounds
public import OpenDP.Transformations.BoundedFloatSum
import FloatLib.Floats.Formats.IEEE754.Native.CanonicalArithmetic

@[expose] public section

namespace OpenDP

set_option warningAsError true

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (ReductionTree)

private theorem nativeFloatModel (x : Float) :
    Numerics.ofFloat x = Model.ofFloatModel x.toModel := by
  change Model.ofNatBits (Model.toNatBits (Model.ofFloatModel x.toModel)) = _
  exact Model.ofNatBits_toNatBits _

/-- Native addition follows the nearest-even model, including exceptional
    results. This uses canonical native words rather than configured storage. -/
theorem nativeFloatAdd (x y : Float) :
    Numerics.ofFloat (x + y) = Model.add (Numerics.ofFloat x) (Numerics.ofFloat y) := by
  rw [nativeFloatModel (x + y), nativeFloatModel x, nativeFloatModel y]
  change Model.ofFloatModel (Float.Model.add x.toModel y.toModel) = _
  rw [Float.Model.add, Model.ofFloatModel_pack]
  have h := Model.add_eq_ofModel_add (by decide)
    (Model.isModelCanonical_ofFloatModel x.toModel)
    (Model.isModelCanonical_ofFloatModel y.toModel)
  rw [Model.toModel_ofFloatModel, Model.toModel_ofFloatModel] at h
  exact h.symm

/-- Any native addition tree has exactly the encoded evaluation of that
    schedule. A packed kernel must separately establish its schedule. -/
theorem nativeReduction_eq (t : ReductionTree Float) :
    Numerics.ofFloat (t.eval (· + ·) id) =
      (t.map Numerics.ofFloat).eval Model.add id := by
  induction t with
  | leaf x => rfl
  | node a b ha hb =>
    simp only [ReductionTree.eval, ReductionTree.map, nativeFloatAdd, ha, hb]

/-- The native packed fold executes one binary64 addition per input. -/
def nativeLeftSum (xs : FloatArray) : Float :=
  xs.foldl (· + ·) 0

theorem nativeLeftSum_schedule (xs : FloatArray) :
    Numerics.ofFloat (nativeLeftSum xs) =
      ((ReductionTree.leftChain 0 xs.data.toList).map Numerics.ofFloat).eval
        Model.add id := by
  rw [← nativeReduction_eq, ReductionTree.eval_leftChain, nativeLeftSum,
    packedFold, ← Array.foldl_toList]
  rfl

/-- Bound the absolute-input budget directly from the leaf count. -/
theorem reductionSumAbs_le {fmt : FloatFormat} (t : ReductionTree (Model fmt))
    (C : ℝ) (h : ∀ x ∈ t.leaves, |Model.toReal x| ≤ C) :
    t.sumAbs Model.toReal ≤ (t.leaves.length : ℝ) * C := by
  rw [ReductionTree.sumAbs, ReductionTree.eval_add_eq_sum]
  generalize t.leaves = xs at *
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Lift the rational decoder to the real interpretation used by error
    analysis. In particular, no finite result is silently replaced by zero. -/
theorem nativeFloat_decode_real (x : Float) (q : Rat)
    (h : decodeFloat x = some q) :
    (Numerics.ofFloat x).isFinite = true ∧
      (Numerics.ofFloat x).toReal = (q : ℝ) := by
  change (Numerics.ofFloat x).toRat? = some q at h
  exact ⟨Model.Algebraic.isFinite_of_toRat?_eq_some h,
    Model.Algebraic.toReal_of_toRat?_eq_some h⟩

/-- A finite native reduction result has an exact rational coordinate,
    suitable for the existing continuous-noise constructors. -/
theorem nativeFloat_decode_of_finite (x : Float)
    (h : (Numerics.ofFloat x).isFinite = true) :
    ∃ q : Rat, decodeFloat x = some q ∧
      (Numerics.ofFloat x).toReal = (q : ℝ) := by
  obtain ⟨q,hq,hr⟩ := Model.Algebraic.exists_toRat?_of_isFinite h
  exact ⟨q,hq,hr⟩

end OpenDP
