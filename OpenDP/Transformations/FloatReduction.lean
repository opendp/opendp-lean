module

public import OpenDP.Transformations.BoundedRatSum
public import FloatLib.Floats.Formats.BinaryInterchange.Reduction.Tree

@[expose] public section

namespace OpenDP

set_option warningAsError true

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (ReductionTree)

/-- A public depth and absolute-input budget simultaneously certify absence
    of overflow and bound the error of the specified nearest-rounded schedule.
    No normal-range assumption is required. -/
theorem reductionCertificate {fmt : FloatFormat}
    (t : ReductionTree (Model fmt)) (D : Nat) (A : ℝ)
    (hf : fmt.isIEEE = true)
    (hleaf : ∀ x ∈ t.leaves, Model.isFinite x = true)
    (hd : t.depth ≤ D) (ha : t.sumAbs Model.toReal ≤ A)
    (hlimit : (1 + Model.unitRoundoffIn fmt .nearest)^D * A ≤
      (Model.posMaxFinite fmt).toReal) :
    Model.ReductionTree.InRange .nearest t ∧
    |Model.toReal (t.eval (fun x y => Model.add x y (mode := .nearest)) id) -
      (t.leaves.map Model.toReal).sum| ≤
      ((1 + Model.unitRoundoffIn fmt .nearest)^D - 1) * A := by
  let u := Model.unitRoundoffIn fmt .nearest
  have hu : 0 ≤ u := (Model.unitRoundoffIn_pos fmt .nearest).le
  have hp : (1 + u)^t.depth ≤ (1 + u)^D :=
    pow_le_pow_right₀ (le_add_of_nonneg_right hu) hd
  have hw : t.weight Model.toReal u ≤ (Model.posMaxFinite fmt).toReal :=
    (t.weight_le_pow_depth Model.toReal u hu).trans
      ((mul_le_mul_of_nonneg_right hp (t.sumAbs_nonneg Model.toReal)).trans
        ((mul_le_mul_of_nonneg_left ha (by positivity)).trans hlimit))
  have hr : Model.ReductionTree.InRange .nearest t :=
    Model.ReductionTree.inRange_of_weight_le hf hleaf hw
  refine ⟨hr, (Model.ReductionTree.abs_toReal_eval_sub_sum_le_depth_mode hf hr).trans ?_⟩
  change ((1 + u)^t.depth - 1) * t.sumAbs Model.toReal ≤ ((1 + u)^D - 1) * A
  have hfactor : 0 ≤ (1 + u)^D - 1 :=
    sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right hu))
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_right hp 1)
    (t.sumAbs_nonneg Model.toReal)).trans
    (mul_le_mul_of_nonneg_left ha hfactor)

end OpenDP
