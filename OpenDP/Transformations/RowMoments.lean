module

public import OpenDP.Transformations.BoundedVectorSum
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace OpenDP

set_option warningAsError true

open scoped BigOperators

/-- Weighted cross products have a factored squared Frobenius norm.
    This covers the Gram block by taking the same field on both sides.
    The real-valued expression is a proof reference, not a runtime kernel. -/
theorem weightedCross_norm_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) (w : ℝ) :
    ‖(WithLp.toLp 2 (fun p : ι × κ => w * x p.1 * y p.2) :
        EuclideanSpace ℝ (ι × κ))‖ ^ 2 =
      w ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq x,
    EuclideanSpace.real_norm_sq_eq y]
  change (∑ p : ι × κ, (w * x p.1 * y p.2)^2) =
    w^2 * (∑ i, (x i)^2) * (∑ j, (y j)^2)
  rw [Fintype.sum_prod_type]
  calc
    (∑ i : ι, ∑ j : κ, (w * x i * y j)^2) =
        ∑ i : ι, (w^2 * (x i)^2) * (∑ j : κ, (y j)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = w^2 * (∑ i : ι, (x i)^2) * (∑ j : κ, (y j)^2) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- The cross block's ideal sensitivity radius needs no dependence on
    feature width. A public precision weight is handled by the same scalar. -/
theorem weightedCross_norm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) (w : ℝ) :
    ‖(WithLp.toLp 2 (fun p : ι × κ => w * x p.1 * y p.2) :
        EuclideanSpace ℝ (ι × κ))‖ =
      |w| * ‖x‖ * ‖y‖ := by
  have h := weightedCross_norm_sq x y w
  have h' : (|w| * ‖x‖ * ‖y‖)^2 = w^2 * ‖x‖^2 * ‖y‖^2 := by
    rw [mul_pow, mul_pow, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (h.trans h'.symm)

end OpenDP
