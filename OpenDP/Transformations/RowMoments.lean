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

private theorem sum_product_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ℝ) (g : κ → ℝ) :
    (∑ p : ι × κ, f p.1 * g p.2) = (∑ i, f i) * (∑ j, g j) := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]

/-- The exact angular identity for cross-product changes. It is the
    common foundation for Gram, two-field and star replacement bounds. -/
theorem crossDifference_norm_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x u : EuclideanSpace ℝ ι) (y v : EuclideanSpace ℝ κ) :
    ‖(WithLp.toLp 2 (fun p : ι × κ => x p.1 * y p.2) :
        EuclideanSpace ℝ (ι × κ)) -
      (WithLp.toLp 2 (fun p : ι × κ => u p.1 * v p.2) :
        EuclideanSpace ℝ (ι × κ))‖^2 =
      ‖x‖^2 * ‖y‖^2 + ‖u‖^2 * ‖v‖^2 -
        2 * (∑ i, x i * u i) * (∑ j, y j * v j) := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq x,
    EuclideanSpace.real_norm_sq_eq y, EuclideanSpace.real_norm_sq_eq u,
    EuclideanSpace.real_norm_sq_eq v]
  change (∑ p : ι × κ, (x p.1 * y p.2 - u p.1 * v p.2)^2) =
    (∑ i, (x i)^2) * (∑ j, (y j)^2) +
    (∑ i, (u i)^2) * (∑ j, (v j)^2) -
      2 * (∑ i, x i * u i) * (∑ j, y j * v j)
  calc
    (∑ p : ι × κ, (x p.1 * y p.2 - u p.1 * v p.2)^2) =
        ∑ p : ι × κ, ((x p.1)^2 * (y p.2)^2 +
          (u p.1)^2 * (v p.2)^2 - 2 * ((x p.1 * u p.1) * (y p.2 * v p.2))) := by
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_product_mul (fun i : ι => (x i)^2) (fun j : κ => (y j)^2),
        sum_product_mul (fun i : ι => (u i)^2) (fun j : κ => (v j)^2),
        sum_product_mul (fun i : ι => x i * u i) (fun j : κ => y j * v j)]
      ring

/-- Gram changes need only twice the fourth-power row bound in squared
    Frobenius distance, not the factor four from the generic diameter. -/
theorem gramReplacement_norm_sq_le {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℝ ι) (B : ℝ) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    ‖(WithLp.toLp 2 (fun p : ι × ι => x p.1 * x p.2) :
        EuclideanSpace ℝ (ι × ι)) -
      (WithLp.toLp 2 (fun p : ι × ι => y p.1 * y p.2) :
        EuclideanSpace ℝ (ι × ι))‖^2 ≤ 2*B^4 := by
  rw [crossDifference_norm_sq]
  have h₁ := pow_le_pow_left₀ (norm_nonneg x) hx 4
  have h₂ := pow_le_pow_left₀ (norm_nonneg y) hy 4
  have h₃ := sq_nonneg (∑ i, x i * y i)
  nlinarith

end OpenDP
