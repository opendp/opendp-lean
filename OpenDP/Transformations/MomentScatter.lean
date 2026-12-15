module

public import OpenDP.Transformations.MomentBlocks
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace OpenDP

set_option warningAsError true

open scoped BigOperators

/-- Exact Gram of a public nonnegative weighted family of feature vectors.
    These definitions describe the ideal polynomial, not another evaluator. -/
def momentModeGram {s p : Nat} (w : Fin s → Rat) (z : Fin s → Fin p → Rat)
    (a b : Fin p) : Rat :=
  ∑ i, w i * z i a * z i b

def momentModeTrace {s p : Nat} (w : Fin s → Rat) (z : Fin s → Fin p → Rat) : Rat :=
  ∑ a, ∑ i, w i * (z i a)^2

theorem momentModeTrace_nonneg {s p : Nat} (w : Fin s → Rat) (z : Fin s → Fin p → Rat)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ momentModeTrace w z := by
  unfold momentModeTrace
  exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun i _ =>
    mul_nonneg (hw i) (sq_nonneg (z i a))))

/-- A PSD Gram's squared Frobenius norm is bounded by its squared trace. -/
theorem momentModeGram_energy_le {s p : Nat} (w : Fin s → Rat) (z : Fin s → Fin p → Rat)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ a, ∑ b, (momentModeGram w z a b)^2) ≤ (momentModeTrace w z)^2 := by
  let q (a : Fin p) : Rat := ∑ i, w i * (z i a)^2
  have h (a b : Fin p) : (momentModeGram w z a b)^2 ≤ q a * q b := by
    unfold momentModeGram
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    · intro i _
      exact mul_nonneg (hw i) (sq_nonneg _)
    · intro i _
      exact mul_nonneg (hw i) (sq_nonneg _)
    · intro i _
      exact le_of_eq (by ring)
  calc
    _ ≤ ∑ a, ∑ b, q a * q b :=
      Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => h a b))
    _ = (momentModeTrace w z)^2 := by
      unfold momentModeTrace
      change (∑ a, ∑ b, q a * q b) = (∑ a, q a)^2
      rw [pow_two,Finset.sum_mul]
      simp only [Finset.mul_sum]

/-- Two PSD Grams have nonnegative Frobenius inner product, even if their
    input feature vectors differ. No eigenvalue or square-root proof is needed. -/
theorem momentModeGram_inner_nonneg {s p : Nat} (w : Fin s → Rat)
    (x y : Fin s → Fin p → Rat) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ ∑ a, ∑ b, momentModeGram w x a b * momentModeGram w y a b := by
  let f (a b : Fin p) (i j : Fin s) : Rat :=
    (w i * w j) * (x i a * y j a) * (x i b * y j b)
  have h (a b : Fin p) : momentModeGram w x a b * momentModeGram w y a b =
      ∑ i, ∑ j, f a b i j := by
    unfold momentModeGram
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold f
    ring
  simp_rw [h]
  have hswap : (∑ a, ∑ b, ∑ i, ∑ j, f a b i j) =
      ∑ i, ∑ j, ∑ a, ∑ b, f a b i j := by
    calc
      _ = ∑ a, ∑ i, ∑ b, ∑ j, f a b i j := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
      _ = ∑ i, ∑ a, ∑ b, ∑ j, f a b i j := Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ j, ∑ b, f a b i j := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
  rw [hswap]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  have he : (∑ a, ∑ b, f a b i j) =
      (w i * w j) * (∑ a, x i a * y j a)^2 := by
    rw [pow_two,Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    unfold f
    ring
  rw [he]
  exact mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _)

/-- The full joint energy uses the total trace budget rather than a
    separate worst-case bound for each orthogonal mode. -/
theorem momentModeJoint_energy_le {m s p : Nat} (w : Fin m → Fin s → Rat)
    (z : Fin m → Fin s → Fin p → Rat) (hw : ∀ k i, 0 ≤ w k i) (C : Rat)
    (hC : 0 ≤ C) (htrace : (∑ k, momentModeTrace (w k) (z k)) ≤ C) :
    (∑ k, ∑ a, ∑ b, (momentModeGram (w k) (z k) a b)^2) ≤ C^2 := by
  calc
    _ ≤ ∑ k, (momentModeTrace (w k) (z k))^2 :=
      Finset.sum_le_sum (fun k _ => momentModeGram_energy_le (w k) (z k) (hw k))
    _ ≤ (∑ k, momentModeTrace (w k) (z k))^2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun k _ => momentModeTrace_nonneg (w k) (z k) (hw k))
    _ ≤ C^2 := (sq_le_sq₀
      (Finset.sum_nonneg (fun k _ => momentModeTrace_nonneg (w k) (z k) (hw k))) hC).mpr htrace

theorem momentModeJoint_replacement_le {m s p : Nat} (w : Fin m → Fin s → Rat)
    (x y : Fin m → Fin s → Fin p → Rat) (hw : ∀ k i, 0 ≤ w k i) (C : Rat)
    (hC : 0 ≤ C) (hx : (∑ k, momentModeTrace (w k) (x k)) ≤ C)
    (hy : (∑ k, momentModeTrace (w k) (y k)) ≤ C) :
    (∑ k, ∑ a, ∑ b,
      (momentModeGram (w k) (x k) a b - momentModeGram (w k) (y k) a b)^2) ≤ 2*C^2 := by
  have hinner : 0 ≤ ∑ k, ∑ a, ∑ b,
      momentModeGram (w k) (x k) a b * momentModeGram (w k) (y k) a b :=
    Finset.sum_nonneg (fun k _ => momentModeGram_inner_nonneg (w k) (x k) (y k) (hw k))
  have h1 := momentModeJoint_energy_le w x hw C hC hx
  have h2 := momentModeJoint_energy_le w y hw C hC hy
  simp only [sub_sq, mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  linarith only [hinner,h1,h2]


/-- A rational factorization of a coefficient matrix supplies the
    transformed vectors only to the ideal proof. Native evaluation can
    still use the expanded bilinear polynomial. -/
def momentModeVector {s n p : Nat} (u : Fin s → Fin n → Rat)
    (x : Fin n → Fin p → Rat) (i : Fin s) (a : Fin p) : Rat :=
  ∑ j, u i j * x j a

theorem momentModeGram_factorized_eq {s n p : Nat} (w : Fin s → Rat)
    (u : Fin s → Fin n → Rat) (x : Fin n → Fin p → Rat) (a b : Fin p) :
    momentModeGram w (momentModeVector u x) a b =
      ∑ i, ∑ j, (∑ k, w k * u k i * u k j) * x i a * x j b := by
  let f (k : Fin s) (i j : Fin n) : Rat :=
    w k * u k i * u k j * x i a * x j b
  calc
    _ = ∑ k, ∑ i, ∑ j, f k i j := by
      unfold momentModeGram momentModeVector
      simp only [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold f
      ring
    _ = ∑ i, ∑ k, ∑ j, f k i j := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, f k i j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.sum_mul,f]

/-- The public rational identity for the sum of the mode coefficient
    matrices is sufficient for the trace budget. It avoids a proof of
    individual orthogonal projections, spectral decomposition or roots. -/
theorem momentModeTrace_partition {m s n p : Nat} (w : Fin m → Fin s → Rat)
    (u : Fin m → Fin s → Fin n → Rat) (x : Fin n → Fin p → Rat) (c : Rat)
    (hpartition : ∀ i j, (∑ k, ∑ l, w k l * u k l i * u k l j) =
      if j = i then c else 0) :
    (∑ k, momentModeTrace (w k) (momentModeVector (u k) x)) =
      c * ∑ i, ∑ a, (x i a)^2 := by
  have hdiag (a : Fin p) :
      (∑ k, momentModeGram (w k) (momentModeVector (u k) x) a a) =
        c * ∑ i, (x i a)^2 := by
    simp_rw [momentModeGram_factorized_eq]
    let f (k : Fin m) (i j : Fin n) : Rat :=
      (∑ l, w k l * u k l i * u k l j) * x i a * x j a
    change (∑ k, ∑ i, ∑ j, f k i j) = _
    calc
      _ = ∑ i, ∑ k, ∑ j, f k i j := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, f k i j := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = ∑ i, c * (x i a)^2 := by
        apply Finset.sum_congr rfl
        intro i _
        have h (j : Fin n) : (∑ k, f k i j) =
            if j = i then c * (x i a)^2 else 0 := by
          unfold f
          rw [← Finset.sum_mul,← Finset.sum_mul,hpartition]
          split
          next he => subst j; ring
          next _ => simp
        simp_rw [h]
        simp
      _ = _ := by rw [Finset.mul_sum]
  have ht (k : Fin m) : momentModeTrace (w k) (momentModeVector (u k) x) =
      ∑ a, momentModeGram (w k) (momentModeVector (u k) x) a a := by
    simp only [momentModeTrace,momentModeGram,pow_two,mul_assoc]
  simp_rw [ht]
  rw [Finset.sum_comm]
  simp_rw [hdiag]
  rw [← Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

end OpenDP
