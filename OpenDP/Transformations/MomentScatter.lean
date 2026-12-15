module

public import OpenDP.Transformations.CompactGram
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace OpenDP

set_option warningAsError true

open scoped BigOperators

/-- Exact Gram of a public nonnegative weighted family of feature vectors.
    These definitions describe the ideal polynomial, not another evaluator. -/
def momentModeCross {s p q : Nat} (w : Fin s → Rat) (x : Fin s → Fin p → Rat)
    (y : Fin s → Fin q → Rat) (a : Fin p) (b : Fin q) : Rat :=
  ∑ i, w i * x i a * y i b

def momentModeGram {s p : Nat} (w : Fin s → Rat) (z : Fin s → Fin p → Rat)
    (a b : Fin p) : Rat :=
  momentModeCross w z z a b

def momentModeTrace {s p : Nat} (w : Fin s → Rat) (z : Fin s → Fin p → Rat) : Rat :=
  ∑ a, ∑ i, w i * (z i a)^2

theorem momentModeTrace_nonneg {s p : Nat} (w : Fin s → Rat) (z : Fin s → Fin p → Rat)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ momentModeTrace w z := by
  unfold momentModeTrace
  exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun i _ =>
    mul_nonneg (hw i) (sq_nonneg (z i a))))

/-- Weighted Cauchy–Schwarz for either a scatter or a cross-product. -/
theorem momentModeCross_energy_le {s p q : Nat} (w : Fin s → Rat)
    (x : Fin s → Fin p → Rat) (y : Fin s → Fin q → Rat) (hw : ∀ i, 0 ≤ w i) :
    (∑ a, ∑ b, (momentModeCross w x y a b)^2) ≤
      momentModeTrace w x * momentModeTrace w y := by
  let X (a : Fin p) : Rat := ∑ i, w i * (x i a)^2
  let Y (b : Fin q) : Rat := ∑ i, w i * (y i b)^2
  have h (a : Fin p) (b : Fin q) : (momentModeCross w x y a b)^2 ≤ X a * Y b := by
    unfold momentModeCross
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    · intro i _
      exact mul_nonneg (hw i) (sq_nonneg _)
    · intro i _
      exact mul_nonneg (hw i) (sq_nonneg _)
    · intro i _
      exact le_of_eq (by ring)
  calc
    _ ≤ ∑ a, ∑ b, X a * Y b :=
      Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => h a b))
    _ = _ := by
      unfold momentModeTrace
      change (∑ a, ∑ b, X a * Y b) = (∑ a, X a) * (∑ b, Y b)
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]

theorem momentModeGram_energy_le {s p : Nat} (w : Fin s → Rat) (z : Fin s → Fin p → Rat)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ a, ∑ b, (momentModeGram w z a b)^2) ≤ (momentModeTrace w z)^2 := by
  simpa only [momentModeGram,pow_two] using momentModeCross_energy_le w z z hw

/-- Two PSD Grams have nonnegative Frobenius inner product, even if their
    input feature vectors differ. No eigenvalue or square-root proof is needed. -/
theorem momentModeGram_inner_nonneg {s t p : Nat} (w : Fin s → Rat) (v : Fin t → Rat)
    (x : Fin s → Fin p → Rat) (y : Fin t → Fin p → Rat)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j) :
    0 ≤ ∑ a, ∑ b, momentModeGram w x a b * momentModeGram v y a b := by
  let f (a b : Fin p) (i : Fin s) (j : Fin t) : Rat :=
    (w i * v j) * (x i a * y j a) * (x i b * y j b)
  have h (a b : Fin p) : momentModeGram w x a b * momentModeGram v y a b =
      ∑ i, ∑ j, f a b i j := by
    unfold momentModeGram momentModeCross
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
      (w i * v j) * (∑ a, x i a * y j a)^2 := by
    rw [pow_two,Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    unfold f
    ring
  rw [he]
  exact mul_nonneg (mul_nonneg (hw i) (hv j)) (sq_nonneg _)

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

theorem momentModeJoint_replacement_le {m s t p : Nat} (w : Fin m → Fin s → Rat) (v : Fin m → Fin t → Rat)
    (x : Fin m → Fin s → Fin p → Rat) (y : Fin m → Fin t → Fin p → Rat)
    (hw : ∀ k i, 0 ≤ w k i) (hv : ∀ k j, 0 ≤ v k j) (C : Rat)
    (hC : 0 ≤ C) (hx : (∑ k, momentModeTrace (w k) (x k)) ≤ C)
    (hy : (∑ k, momentModeTrace (v k) (y k)) ≤ C) :
    (∑ k, ∑ a, ∑ b,
      (momentModeGram (w k) (x k) a b - momentModeGram (v k) (y k) a b)^2) ≤ 2*C^2 := by
  have hinner : 0 ≤ ∑ k, ∑ a, ∑ b,
      momentModeGram (w k) (x k) a b * momentModeGram (v k) (y k) a b :=
    Finset.sum_nonneg (fun k _ => momentModeGram_inner_nonneg (w k) (v k) (x k) (y k) (hw k) (hv k))
  have h1 := momentModeJoint_energy_le w x hw C hC hx
  have h2 := momentModeJoint_energy_le v y hv C hC hy
  simp only [sub_sq, mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  linarith only [hinner,h1,h2]


/-- Joint block Grams of a shared collection of projected features.
    A channel pair is a block of one PSD Gram, not an independent
    bilinear mode. This retains cross-channel covariance without
    charging the trace of a channel once per pair. -/
def momentChannelVector {s m p : Nat} (z : Fin m → Fin s → Fin p → Rat)
    (i : Fin s) (a : Fin (m*p)) : Rat :=
  let j := finProdFinEquiv.symm a
  z j.1 i j.2

theorem momentChannelTrace_eq {s m p : Nat} (w : Fin s → Rat)
    (z : Fin m → Fin s → Fin p → Rat) :
    momentModeTrace w (momentChannelVector z) = ∑ k, momentModeTrace w (z k) := by
  unfold momentModeTrace
  calc
    _ = ∑ j : Fin m × Fin p, ∑ i, w i * (z j.1 i j.2)^2 :=
      finProdFinEquiv.symm.sum_comp (fun j => ∑ i, w i * (z j.1 i j.2)^2)
    _ = _ := Fintype.sum_prod_type (fun j : Fin m × Fin p => ∑ i, w i * (z j.1 i j.2)^2)

theorem momentChannelGram_sum {m p : Nat}
    (g : Fin m → Fin m → Fin p → Fin p → Rat) :
    (∑ i : Fin (m*p), ∑ j : Fin (m*p),
      g (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
        (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2) =
      ∑ k, ∑ l, ∑ a, ∑ b, g k l a b := by
  calc
    _ = ∑ i : Fin m × Fin p, ∑ j : Fin (m*p),
        g i.1 (finProdFinEquiv.symm j).1 i.2 (finProdFinEquiv.symm j).2 :=
      finProdFinEquiv.symm.sum_comp (fun i : Fin m × Fin p => ∑ j : Fin (m*p),
        g i.1 (finProdFinEquiv.symm j).1 i.2 (finProdFinEquiv.symm j).2)
    _ = ∑ i : Fin m × Fin p, ∑ j : Fin m × Fin p, g i.1 j.1 i.2 j.2 := by
      apply Finset.sum_congr rfl
      intro i _
      exact finProdFinEquiv.symm.sum_comp (fun j : Fin m × Fin p => g i.1 j.1 i.2 j.2)
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.sum_comm

/-- All cross-channel blocks share the trace of the distinct channels.
    The full block matrix is proof geometry; a workload may emit only
    selected coordinates or a contracted symmetric encoding. -/
theorem momentChannelGram_energy_le {s m p : Nat} (w : Fin s → Rat)
    (z : Fin m → Fin s → Fin p → Rat) (hw : ∀ i, 0 ≤ w i)
    (C : Rat) (hC : 0 ≤ C) (ht : (∑ k, momentModeTrace w (z k)) ≤ C) :
    (∑ k, ∑ l, ∑ a, ∑ b, (momentModeCross w (z k) (z l) a b)^2) ≤ C^2 := by
  have h := momentModeGram_energy_le w (momentChannelVector z) hw
  rw [momentChannelTrace_eq] at h
  change (∑ i : Fin (m*p), ∑ j : Fin (m*p),
    (momentModeCross w (z (finProdFinEquiv.symm i).1)
      (z (finProdFinEquiv.symm j).1)
      (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2)^2) ≤ _ at h
  rw [momentChannelGram_sum (fun k l a b => (momentModeCross w (z k) (z l) a b)^2)] at h
  exact h.trans ((sq_le_sq₀ (Finset.sum_nonneg (fun k _ =>
    momentModeTrace_nonneg w (z k) hw)) hC).mpr ht)

/-- Cross-channel covariances inherit the full PSD replacement bound.
    There is no extra non-PSD charge for the off-diagonal blocks. -/
theorem momentChannelGram_replacement_le {s t m p : Nat}
    (w : Fin s → Rat) (v : Fin t → Rat)
    (x : Fin m → Fin s → Fin p → Rat) (y : Fin m → Fin t → Fin p → Rat)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (C : Rat) (hC : 0 ≤ C)
    (hx : (∑ k, momentModeTrace w (x k)) ≤ C)
    (hy : (∑ k, momentModeTrace v (y k)) ≤ C) :
    (∑ k, ∑ l, ∑ a, ∑ b,
      (momentModeCross w (x k) (x l) a b-momentModeCross v (y k) (y l) a b)^2) ≤
        2*C^2 := by
  have hinner := momentModeGram_inner_nonneg w v (momentChannelVector x)
    (momentChannelVector y) hw hv
  change 0 ≤ ∑ i : Fin (m*p), ∑ j : Fin (m*p),
    momentModeCross w (x (finProdFinEquiv.symm i).1) (x (finProdFinEquiv.symm j).1)
      (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 *
    momentModeCross v (y (finProdFinEquiv.symm i).1) (y (finProdFinEquiv.symm j).1)
      (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 at hinner
  rw [momentChannelGram_sum (fun k l a b =>
    momentModeCross w (x k) (x l) a b * momentModeCross v (y k) (y l) a b)] at hinner
  have h1 := momentChannelGram_energy_le w x hw C hC hx
  have h2 := momentChannelGram_energy_le v y hv C hC hy
  simp only [sub_sq,mul_assoc,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [hinner,h1,h2]

/-- A cut of the channel Gram is half the difference from the Gram
    obtained by reversing the signs on one side of the cut. -/
theorem momentChannelGram_cut_energy_le {s m p : Nat} (w : Fin s → Rat)
    (z : Fin m → Fin s → Fin p → Rat) (side : Fin m → Bool)
    (hw : ∀ i, 0 ≤ w i) (C : Rat) (hC : 0 ≤ C)
    (ht : (∑ k, momentModeTrace w (z k)) ≤ C) :
    (∑ k, ∑ l, ∑ a, ∑ b, if side k = side l then 0 else
      (momentModeCross w (z k) (z l) a b)^2) ≤ C^2/2 := by
  let sign (k : Fin m) : Rat := if side k then -1 else 1
  let flip (k : Fin m) (i : Fin s) (a : Fin p) := sign k * z k i a
  have hs (k : Fin m) : (sign k)^2 = 1 := by
    unfold sign
    split <;> norm_num
  have htrace (k : Fin m) : momentModeTrace w (flip k) = momentModeTrace w (z k) := by
    unfold momentModeTrace
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro i _
    unfold flip
    rw [mul_pow,hs,one_mul]
  have ht' : (∑ k, momentModeTrace w (flip k)) ≤ C := by
    simp only [htrace]
    exact ht
  have h := momentChannelGram_replacement_le w w z flip hw hw C hC ht ht'
  have hf (k l : Fin m) (a b : Fin p) :
      momentModeCross w (flip k) (flip l) a b =
        sign k * sign l * momentModeCross w (z k) (z l) a b := by
    unfold momentModeCross flip
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have he (k l : Fin m) (a b : Fin p) :
      (if side k = side l then 0 else (momentModeCross w (z k) (z l) a b)^2) =
      (momentModeCross w (z k) (z l) a b -
        momentModeCross w (flip k) (flip l) a b)^2/4 := by
    rw [hf]
    cases hk : side k <;> cases hl : side l <;> simp [sign,hk,hl] <;> ring
  simp only [he,← Finset.sum_div]
  linarith only [h]

/-- Cross-products and scatter share the arithmetic mean of the left
    and right trace budgets. No separate radius is needed per mode. -/
theorem momentModeCrossJoint_energy_le {m s p : Nat} (w : Fin m → Fin s → Rat)
    (x y : Fin m → Fin s → Fin p → Rat) (hw : ∀ k i, 0 ≤ w k i) (C : Rat)
    (hC : 0 ≤ C)
    (htrace : (∑ k, (momentModeTrace (w k) (x k) + momentModeTrace (w k) (y k))/2) ≤ C) :
    (∑ k, ∑ a, ∑ b, (momentModeCross (w k) (x k) (y k) a b)^2) ≤ C^2 := by
  let t (k : Fin m) := (momentModeTrace (w k) (x k) + momentModeTrace (w k) (y k))/2
  have ht (k : Fin m) : 0 ≤ t k :=
    div_nonneg (add_nonneg (momentModeTrace_nonneg (w k) (x k) (hw k))
      (momentModeTrace_nonneg (w k) (y k) (hw k))) (by decide)
  calc
    _ ≤ ∑ k, (t k)^2 := by
      apply Finset.sum_le_sum
      intro k _
      apply (momentModeCross_energy_le (w k) (x k) (y k) (hw k)).trans
      unfold t
      nlinarith only [sq_nonneg (momentModeTrace (w k) (x k) - momentModeTrace (w k) (y k))]
    _ ≤ (∑ k, t k)^2 := Finset.sum_sq_le_sq_sum_of_nonneg (fun k _ => ht k)
    _ ≤ C^2 := (sq_le_sq₀ (Finset.sum_nonneg (fun k _ => ht k)) hC).mpr htrace

/-- Mean trace of the two factors controls the cross-product energy. -/
def momentCrossTrace {s p : Nat} (w : Fin s → Rat)
    (x y : Fin s → Fin p → Rat) : Rat :=
  (momentModeTrace w x + momentModeTrace w y)/2

/-- PSD modes do not incur the potentially negative cross-inner-product
    term of general bilinear modes. Charge that term only to the latter. -/
theorem momentMixedReplacement_le {m s p : Nat} (w : Fin m → Fin s → Rat)
    (xu xv yu yv : Fin m → Fin s → Fin p → Rat)
    (hw : ∀ k i, 0 ≤ w k i) (good : Fin m → Prop) [DecidablePred good]
    (hg : ∀ k, good k → xu k = xv k ∧ yu k = yv k)
    (C2 N2 : Rat)
    (hx : (∑ k, (momentCrossTrace (w k) (xu k) (xv k))^2) ≤ C2)
    (hy : (∑ k, (momentCrossTrace (w k) (yu k) (yv k))^2) ≤ C2)
    (hbx : (∑ k, (if good k then 0 else momentCrossTrace (w k) (xu k) (xv k))^2) ≤ N2)
    (hby : (∑ k, (if good k then 0 else momentCrossTrace (w k) (yu k) (yv k))^2) ≤ N2) :
    (∑ k, ∑ a, ∑ b,
      (momentModeCross (w k) (xu k) (xv k) a b -
        momentModeCross (w k) (yu k) (yv k) a b)^2) ≤ 2*C2+2*N2 := by
  let x (k : Fin m) := momentCrossTrace (w k) (xu k) (xv k)
  let y (k : Fin m) := momentCrossTrace (w k) (yu k) (yv k)
  let bx (k : Fin m) := if good k then 0 else x k
  let by' (k : Fin m) := if good k then 0 else y k
  have henergy (a b : Fin m → Fin s → Fin p → Rat) (k : Fin m) :
      (∑ i, ∑ j, (momentModeCross (w k) (a k) (b k) i j)^2) ≤
        (momentCrossTrace (w k) (a k) (b k))^2 := by
    apply (momentModeCross_energy_le (w k) (a k) (b k) (hw k)).trans
    unfold momentCrossTrace
    nlinarith only [sq_nonneg (momentModeTrace (w k) (a k)-momentModeTrace (w k) (b k))]
  have hmode (k : Fin m) :
      (∑ a, ∑ b, (momentModeCross (w k) (xu k) (xv k) a b -
        momentModeCross (w k) (yu k) (yv k) a b)^2) ≤
        (x k)^2+(y k)^2+(bx k)^2+(by' k)^2 := by
    have h1 := henergy xu xv k
    have h2 := henergy yu yv k
    change _ ≤ (x k)^2 at h1
    change _ ≤ (y k)^2 at h2
    by_cases h : good k
    · have he := hg k h
      have hinner := momentModeGram_inner_nonneg (w k) (w k) (xu k) (yu k) (hw k) (hw k)
      have h1' : (∑ a, ∑ b, (momentModeCross (w k) (xu k) (xu k) a b)^2) ≤ (x k)^2 := by
        simpa only [← he.1] using h1
      have h2' : (∑ a, ∑ b, (momentModeCross (w k) (yu k) (yu k) a b)^2) ≤ (y k)^2 := by
        simpa only [← he.2] using h2
      simp only [momentModeGram] at hinner
      have htarget : (∑ a, ∑ b, (momentModeCross (w k) (xu k) (xu k) a b -
          momentModeCross (w k) (yu k) (yu k) a b)^2) ≤ (x k)^2+(y k)^2 := by
        simp only [sub_sq,mul_assoc,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
        linarith only [hinner,h1',h2']
      have hb1 : bx k = 0 := ite_eq_left h
      have hb2 : by' k = 0 := ite_eq_left h
      rw [hb1,hb2,← he.1,← he.2]
      simpa using htarget
    · simp only [bx,by',h,ite_false]
      have he : (∑ a, ∑ b, (momentModeCross (w k) (xu k) (xv k) a b -
          momentModeCross (w k) (yu k) (yv k) a b)^2) ≤
          ∑ a, ∑ b, (2*(momentModeCross (w k) (xu k) (xv k) a b)^2 +
            2*(momentModeCross (w k) (yu k) (yv k) a b)^2) := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro b _
        nlinarith only [sq_nonneg (momentModeCross (w k) (xu k) (xv k) a b +
          momentModeCross (w k) (yu k) (yv k) a b)]
      simp only [Finset.sum_add_distrib,← Finset.mul_sum] at he
      linarith only [he,h1,h2]
  apply (Finset.sum_le_sum (fun k _ => hmode k)).trans
  simp only [Finset.sum_add_distrib]
  change (∑ k, (x k)^2)+(∑ k, (y k)^2)+(∑ k, (bx k)^2)+
    (∑ k, (by' k)^2) ≤ 2*C2+2*N2
  linarith only [hx,hy,hbx,hby]

/-- The weighted mean is an ideal statistic. Zero total weight has
    mean zero; no native division or float-rounding claim is made here. -/
def momentWeightedMean {s p : Nat} (w : Fin s → Rat)
    (x : Fin s → Fin p → Rat) (a : Fin p) : Rat :=
  (∑ i, w i * x i a) / (∑ i, w i)

theorem momentWeightedMean_mass_mul {s p : Nat} (w : Fin s → Rat)
    (x : Fin s → Fin p → Rat) (hw : ∀ i, 0 ≤ w i) (a : Fin p) :
    (∑ i, w i) * momentWeightedMean w x a = ∑ i, w i * x i a := by
  unfold momentWeightedMean
  by_cases h : (∑ i, w i) = 0
  · have hz (i : Fin s) : w i = 0 := by
      have hi := Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
      rw [h] at hi
      exact le_antisymm hi (hw i)
    simp [hz]
  · field_simp

/-- Weighted centering splits the entire Gram, including zero mass.
    The trace split is its diagonal sum. -/
theorem momentWeightedCenter_gram_split {s p : Nat} (w : Fin s → Rat)
    (x : Fin s → Fin p → Rat) (hw : ∀ i, 0 ≤ w i) (a b : Fin p) :
    momentModeGram w (fun i k => x i k - momentWeightedMean w x k) a b +
      momentModeGram w (fun _ k => momentWeightedMean w x k) a b =
      momentModeGram w x a b := by
  unfold momentModeGram momentModeCross
  let ma := momentWeightedMean w x a
  let mb := momentWeightedMean w x b
  have ha : (∑ i, w i)*ma = ∑ i, w i*x i a :=
    momentWeightedMean_mass_mul w x hw a
  have hb : (∑ i, w i)*mb = ∑ i, w i*x i b :=
    momentWeightedMean_mass_mul w x hw b
  change (∑ i, w i*(x i a-ma)*(x i b-mb)) +
    (∑ i, w i*ma*mb) = ∑ i, w i*x i a*x i b
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ i, (w i*x i a*x i b-(w i*x i a)*mb-(w i*x i b)*ma+
        2*w i*ma*mb) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,
        ← Finset.sum_mul,← Finset.mul_sum]
      rw [← ha,← hb]
      ring

theorem momentModeTrace_eq_gram {s p : Nat} (w : Fin s → Rat)
    (x : Fin s → Fin p → Rat) :
    momentModeTrace w x = ∑ a, momentModeGram w x a a := by
  simp only [momentModeTrace,momentModeGram,momentModeCross,pow_two,mul_assoc]

/-- Centering occupied rows before zero extension partitions weighted
    energy into the residual and mean components. -/
theorem momentWeightedCenter_trace_split {s p : Nat} (w : Fin s → Rat)
    (x : Fin s → Fin p → Rat) (hw : ∀ i, 0 ≤ w i) :
    momentModeTrace w (fun i a => x i a - momentWeightedMean w x a) +
      momentModeTrace w (fun _ a => momentWeightedMean w x a) =
      momentModeTrace w x := by
  simp only [momentModeTrace_eq_gram,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun a _ => momentWeightedCenter_gram_split w x hw a a)

/-- Splitting the mean component again gives a nested covariance
    decomposition. Each subgroup contributes its occupied mass,
    including zero for empty subgroups. -/
theorem momentNestedCenter_trace_split {g s p : Nat}
    (w : Fin g → Fin s → Rat) (x : Fin g → Fin s → Fin p → Rat)
    (hw : ∀ k i, 0 ≤ w k i) :
    let mass (k : Fin g) := ∑ i, w k i
    let mu (k : Fin g) := momentWeightedMean (w k) (x k)
    (∑ k, momentModeTrace (w k) (fun i a => x k i a - mu k a)) +
      momentModeTrace mass (fun k a => mu k a - momentWeightedMean mass mu a) +
      momentModeTrace mass (fun _ a => momentWeightedMean mass mu a) =
        ∑ k, momentModeTrace (w k) (x k) := by
  dsimp only
  let mass (k : Fin g) := ∑ i, w k i
  let mu (k : Fin g) := momentWeightedMean (w k) (x k)
  have hmass (k : Fin g) : 0 ≤ mass k :=
    Finset.sum_nonneg (fun i _ => hw k i)
  have hmean : (∑ k, momentModeTrace (w k) (fun _ a => mu k a)) =
      momentModeTrace mass mu := by
    unfold momentModeTrace
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro k _
    simp only [mass,Finset.sum_mul]
  have hlocal :
      (∑ k, momentModeTrace (w k) (fun i a => x k i a - mu k a)) +
        (∑ k, momentModeTrace (w k) (fun _ a => mu k a)) =
          ∑ k, momentModeTrace (w k) (x k) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ =>
      momentWeightedCenter_trace_split (w k) (x k) (hw k))
  have hroot := momentWeightedCenter_trace_split mass mu hmass
  change (∑ k, momentModeTrace (w k) (fun i a => x k i a - mu k a)) +
      momentModeTrace mass (fun k a => mu k a - momentWeightedMean mass mu a) +
      momentModeTrace mass (fun _ a => momentWeightedMean mass mu a) = _
  linarith only [hlocal,hmean,hroot]

/-- A nested within-leaf mode pools residuals across leaves. Its trace
    is the sum of the leaf residual traces, rather than a separate
    worst-case budget for each leaf. -/
def momentNestedResidual {g s p : Nat} (w : Fin g → Fin s → Rat)
    (x : Fin g → Fin s → Fin p → Rat) (i : Fin g × Fin s) (a : Fin p) : Rat :=
  x i.1 i.2 a - momentWeightedMean (w i.1) (x i.1) a

/-- The pooled within-leaf residual Gram. -/
def momentNestedWithinGram {g s p : Nat} (w : Fin g → Fin s → Rat)
    (x : Fin g → Fin s → Fin p → Rat) : Fin p → Fin p → Rat :=
  momentModeGram (fun i : Fin (g*s) =>
    w (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
    (fun i => momentNestedResidual w x (finProdFinEquiv.symm i))

/-- The Gram of leaf means centered at the outer mean, weighted by
    occupied leaf mass. -/
def momentNestedBetweenGram {g s p : Nat} (w : Fin g → Fin s → Rat)
    (x : Fin g → Fin s → Fin p → Rat) : Fin p → Fin p → Rat :=
  let mass (k : Fin g) := ∑ i, w k i
  let mu (k : Fin g) := momentWeightedMean (w k) (x k)
  momentModeGram mass (fun k a => mu k a - momentWeightedMean mass mu a)

/-- The outer mean Gram with total occupied mass. -/
def momentNestedOuterGram {g s p : Nat} (w : Fin g → Fin s → Rat)
    (x : Fin g → Fin s → Fin p → Rat) : Fin p → Fin p → Rat :=
  let mass (k : Fin g) := ∑ i, w k i
  let mu (k : Fin g) := momentWeightedMean (w k) (x k)
  momentModeGram mass (fun _ a => momentWeightedMean mass mu a)

/-- Between-leaf scatter can be computed from the pooled leaf mean
    products and the outer mean product, without materializing repeated
    centered mean rows. -/
theorem momentNestedBetweenGram_eq_sub {g s p : Nat}
    (w : Fin g → Fin s → Rat) (x : Fin g → Fin s → Fin p → Rat)
    (hw : ∀ k i, 0 ≤ w k i) (a b : Fin p) :
    momentNestedBetweenGram w x a b =
      (∑ k, momentModeGram (w k)
        (fun _ j => momentWeightedMean (w k) (x k) j) a b) -
      momentNestedOuterGram w x a b := by
  let mass (k : Fin g) := ∑ i, w k i
  let mu (k : Fin g) := momentWeightedMean (w k) (x k)
  have hmass (k : Fin g) : 0 ≤ mass k := Finset.sum_nonneg (fun i _ => hw k i)
  have h := momentWeightedCenter_gram_split mass mu hmass a b
  have hp : momentModeGram mass mu a b =
      ∑ k, momentModeGram (w k) (fun _ j => mu k j) a b := by
    unfold momentModeGram momentModeCross
    apply Finset.sum_congr rfl
    intro k _
    simp only [mass,Finset.sum_mul]
  unfold momentNestedBetweenGram momentNestedOuterGram
  change momentModeGram mass (fun k j => mu k j - momentWeightedMean mass mu j) a b =
    (∑ k, momentModeGram (w k) (fun _ j => mu k j) a b) -
    momentModeGram mass (fun _ j => momentWeightedMean mass mu j) a b
  rw [hp] at h
  linarith only [h]

/-- The three orthogonal modes share the input trace budget. Product
    indices flatten the within-leaf observations without changing their
    weights, including empty leaves represented by zero mass. -/
theorem momentNestedCenter_joint_energy_le {g s p : Nat}
    (w : Fin g → Fin s → Rat) (x : Fin g → Fin s → Fin p → Rat)
    (hw : ∀ k i, 0 ≤ w k i) (C : Rat) (hC : 0 ≤ C)
    (hx : (∑ k, momentModeTrace (w k) (x k)) ≤ C) :
    (∑ a, ∑ b, (momentNestedWithinGram w x a b)^2) +
    (∑ a, ∑ b, (momentNestedBetweenGram w x a b)^2) +
    (∑ a, ∑ b, (momentNestedOuterGram w x a b)^2) ≤ C^2 := by
  unfold momentNestedWithinGram momentNestedBetweenGram momentNestedOuterGram
  dsimp only
  let v (i : Fin (g*s)) := w (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  let z (i : Fin (g*s)) := momentNestedResidual w x (finProdFinEquiv.symm i)
  let mass (k : Fin g) := ∑ i, w k i
  let mu (k : Fin g) := momentWeightedMean (w k) (x k)
  let r (k : Fin g) (a : Fin p) := mu k a - momentWeightedMean mass mu a
  let m (_ : Fin g) (a : Fin p) := momentWeightedMean mass mu a
  have hv (i : Fin (g*s)) : 0 ≤ v i := hw _ _
  have hm (k : Fin g) : 0 ≤ mass k := Finset.sum_nonneg (fun i _ => hw k i)
  have ht : momentModeTrace v z =
      ∑ k, momentModeTrace (w k) (fun i a => x k i a - mu k a) := by
    unfold momentModeTrace
    calc
      _ = ∑ a, ∑ k : Fin g, ∑ i : Fin s,
          w k i * (x k i a - mu k a)^2 := by
        apply Finset.sum_congr rfl
        intro a _
        exact (Fintype.sum_equiv finProdFinEquiv.symm
          (fun i : Fin (g*s) => v i*(z i a)^2)
          (fun i : Fin g × Fin s => w i.1 i.2*(x i.1 i.2 a-mu i.1 a)^2)
          (fun i => rfl)).trans (Fintype.sum_prod_type _)
      _ = _ := Finset.sum_comm
  have hsplit := momentNestedCenter_trace_split w x hw
  have htr : momentModeTrace v z + momentModeTrace mass r +
      momentModeTrace mass m ≤ C := by
    rw [ht]
    exact hsplit.le.trans hx
  have hv' := momentModeTrace_nonneg v z hv
  have hr' := momentModeTrace_nonneg mass r hm
  have hm' := momentModeTrace_nonneg mass m hm
  have hsq := (sq_le_sq₀ (add_nonneg (add_nonneg hv' hr') hm') hC).mpr htr
  have h1 := momentModeGram_energy_le v z hv
  have h2 := momentModeGram_energy_le mass r hm
  have h3 := momentModeGram_energy_le mass m hm
  change _ + _ + _ ≤ C^2
  exact (add_le_add (add_le_add h1 h2) h3).trans (by
    nlinarith only [hsq,mul_nonneg hv' hr',mul_nonneg hv' hm',mul_nonneg hr' hm'])

/-- Orthogonal nested scatter modes are PSD, so replacing an entire
    outer unit incurs the sum of the two joint energies. The two units
    may have different public leaf and row capacities. -/
theorem momentNestedCenter_joint_replacement_le {g s h t p : Nat}
    (w : Fin g → Fin s → Rat) (x : Fin g → Fin s → Fin p → Rat)
    (v : Fin h → Fin t → Rat) (y : Fin h → Fin t → Fin p → Rat)
    (hw : ∀ k i, 0 ≤ w k i) (hv : ∀ k i, 0 ≤ v k i)
    (C : Rat) (hC : 0 ≤ C)
    (hx : (∑ k, momentModeTrace (w k) (x k)) ≤ C)
    (hy : (∑ k, momentModeTrace (v k) (y k)) ≤ C) :
    (∑ a, ∑ b, (momentNestedWithinGram w x a b - momentNestedWithinGram v y a b)^2) +
    (∑ a, ∑ b, (momentNestedBetweenGram w x a b - momentNestedBetweenGram v y a b)^2) +
    (∑ a, ∑ b, (momentNestedOuterGram w x a b - momentNestedOuterGram v y a b)^2) ≤ 2*C^2 := by
  have h1 := momentNestedCenter_joint_energy_le w x hw C hC hx
  have h2 := momentNestedCenter_joint_energy_le v y hv C hC hy
  have hi : 0 ≤ ∑ a, ∑ b, momentNestedWithinGram w x a b * momentNestedWithinGram v y a b := by
    unfold momentNestedWithinGram
    exact momentModeGram_inner_nonneg _ _ _ _ (fun _ => hw _ _) (fun _ => hv _ _)
  have hj : 0 ≤ ∑ a, ∑ b, momentNestedBetweenGram w x a b * momentNestedBetweenGram v y a b := by
    unfold momentNestedBetweenGram
    exact momentModeGram_inner_nonneg _ _ _ _
      (fun k => Finset.sum_nonneg (fun i _ => hw k i))
      (fun k => Finset.sum_nonneg (fun i _ => hv k i))
  have hk : 0 ≤ ∑ a, ∑ b, momentNestedOuterGram w x a b * momentNestedOuterGram v y a b := by
    unfold momentNestedOuterGram
    exact momentModeGram_inner_nonneg _ _ _ _
      (fun k => Finset.sum_nonneg (fun i _ => hw k i))
      (fun k => Finset.sum_nonneg (fun i _ => hv k i))
  simp only [sub_sq,mul_assoc,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [h1,h2,hi,hj,hk]

/-- The within and between Grams partition a single trace budget.
    Both remain PSD under replacement, even for unequal occupancies.
    No independent bound on the centered rows is needed. -/
theorem momentWeightedCenter_joint_energy_le {s p : Nat} (w : Fin s → Rat)
    (x : Fin s → Fin p → Rat) (hw : ∀ i, 0 ≤ w i) (C : Rat)
    (hC : 0 ≤ C) (hx : momentModeTrace w x ≤ C) :
    (∑ a, ∑ b,
      (momentModeGram w (fun i j => x i j - momentWeightedMean w x j) a b)^2) +
    (∑ a, ∑ b,
      (momentModeGram w (fun _ j => momentWeightedMean w x j) a b)^2) ≤ C^2 := by
  let z (i : Fin s) (j : Fin p) := x i j - momentWeightedMean w x j
  let mu (_ : Fin s) (j : Fin p) := momentWeightedMean w x j
  have hz := momentModeGram_energy_le w z hw
  have hm := momentModeGram_energy_le w mu hw
  have hnz := momentModeTrace_nonneg w z hw
  have hnm := momentModeTrace_nonneg w mu hw
  have ht : momentModeTrace w z + momentModeTrace w mu = momentModeTrace w x :=
    momentWeightedCenter_trace_split w x hw
  have hsum : (momentModeTrace w z + momentModeTrace w mu)^2 ≤ C^2 :=
    (sq_le_sq₀ (add_nonneg hnz hnm) hC).mpr (ht.le.trans hx)
  change _ + _ ≤ C^2
  exact (add_le_add hz hm).trans (by nlinarith only [hsum,mul_nonneg hnz hnm])

theorem momentWeightedCenter_joint_replacement_le {s t p : Nat}
    (w : Fin s → Rat) (v : Fin t → Rat)
    (x : Fin s → Fin p → Rat) (y : Fin t → Fin p → Rat)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (C : Rat)
    (hC : 0 ≤ C) (hx : momentModeTrace w x ≤ C)
    (hy : momentModeTrace v y ≤ C) :
    (∑ a, ∑ b,
      (momentModeGram w (fun i j => x i j - momentWeightedMean w x j) a b -
        momentModeGram v (fun i j => y i j - momentWeightedMean v y j) a b)^2) +
    (∑ a, ∑ b,
      (momentModeGram w (fun _ j => momentWeightedMean w x j) a b -
        momentModeGram v (fun _ j => momentWeightedMean v y j) a b)^2) ≤ 2*C^2 := by
  have h1 := momentWeightedCenter_joint_energy_le w x hw C hC hx
  have h2 := momentWeightedCenter_joint_energy_le v y hv C hC hy
  have hi := momentModeGram_inner_nonneg w v
    (fun i j => x i j - momentWeightedMean w x j)
    (fun i j => y i j - momentWeightedMean v y j) hw hv
  have hj := momentModeGram_inner_nonneg w v
    (fun _ j => momentWeightedMean w x j)
    (fun _ j => momentWeightedMean v y j) hw hv
  simp only [sub_sq,mul_assoc,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  linarith only [h1,h2,hi,hj]

/-- A rational factorization of a coefficient matrix supplies the
    transformed vectors only to the ideal proof. Native evaluation can
    still use the expanded bilinear polynomial. -/
def momentModeVector {s n p : Nat} (u : Fin s → Fin n → Rat)
    (x : Fin n → Fin p → Rat) (i : Fin s) (a : Fin p) : Rat :=
  ∑ j, u i j * x j a

theorem momentModeCross_factorized_eq {s n p : Nat} (w : Fin s → Rat)
    (u v : Fin s → Fin n → Rat) (x : Fin n → Fin p → Rat) (a b : Fin p) :
    momentModeCross w (momentModeVector u x) (momentModeVector v x) a b =
      ∑ i, ∑ j, (∑ k, w k * u k i * v k j) * x i a * x j b := by
  let f (k : Fin s) (i j : Fin n) : Rat :=
    w k * u k i * v k j * x i a * x j b
  calc
    _ = ∑ k, ∑ i, ∑ j, f k i j := by
      unfold momentModeCross momentModeVector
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

theorem momentModeGram_factorized_eq {s n p : Nat} (w : Fin s → Rat)
    (u : Fin s → Fin n → Rat) (x : Fin n → Fin p → Rat) (a b : Fin p) :
    momentModeGram w (momentModeVector u x) a b =
      ∑ i, ∑ j, (∑ k, w k * u k i * u k j) * x i a * x j b :=
  momentModeCross_factorized_eq w u u x a b

/-- Combine the mode coefficient matrices before bounding the trace.
    Cancellation between modes is retained in this public calculation. -/
theorem momentModeTrace_matrix {m s n p : Nat} (w : Fin m → Fin s → Rat)
    (u : Fin m → Fin s → Fin n → Rat) (x : Fin n → Fin p → Rat) :
    (∑ k, momentModeTrace (w k) (momentModeVector (u k) x)) =
      ∑ i, ∑ j, ∑ a, (∑ k, ∑ l, w k l * u k l i * u k l j) * x i a * x j a := by
  have ht (k : Fin m) : momentModeTrace (w k) (momentModeVector (u k) x) =
      ∑ a, momentModeGram (w k) (momentModeVector (u k) x) a a := by
    simp only [momentModeTrace,momentModeGram,momentModeCross,pow_two,mul_assoc]
  simp_rw [ht,momentModeGram_factorized_eq]
  let f (k : Fin m) (a : Fin p) (i j : Fin n) : Rat :=
    (∑ l, w k l * u k l i * u k l j) * x i a * x j a
  change (∑ k, ∑ a, ∑ i, ∑ j, f k a i j) = _
  calc
    _ = ∑ a, ∑ k, ∑ i, ∑ j, f k a i j := Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ k, ∑ j, f k a i j := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ a, ∑ i, ∑ j, ∑ k, f k a i j := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ a, ∑ j, ∑ k, f k a i j := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ a, ∑ k, f k a i j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro a _
      simp only [f,Finset.sum_mul]

/-- A rational entrywise matrix bound requires no eigensolver or
    completion to an orthogonal partition. B bounds each slot energy. -/
def momentMatrixTraceBound {n : Nat} (A : Fin n → Fin n → Rat) (B : Fin n → Rat) : Rat :=
  ∑ i, ∑ j, |A i j| * ((B i + B j)/2)

theorem momentMatrixTrace_le {n p : Nat} (A : Fin n → Fin n → Rat)
    (x : Fin n → Fin p → Rat) (B : Fin n → Rat)
    (hB : ∀ i, (∑ a, (x i a)^2) ≤ B i) :
    (∑ i, ∑ j, ∑ a, A i j * x i a * x j a) ≤ momentMatrixTraceBound A B := by
  unfold momentMatrixTraceBound
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  calc
    _ ≤ ∑ a, |A i j| * (((x i a)^2+(x j a)^2)/2) := by
      apply Finset.sum_le_sum
      intro a _
      have h : |x i a| * |x j a| ≤ ((x i a)^2+(x j a)^2)/2 := by
        nlinarith only [sq_nonneg (|x i a|-|x j a|),sq_abs (x i a),sq_abs (x j a)]
      calc
        _ ≤ |A i j * x i a * x j a| := le_abs_self _
        _ = |A i j| * (|x i a| * |x j a|) := by rw [abs_mul,abs_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = |A i j| * (((∑ a, (x i a)^2)+(∑ a, (x j a)^2))/2) := by
      rw [← Finset.mul_sum,← Finset.sum_div,Finset.sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (add_le_add (hB i) (hB j)) (by decide)) (abs_nonneg _)


/-- Prune only coefficients that decode to exact zero. Nonfinite
    coefficients are retained for the existing numerical checks. -/
private theorem momentNonzeroTerms_sum {A I : Type} (ts : List A)
    (term : A → MomentTerm I) (x : I → Rat) :
    ((ts.filter (fun t => decodeFloat (term t).scale != some 0)).map
      (fun t => (term t).exact x)).sum = (ts.map (fun t => (term t).exact x)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : decodeFloat (term t).scale = some 0
    · have hz : (term t).exact x = 0 := by
        rw [MomentTerm.exact,momentFold_product,h]
        simp
      simp [h,hz,ih]
    · simp [h,ih]

private theorem momentFlatMap_sum {A B : Type} (xs : List A) (f : A → List B)
    (g : B → Rat) :
    ((xs.flatMap f).map g).sum = (xs.map (fun x => ((f x).map g).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

private theorem momentFlatFin_sum {B : Type} {n : Nat} (f : Fin n → List B) (g : B → Rat) :
    (((List.ofFn f).flatMap id).map g).sum = ∑ i, ((f i).map g).sum := by
  simpa only [List.map_ofFn,List.sum_ofFn,Function.comp_def,id_eq] using
    momentFlatMap_sum (List.ofFn f) id g

private theorem momentFieldEnergy_width (d : MomentFieldDomain) (i : Fin d.fields.size)
    (p : Nat) (hp : (d.fields[i.val]'i.isLt).width = p)
    (xs : Array FloatArray) (hx : Domain.member d xs) :
    (∑ a : Fin p, (momentRowRat (momentField xs i.val) a.val)^2) ≤
      (d.fields[i.val]'i.isLt).radius^2 := by
  subst p
  have h := (hx.2 i).2.2.2.1
  rw [List.sum_ofFn] at h
  exact h

/-- Share sparse polynomial lowering between factored geometries.
    The public support is materialized once, before enumerating features. -/
def momentScatterPolynomials {I : Type} {m n p : Nat}
    (idx : Fin n → Fin p → I) (scales : Fin m → Fin n → Fin n → Float) :
    Fin m → Fin p → Fin p → MomentCoordinate I :=
  let pairs := (List.ofFn (fun i : Fin n =>
    List.ofFn (fun j : Fin n => (i,j)))).flatMap id
  let support := Array.ofFn (fun k : Fin m =>
    pairs.filter (fun ij => decodeFloat (scales k ij.1 ij.2) != some 0))
  fun k a b => MomentCoordinate.sum ((support[k.val]'(by simp [support])).map
    (fun ij => ⟨scales k ij.1 ij.2,[idx ij.1 a,idx ij.2 b]⟩))

theorem momentScatterPolynomials_exact {I : Type} {m s n p : Nat}
    (idx : Fin n → Fin p → I) (scales : Fin m → Fin n → Fin n → Float)
    (w : Fin m → Fin s → Rat) (u v : Fin m → Fin s → Fin n → Rat)
    (hs : ∀ k i j, decodeFloat (scales k i j) =
      some (∑ l, w k l * u k l i * v k l j))
    (x : I → Rat) (k : Fin m) (a b : Fin p) :
    (momentScatterPolynomials idx scales k a b).exact x =
      momentModeCross (w k) (momentModeVector (u k) (fun i j => x (idx i j)))
        (momentModeVector (v k) (fun i j => x (idx i j))) a b := by
  let pairs := (List.ofFn (fun i : Fin n =>
    List.ofFn (fun j : Fin n => (i,j)))).flatMap id
  let term (ij : Fin n × Fin n) : MomentTerm I :=
    ⟨scales k ij.1 ij.2,[idx ij.1 a,idx ij.2 b]⟩
  unfold momentScatterPolynomials
  rw [MomentCoordinate.sum_exact,List.map_map]
  simp only [Array.getElem_ofFn,Function.comp_def]
  change ((pairs.filter (fun ij => decodeFloat (term ij).scale != some 0)).map
    (fun ij => (term ij).exact x)).sum = _
  rw [momentNonzeroTerms_sum]
  unfold pairs
  rw [momentFlatFin_sum]
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def,term,MomentTerm.exact,
    List.foldl_cons,List.foldl_nil,hs,Option.getD_some]
  exact (momentModeCross_factorized_eq (w k) (u k) (v k)
    (fun i j => x (idx i j)) a b).symm

def momentScatterTerms {I : Type} {m p : Nat}
    (polynomial : Fin m → Fin p → Fin p → MomentCoordinate I)
    (selected : Fin m → Bool) : List (MomentCoordinate I) :=
  (List.ofFn (fun k : Fin m => if selected k then
    (List.ofFn (fun a : Fin p => List.ofFn (polynomial k a))).flatMap id
    else [])).flatMap id

theorem momentScatterTerms_sum_le {I : Type} {m p : Nat}
    (polynomial : Fin m → Fin p → Fin p → MomentCoordinate I)
    (selected : Fin m → Bool) (g : MomentCoordinate I → Rat)
    (hg : ∀ t, 0 ≤ g t) :
    ((momentScatterTerms polynomial selected).map g).sum ≤
      ∑ k, ∑ a, ∑ b, g (polynomial k a b) := by
  unfold momentScatterTerms
  rw [momentFlatFin_sum]
  apply Finset.sum_le_sum
  intro k _
  split
  next _ =>
    simp only [momentFlatFin_sum,List.map_ofFn,List.sum_ofFn,Function.comp_def,le_refl]
  next _ =>
    simp only [List.map_nil,List.sum_nil]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hg _))

/-- Compile one joint bilinear workload from public rational factors.
    Equal left and right factors retain the PSD replacement certificate.
    Exact coefficient equality, nonnegative weights and an absolute
    row-sum bound on the mean trace matrix are checked before construction.
    Unselected modes may complete the energy certificate but are not evaluated. -/
def certifyScatterModes? (d : MomentFieldDomain) {m s n p : Nat}
    (fields : Fin n → Fin d.fields.size)
    (hp : ∀ i, (d.fields[(fields i).val]'(fields i).isLt).width = p)
    (scales : Fin m → Fin n → Fin n → Float)
    (w : Fin m → Fin s → Rat) (u : Fin m → Fin s → Fin n → Rat)
    (c : Rat) (selected : Fin m → Bool := fun _ => true)
    (v : Fin m → Fin s → Fin n → Rat := u) : Option (CertifiedMomentBlock d) :=
  if hw : ∀ k i, 0 ≤ w k i then
    if 0 ≤ c then
      let A (ws : Fin m → Fin s → Rat) (f : Fin m → Fin s → Fin n → Rat) (i j : Fin n) :=
        ∑ k, ∑ l, ws k l * f k l i * f k l j
      let H (ws : Fin m → Fin s → Rat) (i j : Fin n) := (A ws u i j + A ws v i j)/2
      if ∀ i, (∑ j, |H w i j|) ≤ c then
        if hs : ∀ k i j, decodeFloat (scales k i j) =
            some (∑ l, w k l * u k l i * v k l j) then
          let idx (i : Fin n) (a : Fin p) : MomentFieldIndex d :=
            ⟨fields i,⟨a.val,by rw [hp i]; exact a.isLt⟩⟩
          let polynomial := momentScatterPolynomials idx scales
          let terms := momentScatterTerms polynomial selected
          let xval (xs : Array FloatArray) (i : MomentFieldIndex d) :=
            (decodeFloat (momentFieldCoordinate d xs i)).getD 0
          let row (xs : Array FloatArray) (i : Fin n) (a : Fin p) := xval xs (idx i a)
          let z (f : Fin m → Fin s → Fin n → Rat) (xs : Array FloatArray) (k : Fin m) :=
            momentModeVector (f k) (row xs)
          let B (i : Fin n) := (d.fields[(fields i).val]'(fields i).isLt).radius^2
          let budget (ws : Fin m → Fin s → Rat) := momentMatrixTraceBound (H ws) B
          let C := budget w
          have hbudget (ws : Fin m → Fin s → Rat) : 0 ≤ budget ws := by
            unfold budget momentMatrixTraceBound
            exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
              mul_nonneg (abs_nonneg _) (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by decide))))
          have hboth (ws : Fin m → Fin s → Rat) (xs : Array FloatArray) (hx : Domain.member d xs) :
              (∑ k, (momentModeTrace (ws k) (z u xs k) +
                momentModeTrace (ws k) (z v xs k))/2) ≤ budget ws := by
            rw [← Finset.sum_div,Finset.sum_add_distrib]
            change ((∑ k, momentModeTrace (ws k) (momentModeVector (u k) (row xs))) +
              (∑ k, momentModeTrace (ws k) (momentModeVector (v k) (row xs))))/2 ≤ budget ws
            rw [momentModeTrace_matrix,momentModeTrace_matrix]
            have he : (∑ i, ∑ j, ∑ a, H ws i j * row xs i a * row xs j a) =
                ((∑ i, ∑ j, ∑ a, A ws u i j * row xs i a * row xs j a) +
                  (∑ i, ∑ j, ∑ a, A ws v i j * row xs i a * row xs j a))/2 := by
              calc
                _ = ∑ i, ∑ j, ∑ a, (A ws u i j * row xs i a * row xs j a +
                    A ws v i j * row xs i a * row xs j a)/2 := by
                  apply Finset.sum_congr rfl
                  intro i _
                  apply Finset.sum_congr rfl
                  intro j _
                  apply Finset.sum_congr rfl
                  intro a _
                  unfold H
                  ring
                _ = _ := by simp only [← Finset.sum_div,Finset.sum_add_distrib]
            rw [← he]
            exact momentMatrixTrace_le (H ws) (row xs) B (fun i =>
              momentFieldEnergy_width d (fields i) p (hp i) xs hx)
          have hC : 0 ≤ C := hbudget w
          let good (k : Fin m) : Prop := ∀ i j, v k i j = u k i j
          letI : DecidablePred good := fun k =>
            inferInstanceAs (Decidable (∀ i j, v k i j = u k i j))
          let bad (k : Fin m) (i : Fin s) := if good k then 0 else w k i
          let N := min C (budget bad)
          have hN : 0 ≤ N := le_min hC (hbudget bad)
          have hbad (xs : Array FloatArray) (hx : Domain.member d xs) :
              (∑ k, if good k then 0 else momentCrossTrace (w k) (z u xs k) (z v xs k)) ≤ N := by
            apply le_min
            · apply (Finset.sum_le_sum (fun k _ => ?_)).trans (hboth w xs hx)
              by_cases h : good k
              · simp only [h,ite_true]
                exact div_nonneg (add_nonneg
                  (momentModeTrace_nonneg (w k) (z u xs k) (hw k))
                  (momentModeTrace_nonneg (w k) (z v xs k) (hw k))) (by decide)
              · simp only [h,ite_false,momentCrossTrace,le_refl]
            · have he : (∑ k, if good k then 0 else momentCrossTrace (w k) (z u xs k) (z v xs k)) =
                  ∑ k, (momentModeTrace (bad k) (z u xs k) + momentModeTrace (bad k) (z v xs k))/2 := by
                apply Finset.sum_congr rfl
                intro k _
                by_cases h : good k
                · simp [bad,h,momentModeTrace]
                · simp [bad,h,momentCrossTrace]
              rw [he]
              exact hboth bad xs hx
          -- The total trace budget and per-mode caps are incomparable.
          -- Use the better bound on squared energy, without splitting the workload.
          let one (k j : Fin m) (i : Fin s) := if j = k then w j i else 0
          let cap (k : Fin m) := budget (one k)
          let C2 := min (C^2) (∑ k, (cap k)^2)
          let N2 := min (N^2) (∑ k, (if good k then 0 else cap k)^2)
          let trace (xs : Array FloatArray) (k : Fin m) :=
            momentCrossTrace (w k) (z u xs k) (z v xs k)
          have htrace_nonneg (xs : Array FloatArray) (k : Fin m) : 0 ≤ trace xs k :=
            div_nonneg (add_nonneg (momentModeTrace_nonneg (w k) (z u xs k) (hw k))
              (momentModeTrace_nonneg (w k) (z v xs k) (hw k))) (by decide)
          have hcap (xs : Array FloatArray) (hx : Domain.member d xs) (k : Fin m) :
              trace xs k ≤ cap k := by
            have h := hboth (one k) xs hx
            have he : (∑ j, (momentModeTrace (one k j) (z u xs j) +
                momentModeTrace (one k j) (z v xs j))/2) = trace xs k := by
              rw [Finset.sum_eq_single k]
              · simp [one,trace,momentCrossTrace]
              · intro j _ hj
                simp [one,hj,momentModeTrace]
              · simp
            rw [he] at h
            exact h
          have hsquares (t : Fin m → Rat) (R : Rat) (ht : ∀ k, 0 ≤ t k)
              (hR : 0 ≤ R) (hs : (∑ k, t k) ≤ R) : (∑ k, (t k)^2) ≤ R^2 :=
            (Finset.sum_sq_le_sq_sum_of_nonneg (fun k _ => ht k)).trans
              ((sq_le_sq₀ (Finset.sum_nonneg (fun k _ => ht k)) hR).mpr hs)
          have hC2 (xs : Array FloatArray) (hx : Domain.member d xs) :
              (∑ k, (trace xs k)^2) ≤ C2 := by
            apply le_min
            · exact hsquares (trace xs) C (htrace_nonneg xs) hC (hboth w xs hx)
            · exact Finset.sum_le_sum (fun k _ =>
                (sq_le_sq₀ (htrace_nonneg xs k) (hbudget (one k))).mpr (hcap xs hx k))
          have hN2 (xs : Array FloatArray) (hx : Domain.member d xs) :
              (∑ k, (if good k then 0 else trace xs k)^2) ≤ N2 := by
            apply le_min
            · apply hsquares _ N _ hN (hbad xs hx)
              intro k
              split
              · exact le_rfl
              · exact htrace_nonneg xs k
            · apply Finset.sum_le_sum
              intro k _
              by_cases h : good k
              · simp [h]
              · simp only [h,ite_false]
                exact (sq_le_sq₀ (htrace_nonneg xs k) (hbudget (one k))).mpr (hcap xs hx k)
          have hexact (xs : Array FloatArray) (k : Fin m) (a b : Fin p) :
              (polynomial k a b).exact (xval xs) =
                momentModeCross (w k) (z u xs k) (z v xs k) a b :=
            momentScatterPolynomials_exact idx scales w u v hs (xval xs) k a b
          have hsum (g : MomentCoordinate (MomentFieldIndex d) → Rat) (hg : ∀ t, 0 ≤ g t) :
              (terms.map g).sum ≤ ∑ k, ∑ a, ∑ b, g (polynomial k a b) :=
            momentScatterTerms_sum_le polynomial selected g hg
          have henergy (xs : Array FloatArray) (hx : Domain.member d xs) :
              (terms.map (fun t => (t.exact (xval xs))^2)).sum ≤ C2 := by
            apply (hsum _ (fun _ => sq_nonneg _)).trans
            simp only [hexact]
            apply le_trans _ (hC2 xs hx)
            apply Finset.sum_le_sum
            intro k _
            apply (momentModeCross_energy_le (w k) (z u xs k) (z v xs k) (hw k)).trans
            unfold trace momentCrossTrace
            nlinarith only [sq_nonneg (momentModeTrace (w k) (z u xs k) -
              momentModeTrace (w k) (z v xs k))]
          some ⟨terms,C2,2*C2+2*N2,henergy,
            (fun xs ys hx hy => by
              apply (hsum _ (fun _ => sq_nonneg _)).trans
              change (∑ k, ∑ a, ∑ b, ((polynomial k a b).exact (xval xs) -
                (polynomial k a b).exact (xval ys))^2) ≤ 2*C2+2*N2
              simp only [hexact]
              apply momentMixedReplacement_le w (z u xs) (z v xs) (z u ys) (z v ys) hw good
                _ C2 N2 (hC2 xs hx) (hC2 ys hy) (hN2 xs hx) (hN2 ys hy)
              intro k hg
              have he : v k = u k := funext fun i => funext fun j => hg i j
              exact ⟨by unfold z; rw [he],by unfold z; rw [he]⟩),MomentProgram.scalar _⟩
        else none
      else none
    else none
  else none

/-- Selected entries of one symmetric matrix in global upper-triangle order.
    Scaling after polynomial evaluation avoids requiring scaled coefficients
    to be exactly representable as binary64. -/
def momentCompactScatterTerms {I : Type} {p : Nat}
    (polynomial : Fin p → Fin p → MomentCoordinate I)
    (selected : Fin p → Fin p → Bool) (off : Float) : List (MomentCoordinate I) :=
  (triangularTerms
    (fun i => if selected i i then [polynomial i i] else [])
    (fun i j => if selected i j then [.scale (polynomial i j) off] else [])
    (List.ofFn (fun i : Fin p => i))).flatMap id

theorem momentCompactScatterTerms_bound {I : Type} {p : Nat}
    (polynomial : Fin p → Fin p → MomentCoordinate I)
    (selected : Fin p → Fin p → Bool) (off : Float)
    (contrast : MomentCoordinate I → Rat) (s : Rat)
    (hs : s^2 ≤ 2)
    (hscale : ∀ t, contrast (.scale t off) = contrast t*s)
    (f : Fin p → Fin p → Rat) (hn : ∀ i j, 0 ≤ f i j)
    (hsym : ∀ i j, f i j = f j i)
    (hselected : ∀ i j, selected i j = true → (contrast (polynomial i j))^2 ≤ f i j) :
    ((momentCompactScatterTerms polynomial selected off).map
      (fun t => (contrast t)^2)).sum ≤ ∑ i, ∑ j, f i j := by
  unfold momentCompactScatterTerms
  rw [momentFlatMap_sum]
  let energy (ts : List (MomentCoordinate I)) := (ts.map (fun t => (contrast t)^2)).sum
  have h := triangularEnergy_le
    (fun i => if selected i i then [polynomial i i] else [])
    (fun i j => if selected i j then [.scale (polynomial i j) off] else [])
    energy f
    (List.ofFn (fun i : Fin p => i)) hsym
    (fun i => by
      unfold energy
      split
      next h =>
        simpa using hselected i i h
      next _ =>
        simpa using hn i i)
    (fun i j => by
      unfold energy
      split
      next h =>
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,hscale,mul_pow]
        have h' := mul_le_mul_of_nonneg_left hs (sq_nonneg (contrast (polynomial i j)))
        linarith only [h',hselected i j h]
      next _ =>
        simp only [List.map_nil,List.sum_nil]
        linarith only [hn i j])
  simpa only [energy,id_eq,List.map_ofFn,List.sum_ofFn,Function.comp_def] using h

/-- Compile blocks of one shared-channel Gram. The ordered channel
    pairs are enumerated once, so selection cannot duplicate a block.
    Cross-channel entries retain the PSD sensitivity certificate. -/
def certifyChannelGram? (d : MomentFieldDomain) {m s n p : Nat}
    (fields : Fin n → Fin d.fields.size)
    (hp : ∀ i, (d.fields[(fields i).val]'(fields i).isLt).width = p)
    (scales : Fin (m*m) → Fin n → Fin n → Float)
    (w : Fin s → Rat) (u : Fin m → Fin s → Fin n → Rat)
    (c : Rat) (selected : Fin (m*m) → Bool := fun _ => true)
    (compact : Bool := false) (off : Float := 1)
    (side : Fin m → Bool := fun _ => false) :
    Option (CertifiedMomentBlock d) :=
  let pair (k : Fin (m*m)) : Fin m × Fin m := finProdFinEquiv.symm k
  let left (k : Fin (m*m)) := u (pair k).1
  let right (k : Fin (m*m)) := u (pair k).2
  let weights (_ : Fin (m*m)) := w
  let A (i j : Fin n) := ∑ k, ∑ l, w l * u k l i * u k l j
  if hw : ∀ i, 0 ≤ w i then
    if 0 ≤ c ∧ (∀ i, (∑ j, |A i j|) ≤ c) then
      if hs : (∀ k i j, decodeFloat (scales k i j) =
          some (∑ l, w l * left k l i * right k l j)) ∧
          decodeFloat off = some ((decodeFloat off).getD 0) ∧
          ((decodeFloat off).getD 0)^2 ≤ 2 then
        let idx (i : Fin n) (a : Fin p) : MomentFieldIndex d :=
          ⟨fields i,⟨a.val,by rw [hp i]; exact a.isLt⟩⟩
        let polynomial := momentScatterPolynomials idx scales
        let feature (i : Fin (m*p)) : Fin m × Fin p := finProdFinEquiv.symm i
        let block (i j : Fin (m*p)) : Fin (m*m) :=
          finProdFinEquiv ((feature i).1,(feature j).1)
        let full (i j : Fin (m*p)) := polynomial (block i j) (feature i).2 (feature j).2
        let terms := if compact then momentCompactScatterTerms full
          (fun i j => selected (block i j)) off else momentScatterTerms polynomial selected
        let xval (xs : Array FloatArray) (i : MomentFieldIndex d) :=
          (decodeFloat (momentFieldCoordinate d xs i)).getD 0
        let row (xs : Array FloatArray) (i : Fin n) (a : Fin p) := xval xs (idx i a)
        let z (xs : Array FloatArray) (k : Fin m) := momentModeVector (u k) (row xs)
        let B (i : Fin n) := (d.fields[(fields i).val]'(fields i).isLt).radius^2
        let C := momentMatrixTraceBound A B
        have hC : 0 ≤ C := by
          unfold C momentMatrixTraceBound
          exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
            mul_nonneg (abs_nonneg _) (div_nonneg
              (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by decide))))
        have htrace (xs : Array FloatArray) (hx : Domain.member d xs) :
            (∑ k, momentModeTrace w (z xs k)) ≤ C := by
          change (∑ k, momentModeTrace ((fun _ : Fin m => w) k)
            (momentModeVector (u k) (row xs))) ≤ C
          rw [momentModeTrace_matrix]
          exact momentMatrixTrace_le A (row xs) B (fun i =>
            momentFieldEnergy_width d (fields i) p (hp i) xs hx)
        have hexact (xs : Array FloatArray) (k : Fin (m*m)) (a b : Fin p) :
            (polynomial k a b).exact (xval xs) =
              momentModeCross w (z xs (pair k).1) (z xs (pair k).2) a b :=
          momentScatterPolynomials_exact idx scales weights left right hs.1 (xval xs) k a b
        have hsum (g : Fin m → Fin m → Rat) :
            (∑ k : Fin (m*m), g (pair k).1 (pair k).2) = ∑ i, ∑ j, g i j := by
          calc
            _ = ∑ ij : Fin m × Fin m, g ij.1 ij.2 :=
              finProdFinEquiv.symm.sum_comp (fun ij : Fin m × Fin m => g ij.1 ij.2)
            _ = _ := Fintype.sum_prod_type (fun ij : Fin m × Fin m => g ij.1 ij.2)
        have hsym (xs : Array FloatArray) (i j : Fin (m*p)) :
            (full i j).exact (xval xs) = (full j i).exact (xval xs) := by
          simp only [full,hexact,pair,block,Equiv.symm_apply_apply]
          unfold momentModeCross
          apply Finset.sum_congr rfl
          intro k _
          ring
        have hcontract (contrast : MomentCoordinate (MomentFieldIndex d) → Rat)
            (hscale : ∀ t, contrast (.scale t off) = contrast t*(decodeFloat off).getD 0)
            (hsy : ∀ i j, contrast (full i j) = contrast (full j i)) :
            (terms.map (fun t => (contrast t)^2)).sum ≤
              ∑ k, ∑ a, ∑ b, (contrast (polynomial k a b))^2 := by
          by_cases hc : compact = true
          · simp only [terms,hc,ite_true]
            apply (momentCompactScatterTerms_bound full _ off contrast _ hs.2.2 hscale
              (fun i j => (contrast (full i j))^2) (fun _ _ => sq_nonneg _)
              (fun i j => by rw [hsy i j]) (fun _ _ _ => le_rfl)).trans
            change (∑ i : Fin (m*p), ∑ j : Fin (m*p),
              (contrast (polynomial (finProdFinEquiv ((feature i).1,(feature j).1))
                (feature i).2 (feature j).2))^2) ≤ _
            unfold feature
            rw [momentChannelGram_sum (fun k l a b => (contrast (polynomial (finProdFinEquiv (k,l)) a b))^2)]
            rw [← hsum (fun k l => ∑ a, ∑ b, (contrast (polynomial (finProdFinEquiv (k,l)) a b))^2)]
            apply Finset.sum_le_sum
            intro k _
            have hk : finProdFinEquiv (pair k) = k := (finProdFinEquiv : Fin m × Fin m ≃ Fin (m*m)).apply_symm_apply k
            have hp' : ((pair k).1, (pair k).2) = pair k := Prod.eta _
            rw [hp',hk]
          · simp only [terms,hc]
            exact momentScatterTerms_sum_le polynomial selected _ (fun _ => sq_nonneg _)
        let cut : Prop := compact = true ∧
          ∀ k, selected k = true → side (pair k).1 ≠ side (pair k).2
        letI : Decidable cut := inferInstanceAs (Decidable (compact = true ∧
          ∀ k, selected k = true → side (pair k).1 ≠ side (pair k).2))
        let C2 := if cut then C^2/2 else C^2
        have henergy (xs : Array FloatArray) (hx : Domain.member d xs) :
            (terms.map (fun t => (t.exact (xval xs))^2)).sum ≤ C2 := by
          by_cases hc : cut
          · simp only [C2,hc,ite_true,terms,hc.1]
            let f (i j : Fin (m*p)) := if side (feature i).1 = side (feature j).1 then 0
              else ((full i j).exact (xval xs))^2
            have hn (i j : Fin (m*p)) : 0 ≤ f i j := by
              unfold f
              split <;> positivity
            have hf (i j : Fin (m*p)) : f i j = f j i := by
              unfold f
              by_cases h : side (feature i).1 = side (feature j).1
              · rw [ite_eq_left h,ite_eq_left h.symm]
              · rw [ite_eq_right h,ite_eq_right (Ne.symm h),hsym xs i j]
            have hsel (i j : Fin (m*p)) (hj : selected (block i j) = true) :
                ((full i j).exact (xval xs))^2 ≤ f i j := by
              have h := hc.2 (block i j) hj
              simp only [pair,block,Equiv.symm_apply_apply] at h
              simp only [f,h,ite_false,le_refl]
            apply (momentCompactScatterTerms_bound full _ off (fun t => t.exact (xval xs))
              _ hs.2.2 (fun _ => rfl) f hn hf hsel).trans
            simp only [f,full,hexact,pair,block,Equiv.symm_apply_apply]
            unfold feature
            rw [momentChannelGram_sum (fun k l a b => if side k = side l then 0 else
              (momentModeCross w (z xs k) (z xs l) a b)^2)]
            exact momentChannelGram_cut_energy_le w (z xs) side hw C hC (htrace xs hx)
          · simp only [C2,hc,ite_false]
            apply (hcontract (fun t => t.exact (xval xs)) (fun _ => rfl) (hsym xs)).trans
            simp only [hexact]
            rw [hsum (fun k l => ∑ a, ∑ b,
              (momentModeCross w (z xs k) (z xs l) a b)^2)]
            exact momentChannelGram_energy_le w (z xs) hw C hC (htrace xs hx)
        some ⟨terms,C2,2*C^2,henergy,
          (fun xs ys hx hy => by
            apply (hcontract (fun t => t.exact (xval xs)-t.exact (xval ys))
              (fun t => by simp only [MomentCoordinate.exact]; ring)
              (fun i j => by rw [hsym xs i j,hsym ys i j])).trans
            simp only [hexact]
            rw [hsum (fun k l => ∑ a, ∑ b,
              (momentModeCross w (z xs k) (z xs l) a b -
                momentModeCross w (z ys k) (z ys l) a b)^2)]
            exact momentChannelGram_replacement_le w w (z xs) (z ys) hw hw C hC
              (htrace xs hx) (htrace ys hy)),MomentProgram.scalar _⟩
      else none
    else none
  else none

end OpenDP
