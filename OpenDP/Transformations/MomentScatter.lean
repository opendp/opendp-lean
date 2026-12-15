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
theorem momentModeGram_inner_nonneg {s t p : Nat} (w : Fin s → Rat) (v : Fin t → Rat)
    (x : Fin s → Fin p → Rat) (y : Fin t → Fin p → Rat)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j) :
    0 ≤ ∑ a, ∑ b, momentModeGram w x a b * momentModeGram v y a b := by
  let f (a b : Fin p) (i : Fin s) (j : Fin t) : Rat :=
    (w i * v j) * (x i a * y j a) * (x i b * y j b)
  have h (a b : Fin p) : momentModeGram w x a b * momentModeGram v y a b =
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

/-- Centering occupied rows before zero extension partitions the weighted
    energy into the residual and mean components. With binary occupancy
    weights, missing and duplicate slots contribute neither component.
    The identity also handles zero mass. -/
theorem momentWeightedCenter_trace_split {s p : Nat} (w : Fin s → Rat)
    (x : Fin s → Fin p → Rat) (hw : ∀ i, 0 ≤ w i) :
    momentModeTrace w (fun i a => x i a - momentWeightedMean w x a) +
      momentModeTrace w (fun _ a => momentWeightedMean w x a) =
      momentModeTrace w x := by
  unfold momentModeTrace
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  let mu := momentWeightedMean w x a
  have hm : (∑ i, w i) * mu = ∑ i, w i * x i a :=
    momentWeightedMean_mass_mul w x hw a
  change (∑ i, w i * (x i a - mu)^2) + (∑ i, w i * mu^2) =
    ∑ i, w i * (x i a)^2
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ i, (w i * (x i a)^2 - 2 * (w i * x i a) * mu + 2 * w i * mu^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,
        ← Finset.sum_mul,← Finset.mul_sum]
      rw [← hm]
      ring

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

/-- Combine the mode coefficient matrices before bounding the trace.
    Cancellation between modes is retained in this public calculation. -/
theorem momentModeTrace_matrix {m s n p : Nat} (w : Fin m → Fin s → Rat)
    (u : Fin m → Fin s → Fin n → Rat) (x : Fin n → Fin p → Rat) :
    (∑ k, momentModeTrace (w k) (momentModeVector (u k) x)) =
      ∑ i, ∑ j, ∑ a, (∑ k, ∑ l, w k l * u k l i * u k l j) * x i a * x j a := by
  have ht (k : Fin m) : momentModeTrace (w k) (momentModeVector (u k) x) =
      ∑ a, momentModeGram (w k) (momentModeVector (u k) x) a a := by
    simp only [momentModeTrace,momentModeGram,pow_two,mul_assoc]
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

/-- Compile one joint scatter workload from public rational factors.
    Exact coefficient equality, nonnegative weights and an absolute
    row-sum bound on the combined matrix are checked before construction.
    Unselected modes may complete the energy certificate but are not evaluated. -/
def certifyScatterModes? (d : MomentFieldDomain) {m s n p : Nat}
    (fields : Fin n → Fin d.fields.size)
    (hp : ∀ i, (d.fields[(fields i).val]'(fields i).isLt).width = p)
    (scales : Fin m → Fin n → Fin n → Float)
    (w : Fin m → Fin s → Rat) (u : Fin m → Fin s → Fin n → Rat)
    (c : Rat) (selected : Fin m → Bool := fun _ => true) : Option (CertifiedMomentBlock d) :=
  if hw : ∀ k i, 0 ≤ w k i then
    if 0 ≤ c then
      let A (i j : Fin n) := ∑ k, ∑ l, w k l * u k l i * u k l j
      if ∀ i, (∑ j, |A i j|) ≤ c then
        if hs : ∀ k i j, decodeFloat (scales k i j) =
            some (∑ l, w k l * u k l i * u k l j) then
          let idx (i : Fin n) (a : Fin p) : MomentFieldIndex d :=
            ⟨fields i,⟨a.val,by rw [hp i]; exact a.isLt⟩⟩
          let polynomial (k : Fin m) (a b : Fin p) :=
            MomentCoordinate.sum ((List.ofFn (fun i : Fin n =>
              List.ofFn (fun j : Fin n =>
                (⟨scales k i j,[idx i a,idx j b]⟩ : MomentTerm (MomentFieldIndex d))))).flatMap id)
          let modeTerms (k : Fin m) :=
            (List.ofFn (fun a : Fin p => List.ofFn (polynomial k a))).flatMap id
          let terms := (List.ofFn (fun k : Fin m =>
            if selected k then modeTerms k else [])).flatMap id
          let xval (xs : Array FloatArray) (i : MomentFieldIndex d) :=
            (decodeFloat (momentFieldCoordinate d xs i)).getD 0
          let row (xs : Array FloatArray) (i : Fin n) (a : Fin p) := xval xs (idx i a)
          let z (xs : Array FloatArray) (k : Fin m) := momentModeVector (u k) (row xs)
          let B (i : Fin n) := (d.fields[(fields i).val]'(fields i).isLt).radius^2
          let C := momentMatrixTraceBound A B
          have hC : 0 ≤ C := by
            unfold C momentMatrixTraceBound
            exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
              mul_nonneg (abs_nonneg _) (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by decide))))
          have htrace (xs : Array FloatArray) (hx : Domain.member d xs) :
              (∑ k, momentModeTrace (w k) (z xs k)) ≤ C := by
            change (∑ k, momentModeTrace (w k) (momentModeVector (u k) (row xs))) ≤ C
            rw [momentModeTrace_matrix]
            exact momentMatrixTrace_le A (row xs) B (fun i =>
              momentFieldEnergy_width d (fields i) p (hp i) xs hx)
          have hexact (xs : Array FloatArray) (k : Fin m) (a b : Fin p) :
              (polynomial k a b).exact (xval xs) = momentModeGram (w k) (z xs k) a b := by
            unfold polynomial
            rw [MomentCoordinate.sum_exact,momentFlatFin_sum]
            simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def,MomentTerm.exact,
              List.foldl_cons,List.foldl_nil,hs,Option.getD_some]
            exact (momentModeGram_factorized_eq (w k) (u k) (row xs) a b).symm
          have hsum (g : MomentCoordinate (MomentFieldIndex d) → Rat) (hg : ∀ t, 0 ≤ g t) :
              (terms.map g).sum ≤ ∑ k, ∑ a, ∑ b, g (polynomial k a b) := by
            unfold terms
            rw [momentFlatFin_sum]
            apply Finset.sum_le_sum
            intro k _
            split
            next _ =>
              unfold modeTerms
              simp only [momentFlatFin_sum,List.map_ofFn,List.sum_ofFn,Function.comp_def,le_refl]
            next _ =>
              simp only [List.map_nil,List.sum_nil]
              exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hg _))
          some ⟨terms,C^2,2*C^2,
            (fun xs hx => by
              apply (hsum _ (fun _ => sq_nonneg _)).trans
              change (∑ k, ∑ a, ∑ b, ((polynomial k a b).exact (xval xs))^2) ≤ _
              simp only [hexact]
              exact momentModeJoint_energy_le w (z xs) hw C hC (htrace xs hx)),
            (fun xs ys hx hy => by
              apply (hsum _ (fun _ => sq_nonneg _)).trans
              change (∑ k, ∑ a, ∑ b, ((polynomial k a b).exact (xval xs) -
                (polynomial k a b).exact (xval ys))^2) ≤ _
              simp only [hexact]
              exact momentModeJoint_replacement_le w w (z xs) (z ys) hw hw C hC
                (htrace xs hx) (htrace ys hy)),MomentProgram.scalar _⟩
        else none
      else none
    else none
  else none

end OpenDP
