module

public import OpenDP.Transformations.MomentGroupedShared

@[expose] public section

namespace OpenDP

open scoped BigOperators

set_option warningAsError true

/-- A sparse row of the encoding matrix. Duplicate indices are summed. -/
def momentContractRow {n : Nat} (row : List (Fin n × Rat)) (f : Fin n → Rat) : Rat :=
  (row.map (fun w => w.2*f w.1)).sum

def momentContractCoeff {n : Nat} (row : List (Fin n × Rat)) (j : Fin n) : Rat :=
  (row.map (fun w => if w.1 = j then w.2 else 0)).sum

theorem momentContractRow_eq_sum {n : Nat} (row : List (Fin n × Rat)) (f : Fin n → Rat) :
    momentContractRow row f = ∑ j, momentContractCoeff row j*f j :=
  momentSparseRow_eval row f

theorem momentContractRow_congr {n : Nat} (row : List (Fin n × Rat)) (f g : Fin n → Rat)
    (h : ∀ j, f j = g j) : momentContractRow row f = momentContractRow row g := by
  unfold momentContractRow
  congr 1
  apply List.map_congr_left
  intro r _
  rcases r with ⟨j,c⟩
  change c*f j = c*g j
  rw [h j]

theorem momentContractRow_sub {n : Nat} (row : List (Fin n × Rat)) (f g : Fin n → Rat) :
    momentContractRow row (fun j => f j-g j) = momentContractRow row f-momentContractRow row g := by
  simp only [momentContractRow_eq_sum,mul_sub,Finset.sum_sub_distrib]

theorem momentContractRow_zero {n : Nat} (row : List (Fin n × Rat)) :
    momentContractRow row (fun _ => 0) = 0 := by simp [momentContractRow_eq_sum]

/-- Schur's bound for the actual signed matrix. It recognizes coordinate
    projections exactly and allows arbitrary overlap and signed weights. -/
theorem momentSchur_energy {n k : Nat} (L : Fin k → Fin n → Rat)
    (a b : Rat) (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hr : ∀ i, (∑ j, |L i j|) ≤ a) (hc : ∀ j, (∑ i, |L i j|) ≤ b)
    (f : Fin n → Rat) :
    (∑ i, (∑ j, L i j*f j)^2) ≤ a*b*(∑ j, (f j)^2) := by
  have hrow (i : Fin k) :
      (∑ j, L i j*f j)^2 ≤ a*(∑ j, |L i j| *(f j)^2) := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun j => L i j*f j) (f := fun j => |L i j|) (g := fun j => |L i j| *(f j)^2)
      (fun j _ => abs_nonneg _) (fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (fun j _ => by rw [mul_pow,← sq_abs (L i j),pow_two]; ring_nf; exact le_rfl)
    exact h.trans (mul_le_mul_of_nonneg_right (hr i) (Finset.sum_nonneg
      (fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))))
  calc
    _ ≤ ∑ i, a*(∑ j, |L i j| *(f j)^2) := Finset.sum_le_sum (fun i _ => hrow i)
    _ = a*(∑ j, (∑ i, |L i j|)*(f j)^2) := by rw [← Finset.mul_sum,Finset.sum_comm]; simp_rw [Finset.sum_mul]
    _ ≤ a*(∑ j, b*(f j)^2) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _))) ha
    _ = _ := by rw [← Finset.mul_sum,mul_assoc]

structure MomentContraction (n : Nat) where
  rows : List (List (Fin n × Rat))
  factor : Rat
  factor_nonneg : 0 ≤ factor
  energy_le (f : Fin n → Rat) :
    (List.ofFn (fun i : Fin rows.length => (momentContractRow rows[i.val] f)^2)).sum ≤
      factor^2 * (List.ofFn (fun j => (f j)^2)).sum

/-- A direct projection keeps the exact unit operator bound without
    scanning a dense coefficient table. -/
def momentSelection? {n : Nat} (sel : List (Fin n)) : Option (MomentContraction n) :=
  if hs : sel.Nodup then some {
    rows := sel.map (fun j => [(j,1)])
    factor := 1
    factor_nonneg := by decide
    energy_le := by
      intro f
      let rows := sel.map (fun j => [(j,(1 : Rat))])
      have h1 : List.ofFn (fun i : Fin rows.length => (momentContractRow rows[i.val] f)^2) =
          sel.map (fun j => (f j)^2) := by
        apply List.ext_getElem
        · simp [rows]
        · intro i hi hj
          simp [rows,momentContractRow]
      have h2 : List.ofFn (fun i : Fin sel.length => (f sel[i.val])^2) =
          sel.map (fun j => (f j)^2) := by
        apply List.ext_getElem
        · simp
        · intro i hi hj
          simp
      change (List.ofFn (fun i : Fin rows.length => (momentContractRow rows[i.val] f)^2)).sum ≤ _
      rw [h1,← h2,one_pow,one_mul,List.sum_ofFn,List.sum_ofFn]
      let e : Fin sel.length ↪ Fin n := ⟨sel.get,List.nodup_iff_injective_get.mp hs⟩
      change (∑ i, (f (e i))^2) ≤ _
      rw [← Finset.sum_map Finset.univ e (fun j => (f j)^2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => sq_nonneg (f j))
  } else none

/-- Exact row and column absolute sums yield a checked joint operator
    certificate. The public coefficient table is not a private Gram. -/
def momentWeightedContraction? {n : Nat} (rows : List (List (Fin n × Rat))) :
    Option (MomentContraction n) := do
  let L (i : Fin rows.length) (j : Fin n) := momentContractCoeff rows[i.val] j
  let a := (List.ofFn (fun i : Fin rows.length => (List.ofFn (fun j => |L i j|)).sum)).foldl max 0
  let b := (List.ofFn (fun j : Fin n => (List.ofFn (fun i => |L i j|)).sum)).foldl max 0
  let c := momentSqrtUpper (a*b)
  if h : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a*b ≤ c^2 ∧
      (∀ i : Fin rows.length, (List.ofFn (fun j => |L i j|)).sum ≤ a) ∧
      (∀ j : Fin n, (List.ofFn (fun i => |L i j|)).sum ≤ b) then
    some {
      rows := rows
      factor := c
      factor_nonneg := h.2.2.1
      energy_le := by
        intro f
        have hr (i : Fin rows.length) : (∑ j, |L i j|) ≤ a := by simpa only [List.sum_ofFn] using h.2.2.2.2.1 i
        have hc (j : Fin n) : (∑ i, |L i j|) ≤ b := by simpa only [List.sum_ofFn] using h.2.2.2.2.2 j
        have he := momentSchur_energy L a b h.1 h.2.1 hr hc f
        simp only [List.sum_ofFn,momentContractRow_eq_sum]
        exact he.trans (mul_le_mul_of_nonneg_right h.2.2.2.1
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    }
  else none

end OpenDP
