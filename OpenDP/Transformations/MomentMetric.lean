module

public import OpenDP.Transformations.NativeMoments

@[expose] public section

namespace OpenDP

set_option warningAsError true

open scoped BigOperators

private theorem zipWith_ofFn {A B C : Type} {n : Nat}
    (f : A → B → C) (x : Fin n → A) (y : Fin n → B) :
    List.zipWith f (List.ofFn x) (List.ofFn y) =
      List.ofFn (fun i => f (x i) (y i)) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.ofFn_succ, List.zipWith_cons_cons, ih]

/-- Interpret a finite native moment vector in the proof-only Euclidean
    space. Its squared distance is exactly the metric consumed by the
    existing vector Gaussian mechanism, not a second numerical metric. -/
theorem finiteMomentVector_close {n : Nat} (x y : Fin n → Float)
    (a b : Fin n → Rat) (R : Rat) (hR : 0 ≤ R)
    (hx : ∀ i, decodeFloat (x i) = some (a i))
    (hy : ∀ i, decodeFloat (y i) = some (b i))
    (h : ‖(WithLp.toLp 2 (fun i => (a i : ℝ)) : EuclideanSpace ℝ (Fin n)) -
          (WithLp.toLp 2 (fun i => (b i : ℝ)) : EuclideanSpace ℝ (Fin n))‖ ≤ (R : ℝ)) :
    floatVectorClose 2 (List.ofFn x) (List.ofFn y) R := by
  have hrad (i : Fin n) : floatCoordinateRadius (x i) (y i) = some |a i - b i| := by
    rw [floatCoordinateRadius_eq]
    change (match decodeFloat (x i), decodeFloat (y i) with
      | some a, some b => some |a-b|
      | none, none => if FloatCarrier.encode (x i) = FloatCarrier.encode (y i) then some 0 else none
      | _, _ => none) = _
    rw [hx i,hy i]
  change 0 ≤ R ∧ (List.ofFn x).length = (List.ofFn y).length ∧
    floatVectorCompatible (List.ofFn x) (List.ofFn y) ∧
    floatVectorCost 2 (List.ofFn x) (List.ofFn y) ≤ R^2
  refine ⟨hR,by simp,?_,?_⟩
  · intro u v hm
    change (u,v) ∈ List.zipWith Prod.mk (List.ofFn x) (List.ofFn y) at hm
    rw [zipWith_ofFn] at hm
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hm
    cases hi
    rw [hrad]
    rfl
  · unfold floatVectorCost
    rw [zipWith_ofFn, List.sum_ofFn]
    have he (i : Fin n) : floatCoordinateCost (x i) (y i)^2 = (a i - b i)^2 := by
      rw [floatCoordinateCost, hrad]
      change |a i - b i|^2 = _
      exact sq_abs _
    simp_rw [he]
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [EuclideanSpace.real_norm_sq_eq] at hs
    change (∑ i, ((a i : ℝ) - (b i : ℝ))^2) ≤ (R : ℝ)^2 at hs
    exact_mod_cast hs

end OpenDP
