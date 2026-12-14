module

public import OpenDP.Transformations.NativeReduction
public import OpenDP.Transformations.RowMoments

@[expose] public section

namespace OpenDP

set_option warningAsError true

open FloatLib.Floats.Formats.BinaryInterchange
open scoped BigOperators

/-- Evaluate one selected moment with a sequential native fold. No column
    or array of row contributions is materialized by this kernel. -/
def nativeMomentCoordinate {A : Type} (row : A → Float) (xs : List A) : Float :=
  xs.foldl (fun acc x => acc + row x) 0

/-- Select a public finite set of coordinates and evaluate each once. -/
def nativeMoments {A : Type} {k : Nat} (row : A → Fin k → Float)
    (xs : List A) : Array Float :=
  Array.ofFn (fun i => nativeMomentCoordinate (fun x => row x i) xs)

theorem nativeMomentCoordinate_error {A : Type} (row : A → Float)
    (xs : List A) (n : Nat) (C : Rat)
    (hC : 0 ≤ C) (hs : xs.length ≤ n)
    (hb : ∀ x ∈ xs, ∃ q : Rat, decodeFloat (row x) = some q ∧ |q| ≤ C)
    (hsmall : 2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest ≤ 1)
    (hlimit : (1 + 2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest) *
      ((n : ℝ) + 1) * (C : ℝ) ≤ (Model.posMaxFinite FloatFormat.binary64).toReal) :
    ∃ q : Rat, decodeFloat (nativeMomentCoordinate row xs) = some q ∧
      |(q : ℝ) - ((xs.map (fun x => (decodeFloat (row x)).getD 0)).sum : Rat)| ≤
        2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest *
          ((n : ℝ) + 1) * (C : ℝ) := by
  have hb' (y : Float) (hy : y ∈ xs.map row) :
      ∃ q : Rat, decodeFloat y = some q ∧ |q| ≤ C := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact hb x hx
  simpa only [List.foldl_map, List.map_map, nativeMomentCoordinate, Function.comp_def] using
    nativeListSum_error (xs.map row) n C hC (by simpa using hs) hb' hsmall hlimit

/-- Combine coordinate error budgets in L2 without an extra factor of
    dimension. The caller supplies a public upper bound on their norm. -/
theorem momentError_norm {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℝ ι) (e : ι → ℝ) (E : ℝ)
    (hE : 0 ≤ E) (he : ∀ i, |x i - y i| ≤ e i)
    (hs : ∑ i, (e i)^2 ≤ E^2) :
    ‖x - y‖ ≤ E := by
  apply (sq_le_sq₀ (norm_nonneg _) hE).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  apply le_trans _ hs
  apply Finset.sum_le_sum
  intro i _
  change (x i - y i)^2 ≤ (e i)^2
  rw [← sq_abs (x i - y i)]
  exact pow_le_pow_left₀ (abs_nonneg _) (he i) 2

end OpenDP
