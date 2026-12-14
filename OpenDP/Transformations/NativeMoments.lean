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

/-- The row evaluation error and reduction error contribute additively.
    This covers any selected coordinate with a uniform row certificate. -/
theorem nativeMomentCoordinate_totalError {A : Type} (row : A → Float)
    (ideal : A → ℝ) (xs : List A) (n : Nat) (C : Rat) (e : ℝ)
    (hC : 0 ≤ C) (he : 0 ≤ e) (hs : xs.length ≤ n)
    (hb : ∀ x ∈ xs, ∃ q : Rat, decodeFloat (row x) = some q ∧
      |q| ≤ C ∧ |(q : ℝ) - ideal x| ≤ e)
    (hsmall : 2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest ≤ 1)
    (hlimit : (1 + 2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest) *
      ((n : ℝ) + 1) * (C : ℝ) ≤ (Model.posMaxFinite FloatFormat.binary64).toReal) :
    ∃ q : Rat, decodeFloat (nativeMomentCoordinate row xs) = some q ∧
      |(q : ℝ) - (xs.map ideal).sum| ≤
        2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest *
          ((n : ℝ) + 1) * (C : ℝ) + (n : ℝ) * e := by
  obtain ⟨q,hq,hr⟩ := nativeMomentCoordinate_error row xs n C hC hs
    (fun x hx => by
      obtain ⟨a,ha,hmag,_⟩ := hb x hx
      exact ⟨a,ha,hmag⟩) hsmall hlimit
  let rounded (x : A) : ℝ := ((decodeFloat (row x)).getD 0 : Rat)
  have bound (zs : List A) (hz : ∀ x ∈ zs, |rounded x - ideal x| ≤ e) :
      |(zs.map rounded).sum - (zs.map ideal).sum| ≤ (zs.length : ℝ) * e := by
    induction zs with
    | nil => simp
    | cons x zs ih =>
      have hx := hz x (by simp)
      have ht := ih (fun y hy => hz y (by simp [hy]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [show rounded x + (zs.map rounded).sum -
        (ideal x + (zs.map ideal).sum) =
        (rounded x - ideal x) + ((zs.map rounded).sum - (zs.map ideal).sum) by ring]
      exact (abs_add_le _ _).trans (by linarith)
  have hrows := bound xs (fun x hx => by
    obtain ⟨a,ha,_,h⟩ := hb x hx
    simpa [rounded,ha] using h)
  have hn : (xs.length : ℝ) ≤ n := by exact_mod_cast hs
  have hsum (zs : List A) : (((zs.map (fun x => (decodeFloat (row x)).getD 0)).sum : Rat) : ℝ) =
      (zs.map rounded).sum := by
    induction zs with
    | nil => simp
    | cons x zs ih =>
      simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih, rounded]
  rw [hsum xs] at hr
  refine ⟨q,hq,?_⟩
  calc
    |(q : ℝ) - (xs.map ideal).sum| ≤
      |(q : ℝ) - (xs.map rounded).sum| +
        |(xs.map rounded).sum - (xs.map ideal).sum| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add hr (hrows.trans (mul_le_mul_of_nonneg_right hn he))

end OpenDP
