module

public import OpenDP.Transformations.NativeReduction
public import OpenDP.Transformations.RowMoments
public import TorchLean.Tensor.Reduce.ReduceOrder

@[expose] public section

namespace OpenDP

set_option warningAsError true

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (ReductionTree)
open TorchLean.Tensor (ReduceOrder)
open scoped BigOperators

/-- Evaluate the zero-seeded pairwise tree over the actual rows. TorchLean
    compiles the fold without allocating the tree or a column of contributions. -/
def nativeMomentCoordinateArray {A : Type} (row : A → Float) (rows : Array A) : Float :=
  ReduceOrder.pairwise.fold rows.size (· + ·) 0 (fun i => row rows[i.val])

def nativeMomentCoordinate {A : Type} (row : A → Float) (xs : List A) : Float :=
  nativeMomentCoordinateArray row xs.toArray

/-- Select a public finite set of coordinates, sharing the input array. -/
def nativeMoments {A : Type} {k : Nat} (row : A → Fin k → Float)
    (xs : List A) : Array Float :=
  let rows := xs.toArray
  Array.ofFn (fun i => nativeMomentCoordinateArray (fun x => row x i) rows)

theorem momentPairwiseFold_congr {a b : Nat} (h : a = b) (u : Fin a → Float) (v : Fin b → Float)
    (hv : ∀ i, u i = v (i.cast h)) :
    ReduceOrder.pairwise.fold a (· + ·) 0 u = ReduceOrder.pairwise.fold b (· + ·) 0 v := by
  subst b
  exact congrArg _ (funext hv)

theorem nativeMomentCoordinate_map {A B : Type} (row : B → Float) (f : A → B) (xs : List A) :
    nativeMomentCoordinate row (xs.map f) = nativeMomentCoordinate (fun x => row (f x)) xs := by
  unfold nativeMomentCoordinate nativeMomentCoordinateArray
  apply momentPairwiseFold_congr (by simp)
  intro i
  simp

theorem nativeMoments_map {A B : Type} {k : Nat} (row : B → Fin k → Float)
    (f : A → B) (xs : List A) :
    nativeMoments row (xs.map f) = nativeMoments (fun x i => row (f x) i) xs := by
  exact congrArg Array.ofFn (funext fun i => nativeMomentCoordinate_map (fun x => row x i) f xs)

/-- A sequential reduction retained inside centering, scatter and calendar
    lag kernels. Its range and error checks use the sequential depth. -/
def nativeSequentialMomentCoordinate {A : Type} (row : A → Float) (xs : List A) : Float :=
  xs.foldl (fun acc x => acc + row x) 0

theorem nativeSequentialMomentCoordinate_error {A : Type} (row : A → Float)
    (xs : List A) (n : Nat) (C : Rat)
    (hC : 0 ≤ C) (hs : xs.length ≤ n)
    (hb : ∀ x ∈ xs, ∃ q : Rat, decodeFloat (row x) = some q ∧ |q| ≤ C)
    (hsmall : 2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest ≤ 1)
    (hlimit : (1 + 2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest) *
      ((n : ℝ) + 1) * (C : ℝ) ≤ (Model.posMaxFinite FloatFormat.binary64).toReal) :
    ∃ q : Rat, decodeFloat (nativeSequentialMomentCoordinate row xs) = some q ∧
      |(q : ℝ) - ((xs.map (fun x => (decodeFloat (row x)).getD 0)).sum : Rat)| ≤
        2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest *
          ((n : ℝ) + 1) * (C : ℝ) := by
  have hb' (y : Float) (hy : y ∈ xs.map row) :
      ∃ q : Rat, decodeFloat y = some q ∧ |q| ≤ C := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact hb x hx
  simpa only [List.foldl_map, List.map_map, nativeSequentialMomentCoordinate, Function.comp_def] using
    nativeListSum_error (xs.map row) n C hC (by simpa using hs) hb' hsmall hlimit

/-- The zero seed is one leaf for depth, but adds nothing to the magnitude
    budget. Coverage is used only on exact real sums, not to reorder floats. -/
theorem nativeMomentCoordinate_error {A : Type} (row : A → Float)
    (xs : List A) (n : Nat) (C : Rat)
    (hC : 0 ≤ C) (hs : xs.length ≤ n)
    (hb : ∀ x ∈ xs, ∃ q : Rat, decodeFloat (row x) = some q ∧ |q| ≤ C)
    (hsmall : 2 * (Nat.clog 2 (n + 1) : ℝ) *
      Model.unitRoundoffIn FloatFormat.binary64 .nearest ≤ 1)
    (hlimit : (1 + 2 * (Nat.clog 2 (n + 1) : ℝ) *
      Model.unitRoundoffIn FloatFormat.binary64 .nearest) * ((n : ℝ) * C) ≤
      (Model.posMaxFinite FloatFormat.binary64).toReal) :
    ∃ q : Rat, decodeFloat (nativeMomentCoordinate row xs) = some q ∧
      |(q : ℝ) - ((xs.map (fun x => (decodeFloat (row x)).getD 0)).sum : Rat)| ≤
        2 * (Nat.clog 2 (n + 1) : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest *
          ((n : ℝ) * C) := by
  let rows := xs.toArray
  let value (i : Fin rows.size) := row rows[i.val]
  let value₀ (i : Option (Fin rows.size)) := i.elim (0 : Float) value
  let tree := (ReduceOrder.pairwise.tree rows.size).map value₀
  let t := tree.map Numerics.ofFloat
  have hleaves : t.leaves.Perm (((0 : Float) :: xs.map row).map Numerics.ofFloat) := by
    have cover := (ReduceOrder.covers_pairwise rows.size).map value₀
    have hrows : ((List.finRange rows.size).map value) = xs.map row := by
      apply List.ext_getElem
      · simp [rows]
      · intro i hi hj
        simp [rows, value]
    simpa only [t, tree, ReductionTree.leaves_map, List.map_cons, List.map_map,
      Function.comp_def, show value₀ none = 0 from rfl, show (fun i => value₀ (some i)) = value from rfl,
      hrows] using cover.map Numerics.ofFloat
  have hz := nativeFloat_decode_real 0 0 nativeFloat_decode_zero
  have hinputs (x : Numerics.Binary64) (hx : x ∈ t.leaves) : x.isFinite = true := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (hleaves.mem_iff.mp hx)
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hz.1
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      obtain ⟨q, hq, _⟩ := hb a ha
      exact (nativeFloat_decode_real _ q hq).1
  have hd : t.depth ≤ Nat.clog 2 (n + 1) := by
    simp only [t, tree, ReductionTree.depth_map]
    exact (ReduceOrder.depth_pairwise_le _).trans
      (Nat.clog_mono_right 2 (Nat.add_le_add_right (by simpa [rows] using hs) 1))
  have ha : t.sumAbs Model.toReal ≤ (n : ℝ) * C := by
    rw [ReductionTree.sumAbs, ReductionTree.eval_add_eq_sum,
      (hleaves.map (fun x => |Model.toReal x|)).sum_eq]
    simp only [List.map_cons, List.sum_cons, hz.2, Rat.cast_zero, abs_zero, zero_add,
      List.map_map, Function.comp_def]
    calc
      _ ≤ (xs.map (fun _ => (C : ℝ))).sum := by
        apply List.sum_le_sum
        intro x hx
        obtain ⟨q, hq, hqC⟩ := hb x hx
        rw [(nativeFloat_decode_real _ q hq).2]
        exact_mod_cast hqC
      _ ≤ _ := by
        change (xs.map (Function.const A (C : ℝ))).sum ≤ _
        rw [List.map_const, List.sum_replicate, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by exact_mod_cast hC)
  obtain ⟨hr, he⟩ := reductionLinearCertificate t (Nat.clog 2 (n + 1)) ((n : ℝ) * C)
    (by decide) hinputs hd ha hsmall hlimit
  have schedule : Numerics.ofFloat (nativeMomentCoordinate row xs) = t.eval Model.add id := by
    dsimp only [t]
    rw [← nativeReduction_eq]
    simp only [tree, ReductionTree.eval_map]
    rfl
  obtain ⟨q, hq, hqr⟩ := nativeFloat_decode_of_finite _ (by
    rw [schedule]
    exact (Model.ReductionTree.InRange.finiteEval (by decide) hr).isFinite_eval)
  have hsum : (t.leaves.map Model.toReal).sum =
      (((xs.map (fun x => (decodeFloat (row x)).getD 0)).sum : Rat) : ℝ) := by
    rw [(hleaves.map Model.toReal).sum_eq]
    simp only [List.map_cons, List.sum_cons, hz.2, Rat.cast_zero, zero_add,
      List.map_map, Function.comp_def, Rat.cast_list_sum]
    congr 1
    apply List.map_congr_left
    intro x hx
    obtain ⟨r, hr, _⟩ := hb x hx
    rw [(nativeFloat_decode_real _ r hr).2, hr]
    rfl
  rw [hsum, ← schedule, hqr] at he
  exact ⟨q, hq, he⟩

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
private theorem momentCoordinate_totalError {A : Type} (row : A → Float)
    (ideal : A → ℝ) (xs : List A) (n : Nat) (e round : ℝ) (result : Float)
    (he : 0 ≤ e) (hs : xs.length ≤ n)
    (hb : ∀ x ∈ xs, ∃ q : Rat, decodeFloat (row x) = some q ∧ |(q : ℝ) - ideal x| ≤ e)
    (hreduction : ∃ q : Rat, decodeFloat result = some q ∧
      |(q : ℝ) - ((xs.map (fun x => (decodeFloat (row x)).getD 0)).sum : Rat)| ≤ round) :
    ∃ q : Rat, decodeFloat result = some q ∧
      |(q : ℝ) - (xs.map ideal).sum| ≤ round + (n : ℝ) * e := by
  obtain ⟨q,hq,hr⟩ := hreduction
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
    obtain ⟨a,ha,h⟩ := hb x hx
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

theorem nativeMomentCoordinate_totalError {A : Type} (row : A → Float)
    (ideal : A → ℝ) (xs : List A) (n : Nat) (C : Rat) (e : ℝ)
    (hC : 0 ≤ C) (he : 0 ≤ e) (hs : xs.length ≤ n)
    (hb : ∀ x ∈ xs, ∃ q : Rat, decodeFloat (row x) = some q ∧
      |q| ≤ C ∧ |(q : ℝ) - ideal x| ≤ e)
    (hsmall : 2 * (Nat.clog 2 (n + 1) : ℝ) *
      Model.unitRoundoffIn FloatFormat.binary64 .nearest ≤ 1)
    (hlimit : (1 + 2 * (Nat.clog 2 (n + 1) : ℝ) *
      Model.unitRoundoffIn FloatFormat.binary64 .nearest) * ((n : ℝ) * C) ≤
      (Model.posMaxFinite FloatFormat.binary64).toReal) :
    ∃ q : Rat, decodeFloat (nativeMomentCoordinate row xs) = some q ∧
      |(q : ℝ) - (xs.map ideal).sum| ≤
        2 * (Nat.clog 2 (n + 1) : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest *
          ((n : ℝ) * C) + (n : ℝ) * e :=
  momentCoordinate_totalError row ideal xs n e _ _ he hs
    (fun x hx => let ⟨a, ha, _, herr⟩ := hb x hx; ⟨a, ha, herr⟩)
    (nativeMomentCoordinate_error row xs n C hC hs
      (fun x hx => let ⟨a, ha, hmag, _⟩ := hb x hx; ⟨a, ha, hmag⟩) hsmall hlimit)

theorem nativeSequentialMomentCoordinate_totalError {A : Type} (row : A → Float)
    (ideal : A → ℝ) (xs : List A) (n : Nat) (C : Rat) (e : ℝ)
    (hC : 0 ≤ C) (he : 0 ≤ e) (hs : xs.length ≤ n)
    (hb : ∀ x ∈ xs, ∃ q : Rat, decodeFloat (row x) = some q ∧
      |q| ≤ C ∧ |(q : ℝ) - ideal x| ≤ e)
    (hsmall : 2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest ≤ 1)
    (hlimit : (1 + 2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest) *
      ((n : ℝ) + 1) * (C : ℝ) ≤ (Model.posMaxFinite FloatFormat.binary64).toReal) :
    ∃ q : Rat, decodeFloat (nativeSequentialMomentCoordinate row xs) = some q ∧
      |(q : ℝ) - (xs.map ideal).sum| ≤
        2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest *
          ((n : ℝ) + 1) * (C : ℝ) + (n : ℝ) * e :=
  momentCoordinate_totalError row ideal xs n e _ _ he hs
    (fun x hx => let ⟨a, ha, _, herr⟩ := hb x hx; ⟨a, ha, herr⟩)
    (nativeSequentialMomentCoordinate_error row xs n C hC hs
      (fun x hx => let ⟨a, ha, hmag, _⟩ := hb x hx; ⟨a, ha, hmag⟩) hsmall hlimit)

end OpenDP
