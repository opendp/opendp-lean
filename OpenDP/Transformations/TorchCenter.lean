module

public import OpenDP.Transformations.TorchMoments
public import OpenDP.Transformations.MomentTerms

@[expose] public section

namespace OpenDP

open TorchLean
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- Compute the occupied-column means once. Padding is not an
    observation, even when its numerical value would be zero. -/
def torchOccupiedMeans {A : Type} {k : Nat} (row : A → Fin k → Float)
    (xs : List A) : Array Float :=
  let divisor := momentOccupancyDivisor xs.length
  (torchMoments row xs).map (fun s => s / divisor)

theorem torchOccupiedMeans_size {A : Type} {k : Nat} (row : A → Fin k → Float)
    (xs : List A) : (torchOccupiedMeans row xs).size = k := by
  simp [torchOccupiedMeans,torchMoments]

theorem torchOccupiedMeans_get {A : Type} {k : Nat} (row : A → Fin k → Float)
    (xs : List A) (i : Fin k) :
    (torchOccupiedMeans row xs)[i.val]'(by rw [torchOccupiedMeans_size]; exact i.isLt) =
      nativeMomentCoordinate (fun x => row x i) xs / momentOccupancyDivisor xs.length := by
  simp [torchOccupiedMeans,torchMoments_eq,nativeMoments]

/-- Shared centered operand, usable by every subsequent tensor
    contraction. A missing slot is retained as none until zero extension;
    an occupied zero is centered just like any other observation. -/
def torchCenterSlots {A : Type} {k : Nat} (row : A → Fin k → Float)
    (slots : List (Option A)) : List (Option (Array Float)) :=
  let occupied := slots.filterMap id
  let means := torchOccupiedMeans row occupied
  slots.map (Option.map fun x => Array.ofFn (fun i : Fin k =>
    row x i - means[i.val]'(by rw [torchOccupiedMeans_size]; exact i.isLt)))

theorem torchCenterSlots_get {A : Type} {k : Nat} (row : A → Fin k → Float)
    (slots : List (Option A)) :
    torchCenterSlots row slots = slots.map (Option.map fun x =>
      Array.ofFn (fun i : Fin k => row x i -
        nativeMomentCoordinate (fun y => row y i) (slots.filterMap id) /
          momentOccupancyDivisor (slots.filterMap id).length)) := by
  unfold torchCenterSlots
  apply List.map_congr_left
  intro x _
  cases x with
  | none => rfl
  | some x =>
    apply congrArg some
    apply congrArg Array.ofFn
    funext i
    rw [torchOccupiedMeans_get]

/-- Uniform bound on an ideal occupied sum. -/
theorem momentOccupiedSum_abs_le {A : Type} (xs : List A)
    (f : A → ℝ) (C : ℝ) (h : ∀ x ∈ xs, |f x| ≤ C) :
    |(xs.map f).sum| ≤ (xs.length : ℝ) * C := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (abs_add_le _ _).trans (by
      have hx := h x (by simp)
      have ht := ih (fun y hy => h y (by simp [hy]))
      linarith only [hx,ht])

/-- Certify the computed mean using the existing summation and quotient
    certificates. The sum bound uses the occupied count rather than
    the padded span, and division removes one factor of that count. -/
theorem torchOccupiedMean_error {A : Type} {k : Nat} (row : A → Fin k → Float)
    (xs : List A) (i : Fin k) (C : Rat) (hC : 0 ≤ C)
    (hc : xs.length ≤ 2^53)
    (hb : ∀ x ∈ xs, ∃ q : Rat, decodeFloat (row x i) = some q ∧ |q| ≤ C)
    (hsmall : 2 * (xs.length : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest ≤ 1)
    (hlimit : (1 + 2 * (xs.length : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest) *
      ((xs.length : ℝ) + 1) * (C : ℝ) ≤ (Model.posMaxFinite FloatFormat.binary64).toReal) :
    let u := Model.unitRoundoffIn FloatFormat.binary64 .nearest
    let e := 2 * u * ((xs.length : ℝ) + 1) * (C : ℝ)
    ∃ q : Rat, decodeFloat ((torchOccupiedMeans row xs)[i.val]'(by
        rw [torchOccupiedMeans_size]; exact i.isLt)) = some q ∧
      |(q : ℝ) - ((xs.map (fun x => ((decodeFloat (row x i)).getD 0 : ℝ))).sum /
        (max 1 xs.length : Nat))| ≤
          e + u * ((C : ℝ) + e) + Model.underflowErrorIn FloatFormat.binary64 .nearest := by
  dsimp only
  let u := Model.unitRoundoffIn FloatFormat.binary64 .nearest
  let m : ℝ := xs.length
  let d : ℝ := (max 1 xs.length : Nat)
  let e := 2 * u * (m+1) * (C : ℝ)
  let S := (xs.map (fun x => ((decodeFloat (row x i)).getD 0 : ℝ))).sum
  have hu : 0 ≤ u := (Model.unitRoundoffIn_pos _ _).le
  have hCr : 0 ≤ (C : ℝ) := by exact_mod_cast hC
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hd : 0 < d := by
    have h : 0 < max 1 xs.length := by omega
    dsimp [d]
    exact_mod_cast h
  have hmd : m ≤ d := by
    dsimp [m,d]
    exact_mod_cast (le_max_right 1 xs.length)
  have h1d : 1 ≤ d := by
    dsimp [d]
    exact_mod_cast (le_max_left 1 xs.length)
  have he : 0 ≤ e := by positivity
  have hS : |S| ≤ m * (C : ℝ) := by
    apply momentOccupiedSum_abs_le
    intro x hx
    obtain ⟨q,hq,hqC⟩ := hb x hx
    rw [hq]
    exact_mod_cast hqC
  obtain ⟨r,hr,herr⟩ := nativeMomentCoordinate_error (fun x => row x i)
    xs xs.length C hC le_rfl hb hsmall hlimit
  have herr' : |(r : ℝ)-S| ≤ m*e := by
    have hsum : (((xs.map (fun x => (decodeFloat (row x i)).getD 0)).sum : Rat) : ℝ) = S := by
      simp [S,Rat.cast_list_sum,List.map_map,Function.comp_def]
    rw [hsum] at herr
    convert herr using 1; dsimp [m,e,u]; ring
  have hround : |(r : ℝ)| ≤ m*((C : ℝ)+e) := by
    calc
      |(r : ℝ)| ≤ |(r : ℝ)-S|+|S| := by
        simpa only [sub_add_cancel] using abs_add_le ((r : ℝ)-S) S
      _ ≤ _ := by linarith only [herr',hS]
  have hquot : |(r : ℝ)/d| ≤ (C : ℝ)+e := by
    rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
    exact hround.trans (by
      have := mul_le_mul_of_nonneg_right hmd (add_nonneg hCr he)
      nlinarith only [this])
  have hmax : |(r : ℝ)/d| ≤ (Model.posMaxFinite FloatFormat.binary64).toReal := by
    calc
      |(r : ℝ)/d| ≤ |(r : ℝ)| := by
        rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
        exact le_mul_of_one_le_right (abs_nonneg _) h1d
      _ ≤ m*((C : ℝ)+e) := hround
      _ ≤ (1+2*m*u)*(m+1)*(C : ℝ) := by
        dsimp [e]
        nlinarith only [hCr]
      _ ≤ _ := hlimit
  obtain ⟨q,hq,hqe⟩ := nativeFloatDiv_error _ _ r (max 1 xs.length : Nat)
    hr (momentOccupancyDivisor_decode _ hc) (by
      have h : 0 < max 1 xs.length := by omega
      exact_mod_cast (ne_of_gt h))
    (by simpa only [Rat.cast_natCast] using hmax)
  have hmean : |(r : ℝ)/d-S/d| ≤ e := by
    rw [← sub_div,abs_div,abs_of_pos hd,div_le_iff₀ hd]
    exact herr'.trans (by
      have := mul_le_mul_of_nonneg_right hmd he
      nlinarith only [this])
  refine ⟨q,?_,?_⟩
  · rw [torchOccupiedMeans_get]
    exact hq
  · change |(q : ℝ)-S/d| ≤ e+u*((C : ℝ)+e)+_
    have hqe' : |(q : ℝ)-(r : ℝ)/d| ≤ u*|(r : ℝ)/d| +
        Model.underflowErrorIn FloatFormat.binary64 .nearest := by
      simpa only [d,u,Rat.cast_natCast] using hqe
    have hround' := hqe'.trans (add_le_add
      (mul_le_mul_of_nonneg_left hquot hu) le_rfl)
    exact (abs_sub_le _ ((r : ℝ)/d) _).trans (by linarith only [hround',hmean])

end OpenDP
