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
  (torchSequentialMoments row xs).map (fun s => s / divisor)

theorem torchOccupiedMeans_size {A : Type} {k : Nat} (row : A → Fin k → Float)
    (xs : List A) : (torchOccupiedMeans row xs).size = k := by
  simp [torchOccupiedMeans,torchSequentialMoments]

theorem torchOccupiedMeans_get {A : Type} {k : Nat} (row : A → Fin k → Float)
    (xs : List A) (i : Fin k) :
    (torchOccupiedMeans row xs)[i.val]'(by rw [torchOccupiedMeans_size]; exact i.isLt) =
      nativeSequentialMomentCoordinate (fun x => row x i) xs / momentOccupancyDivisor xs.length := by
  simp [torchOccupiedMeans,torchSequentialMoments_eq]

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
        nativeSequentialMomentCoordinate (fun y => row y i) (slots.filterMap id) /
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
  obtain ⟨r,hr,herr⟩ := nativeSequentialMomentCoordinate_error (fun x => row x i)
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

/-- Public bound for an occupied mean; the ideal mean stays in the
    original coordinate interval. This is independent of private mass. -/
def momentMeanError (n : Nat) (C : Rat) : Rat :=
  let e := 2 * momentRoundoff * ((n : Rat)+1) * C
  e + momentRoundoff * (C+e) + momentUnderflow

/-- The occupied mean stays within the original coordinate envelope. -/
def momentMeanBounds (n : Nat) (C : Rat) : MomentBounds :=
  let e := momentMeanError n C
  ⟨C,C+e,e⟩

def momentCenteredBounds (n : Nat) (C : Rat) : MomentBounds :=
  let e := momentMeanError n C
  let p := 2*C+e
  ⟨2*C,p+momentRoundoff*p,e+momentRoundoff*p⟩

/-- The specification uses exact decoded values, but the implementation
    computes its shared mean by TorchLean's native floating-point reduction. -/
def momentOccupiedMeanExact {A : Type} (f : A → Rat) (xs : List A) : Rat :=
  (xs.map f).sum / ((max 1 xs.length : Nat) : Rat)

theorem momentMeanError_nonneg (n : Nat) (C : Rat) (hC : 0 ≤ C) :
    0 ≤ momentMeanError n C := by
  have hu : 0 ≤ momentRoundoff := by norm_num [momentRoundoff]
  have ht : 0 ≤ momentUnderflow := by unfold momentUnderflow; positivity
  unfold momentMeanError
  positivity

theorem momentMeanBounds_valid (n : Nat) (C : Rat) (hC : 0 ≤ C) :
    (momentMeanBounds n C).Valid := by
  have he := momentMeanError_nonneg n C hC
  exact ⟨hC,add_nonneg hC he,he⟩

theorem momentCenteredBounds_valid (n : Nat) (C : Rat) (hC : 0 ≤ C) :
    (momentCenteredBounds n C).Valid := by
  have hu : 0 ≤ momentRoundoff := by norm_num [momentRoundoff]
  have he := momentMeanError_nonneg n C hC
  unfold momentCenteredBounds MomentBounds.Valid
  exact ⟨by positivity,by positivity,by positivity⟩

/-- A shared occupied mean has its own approximate-coordinate certificate.
    Centered and between-unit statistics reuse the same bound. -/
theorem torchOccupiedMean_bounds {A : Type} {k : Nat}
    (row : A → Fin k → Float) (xs : List A)
    (i : Fin k) (n : Nat) (C : Rat) (hC : 0 ≤ C) (hs : xs.length ≤ n)
    (hn : n ≤ 2^53)
    (hb : ∀ x ∈ xs, ∃ q : Rat, decodeFloat (row x i) = some q ∧ |q| ≤ C)
    (hsmall : 2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest ≤ 1)
    (hlimit : (1 + 2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest) *
      ((n : ℝ) + 1) * (C : ℝ) ≤ (Model.posMaxFinite FloatFormat.binary64).toReal) :
    let mean := momentOccupiedMeanExact (fun x => (decodeFloat (row x i)).getD 0) xs
    |mean| ≤ C ∧ ∃ q : Rat,
      decodeFloat ((torchOccupiedMeans row xs)[i.val]'(by
        rw [torchOccupiedMeans_size]; exact i.isLt)) = some q ∧
      |q| ≤ C+momentMeanError n C ∧ |q-mean| ≤ momentMeanError n C := by
  dsimp only
  let f := fun x => (decodeFloat (row x i)).getD 0
  let mean := momentOccupiedMeanExact f xs
  let E := momentMeanError n C
  have hu : 0 ≤ momentRoundoff := by norm_num [momentRoundoff]
  have hu' : 0 ≤ Model.unitRoundoffIn FloatFormat.binary64 .nearest :=
    (Model.unitRoundoffIn_pos _ _).le
  have hs' : (xs.length : ℝ) ≤ n := by exact_mod_cast hs
  have hCr : 0 ≤ (C : ℝ) := by exact_mod_cast hC
  have hsmall' : 2 * (xs.length : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest ≤ 1 := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs' (by norm_num)) hu').trans hsmall
  have hlimit' : (1 + 2 * (xs.length : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest) *
      ((xs.length : ℝ) + 1) * (C : ℝ) ≤ (Model.posMaxFinite FloatFormat.binary64).toReal := by
    apply le_trans _ hlimit
    gcongr
  obtain ⟨v,hv,herr⟩ := torchOccupiedMean_error row xs i C hC (hs.trans hn) hb hsmall' hlimit'
  have hmean : |mean| ≤ C := by
    have hS := momentOccupiedSum_abs_le xs (fun x => (f x : ℝ)) (C : ℝ)
      (fun y hy => by
        obtain ⟨q,hq,hqC⟩ := hb y hy
        change |((decodeFloat (row y i)).getD 0 : ℝ)| ≤ _
        rw [hq]
        exact_mod_cast hqC)
    have hD : (0 : ℝ) < (max 1 xs.length : Nat) := by positivity
    have hd : (xs.length : ℝ) ≤ (max 1 xs.length : Nat) := by
      exact_mod_cast le_max_right 1 xs.length
    have h : |((xs.map f).sum : Rat) / ((max 1 xs.length : Nat) : Rat)| ≤ C := by
      have hr : |(((xs.map f).sum : Rat) : ℝ) / (max 1 xs.length : Nat)| ≤ (C : ℝ) := by
        rw [abs_div,abs_of_pos hD,div_le_iff₀ hD]
        exact (by simpa [Rat.cast_list_sum,List.map_map,Function.comp_def] using hS :
          |(((xs.map f).sum : Rat) : ℝ)| ≤ (xs.length : ℝ)*(C : ℝ)).trans
          (by nlinarith only [mul_le_mul_of_nonneg_right hd hCr])
      exact_mod_cast hr
    exact h
  have herror : |v-mean| ≤ E := by
    have he : (2 * momentRoundoff * ((xs.length : Rat)+1) * C) ≤
        2 * momentRoundoff * ((n : Rat)+1) * C := by
      have hsRat : (xs.length : Rat) ≤ n := by exact_mod_cast hs
      gcongr
    have hr : |v-mean| ≤ momentMeanError xs.length C := by
      dsimp [mean,momentOccupiedMeanExact,momentMeanError]
      rw [← momentRoundoff_real,← momentUnderflow_real] at herr
      push_cast
      have hsum : (((xs.map f).sum : Rat) : ℝ) =
          (xs.map (fun x => (f x : ℝ))).sum := by
        simp [Rat.cast_list_sum,List.map_map,Function.comp_def]
      have h' := herr
      change |(v : ℝ)-(xs.map (fun x => (f x : ℝ))).sum /
        (max 1 xs.length : Nat)| ≤ _ at h'
      rw [← hsum] at h'
      exact_mod_cast h'
    exact hr.trans (by
      dsimp [E,momentMeanError]
      exact add_le_add (add_le_add he
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hu)) le_rfl)
  have hvm : |v| ≤ C+E := by
    calc
      |v| ≤ |v-mean|+|mean| := by simpa only [sub_add_cancel] using abs_add_le (v-mean) mean
      _ ≤ _ := by simpa only [add_comm E C] using add_le_add herror hmean
  exact ⟨hmean,v,hv,hvm,herror⟩

/-- The actual subtraction satisfies the common approximate-input
    certificate, with one public error bound for all occupied slots.
    A downstream moment uses the ideal centered coordinate for sensitivity
    and the native coordinate for execution. -/
theorem torchCenteredCoordinate_bounds {A : Type} {k : Nat}
    (row : A → Fin k → Float) (xs : List A) (x : A) (hx : x ∈ xs)
    (i : Fin k) (n : Nat) (C : Rat) (hC : 0 ≤ C) (hs : xs.length ≤ n)
    (hn : n ≤ 2^53)
    (hb : ∀ x ∈ xs, ∃ q : Rat, decodeFloat (row x i) = some q ∧ |q| ≤ C)
    (hsmall : 2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest ≤ 1)
    (hlimit : (1 + 2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest) *
      ((n : ℝ) + 1) * (C : ℝ) ≤ (Model.posMaxFinite FloatFormat.binary64).toReal)
    (hsub : 2*C + momentMeanError n C ≤ momentMaxFinite) :
    let f := fun x => (decodeFloat (row x i)).getD 0
    let ideal := f x - momentOccupiedMeanExact f xs
    let b := momentCenteredBounds n C
    |ideal| ≤ b.ideal ∧
      ∃ q : Rat, decodeFloat (row x i - (torchOccupiedMeans row xs)[i.val]'(by
          rw [torchOccupiedMeans_size]; exact i.isLt)) = some q ∧
        |q| ≤ b.rounded ∧ |q-ideal| ≤ b.error := by
  dsimp only
  let f := fun x => (decodeFloat (row x i)).getD 0
  let mean := momentOccupiedMeanExact f xs
  let E := momentMeanError n C
  have hu : 0 ≤ momentRoundoff := by norm_num [momentRoundoff]
  obtain ⟨hmean,v,hv,hvm,herror⟩ :=
    torchOccupiedMean_bounds row xs i n C hC hs hn hb hsmall hlimit
  obtain ⟨a,ha,ham⟩ := hb x hx
  have haf : f x = a := by simp [f,ha]
  have hmag : |a-v| ≤ 2*C+E := by
    exact (show |a-v| ≤ |a|+|v| from by simpa using abs_sub_le a 0 v).trans (by linarith only [ham,hvm])
  have hlim : |(a : ℝ)-(v : ℝ)| ≤ (Model.posMaxFinite FloatFormat.binary64).toReal := by
    rw [← momentMaxFinite_real]
    exact_mod_cast hmag.trans hsub
  obtain ⟨q,hq,hqe⟩ := nativeFloatSub_error _ _ a v ha hv hlim
  rw [← momentRoundoff_real] at hqe
  have hround : |q-(a-v)| ≤ momentRoundoff * (2*C+E) := by
    have h' : |q-(a-v)| ≤ momentRoundoff*|a-v| := by exact_mod_cast hqe
    exact h'.trans (mul_le_mul_of_nonneg_left hmag hu)
  change |f x-mean| ≤ 2*C ∧ ∃ q : Rat, _ ∧
    |q| ≤ 2*C+E+momentRoundoff*(2*C+E) ∧
      |q-(f x-mean)| ≤ E+momentRoundoff*(2*C+E)
  rw [haf]
  refine ⟨(show |a-mean| ≤ |a|+|mean| from by simpa using abs_sub_le a 0 mean).trans (by linarith only [ham,hmean]),q,hq,?_,?_⟩
  · calc
      |q| ≤ |q-(a-v)|+|a-v| := by simpa only [sub_add_cancel] using abs_add_le (q-(a-v)) (a-v)
      _ ≤ _ := by linarith only [hround,hmag]
  · have h : |a-v-(a-mean)| = |v-mean| := by
      rw [show a-v-(a-mean) = -(v-mean) by ring,abs_neg]
    exact (abs_sub_le q (a-v) (a-mean)).trans (by rw [h]; linarith only [hround,herror])

end OpenDP
