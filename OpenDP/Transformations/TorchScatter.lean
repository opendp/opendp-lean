module

public import OpenDP.Transformations.TorchCenter
public import OpenDP.Transformations.MomentScatter

@[expose] public section

namespace OpenDP

open TorchLean
open FloatLib.Floats.Formats.BinaryInterchange
open scoped BigOperators

set_option warningAsError true

/-- The inner reduction of a per-unit workload uses the same public
    error and range accounting as the outer dataset reduction. -/
def MomentBounds.reduce (b : MomentBounds) (n : Nat) : MomentBounds :=
  let e := momentCoordinateError n b
  ⟨(n : Rat)*b.ideal,(n : Rat)*b.ideal+e,e⟩

theorem MomentBounds.reduce_sound {A : Type} (b : MomentBounds) (n : Nat)
    (hb : b.Valid) (xs : List A) (hs : xs.length ≤ n)
    (row : A → Float) (ideal : A → Rat)
    (hrow : ∀ x ∈ xs, |ideal x| ≤ b.ideal ∧
      ∃ q : Rat, decodeFloat (row x) = some q ∧
        |q| ≤ b.rounded ∧ |q-ideal x| ≤ b.error)
    (hsmall : momentReductionFactor n ≤ 1)
    (hlimit : momentCoordinateRange n b ≤ momentMaxFinite) :
    (b.reduce n).Valid ∧ |(xs.map ideal).sum| ≤ (b.reduce n).ideal ∧
      ∃ q : Rat, decodeFloat (nativeMomentCoordinate row xs) = some q ∧
        |q| ≤ (b.reduce n).rounded ∧ |q-(xs.map ideal).sum| ≤ (b.reduce n).error := by
  have hu : 0 ≤ momentRoundoff := by norm_num [momentRoundoff]
  obtain ⟨hi,hr,he⟩ := hb
  have hE : 0 ≤ momentCoordinateError n b := by
    unfold momentCoordinateError momentReductionFactor
    positivity
  have hsmall' : 2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest ≤ 1 := by
    rw [← momentRoundoff_real]
    unfold momentReductionFactor at hsmall
    exact_mod_cast hsmall
  have hlimit' : (1+2*(n : ℝ)*Model.unitRoundoffIn FloatFormat.binary64 .nearest) *
      ((n : ℝ)+1)*(b.rounded : ℝ) ≤ (Model.posMaxFinite FloatFormat.binary64).toReal := by
    rw [← momentRoundoff_real,← momentMaxFinite_real]
    unfold momentCoordinateRange momentReductionFactor at hlimit
    exact_mod_cast hlimit
  obtain ⟨q,hq,herr⟩ := nativeMomentCoordinate_totalError row
    (fun x => (ideal x : ℝ)) xs n b.rounded (b.error : ℝ) hr
    (by exact_mod_cast he) hs (fun x hx => by
      obtain ⟨_,v,hv,hm,hvE⟩ := hrow x hx
      exact ⟨v,hv,hm,by exact_mod_cast hvE⟩) hsmall' hlimit'
  have hcast : (((xs.map ideal).sum : Rat) : ℝ) =
      (xs.map (fun x => (ideal x : ℝ))).sum := by
    simp [Rat.cast_list_sum,List.map_map,Function.comp_def]
  have hmag : |(xs.map ideal).sum| ≤ (n : Rat)*b.ideal := by
    have h := momentOccupiedSum_abs_le xs (fun x => (ideal x : ℝ)) (b.ideal : ℝ)
      (fun x hx => by exact_mod_cast (hrow x hx).1)
    rw [← hcast] at h
    have hn : (xs.length : ℝ) ≤ n := by exact_mod_cast hs
    exact_mod_cast h.trans (mul_le_mul_of_nonneg_right hn (by exact_mod_cast hi))
  have herror : |q-(xs.map ideal).sum| ≤ momentCoordinateError n b := by
    rw [← hcast,← momentRoundoff_real] at herr
    unfold momentCoordinateError momentReductionFactor
    exact_mod_cast herr
  refine ⟨⟨by unfold MomentBounds.reduce; positivity,
    by unfold MomentBounds.reduce; positivity,hE⟩,hmag,q,hq,?_,herror⟩
  change |q| ≤ (n : Rat)*b.ideal+momentCoordinateError n b
  calc
    |q| ≤ |q-(xs.map ideal).sum|+|(xs.map ideal).sum| := by
      simpa only [sub_add_cancel] using abs_add_le (q-(xs.map ideal).sum) (xs.map ideal).sum
    _ ≤ _ := by linarith only [hmag,herror]

/-- Occupied rows are already in their deterministic calendar order.
    Share the column means across the two operands of the Gram matrix.
    Neither missing slots nor duplicate timestamps occur in this list. -/
def torchWithinGram {A : Type} {p : Nat} (row : A → Fin p → Float)
    (xs : List A) : Tensor Float [p,p] :=
  let mean := torchOccupiedMeans row xs
  let z (x : A) (a : Fin p) :=
    row x a - mean[a.val]'(by rw [torchOccupiedMeans_size]; exact a.isLt)
  torchCrossMoments z z xs

def momentWithinGramExact {A : Type} {p : Nat} (f : A → Fin p → Rat)
    (xs : List A) (a b : Fin p) : Rat :=
  let za x := f x a - momentOccupiedMeanExact (fun y => f y a) xs
  let zb x := f x b - momentOccupiedMeanExact (fun y => f y b) xs
  (xs.map (fun x => za x * zb x)).sum

/-- Composes the existing centered-coordinate, multiplication and
    reduction certificates. All checks depend only on public bounds. -/
theorem torchWithinGram_bounds {A : Type} {p : Nat} (row : A → Fin p → Float)
    (xs : List A) (a b : Fin p) (n : Nat) (C : Rat) (hC : 0 ≤ C)
    (hs : xs.length ≤ n) (hn : n ≤ 2^53)
    (hb : ∀ x ∈ xs, ∀ i, ∃ q : Rat, decodeFloat (row x i) = some q ∧ |q| ≤ C)
    (hsmall : momentReductionFactor n ≤ 1)
    (hlimit : momentCoordinateRange n (MomentBounds.exact C) ≤ momentMaxFinite)
    (hsub : 2*C+momentMeanError n C ≤ momentMaxFinite)
    (prod : MomentBounds)
    (hp : (momentCenteredBounds n C).mul? (momentCenteredBounds n C) = some prod)
    (hprod : momentCoordinateRange n prod ≤ momentMaxFinite) :
    let ideal := momentWithinGramExact (fun x i => (decodeFloat (row x i)).getD 0) xs a b
    let budget := prod.reduce n
    budget.Valid ∧ |ideal| ≤ budget.ideal ∧
      ∃ q : Rat, decodeFloat (Tensor.get2 (torchWithinGram row xs) a b) = some q ∧
        |q| ≤ budget.rounded ∧ |q-ideal| ≤ budget.error := by
  dsimp only
  let z (x : A) (i : Fin p) := row x i -
    (torchOccupiedMeans row xs)[i.val]'(by rw [torchOccupiedMeans_size]; exact i.isLt)
  let f (x : A) (i : Fin p) := (decodeFloat (row x i)).getD 0 -
    momentOccupiedMeanExact (fun y => (decodeFloat (row y i)).getD 0) xs
  let c := momentCenteredBounds n C
  have hc := momentCenteredBounds_valid n C hC
  have hsmall' : 2 * (n : ℝ) * Model.unitRoundoffIn FloatFormat.binary64 .nearest ≤ 1 := by
    rw [← momentRoundoff_real]
    unfold momentReductionFactor at hsmall
    exact_mod_cast hsmall
  have hlimit' : (1+2*(n : ℝ)*Model.unitRoundoffIn FloatFormat.binary64 .nearest) *
      ((n : ℝ)+1)*(C : ℝ) ≤ (Model.posMaxFinite FloatFormat.binary64).toReal := by
    rw [← momentRoundoff_real,← momentMaxFinite_real]
    unfold momentCoordinateRange momentReductionFactor MomentBounds.exact at hlimit
    exact_mod_cast hlimit
  have hcoord (x : A) (hx : x ∈ xs) (i : Fin p) :=
    torchCenteredCoordinate_bounds row xs x hx i n C hC hs hn
      (fun y hy => hb y hy i) hsmall' hlimit' hsub
  have hprodValid : prod.Valid := by
    -- Public multiplication bounds preserve nonnegativity even for
    -- an empty occupied list, where no row certificate is available.
    unfold MomentBounds.mul? at hp
    split at hp
    next _ =>
      cases hp
      obtain ⟨hi,hr,he⟩ := hc
      have hu : 0 ≤ momentRoundoff := by norm_num [momentRoundoff]
      have ht : 0 ≤ momentUnderflow := by unfold momentUnderflow; positivity
      exact ⟨by positivity,by positivity,by positivity⟩
    next _ => contradiction
  have hrow (x : A) (hx : x ∈ xs) : |f x a*f x b| ≤ prod.ideal ∧
      ∃ q : Rat, decodeFloat (z x a*z x b) = some q ∧
        |q| ≤ prod.rounded ∧ |q-f x a*f x b| ≤ prod.error := by
    obtain ⟨ha,r,hr,hra,hre⟩ := hcoord x hx a
    obtain ⟨hb,s,hs,hsb,hse⟩ := hcoord x hx b
    exact (c.mul_sound c prod hc hc hp (z x a) (z x b) (f x a) (f x b) r s
      hr hs ha hb hra hsb hre hse).2
  rw [torchWithinGram,torchCrossMoments_get]
  exact prod.reduce_sound n hprodValid xs hs (fun x => z x a*z x b)
    (fun x => f x a*f x b) hrow hsmall hprod

/-- The exact list-indexed mean agrees with the existing weighted
    scatter specification, including the empty-list convention. -/
theorem momentOccupiedMeanExact_eq_weighted {A : Type} {p : Nat}
    (f : A → Fin p → Rat) (xs : List A) (a : Fin p) :
    momentOccupiedMeanExact (fun x => f x a) xs =
      momentWeightedMean (fun _ : Fin xs.length => 1)
        (fun i j => f xs[i.val] j) a := by
  cases xs with
  | nil => simp [momentOccupiedMeanExact,momentWeightedMean]
  | cons x xs =>
    unfold momentOccupiedMeanExact momentWeightedMean
    have h : max 1 (x::xs).length = (x::xs).length := by simp
    rw [h]
    have hsum : ((x::xs).map (fun y => f y a)).sum =
        ∑ i : Fin (x::xs).length, f (x::xs)[i.val] a := by
      rw [← List.sum_ofFn,← List.map_ofFn]
      simp
    simp [hsum]

theorem momentWithinGramExact_eq_mode {A : Type} {p : Nat} (f : A → Fin p → Rat)
    (xs : List A) (a b : Fin p) :
    momentWithinGramExact f xs a b =
      momentModeGram (fun _ : Fin xs.length => 1)
        (fun i j => f xs[i.val] j - momentWeightedMean (fun _ : Fin xs.length => 1)
          (fun l k => f xs[l.val] k) j) a b := by
  unfold momentWithinGramExact momentModeGram
  simp only [momentOccupiedMeanExact_eq_weighted,one_mul]
  rw [← List.sum_ofFn,← List.map_ofFn]
  simp

/-- Reuse the PSD Gram bound after centering. The trace is bounded by
    the original occupied energy, not by twice each coordinate bound. -/
theorem momentWithinGramExact_energy_le {A : Type} {p : Nat} (f : A → Fin p → Rat)
    (xs : List A) (C : Rat) (hC : 0 ≤ C)
    (htrace : (∑ i : Fin xs.length, ∑ a : Fin p, (f xs[i.val] a)^2) ≤ C) :
    (∑ a, ∑ b, (momentWithinGramExact f xs a b)^2) ≤ C^2 := by
  let w : Fin xs.length → Rat := fun _ => 1
  let x (i : Fin xs.length) (a : Fin p) := f xs[i.val] a
  let z (i : Fin xs.length) (a : Fin p) := x i a - momentWeightedMean w x a
  have hw (i : Fin xs.length) : 0 ≤ w i := by simp [w]
  have ht := momentWeightedCenter_trace_split w x hw
  have hb := momentModeTrace_nonneg w (fun _ a => momentWeightedMean w x a) hw
  have hx : momentModeTrace w x ≤ C := by
    unfold momentModeTrace
    rw [Finset.sum_comm]
    simpa [w,x] using htrace
  have hz : momentModeTrace w z ≤ C := by
    change momentModeTrace w z + _ = _ at ht
    linarith only [ht,hb,hx]
  simp only [momentWithinGramExact_eq_mode]
  change (∑ a, ∑ b, (momentModeGram w z a b)^2) ≤ C^2
  exact (momentModeGram_energy_le w z hw).trans
    ((sq_le_sq₀ (momentModeTrace_nonneg w z hw) hC).mpr hz)

/-- Centered Gram replacement reuses the PSD inner-product bound.
    Units need not have equal occupancy counts. -/
theorem momentWithinGramExact_replacement_le {A : Type} {p : Nat}
    (f : A → Fin p → Rat) (xs ys : List A) (C : Rat) (hC : 0 ≤ C)
    (hx : (∑ i : Fin xs.length, ∑ a : Fin p, (f xs[i.val] a)^2) ≤ C)
    (hy : (∑ i : Fin ys.length, ∑ a : Fin p, (f ys[i.val] a)^2) ≤ C) :
    (∑ a, ∑ b, (momentWithinGramExact f xs a b -
      momentWithinGramExact f ys a b)^2) ≤ 2*C^2 := by
  have h1 := momentWithinGramExact_energy_le f xs C hC hx
  have h2 := momentWithinGramExact_energy_le f ys C hC hy
  have hinner : 0 ≤ ∑ a, ∑ b,
      momentWithinGramExact f xs a b * momentWithinGramExact f ys a b := by
    simp only [momentWithinGramExact_eq_mode]
    apply momentModeGram_inner_nonneg <;> intro i <;> norm_num
  simp only [sub_sq,mul_assoc,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  linarith only [h1,h2,hinner]

end OpenDP
