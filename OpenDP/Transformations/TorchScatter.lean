module

public import OpenDP.Transformations.TorchCenter
public import OpenDP.Transformations.MomentScatter
public import OpenDP.Transformations.CompactGram
public import OpenDP.Transformations.MomentCalendar
public import OpenDP.Transformations.MomentPrecision
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace OpenDP

open TorchLean
open FloatLib.Floats.Formats.BinaryInterchange
open scoped BigOperators

set_option warningAsError true

/-- Compose the row budget with the shared pairwise reduction budget. -/
def MomentBounds.reduce (b : MomentBounds) (n : Nat) : MomentBounds :=
  let e := momentPairwiseError n b
  ⟨(n : Rat)*b.ideal,(n : Rat)*b.ideal+e,e⟩

theorem MomentBounds.reduce_sound {A : Type} (b : MomentBounds) (n : Nat)
    (hb : b.Valid) (xs : List A) (hs : xs.length ≤ n)
    (row : A → Float) (ideal : A → Rat)
    (hrow : ∀ x ∈ xs, |ideal x| ≤ b.ideal ∧
      ∃ q : Rat, decodeFloat (row x) = some q ∧
        |q| ≤ b.rounded ∧ |q-ideal x| ≤ b.error)
    (hsmall : momentPairwiseFactor n ≤ 1)
    (hlimit : momentPairwiseRange n b ≤ momentMaxFinite) :
    (b.reduce n).Valid ∧ |(xs.map ideal).sum| ≤ (b.reduce n).ideal ∧
      ∃ q : Rat, decodeFloat (nativeMomentCoordinate row xs) = some q ∧
        |q| ≤ (b.reduce n).rounded ∧ |q-(xs.map ideal).sum| ≤ (b.reduce n).error := by
  have hu : 0 ≤ momentRoundoff := by norm_num [momentRoundoff]
  obtain ⟨hi,hr,he⟩ := hb
  have hE : 0 ≤ momentPairwiseError n b := by
    unfold momentPairwiseError momentPairwiseFactor
    positivity
  have hsmall' : (momentPairwiseFactor n : ℝ) ≤ 1 := by exact_mod_cast hsmall
  have hlimit' : (momentPairwiseRange n b : ℝ) ≤ (momentMaxFinite : ℝ) := Rat.cast_le.mpr hlimit
  rw [momentPairwiseFactor_real] at hsmall'
  rw [momentPairwiseRange_real, momentMaxFinite_real] at hlimit'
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
  have herror : |q-(xs.map ideal).sum| ≤ momentPairwiseError n b := by
    rw [← hcast, ← momentPairwiseError_real] at herr
    exact_mod_cast herr
  refine ⟨⟨by unfold MomentBounds.reduce; positivity,
    by unfold MomentBounds.reduce; positivity,hE⟩,hmag,q,hq,?_,herror⟩
  change |q| ≤ (n : Rat)*b.ideal+momentPairwiseError n b
  calc
    |q| ≤ |q-(xs.map ideal).sum|+|(xs.map ideal).sum| := by
      simpa only [sub_add_cancel] using abs_add_le (q-(xs.map ideal).sum) (xs.map ideal).sum
    _ ≤ _ := by linarith only [hmag,herror]

/-- Apply either residual or mean geometry to the same occupied rows. -/
def torchGramWithMean {A : Type} {p : Nat} (row : A → Fin p → Float)
    (xs : List A) (mean : Fin p → Float) (between : Bool) : Tensor Float [p,p] :=
  if between then
    let count := xs.length.toUInt64.toFloat
    Tensor.ofCoordFn (fun c => (mean c.1 * mean c.2.1) * count)
  else
    let z (x : A) (a : Fin p) := row x a - mean a
    torchCrossMoments z z xs

def torchCenteredGrams {A : Type} {p : Nat} (row : A → Fin p → Float)
    (xs : List A) : Tensor Float [p,p] × Tensor Float [p,p] :=
  let mean := torchOccupiedMeans row xs
  let mu (a : Fin p) := mean[a.val]'(by rw [torchOccupiedMeans_size]; exact a.isLt)
  (torchGramWithMean row xs mu false, torchGramWithMean row xs mu true)

theorem torchCenteredGrams_map {A B : Type} {p : Nat} (row : B → Fin p → Float)
    (f : A → B) (xs : List A) :
    torchCenteredGrams row (xs.map f) = torchCenteredGrams (fun x => row (f x)) xs := by
  let a := torchCenteredGrams row (xs.map f)
  let b := torchCenteredGrams (fun x => row (f x)) xs
  have hmean (i : Fin p) :
      (torchOccupiedMeans row (xs.map f))[i.val]'(by rw [torchOccupiedMeans_size]; exact i.isLt) =
      (torchOccupiedMeans (fun x => row (f x)) xs)[i.val]'(by rw [torchOccupiedMeans_size]; exact i.isLt) := by
    rw [torchOccupiedMeans_get,torchOccupiedMeans_get,List.length_map,nativeMomentCoordinate_map]
  refine Prod.ext ?_ ?_
  · apply Tensor.ext
    rintro ⟨i,j,⟨⟩⟩
    change Tensor.get2 a.1 i j = Tensor.get2 b.1 i j
    simp only [a,b,torchCenteredGrams,torchGramWithMean,Bool.false_eq_true,ite_false]
    rw [torchCrossMoments_get,torchCrossMoments_get,nativeMomentCoordinate_map]
    simp only [hmean]
  · apply Tensor.ext
    rintro ⟨i,j,⟨⟩⟩
    change Tensor.get2 a.2 i j = Tensor.get2 b.2 i j
    simp only [a,b,torchCenteredGrams,torchGramWithMean,ite_true,
      Tensor.get2_eq_apply,Tensor.get_ofCoordFn,hmean,List.length_map]

/-- Reuse the original centered contraction and output encoding on typed row
references. In particular, centering does not include inserted zero rows. -/
def calendarCenteredExecutor (d : MomentCalendarDomain) {p : Nat}
    (index : Fin p → MomentFieldIndex d.row)
    (finish : List (Tensor Float [p,p] × Tensor Float [p,p]) → Array Float) :
    CalendarNativeOccupied d where
  run read units := finish (units.map (torchCenteredGrams (fun r i => read r (index i))))
  reference units := finish (units.map (torchCenteredGrams (fun r i =>
    momentFieldCoordinate d.row r (index i))))
  map_eq f units := by simp only [List.map_map,Function.comp_def,torchCenteredGrams_map]

def torchCenteredGram {A : Type} {p : Nat} (row : A → Fin p → Float)
    (xs : List A) (between : Bool) : Tensor Float [p,p] :=
  if between then (torchCenteredGrams row xs).2 else (torchCenteredGrams row xs).1

def momentCenteredGramExact {A : Type} {p : Nat} (f : A → Fin p → Rat)
    (xs : List A) (between : Bool) (a b : Fin p) : Rat :=
  let z (x : A) (i : Fin p) :=
    let mu := momentOccupiedMeanExact (fun y => f y i) xs
    if between then mu else f x i - mu
  (xs.map (fun x => z x a * z x b)).sum

/-- Composes the existing centered-coordinate, multiplication and
    reduction certificates. All checks depend only on public bounds. -/
theorem torchWithinGram_bounds {A : Type} {p : Nat} (row : A → Fin p → Float)
    (xs : List A) (a b : Fin p) (n : Nat) (C : Rat) (hC : 0 ≤ C)
    (hs : xs.length ≤ n) (hn : n ≤ 2^53)
    (hb : ∀ x ∈ xs, ∀ i, ∃ q : Rat, decodeFloat (row x i) = some q ∧ |q| ≤ C)
    (hsmall : momentPairwiseFactor n ≤ 1)
    (hlimit : momentPairwiseRange n (MomentBounds.exact C) ≤ momentMaxFinite)
    (hsub : 2*C+momentMeanError n C ≤ momentMaxFinite)
    (prod : MomentBounds)
    (hp : (momentCenteredBounds n C).mul? (momentCenteredBounds n C) = some prod)
    (hprod : momentPairwiseRange n prod ≤ momentMaxFinite) :
    let ideal := momentCenteredGramExact (fun x i => (decodeFloat (row x i)).getD 0) xs false a b
    let budget := prod.reduce n
    budget.Valid ∧ |ideal| ≤ budget.ideal ∧
      ∃ q : Rat, decodeFloat (Tensor.get2 (torchCenteredGram row xs false) a b) = some q ∧
        |q| ≤ budget.rounded ∧ |q-ideal| ≤ budget.error := by
  dsimp only
  let z (x : A) (i : Fin p) := row x i -
    (torchOccupiedMeans row xs)[i.val]'(by rw [torchOccupiedMeans_size]; exact i.isLt)
  let f (x : A) (i : Fin p) := (decodeFloat (row x i)).getD 0 -
    momentOccupiedMeanExact (fun y => (decodeFloat (row y i)).getD 0) xs
  let c := momentCenteredBounds n C
  have hc := momentCenteredBounds_valid n C hC
  have hcoord (x : A) (hx : x ∈ xs) (i : Fin p) :=
    torchCenteredCoordinate_bounds row xs x hx i n C hC hs hn
      (fun y hy => hb y hy i) hsmall hlimit hsub
  have hprodValid := c.mul_valid c prod hc hc hp
  have hrow (x : A) (hx : x ∈ xs) : |f x a*f x b| ≤ prod.ideal ∧
      ∃ q : Rat, decodeFloat (z x a*z x b) = some q ∧
        |q| ≤ prod.rounded ∧ |q-f x a*f x b| ≤ prod.error := by
    obtain ⟨ha,r,hr,hra,hre⟩ := hcoord x hx a
    obtain ⟨hb,s,hs,hsb,hse⟩ := hcoord x hx b
    exact (c.mul_sound c prod hc hc hp (z x a) (z x b) (f x a) (f x b) r s
      hr hs ha hb hra hsb hre hse).2
  rw [show torchCenteredGram row xs false = torchCrossMoments z z xs from rfl,
    torchCrossMoments_get]
  exact prod.reduce_sound n hprodValid xs hs (fun x => z x a*z x b)
    (fun x => f x a*f x b) hrow hsmall hprod

/-- Count-weighted mean products need only two certified multiplications.
    No contraction over repeated means is needed. -/
theorem torchBetweenGram_bounds {A : Type} {p : Nat} (row : A → Fin p → Float)
    (xs : List A) (a b : Fin p) (n : Nat) (C : Rat) (hC : 0 ≤ C)
    (hs : xs.length ≤ n) (hn : n ≤ 2^53)
    (hb : ∀ x ∈ xs, ∀ i, ∃ q : Rat, decodeFloat (row x i) = some q ∧ |q| ≤ C)
    (hsmall : momentPairwiseFactor n ≤ 1)
    (hlimit : momentPairwiseRange n (MomentBounds.exact C) ≤ momentMaxFinite)
    (prod : MomentBounds)
    (hp : (momentMeanBounds n C).mul? (momentMeanBounds n C) = some prod)
    (weighted : MomentBounds) (hw : prod.mul? (MomentBounds.exact (n : Rat)) = some weighted) :
    let ideal := momentCenteredGramExact (fun x i => (decodeFloat (row x i)).getD 0) xs true a b
    weighted.Valid ∧ |ideal| ≤ weighted.ideal ∧
      ∃ q : Rat, decodeFloat (Tensor.get2 (torchCenteredGram row xs true) a b) = some q ∧
        |q| ≤ weighted.rounded ∧ |q-ideal| ≤ weighted.error := by
  dsimp only
  let mu (i : Fin p) :=
    (torchOccupiedMeans row xs)[i.val]'(by rw [torchOccupiedMeans_size]; exact i.isLt)
  let exactMean (i : Fin p) :=
    momentOccupiedMeanExact (fun y => (decodeFloat (row y i)).getD 0) xs
  let c := momentMeanBounds n C
  have hc := momentMeanBounds_valid n C hC
  have hmean (i : Fin p) :
      |exactMean i| ≤ c.ideal ∧ ∃ q : Rat, decodeFloat (mu i) = some q ∧
        |q| ≤ c.rounded ∧ |q-exactMean i| ≤ c.error := by
    exact torchOccupiedMean_bounds row xs i n C hC hs hn
      (fun y hy => hb y hy i) hsmall hlimit
  obtain ⟨ha,r,hr,hra,hre⟩ := hmean a
  obtain ⟨hb',t,ht,htb,hte⟩ := hmean b
  obtain ⟨hv,hm,q,hq,hqr,hqe⟩ := c.mul_sound c prod hc hc hp (mu a) (mu b)
    (exactMean a) (exactMean b) r t hr ht ha hb' hra htb hre hte
  have hcast : xs.length.toUInt64.toNat = xs.length := by
    change xs.length % 2^64 = xs.length
    exact Nat.mod_eq_of_lt ((hs.trans hn).trans_lt (by decide))
  have hcount : decodeFloat xs.length.toUInt64.toFloat = some (xs.length : Rat) := by
    simpa only [hcast] using nativeCount_decode xs.length.toUInt64 (by rw [hcast]; exact hs.trans hn)
  have hN : |(xs.length : Rat)| ≤ (n : Rat) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hs
  have h := prod.step_sound weighted (n : Rat) (Nat.cast_nonneg _) hv hw
    (mu a*mu b) xs.length.toUInt64.toFloat (exactMean a*exactMean b) q
    (xs.length : Rat) hq hcount hm hqr hqe hN
  have hideal : momentCenteredGramExact (fun x i => (decodeFloat (row x i)).getD 0)
      xs true a b = (exactMean a*exactMean b)*(xs.length : Rat) := by
    simp [momentCenteredGramExact,exactMean,mul_comm]
  have hnative : Tensor.get2 (torchCenteredGram row xs true) a b =
      (mu a*mu b)*xs.length.toUInt64.toFloat := by
    change Tensor.get2 (Tensor.ofCoordFn (fun c => (mu c.1 * mu c.2.1) *
      xs.length.toUInt64.toFloat)) a b = _
    simp only [Tensor.get2_eq_apply,Tensor.get_ofCoordFn]
  rw [hideal,hnative]
  exact h

/-- Dispatch the two certificates without reducing dependent local lets. -/
theorem torchCenteredGram_bounds {A : Type} {p : Nat} (row : A → Fin p → Float)
    (xs : List A) (between : Bool) (a b : Fin p) (n : Nat) (C : Rat) (hC : 0 ≤ C)
    (hs : xs.length ≤ n) (hn : n ≤ 2^53)
    (hb : ∀ x ∈ xs, ∀ i, ∃ q : Rat, decodeFloat (row x i) = some q ∧ |q| ≤ C)
    (hsmall : momentPairwiseFactor n ≤ 1)
    (hlimit : momentPairwiseRange n (MomentBounds.exact C) ≤ momentMaxFinite)
    (hsub : 2*C+momentMeanError n C ≤ momentMaxFinite)
    (prod : MomentBounds)
    (hp : (momentCenteredBounds n C).mul? (momentCenteredBounds n C) = some prod)
    (hprod : momentPairwiseRange n prod ≤ momentMaxFinite)
    (meanProd : MomentBounds)
    (hm : (momentMeanBounds n C).mul? (momentMeanBounds n C) = some meanProd)
    (weighted : MomentBounds) (hw : meanProd.mul? (MomentBounds.exact (n : Rat)) = some weighted) :
    let ideal := momentCenteredGramExact (fun x i => (decodeFloat (row x i)).getD 0) xs between a b
    let budget := if between then weighted else prod.reduce n
    budget.Valid ∧ |ideal| ≤ budget.ideal ∧
      ∃ q : Rat, decodeFloat (Tensor.get2 (torchCenteredGram row xs between) a b) = some q ∧
        |q| ≤ budget.rounded ∧ |q-ideal| ≤ budget.error := by
  cases between
  · exact torchWithinGram_bounds row xs a b n C hC hs hn hb hsmall hlimit hsub prod hp hprod
  · exact torchBetweenGram_bounds row xs a b n C hC hs hn hb hsmall hlimit meanProd hm weighted hw

/-- Pool leaf-local scatter and mean Grams, computing each leaf's mean
    and matrices only once. No leaf identity is released. -/
def torchPooledCenteredGrams {A : Type} {p : Nat} (row : A → Fin p → Float)
    (leaves : List (List A)) : Tensor Float [p,p] × Tensor Float [p,p] :=
  let grams := (leaves.map (torchCenteredGrams row)).toArray
  (Tensor.ofCoordFn (fun c => nativeMomentCoordinateArray
      (fun g => Tensor.get2 g.1 c.1 c.2.1) grams),
   Tensor.ofCoordFn (fun c => nativeMomentCoordinateArray
      (fun g => Tensor.get2 g.2 c.1 c.2.1) grams))

def torchPooledCenteredGram {A : Type} {p : Nat} (row : A → Fin p → Float)
    (leaves : List (List A)) (between : Bool) : Tensor Float [p,p] :=
  if between then (torchPooledCenteredGrams row leaves).2
  else (torchPooledCenteredGrams row leaves).1

theorem torchPooledCenteredGram_get {A : Type} {p : Nat} (row : A → Fin p → Float)
    (leaves : List (List A)) (between : Bool) (a b : Fin p) :
    Tensor.get2 (torchPooledCenteredGram row leaves between) a b =
      nativeMomentCoordinate (fun xs => Tensor.get2 (torchCenteredGram row xs between) a b)
        leaves := by
  cases between <;>
    simp only [torchPooledCenteredGram,torchPooledCenteredGrams,torchCenteredGram,
      Bool.false_eq_true,ite_false,ite_true,Tensor.get2_eq_apply,Tensor.get_ofCoordFn] <;>
    exact nativeMomentCoordinate_map _ (torchCenteredGrams row) leaves

/-- The outer reduction reuses the per-leaf numerical certificates.
    The ideal value remains the exact sum, not a Gram of rounded means. -/
theorem torchPooledCenteredGram_bounds {A : Type} {p : Nat} (row : A → Fin p → Float)
    (leaves : List (List A)) (between : Bool) (a b : Fin p) (n : Nat)
    (budget : MomentBounds) (hb : budget.Valid) (hs : leaves.length ≤ n)
    (hrow : ∀ xs ∈ leaves,
      |momentCenteredGramExact (fun x i => (decodeFloat (row x i)).getD 0) xs between a b| ≤
        budget.ideal ∧
      ∃ q : Rat, decodeFloat (Tensor.get2 (torchCenteredGram row xs between) a b) = some q ∧
        |q| ≤ budget.rounded ∧
        |q-momentCenteredGramExact (fun x i => (decodeFloat (row x i)).getD 0) xs between a b| ≤
          budget.error)
    (hsmall : momentPairwiseFactor n ≤ 1)
    (hlimit : momentPairwiseRange n budget ≤ momentMaxFinite) :
    let ideal := (leaves.map (fun xs =>
      momentCenteredGramExact (fun x i => (decodeFloat (row x i)).getD 0) xs between a b)).sum
    (budget.reduce n).Valid ∧ |ideal| ≤ (budget.reduce n).ideal ∧
      ∃ q : Rat, decodeFloat (Tensor.get2 (torchPooledCenteredGram row leaves between) a b) = some q ∧
        |q| ≤ (budget.reduce n).rounded ∧ |q-ideal| ≤ (budget.reduce n).error := by
  dsimp only
  rw [torchPooledCenteredGram_get]
  exact budget.reduce_sound n hb leaves hs _ _ hrow hsmall hlimit

/-- Three pooled nested scatter modes. Only the outer mean product is
    needed at the root; there is no root residual contraction. -/
def torchNestedGrams {A : Type} {p : Nat} (row : A → Fin p → Float)
    (leaves : List (List A)) :
    Tensor Float [p,p] × Tensor Float [p,p] × Tensor Float [p,p] :=
  let pooled := torchPooledCenteredGrams row leaves
  let xs := leaves.flatten
  let mean := torchOccupiedMeans row xs
  let mu (i : Fin p) := mean[i.val]'(by rw [torchOccupiedMeans_size]; exact i.isLt)
  let outer := torchGramWithMean row xs mu true
  (pooled.1,Tensor.ofCoordFn (fun c =>
    Tensor.get2 pooled.2 c.1 c.2.1 - Tensor.get2 outer c.1 c.2.1),outer)

theorem torchNestedGrams_get {A : Type} {p : Nat} (row : A → Fin p → Float)
    (leaves : List (List A)) (a b : Fin p) :
    Tensor.get2 (torchNestedGrams row leaves).1 a b =
        Tensor.get2 (torchPooledCenteredGram row leaves false) a b ∧
    Tensor.get2 (torchNestedGrams row leaves).2.1 a b =
        Tensor.get2 (torchPooledCenteredGram row leaves true) a b -
          Tensor.get2 (torchCenteredGram row leaves.flatten true) a b ∧
    Tensor.get2 (torchNestedGrams row leaves).2.2 a b =
        Tensor.get2 (torchCenteredGram row leaves.flatten true) a b := by
  refine ⟨rfl,?_,rfl⟩
  simp only [torchNestedGrams,Tensor.get2_eq_apply,Tensor.get_ofCoordFn,
    torchPooledCenteredGram,torchCenteredGram,torchCenteredGrams,ite_true]

/-- The middle mode uses the actual subtraction schedule with the same
    absolute error envelope as an addition of the two Gram operands. -/
theorem torchNestedBetweenGram_bounds {A : Type} {p : Nat} (row : A → Fin p → Float)
    (leaves : List (List A)) (a b : Fin p) (n : Nat)
    (leaf root budget : MomentBounds) (hl : leaf.Valid) (hs : leaves.length ≤ n)
    (hrow : ∀ xs ∈ leaves,
      |momentCenteredGramExact (fun x i => (decodeFloat (row x i)).getD 0) xs true a b| ≤
        leaf.ideal ∧
      ∃ q : Rat, decodeFloat (Tensor.get2 (torchCenteredGram row xs true) a b) = some q ∧
        |q| ≤ leaf.rounded ∧
        |q-momentCenteredGramExact (fun x i => (decodeFloat (row x i)).getD 0) xs true a b| ≤
          leaf.error)
    (hroot : root.Valid ∧
      |momentCenteredGramExact (fun x i => (decodeFloat (row x i)).getD 0)
        leaves.flatten true a b| ≤ root.ideal ∧
      ∃ q : Rat, decodeFloat (Tensor.get2 (torchCenteredGram row leaves.flatten true) a b) = some q ∧
        |q| ≤ root.rounded ∧
        |q-momentCenteredGramExact (fun x i => (decodeFloat (row x i)).getD 0)
          leaves.flatten true a b| ≤ root.error)
    (hsmall : momentPairwiseFactor n ≤ 1)
    (hlimit : momentPairwiseRange n leaf ≤ momentMaxFinite)
    (hbudget : (leaf.reduce n).add? root = some budget) :
    let f (x : A) (i : Fin p) := (decodeFloat (row x i)).getD 0
    let ideal := (leaves.map (fun xs => momentCenteredGramExact f xs true a b)).sum -
      momentCenteredGramExact f leaves.flatten true a b
    budget.Valid ∧ |ideal| ≤ budget.ideal ∧
      ∃ q : Rat, decodeFloat (Tensor.get2 (torchNestedGrams row leaves).2.1 a b) = some q ∧
        |q| ≤ budget.rounded ∧ |q-ideal| ≤ budget.error := by
  dsimp only
  rw [(torchNestedGrams_get row leaves a b).2.1]
  obtain ⟨hp,hi,r,hr,hm,he⟩ :=
    torchPooledCenteredGram_bounds row leaves true a b n leaf hl hs hrow hsmall hlimit
  obtain ⟨hv,hj,s,ht,hn,hf⟩ := hroot
  exact (leaf.reduce n).sub_sound root budget hp hv hbudget _ _ _ _ r s
    hr ht hi hj hm hn he hf

/-- Reindex a list reduction without relying on elaborator composition matching. -/
private theorem momentListMap_sum {A : Type} (xs : List A) (f : A → Rat) :
    (xs.map f).sum = ∑ i : Fin xs.length, f xs[i.val] := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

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
    rw [momentListMap_sum]
    simp

theorem momentCenteredGramExact_eq_mode {A : Type} {p : Nat}
    (f : A → Fin p → Rat) (xs : List A) (between : Bool) (a b : Fin p) :
    momentCenteredGramExact f xs between a b =
      momentModeGram (fun _ : Fin xs.length => 1)
        (fun i j => if between then momentWeightedMean (fun _ : Fin xs.length => 1)
          (fun l k => f xs[l.val] k) j else f xs[i.val] j -
          momentWeightedMean (fun _ : Fin xs.length => 1) (fun l k => f xs[l.val] k) j) a b := by
  unfold momentCenteredGramExact momentModeGram momentModeCross
  simp only [momentOccupiedMeanExact_eq_weighted,one_mul]
  exact momentListMap_sum xs _

/-- Reindex a rectangular tensor in row-major order. -/
theorem momentProduct_sum {p q : Nat} (f : Fin p → Fin q → Rat) :
    (List.ofFn (fun i : Fin (p*q) =>
      f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)).sum =
      ∑ a, ∑ b, f a b := by
  rw [List.sum_ofFn]
  calc
    _ = ∑ j : Fin p × Fin q, f j.1 j.2 :=
      finProdFinEquiv.symm.sum_comp (fun j => f j.1 j.2)
    _ = _ := Fintype.sum_prod_type _

/-- Flatten the two scatter modes in within, between order. -/
def momentCenteredIndex {p : Nat} (i : Fin (2*(p*p))) : Bool × Fin p × Fin p :=
  let j := finProdFinEquiv.symm i
  let ab := finProdFinEquiv.symm j.2
  (j.1.val == 1,ab.1,ab.2)

theorem momentCentered_sum {p : Nat} (f : Bool → Fin p → Fin p → Rat) :
    (List.ofFn (fun i : Fin (2*(p*p)) =>
      f (momentCenteredIndex i).1 (momentCenteredIndex i).2.1
        (momentCenteredIndex i).2.2)).sum =
      (∑ a, ∑ b, f false a b)+(∑ a, ∑ b, f true a b) := by
  change (List.ofFn (fun i : Fin (2*(p*p)) =>
    f ((finProdFinEquiv.symm i).1.val == 1)
      (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).1
      (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).2)).sum = _
  rw [momentProduct_sum (fun (k : Fin 2) (j : Fin (p*p)) =>
    f (k.val == 1) (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)]
  simp only [Fin.sum_univ_two]
  change (∑ j : Fin (p*p), f false (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) +
    (∑ j : Fin (p*p), f true (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) = _
  rw [← List.sum_ofFn,← List.sum_ofFn,
    momentProduct_sum (f false),momentProduct_sum (f true)]

/-- Compact centered scatter retains one triangle per enabled mode,
    in within, between order. -/
def momentCenteredCompactIndices (p : Nat)
    (enabled : Bool → Bool := fun _ => true) : List (Bool × Fin p × Fin p) :=
  [false,true].flatMap fun k =>
    if enabled k then
      triangularTerms (fun a => (k,a,a)) (fun a b => (k,a,b))
        (List.ofFn (fun i : Fin p => i))
    else []

/-- Weighted full-matrix reference energy for the physical layout. -/
def momentCenteredEnergy {p : Nat} (a : Bool → Rat)
    (g : Bool → Fin p → Fin p → Rat) : Rat :=
  (List.ofFn (fun i : Fin (2*(p*p)) =>
    (a (momentCenteredIndex i).1 *
      g (momentCenteredIndex i).1 (momentCenteredIndex i).2.1
        (momentCenteredIndex i).2.2)^2)).sum

theorem momentCenteredEnergy_le {p : Nat} (a : Bool → Rat)
    (g : Bool → Fin p → Fin p → Rat) (M : Rat)
    (hM : ∀ k, (a k)^2 ≤ M) :
    momentCenteredEnergy a g ≤ M*momentCenteredEnergy (fun _ => 1) g := by
  unfold momentCenteredEnergy
  rw [List.sum_ofFn,List.sum_ofFn,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [one_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (hM (momentCenteredIndex i).1) (sq_nonneg _)

/-- Each retained triangle contracts the corresponding weighted full
    matrix. Disabled modes contribute no physical coordinates. -/
theorem momentCenteredCompact_weighted_energy_le {p : Nat}
    (g : Bool → Fin p → Fin p → Rat) (a s : Bool → Rat)
    (enabled : Bool → Bool) (hs : ∀ k, (s k)^2 ≤ 2*(a k)^2)
    (hsym : ∀ k i j, g k i j = g k j i) :
    ((momentCenteredCompactIndices p enabled).map (fun j =>
      (g j.1 j.2.1 j.2.2 *
        (if j.2.1 = j.2.2 then a j.1 else s j.1))^2)).sum ≤
      momentCenteredEnergy a g := by
  let energy (j : Bool × Fin p × Fin p) :=
    (g j.1 j.2.1 j.2.2*(if j.2.1 = j.2.2 then a j.1 else s j.1))^2
  have hmode (k : Bool) :
      ((if enabled k then
        triangularTerms (fun i : Fin p => (k,i,i)) (fun i j => (k,i,j))
          (List.ofFn (fun i : Fin p => i))
        else []).map energy).sum ≤
      ∑ i, ∑ j, (a k*g k i j)^2 := by
    by_cases he : enabled k
    · simp only [he,ite_true]
      have h := triangularEnergy_le (fun i : Fin p => (k,i,i))
        (fun i j => (k,i,j)) energy (fun i j => (a k*g k i j)^2)
        (List.ofFn (fun i : Fin p => i))
        (fun i j => by rw [hsym k i j])
        (fun i => by simp [energy,mul_comm])
        (fun i j => by
          by_cases hij : i = j
          · simp only [energy,hij,ite_true,mul_comm (g k j j)]
            nlinarith only [sq_nonneg (a k*g k j j)]
          · simp only [energy,hij,ite_false,mul_pow]
            have h := mul_le_mul_of_nonneg_left (hs k) (sq_nonneg (g k i j))
            linarith only [h])
      simpa only [List.map_ofFn,Function.comp_def,List.sum_ofFn] using h
    · simp only [he]
      positivity
  unfold momentCenteredEnergy
  rw [momentCentered_sum (fun k i j => (a k*g k i j)^2)]
  change ((momentCenteredCompactIndices p enabled).map energy).sum ≤ _
  unfold momentCenteredCompactIndices
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.sum_append]
  exact add_le_add (hmode false) (hmode true)

theorem momentCenteredCompact_energy_le {p : Nat}
    (g : Bool → Fin p → Fin p → Rat) (s : Rat) (hs : s^2 ≤ 2)
    (hsym : ∀ k a b, g k a b = g k b a) :
    ((momentCenteredCompactIndices p).map (fun j =>
      (if j.2.1 = j.2.2 then g j.1 j.2.1 j.2.2
       else g j.1 j.2.1 j.2.2*s)^2)).sum ≤
      (List.ofFn (fun i : Fin (2*(p*p)) =>
        (g (momentCenteredIndex i).1 (momentCenteredIndex i).2.1
          (momentCenteredIndex i).2.2)^2)).sum := by
  have h := momentCenteredCompact_weighted_energy_le g (fun _ => 1) (fun _ => s)
    (fun _ => true) (fun _ => by simpa using hs) hsym
  have he (j : Bool × Fin p × Fin p) :
      g j.1 j.2.1 j.2.2*(if j.2.1 = j.2.2 then (1 : Rat) else s) =
        if j.2.1 = j.2.2 then g j.1 j.2.1 j.2.2 else g j.1 j.2.1 j.2.2*s := by
    split <;> simp
  simpa only [he,momentCenteredEnergy,one_mul] using h

theorem momentCenteredGramExact_symm {A : Type} {p : Nat}
    (f : A → Fin p → Rat) (xs : List A) (k : Bool) (a b : Fin p) :
    momentCenteredGramExact f xs k a b = momentCenteredGramExact f xs k b a := by
  unfold momentCenteredGramExact
  dsimp only
  congr 1
  apply List.map_congr_left
  intro x _
  exact mul_comm _ _

/-- Within and between scatter sum to the uncentered Gram, including
    the empty occupied list. -/
theorem momentCenteredGramExact_split {A : Type} {p : Nat}
    (f : A → Fin p → Rat) (xs : List A) (a b : Fin p) :
    momentCenteredGramExact f xs false a b + momentCenteredGramExact f xs true a b =
      (xs.map (fun x => f x a*f x b)).sum := by
  rw [momentCenteredGramExact_eq_mode,momentCenteredGramExact_eq_mode,momentListMap_sum]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  simpa only [momentModeGram,momentModeCross,one_mul] using
    momentWeightedCenter_gram_split (fun _ : Fin xs.length => 1)
      (fun i k => f xs[i.val] k) (fun _ => by decide) a b

/-- Conceptual rows for the two leaf-local modes, used only in the ideal
    geometry. The native kernel pools per-leaf Grams directly. -/
def momentNestedModeRows {A : Type} {p : Nat} (f : A → Fin p → Rat)
    (leaves : List (List A)) (between : Bool) : List (Fin p → Rat) :=
  leaves.flatMap fun xs => xs.map fun x i =>
    let mu := momentOccupiedMeanExact (fun y => f y i) xs
    if between then mu else f x i-mu

theorem momentNestedModeRows_length {A : Type} {p : Nat} (f : A → Fin p → Rat)
    (leaves : List (List A)) (between : Bool) :
    (momentNestedModeRows f leaves between).length = leaves.flatten.length := by
  induction leaves with
  | nil => rfl
  | cons xs leaves ih =>
    change (xs.map _ ++ momentNestedModeRows f leaves between).length =
      (xs ++ leaves.flatten).length
    simp only [List.length_append,List.length_map,ih]

theorem momentNestedModeRows_gram {A : Type} {p : Nat} (f : A → Fin p → Rat)
    (leaves : List (List A)) (between : Bool) (a b : Fin p) :
    ((momentNestedModeRows f leaves between).map (fun z => z a*z b)).sum =
      (leaves.map (fun xs => momentCenteredGramExact f xs between a b)).sum := by
  induction leaves with
  | nil => rfl
  | cons xs leaves ih =>
    change ((xs.map _ ++ momentNestedModeRows f leaves between).map
      (fun z : Fin p → Rat => z a*z b)).sum =
      momentCenteredGramExact f xs between a b +
        (leaves.map (fun xs => momentCenteredGramExact f xs between a b)).sum
    rw [List.map_append,List.sum_append,ih]
    simp only [List.map_map,Function.comp_def,momentCenteredGramExact]

theorem momentOccupiedMeanExact_mass_mul {A : Type} {p : Nat}
    (f : A → Fin p → Rat) (xs : List A) (a : Fin p) :
    (xs.length : Rat)*momentOccupiedMeanExact (fun x => f x a) xs =
      (xs.map (fun x => f x a)).sum := by
  rw [momentOccupiedMeanExact_eq_weighted,momentListMap_sum]
  simpa using momentWeightedMean_mass_mul (fun _ : Fin xs.length => (1 : Rat))
    (fun i j => f xs[i.val] j) (fun _ => by decide) a

/-- Repeating exact leaf means conceptually preserves the first moments,
    even when leaves have unequal lengths or are empty. -/
theorem momentNestedMeanRows_sum {A : Type} {p : Nat} (f : A → Fin p → Rat)
    (leaves : List (List A)) (a : Fin p) :
    ((momentNestedModeRows f leaves true).map (fun z => z a)).sum =
      (leaves.flatten.map (fun x => f x a)).sum := by
  induction leaves with
  | nil => rfl
  | cons xs leaves ih =>
    change ((xs.map _ ++ momentNestedModeRows f leaves true).map (fun z : Fin p → Rat => z a)).sum =
      ((xs ++ leaves.flatten).map (fun x => f x a)).sum
    rw [List.map_append,List.map_append,List.sum_append,List.sum_append,ih]
    congr 1
    rw [List.map_map]
    change (xs.map (fun _ => momentOccupiedMeanExact (fun y => f y a) xs)).sum = _
    rw [momentListMap_sum]
    simpa [nsmul_eq_mul] using momentOccupiedMeanExact_mass_mul f xs a

theorem momentNestedMeanRows_mean {A : Type} {p : Nat} (f : A → Fin p → Rat)
    (leaves : List (List A)) (a : Fin p) :
    momentOccupiedMeanExact (fun z => z a) (momentNestedModeRows f leaves true) =
      momentOccupiedMeanExact (fun x => f x a) leaves.flatten := by
  unfold momentOccupiedMeanExact
  rw [momentNestedMeanRows_sum,momentNestedModeRows_length]

/-- The three-mode exact statistic evaluated by pooled leaf Grams and
    the outer mean Gram. The middle mode is an ordinary centered Gram
    of the conceptual mass-weighted leaf mean rows. -/
theorem momentNestedListBetweenGram_eq {A : Type} {p : Nat} (f : A → Fin p → Rat)
    (leaves : List (List A)) (a b : Fin p) :
    (leaves.map (fun xs => momentCenteredGramExact f xs true a b)).sum -
      momentCenteredGramExact f leaves.flatten true a b =
      momentCenteredGramExact (fun z => z) (momentNestedModeRows f leaves true) false a b := by
  have houter : momentCenteredGramExact (fun z => z) (momentNestedModeRows f leaves true)
      true a b = momentCenteredGramExact f leaves.flatten true a b := by
    simp only [momentCenteredGramExact,ite_true,momentNestedMeanRows_mean]
    rw [momentListMap_sum,momentListMap_sum]
    simp [momentNestedModeRows_length]
  have h := momentCenteredGramExact_split (fun z => z)
    (momentNestedModeRows f leaves true) a b
  rw [houter,momentNestedModeRows_gram] at h
  linarith only [h]

/-- Exact three-mode statistic of a ragged nested unit, in within-leaf,
    between-leaf and outer-mean order. -/
def momentNestedListGram {A : Type} {p : Nat} (f : A → Fin p → Rat)
    (leaves : List (List A)) (k : Fin 3) (a b : Fin p) : Rat :=
  if k.val = 0 then (leaves.map (fun xs => momentCenteredGramExact f xs false a b)).sum
  else if k.val = 1 then
    (leaves.map (fun xs => momentCenteredGramExact f xs true a b)).sum -
      momentCenteredGramExact f leaves.flatten true a b
  else momentCenteredGramExact f leaves.flatten true a b

/-- Proof-only feature rows for the three PSD modes. -/
def momentNestedListRows {A : Type} {p : Nat} (f : A → Fin p → Rat)
    (leaves : List (List A)) (k : Fin 3) : List (Fin p → Rat) :=
  if k.val = 0 then momentNestedModeRows f leaves false
  else if k.val = 1 then
    let xs := momentNestedModeRows f leaves true
    xs.map (fun x a => x a - momentOccupiedMeanExact (fun z => z a) xs)
  else leaves.flatten.map (fun _ a => momentOccupiedMeanExact (fun x => f x a) leaves.flatten)

theorem momentNestedListGram_eq_rows {A : Type} {p : Nat}
    (f : A → Fin p → Rat) (leaves : List (List A)) (k : Fin 3) (a b : Fin p) :
    momentNestedListGram f leaves k a b =
      ((momentNestedListRows f leaves k).map (fun z => z a*z b)).sum := by
  unfold momentNestedListGram momentNestedListRows
  split
  · exact (momentNestedModeRows_gram f leaves false a b).symm
  · split
    · rw [momentNestedListBetweenGram_eq]
      simp only [momentCenteredGramExact,Bool.false_eq_true,ite_false,List.map_map,Function.comp_def]
    · simp only [momentCenteredGramExact,ite_true,List.map_map,Function.comp_def]

/-- Each input row contributes its energy to exactly the three pooled
    modes combined, including when a leaf is empty. -/
theorem momentNestedListGram_split {A : Type} {p : Nat} (f : A → Fin p → Rat)
    (leaves : List (List A)) (a b : Fin p) :
    (∑ k : Fin 3, momentNestedListGram f leaves k a b) =
      (leaves.flatten.map (fun x => f x a*f x b)).sum := by
  have h (zs : List (List A)) :
      (zs.map (fun xs => momentCenteredGramExact f xs false a b)).sum +
      (zs.map (fun xs => momentCenteredGramExact f xs true a b)).sum =
        (zs.flatten.map (fun x => f x a*f x b)).sum := by
    induction zs with
    | nil => simp
    | cons xs zs ih =>
      simp only [List.map_cons,List.sum_cons,List.flatten_cons,List.map_append,List.sum_append]
      linarith only [ih,momentCenteredGramExact_split f xs a b]
  rw [Fin.sum_univ_succ,Fin.sum_univ_two]
  change (leaves.map (fun xs => momentCenteredGramExact f xs false a b)).sum +
    ((leaves.map (fun xs => momentCenteredGramExact f xs true a b)).sum -
      momentCenteredGramExact f leaves.flatten true a b +
      momentCenteredGramExact f leaves.flatten true a b) = _
  linarith only [h leaves]

/-- Reuse ordinary Gram energy and inner-product certificates on the
    conceptual rows; no rectangular padding is required. -/
theorem momentNestedListGram_joint_energy_le {A : Type} {p : Nat}
    (f : A → Fin p → Rat) (leaves : List (List A)) (C : Rat) (hC : 0 ≤ C)
    (hx : (∑ a, (leaves.flatten.map (fun x => (f x a)^2)).sum) ≤ C) :
    (∑ k : Fin 3, ∑ a, ∑ b, (momentNestedListGram f leaves k a b)^2) ≤ C^2 := by
  let rows (k : Fin 3) := momentNestedListRows f leaves k
  let w (k : Fin 3) (_ : Fin (rows k).length) : Rat := 1
  let z (k : Fin 3) (i : Fin (rows k).length) (a : Fin p) := (rows k)[i.val] a
  have hg (k : Fin 3) (a b : Fin p) :
      momentNestedListGram f leaves k a b = momentModeGram (w k) (z k) a b := by
    rw [momentNestedListGram_eq_rows,momentListMap_sum]
    simp only [momentModeGram,momentModeCross,w,z,rows,one_mul]
  let T (k : Fin 3) := momentModeTrace (w k) (z k)
  have hn (k : Fin 3) : 0 ≤ T k := momentModeTrace_nonneg _ _ (fun _ => by decide)
  have ht : (∑ k, T k) ≤ C := by
    have hdiag (k : Fin 3) : T k = ∑ a, momentNestedListGram f leaves k a a := by
      simp only [hg]
      exact momentModeTrace_eq_gram _ _
    simp only [hdiag]
    rw [Finset.sum_comm]
    simp only [momentNestedListGram_split,pow_two] at hx ⊢
    exact hx
  calc
    _ ≤ ∑ k, (T k)^2 := by
      apply Finset.sum_le_sum
      intro k _
      simp only [hg,T]
      exact momentModeGram_energy_le _ _ (fun _ => by decide)
    _ ≤ (∑ k, T k)^2 := Finset.sum_sq_le_sq_sum_of_nonneg (fun k _ => hn k)
    _ ≤ C^2 := (sq_le_sq₀ (Finset.sum_nonneg (fun k _ => hn k)) hC).mpr ht

theorem momentNestedListGram_joint_replacement_le {A : Type} {p : Nat}
    (f : A → Fin p → Rat) (xs ys : List (List A)) (C : Rat) (hC : 0 ≤ C)
    (hx : (∑ a, (xs.flatten.map (fun x => (f x a)^2)).sum) ≤ C)
    (hy : (∑ a, (ys.flatten.map (fun x => (f x a)^2)).sum) ≤ C) :
    (∑ k : Fin 3, ∑ a, ∑ b,
      (momentNestedListGram f xs k a b-momentNestedListGram f ys k a b)^2) ≤ 2*C^2 := by
  have hinner (k : Fin 3) : 0 ≤ ∑ a, ∑ b,
      momentNestedListGram f xs k a b*momentNestedListGram f ys k a b := by
    let x := momentNestedListRows f xs k
    let y := momentNestedListRows f ys k
    have h (zs : List (List A)) (a b : Fin p) :
        momentNestedListGram f zs k a b =
          momentModeGram (fun _ : Fin (momentNestedListRows f zs k).length => 1)
            (fun i j => (momentNestedListRows f zs k)[i.val] j) a b := by
      rw [momentNestedListGram_eq_rows,momentListMap_sum]
      simp only [momentModeGram,momentModeCross,one_mul]
    simp only [h]
    exact momentModeGram_inner_nonneg (fun _ : Fin x.length => 1)
      (fun _ : Fin y.length => 1) (fun i a => x[i.val] a) (fun i a => y[i.val] a)
      (fun _ => by decide) (fun _ => by decide)
  have hi := Finset.sum_nonneg (fun k (_ : k ∈ (Finset.univ : Finset (Fin 3))) => hinner k)
  have h1 := momentNestedListGram_joint_energy_le f xs C hC hx
  have h2 := momentNestedListGram_joint_energy_le f ys C hC hy
  simp only [sub_sq,mul_assoc,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [h1,h2,hi]

/-- The mean Gram changes by the outer product of the inserted row
    minus the rank-one within-scatter update. -/
theorem momentCenteredGramExact_cons_between {A : Type} {p : Nat}
    (f : A → Fin p → Rat) (r : A) (xs : List A) (a b : Fin p) :
    let mu (i : Fin p) := momentOccupiedMeanExact (fun x => f x i) xs
    momentCenteredGramExact f (r::xs) true a b -
      momentCenteredGramExact f xs true a b =
        f r a*f r b - (xs.length : Rat)/((xs.length : Rat)+1)*
          (f r a-mu a)*(f r b-mu b) := by
  dsimp only
  have hb (ys : List A) : momentCenteredGramExact f ys true a b =
      (ys.length : Rat) *
        (momentOccupiedMeanExact (fun y => f y a) ys *
          momentOccupiedMeanExact (fun y => f y b) ys) := by
    unfold momentCenteredGramExact
    simp only [ite_true]
    rw [momentListMap_sum]
    simp [nsmul_eq_mul]
  rw [hb,hb]
  cases xs with
  | nil => simp [momentOccupiedMeanExact]
  | cons x xs =>
    have hm : max 1 (x::xs).length = (x::xs).length := by simp
    have hm' : max 1 (r::x::xs).length = (r::x::xs).length := by simp
    unfold momentOccupiedMeanExact
    rw [hm,hm']
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have hn : (xs.length : Rat)+1 ≠ 0 := by positivity
    have hn1 : (xs.length : Rat)+1+1 ≠ 0 := by positivity
    field_simp [hn,hn1]
    ring

theorem momentCenteredGramExact_cons_within {A : Type} {p : Nat}
    (f : A → Fin p → Rat) (r : A) (xs : List A) (a b : Fin p) :
    let mu (i : Fin p) := momentOccupiedMeanExact (fun x => f x i) xs
    momentCenteredGramExact f (r::xs) false a b -
      momentCenteredGramExact f xs false a b =
        (xs.length : Rat)/((xs.length : Rat)+1)*(f r a-mu a)*(f r b-mu b) := by
  dsimp only
  have h := momentCenteredGramExact_cons_between f r xs a b
  have hn := momentCenteredGramExact_split f (r::xs) a b
  have ho := momentCenteredGramExact_split f xs a b
  simp only [List.map_cons,List.sum_cons] at hn
  linarith only [h,hn,ho]

/-- Separate local energy bounds retain the public interpolation weight.
    The within update has norm at most 4wQ; the between update has norm
    at most (1+2w)Q. -/
theorem momentCenteredUpdate_modes_energy_le {p : Nat} (x mu : Fin p → Rat)
    (Q w : Rat) (hQ : 0 ≤ Q) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hx : (∑ a, (x a)^2) ≤ Q) (hm : (∑ a, (mu a)^2) ≤ Q) :
    let u (a b : Fin p) := w*(x a-mu a)*(x b-mu b)
    (∑ a, ∑ b, (u a b)^2) ≤ (4*w*Q)^2 ∧
      (∑ a, ∑ b, (x a*x b-u a b)^2) ≤ ((1+2*w)*Q)^2 := by
  dsimp only
  let z (a : Fin p) := x a-mu a
  let Z := ∑ a, (z a)^2
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hZ : Z ≤ 4*Q := by
    calc
      Z ≤ ∑ a, (2*(x a)^2+2*(mu a)^2) := by
        apply Finset.sum_le_sum
        intro a _
        dsimp [z]
        nlinarith only [sq_nonneg (x a+mu a)]
      _ ≤ 4*Q := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
        linarith only [hx,hm]
  have hu : (∑ a, ∑ b, (w*z a*z b)^2) ≤ (4*w*Q)^2 := by
    have hz : w*Z ≤ w*(4*Q) := mul_le_mul_of_nonneg_left hZ hw
    have hsq := (sq_le_sq₀ (mul_nonneg hw hZ0)
      (by positivity : 0 ≤ w*(4*Q))).mpr hz
    simp only [mul_pow,← Finset.mul_sum,← Finset.sum_mul]
    change w^2*Z*Z ≤ _
    nlinarith only [hsq]
  have outer (u v : Fin p → Rat) (hu : (∑ a, (u a)^2) ≤ Q)
      (hv : (∑ a, (v a)^2) ≤ Q) :
      (∑ a, ∑ b, (u a*v b)^2) ≤ Q^2 := by
    simp only [mul_pow,← Finset.mul_sum,← Finset.sum_mul]
    simpa only [pow_two] using mul_le_mul hu hv
      (Finset.sum_nonneg (fun a _ => sq_nonneg (v a))) hQ
  let v (a b : Fin p) := x a*x b
  let s (a b : Fin p) := x a*mu b + mu a*x b - mu a*mu b
  have hs : (∑ a, ∑ b, (s a b)^2) ≤ 9*Q^2 := by
    calc
      _ ≤ ∑ a, ∑ b, 3*((x a*mu b)^2+(mu a*x b)^2+(mu a*mu b)^2) := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro b _
        dsimp [s]
        nlinarith only [sq_nonneg (x a*mu b-mu a*x b),
          sq_nonneg (x a*mu b+mu a*mu b),sq_nonneg (mu a*x b+mu a*mu b)]
      _ ≤ _ := by
        simp only [Finset.sum_add_distrib,← Finset.mul_sum]
        linarith only [outer x mu hx hm,outer mu x hm hx,outer mu mu hm hm]
  have hb : (∑ a, ∑ b, (x a*x b-w*z a*z b)^2) ≤ ((1+2*w)*Q)^2 := by
    have h1w : 0 ≤ 1-w := sub_nonneg.mpr hw1
    calc
      _ ≤ ∑ a, ∑ b, (1+2*w)*((1-w)*(v a b)^2+(w/3)*(s a b)^2) := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro b _
        have he : x a*x b-w*z a*z b = (1-w)*v a b+w*s a b := by
          dsimp [z,v,s]
          ring
        rw [he]
        nlinarith only [mul_nonneg (mul_nonneg hw h1w) (sq_nonneg (3*v a b-s a b))]
      _ = (1+2*w)*((1-w)*(∑ a, ∑ b, (v a b)^2)+(w/3)*(∑ a, ∑ b, (s a b)^2)) := by
        simp only [← Finset.mul_sum,Finset.sum_add_distrib]
      _ ≤ (1+2*w)*((1-w)*Q^2+(w/3)*(9*Q^2)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left (outer x x hx hx) h1w)
            (mul_le_mul_of_nonneg_left hs (by positivity))) (by positivity)
      _ = _ := by ring
  exact ⟨hu,hb⟩

/-- The original uniform bound is the unweighted specialization. -/
theorem momentCenteredUpdate_energy_le {p : Nat} (x mu : Fin p → Rat)
    (Q w : Rat) (hQ : 0 ≤ Q) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hx : (∑ a, (x a)^2) ≤ Q) (hm : (∑ a, (mu a)^2) ≤ Q) :
    let u (a b : Fin p) := w*(x a-mu a)*(x b-mu b)
    (∑ a, ∑ b, (u a b)^2) +
      (∑ a, ∑ b, (x a*x b-u a b)^2) ≤ 25*Q^2 := by
  dsimp only
  obtain ⟨hu,hb⟩ := momentCenteredUpdate_modes_energy_le x mu Q w hQ hw hw1 hx hm
  have h1 : (4*w*Q)^2 ≤ (4*Q)^2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hw1) hQ]
  have h2 : ((1+2*w)*Q)^2 ≤ (3*Q)^2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hw1) hQ]
  nlinarith only [hu,hb,h1,h2]

/-- The occupied mean of rows in a common L2 ball remains in that ball. -/
theorem momentOccupiedMean_energy_le {A : Type} {p : Nat}
    (f : A → Fin p → Rat) (xs : List A) (Q : Rat) (hQ : 0 ≤ Q)
    (hx : ∀ x ∈ xs, (∑ a, (f x a)^2) ≤ Q) :
    (∑ a, (momentOccupiedMeanExact (fun x => f x a) xs)^2) ≤ Q := by
  cases xs with
  | nil => simpa [momentOccupiedMeanExact] using hQ
  | cons x xs =>
    let ys := x::xs
    let w (_ : Fin ys.length) : Rat := 1
    let z (i : Fin ys.length) (a : Fin p) := f ys[i.val] a
    let mu (a : Fin p) := momentOccupiedMeanExact (fun x => f x a) ys
    have hm (a : Fin p) : momentWeightedMean w z a = mu a :=
      (momentOccupiedMeanExact_eq_weighted f ys a).symm
    have ht := momentWeightedCenter_trace_split w z (fun _ => by decide)
    have hn := momentModeTrace_nonneg w
      (fun i a => z i a - momentWeightedMean w z a) (fun _ => by decide)
    have hu : momentModeTrace w (fun _ a => momentWeightedMean w z a) ≤
        momentModeTrace w z := by linarith only [ht,hn]
    have hb : momentModeTrace w z ≤ (ys.length : Rat)*Q := by
      unfold momentModeTrace
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ _ : Fin ys.length, Q := by
          apply Finset.sum_le_sum
          intro i _
          simpa only [w,one_mul,z] using hx ys[i.val] (List.getElem_mem i.isLt)
        _ = _ := by simp
    have hc : momentModeTrace w (fun _ a => momentWeightedMean w z a) =
        (ys.length : Rat)*(∑ a, (mu a)^2) := by
      unfold momentModeTrace
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp [w,hm]
    have hn' : 0 < (ys.length : Rat) := by dsimp [ys]; positivity
    change (∑ a, (mu a)^2) ≤ Q
    have hle : (ys.length : Rat)*(∑ a, (mu a)^2) ≤ (ys.length : Rat)*Q := by
      rw [← hc]
      exact hu.trans hb
    by_contra! hbad
    exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_left hbad hn')

/-- The exact centered Gram depends only on the occupied multiset. -/
theorem momentCenteredGramExact_perm {A : Type} {p : Nat}
    (f : A → Fin p → Rat) {xs ys : List A} (h : xs.Perm ys)
    (k : Bool) (a b : Fin p) :
    momentCenteredGramExact f xs k a b = momentCenteredGramExact f ys k a b := by
  have hm (i : Fin p) : momentOccupiedMeanExact (fun x => f x i) xs =
      momentOccupiedMeanExact (fun x => f x i) ys := by
    unfold momentOccupiedMeanExact
    rw [h.length_eq,(h.map (fun x => f x i)).sum_eq]
  unfold momentCenteredGramExact
  simp only [hm]
  exact (h.map _).sum_eq

theorem momentCenteredGramExact_cons_energy_le {A : Type} {p : Nat}
    (f : A → Fin p → Rat) (r : A) (xs : List A) (Q : Rat) (hQ : 0 ≤ Q)
    (hr : (∑ a, (f r a)^2) ≤ Q)
    (hx : ∀ x ∈ xs, (∑ a, (f x a)^2) ≤ Q) :
    (List.ofFn (fun i : Fin (2*(p*p)) =>
      (momentCenteredGramExact f (r::xs) (momentCenteredIndex i).1
        (momentCenteredIndex i).2.1 (momentCenteredIndex i).2.2 -
       momentCenteredGramExact f xs (momentCenteredIndex i).1
        (momentCenteredIndex i).2.1 (momentCenteredIndex i).2.2)^2)).sum ≤ 25*Q^2 := by
  rw [momentCentered_sum (fun k a b =>
    (momentCenteredGramExact f (r::xs) k a b - momentCenteredGramExact f xs k a b)^2)]
  simp only [momentCenteredGramExact_cons_within,momentCenteredGramExact_cons_between]
  exact momentCenteredUpdate_energy_le (f r)
    (fun a => momentOccupiedMeanExact (fun x => f x a) xs) Q
    ((xs.length : Rat)/((xs.length : Rat)+1)) hQ (by positivity)
    (by apply (div_le_iff₀ (by positivity)).mpr; linarith)
    hr (momentOccupiedMean_energy_le f xs Q hQ hx)

/-- The two exact scatter differences inherit the rank-one update bounds. -/
theorem momentCenteredGramExact_cons_modes_energy_le {A : Type} {p : Nat}
    (f : A → Fin p → Rat) (r : A) (xs : List A) (Q : Rat) (hQ : 0 ≤ Q)
    (hr : (∑ a, (f r a)^2) ≤ Q)
    (hx : ∀ x ∈ xs, (∑ a, (f x a)^2) ≤ Q) :
    let v := (xs.length : Rat)/((xs.length : Rat)+1)
    (∑ i, ∑ j, (momentCenteredGramExact f (r::xs) false i j -
      momentCenteredGramExact f xs false i j)^2) ≤ (4*v*Q)^2 ∧
    (∑ i, ∑ j, (momentCenteredGramExact f (r::xs) true i j -
      momentCenteredGramExact f xs true i j)^2) ≤ ((1+2*v)*Q)^2 := by
  dsimp only
  simp only [momentCenteredGramExact_cons_within,momentCenteredGramExact_cons_between]
  exact momentCenteredUpdate_modes_energy_le (f r)
    (fun i => momentOccupiedMeanExact (fun x => f x i) xs) Q
    ((xs.length : Rat)/((xs.length : Rat)+1)) hQ (by positivity)
    (by apply (div_le_iff₀ (by positivity)).mpr; linarith)
    hr (momentOccupiedMean_energy_le f xs Q hQ hx)

/-- Public precision weights and a public upper envelope for occupancy
    preserve independent sensitivity bounds for the two modes. -/
theorem momentCenteredGramExact_cons_weighted_energy_le {A : Type} {p : Nat}
    (f : A → Fin p → Rat) (r : A) (xs : List A) (Q : Rat) (hQ : 0 ≤ Q)
    (hr : (∑ a, (f r a)^2) ≤ Q)
    (hx : ∀ x ∈ xs, (∑ a, (f x a)^2) ≤ Q)
    (a b w : Rat) (hw : (xs.length : Rat)/((xs.length : Rat)+1) ≤ w)
    (hwn : 0 ≤ w) :
    (List.ofFn (fun i : Fin (2*(p*p)) =>
      ((if (momentCenteredIndex i).1 then b else a) *
        (momentCenteredGramExact f (r::xs) (momentCenteredIndex i).1
          (momentCenteredIndex i).2.1 (momentCenteredIndex i).2.2 -
         momentCenteredGramExact f xs (momentCenteredIndex i).1
          (momentCenteredIndex i).2.1 (momentCenteredIndex i).2.2))^2)).sum ≤
      a^2*(4*w*Q)^2+b^2*((1+2*w)*Q)^2 := by
  let v := (xs.length : Rat)/((xs.length : Rat)+1)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hvw : v ≤ w := hw
  have h1 : (4*v*Q)^2 ≤ (4*w*Q)^2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hvw) hQ]
  have h2 : ((1+2*v)*Q)^2 ≤ ((1+2*w)*Q)^2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hvw) hQ]
  have h := momentCenteredGramExact_cons_modes_energy_le f r xs Q hQ hr hx
  let g (k : Bool) (i j : Fin p) :=
    momentCenteredGramExact f (r::xs) k i j - momentCenteredGramExact f xs k i j
  have hu : (∑ i, ∑ j, (g false i j)^2) ≤ (4*v*Q)^2 := h.1
  have hb : (∑ i, ∑ j, (g true i j)^2) ≤ ((1+2*v)*Q)^2 := h.2
  change (List.ofFn (fun i : Fin (2*(p*p)) =>
    ((if (momentCenteredIndex i).1 then b else a) *
      g (momentCenteredIndex i).1 (momentCenteredIndex i).2.1
        (momentCenteredIndex i).2.2)^2)).sum ≤ _
  rw [momentCentered_sum (fun k i j => ((if k then b else a)*g k i j)^2)]
  simp only [Bool.false_eq_true,ite_false,ite_true,mul_pow,← Finset.mul_sum]
  simpa only [mul_pow] using
    (add_le_add (mul_le_mul_of_nonneg_left (hu.trans h1) (sq_nonneg a))
      (mul_le_mul_of_nonneg_left (hb.trans h2) (sq_nonneg b)))

/-- The public calendar capacity bounds the mass of the smaller occupied
    list in either direction of a raw-row toggle. -/
def momentCalendarCenterWeight (slots : Nat) : Rat :=
  ((slots-1 : Nat) : Rat)/(((slots-1 : Nat) : Rat)+1)

theorem momentCalendarCentered_weighted_edit_le (d : MomentCalendarDomain) {p : Nat}
    (f : Array FloatArray → Fin p → Rat) (Q : Rat) (hQ : 0 ≤ Q)
    (henergy : ∀ x, Domain.member d.row x → (∑ i, (f x i)^2) ≤ Q)
    (a b : Rat) (r : Nat × Array FloatArray) (xs : List (Nat × Array FloatArray))
    (hx : Domain.member d (r::xs)) :
    let w := momentCalendarCenterWeight d.slots
    (List.ofFn (fun i : Fin (2*(p*p)) =>
      ((if (momentCenteredIndex i).1 then b else a) *
        (momentCenteredGramExact f (momentCalendarOccupied d.slots (r::xs))
          (momentCenteredIndex i).1 (momentCenteredIndex i).2.1 (momentCenteredIndex i).2.2 -
         momentCenteredGramExact f (momentCalendarOccupied d.slots xs)
          (momentCenteredIndex i).1 (momentCenteredIndex i).2.1 (momentCenteredIndex i).2.2))^2)).sum ≤
      a^2*(4*w*Q)^2+b^2*((1+2*w)*Q)^2 := by
  dsimp only
  let w := momentCalendarCenterWeight d.slots
  let E := a^2*(4*w*Q)^2+b^2*((1+2*w)*Q)^2
  let diff (us vs : List (Array FloatArray)) (i : Fin (2*(p*p))) :=
    (if (momentCenteredIndex i).1 then b else a) *
      (momentCenteredGramExact f us (momentCenteredIndex i).1
        (momentCenteredIndex i).2.1 (momentCenteredIndex i).2.2 -
       momentCenteredGramExact f vs (momentCenteredIndex i).1
        (momentCenteredIndex i).2.1 (momentCenteredIndex i).2.2)
  let ys := momentCalendarOccupied d.slots (r::xs)
  let zs := momentCalendarOccupied d.slots xs
  have hys (x : Array FloatArray) (hm : x ∈ ys) :=
    henergy x (momentCalendarOccupied_member d _ hx x hm)
  have hzs (x : Array FloatArray) (hm : x ∈ zs) :=
    henergy x (momentCalendarOccupied_member d xs
      (fun y hy => hx y (by simp [hy])) x hm)
  have step (us vs : List (Array FloatArray)) (o : Option (Array FloatArray))
      (hp : us.Perm (o.toList ++ vs)) (hlen : us.length ≤ d.slots)
      (hu : ∀ x ∈ us, (∑ i, (f x i)^2) ≤ Q)
      (hv : ∀ x ∈ vs, (∑ i, (f x i)^2) ≤ Q) :
      (List.ofFn (fun i => (diff us vs i)^2)).sum ≤ E := by
    cases o with
    | none =>
      simp only [Option.toList_none,List.nil_append] at hp
      simp [diff,momentCenteredGramExact_perm f hp,E]; positivity
    | some x =>
      simp only [Option.toList_some,List.singleton_append] at hp
      have hlen' := hp.length_eq
      have hvlen : vs.length ≤ d.slots-1 := by simp only [List.length_cons] at hlen'; omega
      have hvcast : (vs.length : Rat) ≤ ((d.slots-1 : Nat) : Rat) := by exact_mod_cast hvlen
      have hw : (vs.length : Rat)/((vs.length : Rat)+1) ≤ w := by
        unfold w momentCalendarCenterWeight
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith only [hvcast]
      have hwn : 0 ≤ w := by unfold w momentCalendarCenterWeight; positivity
      have hr := hu x (hp.mem_iff.mpr (by simp))
      simpa only [diff,E,momentCenteredGramExact_perm f hp] using
        (momentCenteredGramExact_cons_weighted_energy_le f x vs Q hQ hr hv a b w hw hwn)
  change (List.ofFn (fun i => (diff ys zs i)^2)).sum ≤ E
  rcases momentCalendarOccupied_cons d.slots r xs with ⟨o,hp⟩ | ⟨o,hp⟩
  · exact step ys zs o hp (momentCalendarOccupied_le d.slots _) hys hzs
  · have hs := step zs ys o hp (momentCalendarOccupied_le d.slots _) hzs hys
    rw [List.sum_ofFn] at hs ⊢
    calc
      _ = ∑ i : Fin (2*(p*p)), (diff zs ys i)^2 := by
        apply Finset.sum_congr rfl
        intro i _
        unfold diff
        ring
      _ ≤ _ := hs

/-- A zero lag has one incident edge; a positive lag has at most two. -/
def momentLagDegree (lag : Nat) : Rat := if lag = 0 then 1 else 2

/-- Sum incident edge changes before charging numerical error. -/
theorem momentLagEdit_energy_le {k : Nat} (n lag slot : Nat)
    (delta : Nat → Fin k → Rat) (C : Rat) (hC : 0 ≤ C)
    (hzero : ∀ j, j ≠ slot → j+lag ≠ slot → ∀ i, delta j i = 0)
    (hbound : ∀ j < n, (List.ofFn (fun i => (delta j i)^2)).sum ≤ C^2) :
    (List.ofFn (fun i => (((List.range n).map (fun j => delta j i)).sum)^2)).sum ≤
      (momentLagDegree lag*C)^2 := by
  let touched := (List.range n).filter (fun j => j == slot || j+lag == slot)
  have hlen : touched.length ≤ (if lag = 0 then 1 else 2) := by
    have hnodup : touched.Nodup := (List.nodup_range).filter _
    have hsub : ∀ j ∈ touched, j ∈ [slot,slot-lag] := by
      intro j hj
      have hm := (List.mem_filter.mp hj).2
      simp only [Bool.or_eq_true,beq_iff_eq] at hm
      rcases hm with h | h
      · simp [h]
      · have he : j = slot-lag := by omega
        simp [he]
    by_cases h : lag = 0
    · have hsingle : ∀ j ∈ touched, j ∈ [slot] := by
        intro j hj
        simpa [h] using hsub j hj
      simpa [h] using hnodup.length_le_of_subset hsingle
    · simpa [h] using hnodup.length_le_of_subset hsub
  have hsum (i : Fin k) (js : List Nat) :
      (js.map (fun j => delta j i)).sum =
        ((js.filter (fun j => j == slot || j+lag == slot)).map
          (fun j => delta j i)).sum := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      by_cases ht : j = slot ∨ j+lag = slot
      · have hb : (j == slot || j+lag == slot) = true := by simpa using ht
        simp only [List.map_cons,List.sum_cons,List.filter_cons,hb,ite_true,ih]
      · have hb : (j == slot || j+lag == slot) = false := by
          cases h : (j == slot || j+lag == slot)
          · rfl
          · exact False.elim (ht (by simpa using h))
        have hz := hzero j (fun h => ht (Or.inl h)) (fun h => ht (Or.inr h)) i
        simp only [List.map_cons,List.sum_cons,List.filter_cons,hb,hz,zero_add,ih,Bool.false_eq_true,ite_false]
  have he := momentSumEnergy_le touched delta (fun _ => C) (fun _ _ => hC)
    (fun j hj => hbound j (List.mem_range.mp (List.mem_filter.mp hj).1))
  have hdeg : 0 ≤ momentLagDegree lag := by
    unfold momentLagDegree
    split <;> norm_num
  have hrad : (touched.map (fun _ => C)).sum ≤ momentLagDegree lag*C := by
    change (touched.map (Function.const Nat C)).sum ≤ momentLagDegree lag*C
    rw [List.map_const,List.sum_replicate,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hC
    by_cases h : lag = 0 <;> simp only [momentLagDegree,h,ite_true,ite_false] at hlen ⊢ <;>
      exact_mod_cast hlen
  have hnonneg : 0 ≤ (touched.map (fun _ => C)).sum := by
    apply List.sum_nonneg
    intro q hq
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
    exact hC
  simp only [hsum _ (List.range n)] 
  exact he.trans ((sq_le_sq₀ hnonneg (by positivity)).mpr hrad)

/-- Squared Frobenius energy of a single outer product. -/
theorem momentOuterProduct_energy_le {p q : Nat} (x : Fin p → Rat)
    (y : Fin q → Rat) (L R : Rat)
    (hx : (∑ a, (x a)^2) ≤ L^2) (hy : (∑ b, (y b)^2) ≤ R^2) :
    (∑ a, ∑ b, (x a*y b)^2) ≤ (L*R)^2 := by
  simp only [mul_pow,← Finset.mul_sum,← Finset.sum_mul]
  exact mul_le_mul hx hy (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _)

/-- The ideal lag workload is Lipschitz under a one-slot occupancy
    toggle. Each affected edge has a zero endpoint on one side of the
    edit, so its change is one outer product, not a replacement of two.
    The hypothesis follows from unique-occupancy calendar selection. -/
theorem momentLagToggle_energy_le {p q : Nat} (n lag slot : Nat)
    (x x' : Nat → Fin p → Rat) (y y' : Nat → Fin q → Rat)
    (L R : Rat) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hx : ∀ j, (∑ a, (x j a)^2) ≤ L^2)
    (hx' : ∀ j, (∑ a, (x' j a)^2) ≤ L^2)
    (hy : ∀ j, (∑ b, (y j b)^2) ≤ R^2)
    (hy' : ∀ j, (∑ b, (y' j b)^2) ≤ R^2)
    (hsame : ∀ j, j ≠ slot → x j = x' j ∧ y j = y' j)
    (htoggle : (x slot = 0 ∧ y slot = 0) ∨ (x' slot = 0 ∧ y' slot = 0)) :
    (∑ a, ∑ b, (((List.range n).map
      (fun j => x j a*y (j+lag) b-x' j a*y' (j+lag) b)).sum)^2) ≤
        (momentLagDegree lag*L*R)^2 := by
  let delta (j : Nat) (i : Fin (p*q)) :=
    let a := (finProdFinEquiv.symm i).1
    let b := (finProdFinEquiv.symm i).2
    x j a*y (j+lag) b-x' j a*y' (j+lag) b
  have hzero (j : Nat) (h1 : j ≠ slot) (h2 : j+lag ≠ slot) (i : Fin (p*q)) :
      delta j i = 0 := by
    simp [delta,(hsame j h1).1,(hsame (j+lag) h2).2]
  have hb (j : Nat) :
      (List.ofFn (fun i => (delta j i)^2)).sum ≤ (L*R)^2 := by
    change (List.ofFn (fun i : Fin (p*q) =>
      (x j (finProdFinEquiv.symm i).1*y (j+lag) (finProdFinEquiv.symm i).2 -
        x' j (finProdFinEquiv.symm i).1*y' (j+lag) (finProdFinEquiv.symm i).2)^2)).sum ≤ _
    rw [momentProduct_sum (fun a b =>
      (x j a*y (j+lag) b-x' j a*y' (j+lag) b)^2)]
    by_cases hj : j = slot ∨ j+lag = slot
    · rcases htoggle with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · have hz (a : Fin p) (b : Fin q) : x j a*y (j+lag) b = 0 := by
          rcases hj with h | h
          · simp [h,h1]
          · simp [h,h2]
        simp only [hz,zero_sub,neg_sq]
        exact momentOuterProduct_energy_le _ _ L R (hx' j) (hy' (j+lag))
      · have hz (a : Fin p) (b : Fin q) : x' j a*y' (j+lag) b = 0 := by
          rcases hj with h | h
          · simp [h,h1]
          · simp [h,h2]
        simp only [hz,sub_zero]
        exact momentOuterProduct_energy_le _ _ L R (hx j) (hy (j+lag))
    · simp [(hsame j (fun h => hj (Or.inl h))).1,
        (hsame (j+lag) (fun h => hj (Or.inr h))).2]
      positivity
  have h := momentLagEdit_energy_le n lag slot delta (L*R) (mul_nonneg hL hR)
    hzero (fun j _ => hb j)
  change (List.ofFn (fun i : Fin (p*q) =>
    (((List.range n).map (fun j => x j (finProdFinEquiv.symm i).1*
      y (j+lag) (finProdFinEquiv.symm i).2 -
      x' j (finProdFinEquiv.symm i).1*y' (j+lag) (finProdFinEquiv.symm i).2)).sum)^2)).sum ≤ _ at h
  rw [momentProduct_sum (fun a b =>
    (((List.range n).map (fun j => x j a*y (j+lag) b-x' j a*y' (j+lag) b)).sum)^2)] at h
  simpa only [mul_assoc] using h

/-- The ideal nonnegative-lag block, in the same orientation and order
    as the native contraction. -/
def momentCalendarLagExact (d : MomentCalendarDomain)
    (left right : Fin d.row.fields.size) (lag : Nat) (zero : Array FloatArray)
    (xs : List (Nat × Array FloatArray))
    (a : Fin (d.row.fields[left.val]'left.isLt).width)
    (b : Fin (d.row.fields[right.val]'right.isLt).width) : Rat :=
  ((List.range (d.slots-lag)).map fun j =>
    momentRowRat (momentField (momentCalendarSlot zero xs j) left.val) a.val *
      momentRowRat (momentField (momentCalendarSlot zero xs (j+lag)) right.val) b.val).sum

/-- Connect the local edit envelope to the actual calendar statistic.
    Zero padding must be numerically zero, not merely a domain member. -/
theorem momentCalendarLagCons_energy_le (d : MomentCalendarDomain)
    (left right : Fin d.row.fields.size) (lag : Nat)
    (zero : Array FloatArray) (hz : Domain.member d.row zero)
    (hzL : ∀ a : Fin (d.row.fields[left.val]'left.isLt).width,
      momentRowRat (momentField zero left.val) a.val = 0)
    (hzR : ∀ b : Fin (d.row.fields[right.val]'right.isLt).width,
      momentRowRat (momentField zero right.val) b.val = 0)
    (r : Nat × Array FloatArray) (xs : List (Nat × Array FloatArray))
    (hr : Domain.member d (r::xs)) :
    (∑ a, ∑ b, (momentCalendarLagExact d left right lag zero (r::xs) a b -
      momentCalendarLagExact d left right lag zero xs a b)^2) ≤
        (momentLagDegree lag*(d.row.fields[left.val]'left.isLt).radius*
          (d.row.fields[right.val]'right.isLt).radius)^2 := by
  let p := (d.row.fields[left.val]'left.isLt).width
  let q := (d.row.fields[right.val]'right.isLt).width
  let L := (d.row.fields[left.val]'left.isLt).radius
  let R := (d.row.fields[right.val]'right.isLt).radius
  let f (zs : List (Nat × Array FloatArray)) (j : Nat) (a : Fin p) :=
    momentRowRat (momentField (momentCalendarSlot zero zs j) left.val) a.val
  let g (zs : List (Nat × Array FloatArray)) (j : Nat) (b : Fin q) :=
    momentRowRat (momentField (momentCalendarSlot zero zs j) right.val) b.val
  have hx : Domain.member d xs := fun x h => hr x (by simp [h])
  have hf (zs : List (Nat × Array FloatArray)) (hs : Domain.member d zs) (j : Nat) :
      (∑ a : Fin p, (f zs j a)^2) ≤ L^2 := by
    have h := (momentCalendarSlot_member d zero hz zs hs j).2 left
    exact (by
      have he := h.2.2.2.1
      rw [List.sum_ofFn] at he
      exact he)
  have hg (zs : List (Nat × Array FloatArray)) (hs : Domain.member d zs) (j : Nat) :
      (∑ b : Fin q, (g zs j b)^2) ≤ R^2 := by
    have h := (momentCalendarSlot_member d zero hz zs hs j).2 right
    have he := h.2.2.2.1
    rw [List.sum_ofFn] at he
    exact he
  have hsame (j : Nat) (hj : j ≠ r.1) :
      f (r::xs) j = f xs j ∧ g (r::xs) j = g xs j := by
    simp only [f,g,momentCalendarSlot,momentCalendarSelect_cons_ne r xs j (Ne.symm hj),and_self]
  have hempty (zs : List (Nat × Array FloatArray))
      (h : momentCalendarSelect zs r.1 = none) :
      f zs r.1 = 0 ∧ g zs r.1 = 0 := by
    constructor
    · funext a
      simpa [f,momentCalendarSlot,h] using hzL a
    · funext b
      simpa [g,momentCalendarSlot,h] using hzR b
  have htoggle : (f (r::xs) r.1 = 0 ∧ g (r::xs) r.1 = 0) ∨
      (f xs r.1 = 0 ∧ g xs r.1 = 0) :=
    (momentCalendarSelect_cons_empty r xs).imp (hempty (r::xs)) (hempty xs)
  have he := momentLagToggle_energy_le (d.slots-lag) lag r.1
    (f (r::xs)) (f xs) (g (r::xs)) (g xs) L R
    (hz.2 left).2.1 (hz.2 right).2.1
    (hf (r::xs) hr) (hf xs hx) (hg (r::xs) hr) (hg xs hx) hsame htoggle
  have hsum (a : Fin p) (b : Fin q) (js : List Nat) :
      (js.map (fun j => f (r::xs) j a*g (r::xs) (j+lag) b)).sum -
        (js.map (fun j => f xs j a*g xs (j+lag) b)).sum =
        (js.map (fun j => f (r::xs) j a*g (r::xs) (j+lag) b -
          f xs j a*g xs (j+lag) b)).sum := by
    induction js with
    | nil => simp
    | cons j js ih =>
      simp only [List.map_cons,List.sum_cons,← ih]
      ring
  change (∑ a : Fin p, ∑ b : Fin q,
    (((List.range (d.slots-lag)).map (fun j => f (r::xs) j a*g (r::xs) (j+lag) b)).sum -
      ((List.range (d.slots-lag)).map (fun j => f xs j a*g xs (j+lag) b)).sum)^2) ≤ _
  simp only [hsum]
  exact he

set_option maxHeartbeats 600000 in
/-- A layout of a centered Gram workload may select and scale coordinates,
    provided its ideal energy contracts the full symmetric matrices.
    Numerical certification and the tensor reduction are shared by all
    layouts, including the original unscaled rectangular representation. -/
def certifyCenteredLayout? (d : MomentCalendarDomain) {p k : Nat}
    (index : Fin p → MomentFieldIndex d.row)
    (row : Array FloatArray → Fin p → Float)
    (hindex : ∀ x i, row x i = momentFieldCoordinate d.row x (index i))
    (j : Fin k → Bool × Fin p × Fin p)
    (scaled : Fin k → Prop) [DecidablePred scaled]
    (off : Fin k → Float) (s : Fin k → Rat)
    (hs : ∀ i, scaled i → decodeFloat (off i) = some (s i) ∧ 0 ≤ s i)
    (budgetAt : Bool × Fin p × Fin p → MomentBounds)
    (hrow : ∀ xs, Domain.member d xs → ∀ t,
      (budgetAt t).Valid ∧
      |momentCenteredGramExact (fun x a => (decodeFloat (row x a)).getD 0)
        (momentCalendarOccupied d.slots xs) t.1 t.2.1 t.2.2| ≤ (budgetAt t).ideal ∧
      ∃ q : Rat, decodeFloat (Tensor.get2
        (torchCenteredGram row (momentCalendarOccupied d.slots xs) t.1) t.2.1 t.2.2) = some q ∧
        |q| ≤ (budgetAt t).rounded ∧
        |q-momentCenteredGramExact (fun x a => (decodeFloat (row x a)).getD 0)
          (momentCalendarOccupied d.slots xs) t.1 t.2.1 t.2.2| ≤ (budgetAt t).error)
    (energy : (Bool → Fin p → Fin p → Rat) → Rat)
    (contract : ∀ g : Bool → Fin p → Fin p → Rat,
      (∀ b a c, g b a c = g b c a) →
      (List.ofFn (fun i : Fin k =>
        (if scaled i then g (j i).1 (j i).2.1 (j i).2.2*s i
         else g (j i).1 (j i).2.1 (j i).2.2)^2)).sum ≤ energy g)
    (C2 D2 E2 : Rat)
    (hnorm : ∀ xs, Domain.member d xs →
      energy (momentCenteredGramExact (fun x a => (decodeFloat (row x a)).getD 0)
        (momentCalendarOccupied d.slots xs)) ≤ C2)
    (hdiam : ∀ xs ys, Domain.member d xs → Domain.member d ys →
      energy (fun b a c =>
        momentCenteredGramExact (fun x a => (decodeFloat (row x a)).getD 0)
          (momentCalendarOccupied d.slots xs) b a c -
        momentCenteredGramExact (fun x a => (decodeFloat (row x a)).getD 0)
          (momentCalendarOccupied d.slots ys) b a c) ≤ D2)
    (hlocal : ∀ r xs, Domain.member d (r::xs) →
      energy (fun b a c =>
        momentCenteredGramExact (fun x a => (decodeFloat (row x a)).getD 0)
          (momentCalendarOccupied d.slots (momentCalendarRecords d.slots (r::xs))) b a c -
        momentCenteredGramExact (fun x a => (decodeFloat (row x a)).getD 0)
          (momentCalendarOccupied d.slots (momentCalendarRecords d.slots xs)) b a c) ≤ E2) :
    Option (CertifiedCalendarBlock d) := do
  let occupied := momentCalendarOccupied d.slots
  let f (x : Array FloatArray) (a : Fin p) := (decodeFloat (row x a)).getD 0
  let gram (xs : List (Nat × Array FloatArray)) := momentCenteredGramExact f (occupied xs)
  let raw (xs : List (Nat × Array FloatArray)) (t : Bool × Fin p × Fin p) :=
    Tensor.get2 (torchCenteredGram row (occupied xs) t.1) t.2.1 t.2.2
  let value (xs : List (Nat × Array FloatArray)) (i : Fin k) :=
    gram xs (j i).1 (j i).2.1 (j i).2.2
  let ideal (xs : List (Nat × Array FloatArray)) (i : Fin k) :=
    if scaled i then value xs i*s i else value xs i
  let coord (xs : List (Nat × Array FloatArray)) (i : Fin k) :=
    if scaled i then raw xs (j i)*off i else raw xs (j i)
  let budget? (i : Fin k) :=
    if scaled i then (budgetAt (j i)).step (s i) else some (budgetAt (j i))
  if hbs : ∀ i : Fin k, (budget? i).isSome = true then
    let budget (i : Fin k) := (budget? i).getD ⟨0,0,0⟩
    have hb (i : Fin k) : budget? i = some (budget i) := by
      have hi := hbs i
      cases he : budget? i <;> simp_all [budget]
    have hsound (xs : List (Nat × Array FloatArray)) (hx : Domain.member d xs)
        (i : Fin k) :
        |ideal xs i| ≤ (budget i).ideal ∧
          ∃ q : Rat, decodeFloat (coord xs i) = some q ∧
            |q| ≤ (budget i).rounded ∧ |q-ideal xs i| ≤ (budget i).error := by
      have hv := hrow xs hx (j i)
      have he := hb i
      by_cases hi : scaled i
      · have hp : (budgetAt (j i)).step (s i) = some (budget i) := by
          simpa only [budget?,hi,ite_true] using he
        obtain ⟨hv,hm,q,hq,hqr,hqe⟩ := hv
        have hscale := hs i hi
        simpa only [coord,ideal,hi,ite_true] using
          ((budgetAt (j i)).step_sound (budget i) (s i) hscale.2 hv hp
            (raw xs (j i)) (off i) (value xs i) q (s i) hq hscale.1 hm hqr hqe
            (by rw [abs_of_nonneg hscale.2])).2
      · simp only [budget?,hi,ite_false,Option.some.injEq] at he
        simpa only [coord,ideal,hi,ite_false,← he] using hv.2
    have hdiff (xs ys : List (Nat × Array FloatArray)) :
        (List.ofFn (fun i => (ideal xs i-ideal ys i)^2)).sum ≤
          energy (fun b a c => gram xs b a c-gram ys b a c) := by
      let g (b : Bool) (a c : Fin p) := gram xs b a c-gram ys b a c
      have hg (b : Bool) (a c : Fin p) : g b a c = g b c a := by
        unfold g gram
        rw [momentCenteredGramExact_symm f (occupied xs) b a c,
          momentCenteredGramExact_symm f (occupied ys) b a c]
      have he (i : Fin k) : ideal xs i-ideal ys i =
          if scaled i then g (j i).1 (j i).2.1 (j i).2.2*s i
          else g (j i).1 (j i).2.1 (j i).2.2 := by
        dsimp only [ideal,value,g]
        split <;> ring
      simp only [he]
      exact contract g hg
    let finish := torchMoments (fun (g : Tensor Float [p,p] × Tensor Float [p,p]) (i : Fin k) =>
      let t := j i
      let v := Tensor.get2 (if t.1 then g.2 else g.1) t.2.1 t.2.2
      if scaled i then v*off i else v)
    let compute (xs : List (List (Nat × Array FloatArray))) :=
      finish (xs.map (fun x => torchCenteredGrams row (occupied x)))
    have hcompute (xs : List (List (Nat × Array FloatArray))) :
        compute xs = nativeMoments coord xs := by
      unfold compute finish
      rw [torchMoments_eq, nativeMoments_map]
      rfl
    let block : CertifiedUnitBlock d := CertifiedUnitBlock.ofFn
      (fun i => ⟨fun xs => coord xs i,fun xs => ideal xs i,budget i,
        fun xs hx => hsound xs hx i⟩) C2 D2
      (fun xs hx => (contract (gram xs) (momentCenteredGramExact_symm f (occupied xs))).trans
        (hnorm xs hx))
      (fun xs ys hx hy => (hdiff xs ys).trans (hdiam xs ys hx hy)) compute hcompute
    let terms (i : Fin k) : CalendarCenteredCoordinate d × Rat :=
      (⟨(j i).1,index (j i).2.1,index (j i).2.2⟩, if scaled i then s i else 1)
    let layout : CalendarCenteredLayout block := ⟨List.ofFn terms,fun xs => by
      simp only [block,CertifiedUnitBlock.ofFn,List.map_ofFn,Function.comp_def]
      apply congrArg List.ofFn
      funext i
      simp only [terms,ideal,value,gram,momentCenteredGramExact,CalendarCenteredCoordinate.exact,
        occupied,f,hindex,momentOccupiedMeanExact]
      by_cases hi : scaled i
      · simp only [hi,ite_true]
        exact mul_comm _ _
      · simp only [hi,ite_false,one_mul]⟩
    let native := calendarCenteredExecutor d index finish
    have hnative (xs : List (List (Nat × Array FloatArray))) :
        (native.reference (xs.map occupied)).toList = block.run xs := by
      change (finish ((xs.map occupied).map
        (torchCenteredGrams (fun x i => momentFieldCoordinate d.row x (index i))))).toList =
        (compute xs).toList
      have hr : row = fun x i => momentFieldCoordinate d.row x (index i) := funext fun x => funext (hindex x)
      dsimp only [compute]
      rw [hr,List.map_map]
      rfl
    if E2 ≤ D2 then
      return ⟨block,E2,fun r xs hx => by
        simp only [block,CertifiedUnitBlock.ofFn,List.map_ofFn,Function.comp_def]
        exact (hdiff _ _).trans (hlocal r xs hx),none,some layout,none,some ⟨native,hnative⟩,none⟩
    else return { CertifiedCalendarBlock.ofUnit block with
      centeredLayout := some layout
      nativeOccupied := some ⟨native,hnative⟩ }
  else none

/-- A public row-count and magnitude budget certifies either centered
    Gram mode on any bounded row list. -/
def certifyCenteredRows? {A : Type} {p : Nat}
    (row : A → Fin p → Float) (n : Nat) (R : Rat) (hR : 0 ≤ R) :
    Option {b : Bool → MomentBounds // ∀ (xs : List A), xs.length ≤ n →
      (∀ x ∈ xs, ∀ i, ∃ q : Rat, decodeFloat (row x i) = some q ∧ |q| ≤ R) →
      ∀ k a c, (b k).Valid ∧
        |momentCenteredGramExact (fun x i => (decodeFloat (row x i)).getD 0) xs k a c| ≤ (b k).ideal ∧
        ∃ q : Rat, decodeFloat (Tensor.get2 (torchCenteredGram row xs k) a c) = some q ∧
          |q| ≤ (b k).rounded ∧
          |q-momentCenteredGramExact (fun x i => (decodeFloat (row x i)).getD 0) xs k a c| ≤ (b k).error} := do
  if h : n ≤ 2^53 ∧ momentPairwiseFactor n ≤ 1 ∧
      momentPairwiseRange n (MomentBounds.exact R) ≤ momentMaxFinite ∧
      2*R+momentMeanError n R ≤ momentMaxFinite then
    let centered := momentCenteredBounds n R
    match hp : centered.mul? centered with
    | none => none
    | some prod =>
      if hr : momentPairwiseRange n prod ≤ momentMaxFinite then
        let mean := momentMeanBounds n R
        match hm : mean.mul? mean with
        | none => none
        | some meanProd =>
          match hw : meanProd.mul? (MomentBounds.exact (n : Rat)) with
          | none => none
          | some weighted =>
            return ⟨fun k => if k then weighted else prod.reduce n,
              fun xs hs hb k a c => torchCenteredGram_bounds row xs k a c n R hR
                hs h.1 hb h.2.1 h.2.2.1 h.2.2.2 prod hp hr meanProd hm weighted hw⟩
      else none
  else none

/-- Concatenating selected bounded fields charges their squared radii
    once per occurrence, including repeated field selections. -/
theorem momentSelectedField_energy_le (d : MomentFieldDomain)
    (fields : List (Fin d.fields.size)) (xs : Array FloatArray)
    (hx : Domain.member d xs) :
    let indices := fields.flatMap (momentFieldChoices d)
    (∑ i : Fin indices.length,
      ((decodeFloat (momentFieldCoordinate d xs indices[i.val])).getD 0)^2) ≤
      (fields.map fun i => (d.fields[i.val]'i.isLt).radius^2).sum := by
  dsimp only
  let indices := fields.flatMap (momentFieldChoices d)
  let v (i : MomentFieldIndex d) := (decodeFloat (momentFieldCoordinate d xs i)).getD 0
  change (∑ i : Fin indices.length, (v indices[i.val])^2) ≤ _
  have hl : List.ofFn (fun i : Fin indices.length => (v indices[i.val])^2) =
      indices.map (fun i => (v i)^2) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [← List.sum_ofFn,hl]
  exact blockSum_le fields (momentFieldChoices d) (fun i => (v i)^2)
    (fun i => (d.fields[i.val]'i.isLt).radius^2) (fun i _ => by
      rw [momentFieldChoices,List.map_ofFn]
      exact (hx.2 i).2.2.2.1)

/-- The coordinate magnitude follows from the joint row energy budget. -/
theorem momentSelectedField_decode (d : MomentFieldDomain)
    (fields : List (Fin d.fields.size)) (xs : Array FloatArray)
    (hx : Domain.member d xs) (R : Rat) (hR : 0 ≤ R)
    (hQ : (fields.map fun i => (d.fields[i.val]'i.isLt).radius^2).sum ≤ R^2)
    (a : Fin (fields.flatMap (momentFieldChoices d)).length) :
    ∃ q : Rat, decodeFloat (momentFieldCoordinate d xs
      (fields.flatMap (momentFieldChoices d))[a.val]) = some q ∧ |q| ≤ R := by
  let indices := fields.flatMap (momentFieldChoices d)
  let i := indices[a.val]'a.isLt
  let f (a : Fin indices.length) :=
    (decodeFloat (momentFieldCoordinate d xs indices[a.val])).getD 0
  have hd := momentRow_decode (d.fields[i.1.val]'i.1.isLt)
    (momentField xs i.1.val) (hx.2 i.1) i.2
  refine ⟨f a,hd.1,?_⟩
  apply (sq_le_sq₀ (abs_nonneg _) hR).mp
  rw [sq_abs]
  exact (Finset.single_le_sum (fun j _ => sq_nonneg (f j))
    (Finset.mem_univ a)).trans ((momentSelectedField_energy_le d fields xs hx).trans hQ)

/-- Whole-unit nested scatter on bounded lists of complete leaves.
    Leaf-level adjacency is deliberately not asserted here. -/
def certifyNestedCentered? (d : MomentDatasetDomain (MomentDatasetDomain MomentFieldDomain))
    (fields : List (Fin d.vector.elementDomain.vector.elementDomain.fields.size)) :
    Option (CertifiedUnitBlock d) := do
  let rd := d.vector.elementDomain.vector.elementDomain
  let n := d.maxRows
  let m := d.vector.elementDomain.maxRows
  let N := n*m
  let indices := fields.flatMap (momentFieldChoices rd)
  let p := indices.length
  let index (i : Fin p) := indices[i.val]'i.isLt
  let Q := (fields.map fun i => (rd.fields[i.val]'i.isLt).radius^2).sum
  let R := momentSqrtUpper Q
  let row (xs : Array FloatArray) (i : Fin p) := momentFieldCoordinate rd xs (index i)
  let f (xs : Array FloatArray) (i : Fin p) := (decodeFloat (row xs i)).getD 0
  let C := (N : Rat)*Q
  have hQ : 0 ≤ Q := by
    apply List.sum_nonneg
    intro q hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact sq_nonneg _
  have henergy (xs : Array FloatArray) (hx : Domain.member rd xs) :
      (∑ i : Fin p, (f xs i)^2) ≤ Q :=
    momentSelectedField_energy_le rd fields xs hx
  if hR : 0 ≤ R ∧ Q ≤ R^2 then do
    have hc (x : Array FloatArray) (hx : Domain.member rd x) (a : Fin p) :
        ∃ q : Rat, decodeFloat (row x a) = some q ∧ |q| ≤ R := by
      exact momentSelectedField_decode rd fields x hx R hR.1 hR.2 a
    let leaf ← certifyCenteredRows? row m R hR.1
    let root ← certifyCenteredRows? row N R hR.1
    if hpool : momentPairwiseFactor n ≤ 1 ∧
        (∀ k : Bool, momentPairwiseRange n (leaf.val k) ≤ momentMaxFinite) then
      match hmid : ((leaf.val true).reduce n).add? (root.val true) with
      | none => none
      | some middle => do
        let budget (k : Fin 3) :=
          if k.val = 0 then (leaf.val false).reduce n
          else if k.val = 1 then middle else root.val true
        let pick (g : Tensor Float [p,p] × Tensor Float [p,p] × Tensor Float [p,p])
            (k : Fin 3) := if k.val = 0 then g.1 else if k.val = 1 then g.2.1 else g.2.2
        let raw (xs : List (List (Array FloatArray))) (k : Fin 3) (a b : Fin p) :=
          Tensor.get2 (pick (torchNestedGrams row xs) k) a b
        have hsound (xs : List (List (Array FloatArray))) (hx : Domain.member d xs)
            (k : Fin 3) (a b : Fin p) :
            |momentNestedListGram f xs k a b| ≤ (budget k).ideal ∧
              ∃ q : Rat, decodeFloat (raw xs k a b) = some q ∧
                |q| ≤ (budget k).rounded ∧ |q-momentNestedListGram f xs k a b| ≤ (budget k).error := by
          have hleaf (ys : List (Array FloatArray)) (hy : ys ∈ xs) (mode : Bool) :=
            (leaf.property ys (hx.1.2 ys hy).2
              (fun x hm i => hc x ((hx.1.2 ys hy).1.2 x hm) i) mode a b)
          have hroot := root.property xs.flatten (d.flatten_length_le xs hx)
            (fun x hm i => hc x (d.flatten_row_member xs hx x hm) i) true a b
          have hv (mode : Bool) : (leaf.val mode).Valid :=
            (leaf.property [] (Nat.zero_le _) (by simp) mode a b).1
          have hg := torchNestedGrams_get row xs a b
          by_cases hk : k.val = 0
          · simp only [raw,pick,budget,momentNestedListGram,hk,ite_true,hg.1]
            exact (torchPooledCenteredGram_bounds row xs false a b n (leaf.val false)
              (hv false) hx.2 (fun ys hy => (hleaf ys hy false).2) hpool.1 (hpool.2 false)).2
          · by_cases hk' : k.val = 1
            · simp only [raw,pick,budget,momentNestedListGram,hk',ite_true]
              exact (torchNestedBetweenGram_bounds row xs a b n (leaf.val true) (root.val true)
                middle (hv true) hx.2 (fun ys hy => (hleaf ys hy true).2) hroot
                hpool.1 (hpool.2 true) hmid).2
            · simp only [raw,pick,budget,momentNestedListGram,hk,hk',ite_false,hg.2.2]
              exact hroot.2
        have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) hQ
        have htrace (xs : List (List (Array FloatArray))) (hx : Domain.member d xs) :
            (∑ a, (xs.flatten.map (fun x => (f x a)^2)).sum) ≤ C := by
          simp only [momentListMap_sum]
          rw [Finset.sum_comm]
          calc
            _ ≤ ∑ _ : Fin xs.flatten.length, Q := Finset.sum_le_sum (fun i _ =>
              henergy _ (d.flatten_row_member xs hx _ (List.getElem_mem i.isLt)))
            _ = (xs.flatten.length : Rat)*Q := by simp
            _ ≤ C := mul_le_mul_of_nonneg_right
              (by exact_mod_cast d.flatten_length_le xs hx) hQ
        let j (i : Fin (3*(p*p))) :=
          let t := finProdFinEquiv.symm i
          let ab := finProdFinEquiv.symm t.2
          (t.1,ab.1,ab.2)
        let ideal (xs : List (List (Array FloatArray))) (i : Fin (3*(p*p))) :=
          momentNestedListGram f xs (j i).1 (j i).2.1 (j i).2.2
        let eval (xs : List (List (Array FloatArray))) (i : Fin (3*(p*p))) :=
          raw xs (j i).1 (j i).2.1 (j i).2.2
        have hsum (g : Fin 3 → Fin p → Fin p → Rat) :
            (List.ofFn (fun i : Fin (3*(p*p)) => g (j i).1 (j i).2.1 (j i).2.2)).sum =
              ∑ k, ∑ a, ∑ b, g k a b := by
          exact (momentProduct_sum (fun (k : Fin 3) (ab : Fin (p*p)) =>
            g k (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2)).trans
            (Finset.sum_congr rfl (fun k _ =>
              List.sum_ofFn.symm.trans (momentProduct_sum (g k))))
        let compute (xs : List (List (List (Array FloatArray)))) :=
          let grams := xs.map (torchNestedGrams row)
          torchMoments (fun g i => Tensor.get2 (pick g (j i).1) (j i).2.1 (j i).2.2) grams
        have hcompute (xs : List (List (List (Array FloatArray)))) :
            compute xs = nativeMoments eval xs := by
          unfold compute
          rw [torchMoments_eq, nativeMoments_map]
        return CertifiedUnitBlock.ofFn
          (fun i => ⟨fun xs => eval xs i,fun xs => ideal xs i,budget (j i).1,
            fun xs hx => hsound xs hx (j i).1 (j i).2.1 (j i).2.2⟩)
          (C^2) (2*C^2)
          (fun xs hx => by
            change (List.ofFn (fun i => (ideal xs i)^2)).sum ≤ _
            unfold ideal
            rw [hsum (fun k a b => (momentNestedListGram f xs k a b)^2)]
            exact momentNestedListGram_joint_energy_le f xs C hC (htrace xs hx))
          (fun xs ys hx hy => by
            change (List.ofFn (fun i => (ideal xs i-ideal ys i)^2)).sum ≤ _
            unfold ideal
            rw [hsum (fun k a b => (momentNestedListGram f xs k a b-momentNestedListGram f ys k a b)^2)]
            exact momentNestedListGram_joint_replacement_le f xs ys C hC (htrace xs hx) (htrace ys hy))
          compute hcompute
    else none
  else none

/-- Both centered modes use one trace certificate and one dataset reduction. -/
def certifyCalendarCentered? (d : MomentCalendarDomain)
    (fields : List (Fin d.row.fields.size)) (offScale : Option Float := none)
    (scales : Option (Float × Float × Float × Float) := none)
    (coupled : Option (Float × Float) := none) :
    Option (CertifiedCalendarBlock d) := do
  let indices := fields.flatMap (momentFieldChoices d.row)
  let p := indices.length
  let index (i : Fin p) := indices[i.val]'i.isLt
  let Q := (fields.map fun i => (d.row.fields[i.val]'i.isLt).radius^2).sum
  let R := momentSqrtUpper Q
  let row (xs : Array FloatArray) (i : Fin p) :=
    momentFieldCoordinate d.row xs (index i)
  let f (xs : Array FloatArray) (i : Fin p) := (decodeFloat (row xs i)).getD 0
  let occupied := momentCalendarOccupied d.slots
  let C := (d.slots : Rat)*Q
  have hQ : 0 ≤ Q := by
    apply List.sum_nonneg
    intro q hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact sq_nonneg _
  have henergy (xs : Array FloatArray) (hx : Domain.member d.row xs) :
      (∑ i : Fin p, (f xs i)^2) ≤ Q :=
    momentSelectedField_energy_le d.row fields xs hx
  let coordAt (xs : List (Nat × Array FloatArray)) (j : Bool × Fin p × Fin p) :=
    Tensor.get2 (torchCenteredGram row (occupied xs) j.1) j.2.1 j.2.2
  let idealAt (xs : List (Nat × Array FloatArray)) (j : Bool × Fin p × Fin p) :=
    momentCenteredGramExact f (occupied xs) j.1 j.2.1 j.2.2
  let ideal (xs : List (Nat × Array FloatArray)) (i : Fin (2*(p*p))) :=
    idealAt xs (momentCenteredIndex i)
  if hR : 0 ≤ R ∧ Q ≤ R^2 then do
    let cert ← certifyCenteredRows? row d.slots R hR.1
    let budgetAt (j : Bool × Fin p × Fin p) := cert.val j.1
    have hrow (xs : List (Nat × Array FloatArray)) (hx : Domain.member d xs)
        (j : Bool × Fin p × Fin p) :
        (budgetAt j).Valid ∧ |idealAt xs j| ≤ (budgetAt j).ideal ∧
          ∃ q : Rat, decodeFloat (coordAt xs j) = some q ∧
            |q| ≤ (budgetAt j).rounded ∧ |q-idealAt xs j| ≤ (budgetAt j).error := by
      apply cert.property (occupied xs) (momentCalendarOccupied_le d.slots xs) _ j.1 j.2.1 j.2.2
      intro x hm a
      exact momentSelectedField_decode d.row fields x
        (momentCalendarOccupied_member d xs hx x hm) R hR.1 hR.2 a
    have htrace (xs : List (Nat × Array FloatArray)) (hx : Domain.member d xs) :
        (∑ i : Fin (occupied xs).length, ∑ a : Fin p,
          (f (occupied xs)[i.val] a)^2) ≤ C := by
      calc
        _ ≤ ∑ _ : Fin (occupied xs).length, Q := by
          apply Finset.sum_le_sum
          intro i _
          exact henergy _ (momentCalendarOccupied_member d xs hx (occupied xs)[i.val]
            (List.getElem_mem i.isLt))
        _ = ((occupied xs).length : Rat)*Q := by simp
        _ ≤ C := by
          apply mul_le_mul_of_nonneg_right _ hQ
          exact_mod_cast momentCalendarOccupied_le d.slots xs
    have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) hQ
    have htrace' (xs : List (Nat × Array FloatArray)) (hx : Domain.member d xs) :
        momentModeTrace (fun _ : Fin (occupied xs).length => 1)
          (fun i a => f (occupied xs)[i.val] a) ≤ C := by
      unfold momentModeTrace
      rw [Finset.sum_comm]
      simpa using htrace xs hx
    have hnorm (xs : List (Nat × Array FloatArray)) (hx : Domain.member d xs) :
        (List.ofFn (fun i => (ideal xs i)^2)).sum ≤ C^2 := by
      change (List.ofFn (fun i : Fin (2*(p*p)) =>
        (momentCenteredGramExact f (occupied xs) (momentCenteredIndex i).1
          (momentCenteredIndex i).2.1 (momentCenteredIndex i).2.2)^2)).sum ≤ C^2
      rw [momentCentered_sum (fun k a b => (momentCenteredGramExact f (occupied xs) k a b)^2)]
      simpa only [momentCenteredGramExact_eq_mode,Bool.false_eq_true,ite_false,ite_true] using
        momentWeightedCenter_joint_energy_le (fun _ : Fin (occupied xs).length => 1)
          (fun i a => f (occupied xs)[i.val] a) (fun _ => by decide) C hC (htrace' xs hx)
    have hdiam (xs ys : List (Nat × Array FloatArray))
        (hx : Domain.member d xs) (hy : Domain.member d ys) :
        (List.ofFn (fun i => (ideal xs i-ideal ys i)^2)).sum ≤ 2*C^2 := by
      change (List.ofFn (fun i : Fin (2*(p*p)) =>
        (momentCenteredGramExact f (occupied xs) (momentCenteredIndex i).1
          (momentCenteredIndex i).2.1 (momentCenteredIndex i).2.2 -
         momentCenteredGramExact f (occupied ys) (momentCenteredIndex i).1
          (momentCenteredIndex i).2.1 (momentCenteredIndex i).2.2)^2)).sum ≤ 2*C^2
      rw [momentCentered_sum (fun k a b => (momentCenteredGramExact f (occupied xs) k a b -
        momentCenteredGramExact f (occupied ys) k a b)^2)]
      simpa only [momentCenteredGramExact_eq_mode,Bool.false_eq_true,ite_false,ite_true] using
        momentWeightedCenter_joint_replacement_le
          (fun _ : Fin (occupied xs).length => 1) (fun _ : Fin (occupied ys).length => 1)
          (fun i a => f (occupied xs)[i.val] a) (fun i a => f (occupied ys)[i.val] a)
          (fun _ => by decide) (fun _ => by decide) C hC (htrace' xs hx) (htrace' ys hy)
    let w := momentCalendarCenterWeight d.slots
    let E2 := (4*w*Q)^2+((1+2*w)*Q)^2
    have hlocal (r : Nat × Array FloatArray) (xs : List (Nat × Array FloatArray))
        (hx : Domain.member d (r::xs)) :
        (List.ofFn (fun i : Fin (2*(p*p)) =>
          (ideal (momentCalendarRecords d.slots (r::xs)) i -
           ideal (momentCalendarRecords d.slots xs) i)^2)).sum ≤ E2 := by
      simpa only [ideal,idealAt,occupied,momentCalendarOccupied_records,
        ite_self,one_mul,one_pow,E2,w] using
        (momentCalendarCentered_weighted_edit_le d f Q hQ henergy 1 1 r xs hx)
    let energy (g : Bool → Fin p → Fin p → Rat) :=
      (List.ofFn (fun i : Fin (2*(p*p)) =>
        (g (momentCenteredIndex i).1 (momentCenteredIndex i).2.1
          (momentCenteredIndex i).2.2)^2)).sum
    if let some (s,t) := coupled then
      if offScale.isSome || scales.isSome then none else
      if hp : p = 1 then do
        let i : Fin p := ⟨0,by omega⟩
        let cs (k : Bool) : CertifiedUnitCoordinate d :=
          ⟨fun xs => coordAt xs (k,i,i),fun xs => idealAt xs (k,i,i),
            budgetAt (k,i,i),fun xs hx => (hrow xs hx (k,i,i)).2⟩
        have hempty : Domain.member d [] := by
          intro r hr
          simp at hr
        have hv (k : Bool) : (cs k).bounds.Valid := (hrow [] hempty (k,i,i)).1
        let readPair (gs : Tensor Float [p,p] × Tensor Float [p,p]) :=
          (Tensor.get2 gs.1 i i,Tensor.get2 gs.2 i i)
        let pair (xs : List (Nat × Array FloatArray)) := readPair (torchCenteredGrams row (occupied xs))
        have hpair (xs : List (Nat × Array FloatArray)) :
            pair xs = ((cs false).eval xs,(cs true).eval xs) := rfl
        have hpos (xs : List (Nat × Array FloatArray)) (k : Bool) :
            0 ≤ (cs k).ideal xs := by
          unfold cs idealAt momentCenteredGramExact
          dsimp only
          apply List.sum_nonneg
          intro q hq
          obtain ⟨x,_,rfl⟩ := List.mem_map.mp hq
          exact mul_self_nonneg _
        have hscalar (xs : List (Nat × Array FloatArray)) (hx : Domain.member d xs) :
            0 ≤ (cs false).ideal xs ∧ 0 ≤ (cs true).ideal xs ∧
              (cs false).ideal xs+(cs true).ideal xs ≤ C := by
          refine ⟨hpos xs false,hpos xs true,?_⟩
          change momentCenteredGramExact f (occupied xs) false i i +
            momentCenteredGramExact f (occupied xs) true i i ≤ C
          rw [momentCenteredGramExact_split,momentListMap_sum]
          simp_rw [← pow_two]
          calc
            _ ≤ ∑ j : Fin (occupied xs).length, ∑ a : Fin p, (f (occupied xs)[j.val] a)^2 := by
              apply Finset.sum_le_sum
              intro j _
              exact Finset.single_le_sum (fun a _ => sq_nonneg (f (occupied xs)[j.val] a))
                (Finset.mem_univ i)
            _ ≤ C := htrace xs hx
        let ⟨block,hrun⟩ ← certifyCoupledScalarBlockWithRun? (cs false) (cs true) (hv false) (hv true)
          pair hpair C hC hscalar s t
        let native := calendarCenteredExecutor d index
          (fun gs => nativeMoments (momentCoupledScalarEncode s t) (gs.map readPair))
        have hnative (xs : List (List (Nat × Array FloatArray))) :
            (native.reference (xs.map occupied)).toList = block.run xs := by
          rw [hrun]
          simp only [native,calendarCenteredExecutor,List.map_map,Function.comp_def,pair,row]
        return { CertifiedCalendarBlock.ofUnit block with nativeOccupied := some ⟨native,hnative⟩ }
      else none
    else
      match offScale,scales with
      | none,none =>
        certifyCenteredLayout? d index row (fun _ _ => rfl) momentCenteredIndex (fun _ => False) (fun _ => 0) (fun _ => 0)
          (fun _ h => h.elim) budgetAt hrow energy
          (fun g _ => by simp only [ite_false]; exact le_rfl)
          (C^2) (2*C^2) E2 hnorm hdiam hlocal
      | _,_ => do
        -- Scales are the actual encoded diagonal and off-diagonal
        -- weights, not products of approximate public multipliers.
        let (aw,sw,ab,sb) := scales.getD (1,offScale.getD 1,1,offScale.getD 1)
        let diag (k : Bool) := if k then ab else aw
        let off (k : Bool) := if k then sb else sw
        let a (k : Bool) := (decodeFloat (diag k)).getD 0
        let s (k : Bool) := (decodeFloat (off k)).getD 0
        if hs : ∀ k, decodeFloat (diag k) = some (a k) ∧
            decodeFloat (off k) = some (s k) ∧
            0 ≤ a k ∧ 0 ≤ s k ∧ (s k)^2 ≤ 2*(a k)^2 then
          if (a false = 0 ∧ a true = 0) ∨
              (scales.isNone ∧ s false = 0) then none else do
          let layout := momentCenteredCompactIndices p (fun k => a k != 0)
          let j (i : Fin layout.length) := layout[i.val]'i.isLt
          let coefficient (i : Fin layout.length) :=
            if (j i).2.1 = (j i).2.2 then diag (j i).1 else off (j i).1
          let weight (i : Fin layout.length) :=
            if (j i).2.1 = (j i).2.2 then a (j i).1 else s (j i).1
          have hscale (i : Fin layout.length) :
              decodeFloat (coefficient i) = some (weight i) ∧ 0 ≤ weight i := by
            by_cases h : (j i).2.1 = (j i).2.2
            · simpa only [coefficient,weight,h,ite_true] using
                And.intro (hs (j i).1).1 (hs (j i).1).2.2.1
            · simpa only [coefficient,weight,h,ite_false] using
                And.intro (hs (j i).1).2.1 (hs (j i).1).2.2.2.1
          have hlist : List.ofFn j = layout := by
            apply List.ext_getElem
            · simp
            · intro i hi hj
              simp [j]
          have hcontract (g : Bool → Fin p → Fin p → Rat)
              (hg : ∀ k i j, g k i j = g k j i) :
              (List.ofFn (fun i : Fin layout.length =>
                (if weight i ≠ 1 then g (j i).1 (j i).2.1 (j i).2.2*weight i
                 else g (j i).1 (j i).2.1 (j i).2.2)^2)).sum ≤
              momentCenteredEnergy a g := by
            let e (t : Bool × Fin p × Fin p) :=
              (g t.1 t.2.1 t.2.2*(if t.2.1 = t.2.2 then a t.1 else s t.1))^2
            have he (i : Fin layout.length) :
                (if weight i ≠ 1 then g (j i).1 (j i).2.1 (j i).2.2*weight i
                 else g (j i).1 (j i).2.1 (j i).2.2)^2 = e (j i) := by
              by_cases h : weight i = 1
              · simp only [ne_eq,h,not_true_eq_false,ite_false]
                change _ = (g (j i).1 (j i).2.1 (j i).2.2*weight i)^2
                rw [h,mul_one]
              · simp only [ne_eq,h,not_false_eq_true,ite_true]
                rfl
            simp only [he]
            change (List.ofFn (e ∘ j)).sum ≤ _
            rw [← List.map_ofFn,hlist]
            exact momentCenteredCompact_weighted_energy_le g a s _
              (fun k => (hs k).2.2.2.2) hg
          let M := max ((a false)^2) ((a true)^2)
          have hM (k : Bool) : (a k)^2 ≤ M := by
            cases k
            · exact le_max_left _ _
            · exact le_max_right _ _
          have hMn : 0 ≤ M := (sq_nonneg (a false)).trans (le_max_left _ _)
          have hnormW (xs : List (Nat × Array FloatArray)) (hx : Domain.member d xs) :
              momentCenteredEnergy a (momentCenteredGramExact f (occupied xs)) ≤ M*C^2 := by
            apply (momentCenteredEnergy_le a _ M hM).trans
            apply mul_le_mul_of_nonneg_left _ hMn
            simpa only [momentCenteredEnergy,one_mul,ideal,idealAt] using hnorm xs hx
          have hdiamW (xs ys : List (Nat × Array FloatArray))
              (hx : Domain.member d xs) (hy : Domain.member d ys) :
              momentCenteredEnergy a (fun k i j =>
                momentCenteredGramExact f (occupied xs) k i j -
                momentCenteredGramExact f (occupied ys) k i j) ≤ M*(2*C^2) := by
            apply (momentCenteredEnergy_le a _ M hM).trans
            apply mul_le_mul_of_nonneg_left _ hMn
            simpa only [momentCenteredEnergy,one_mul,ideal,idealAt] using hdiam xs ys hx hy
          let EW := (a false)^2*(4*w*Q)^2+(a true)^2*((1+2*w)*Q)^2
          have hlocalW (r : Nat × Array FloatArray) (xs : List (Nat × Array FloatArray))
              (hx : Domain.member d (r::xs)) :
              momentCenteredEnergy a (fun k i j =>
                momentCenteredGramExact f (occupied (momentCalendarRecords d.slots (r::xs))) k i j -
                momentCenteredGramExact f (occupied (momentCalendarRecords d.slots xs)) k i j) ≤ EW := by
            have ha (k : Bool) : (if k then a true else a false) = a k := by cases k <;> rfl
            simpa only [momentCenteredEnergy,occupied,momentCalendarOccupied_records,ha,EW,w] using
              (momentCalendarCentered_weighted_edit_le d f Q hQ henergy (a false) (a true) r xs hx)
          certifyCenteredLayout? d index row (fun _ _ => rfl) j (fun i => weight i ≠ 1)
            coefficient weight (fun i _ => hscale i) budgetAt hrow
            (momentCenteredEnergy a) hcontract
            (M*C^2) (M*(2*C^2)) EW hnormW hdiamW hlocalW
        else none
  else none

set_option maxHeartbeats 400000 in
/-- A nonnegative calendar lag is one rectangular tensor contraction,
    with exactly the public number of possible aligned pairs. The
    geometry uses field radii rather than expanded polynomial terms. -/
def certifyCalendarLag? (d : MomentCalendarDomain)
    (left right : Fin d.row.fields.size) (lag : Nat)
    (hz : Domain.member d.row (momentCalendarZero d)) :
    Option (CertifiedCalendarBlock d) := do
  let zero := momentCalendarZero d
  let p := (d.row.fields[left.val]'left.isLt).width
  let q := (d.row.fields[right.val]'right.isLt).width
  let L := (d.row.fields[left.val]'left.isLt).radius
  let R := (d.row.fields[right.val]'right.isLt).radius
  let n := d.slots-lag
  let pairs (xs : List (Nat × Array FloatArray)) :=
    (List.range n).map fun i =>
      (momentCalendarSlot zero xs i,momentCalendarSlot zero xs (i+lag))
  let l (x : Array FloatArray × Array FloatArray) (a : Fin p) :=
    momentRowCoordinate (momentField x.1 left.val) a.val
  let r (x : Array FloatArray × Array FloatArray) (b : Fin q) :=
    momentRowCoordinate (momentField x.2 right.val) b.val
  let f (x : Array FloatArray × Array FloatArray) (a : Fin p) := (decodeFloat (l x a)).getD 0
  let g (x : Array FloatArray × Array FloatArray) (b : Fin q) := (decodeFloat (r x b)).getD 0
  let exactGram (xs : List (Nat × Array FloatArray)) (a : Fin p) (b : Fin q) :=
    ((pairs xs).map fun x => f x a*g x b).sum
  let ideal (xs : List (Nat × Array FloatArray)) (i : Fin (p*q)) :=
    exactGram xs (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  let gram (xs : List (Nat × Array FloatArray)) := torchCrossMoments l r (pairs xs)
  let coord (xs : List (Nat × Array FloatArray)) (i : Fin (p*q)) :=
    Tensor.get2 (gram xs) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  let C2 := ((n : Rat)*L*R)^2
  if hlag : d.slots ≤ lag then none else
  if hLR : 0 ≤ L ∧ 0 ≤ R then do
    match hp : (MomentBounds.exact L).mul? (MomentBounds.exact R) with
    | none => none
    | some prod =>
      if h : momentPairwiseFactor n ≤ 1 ∧
          momentPairwiseRange n prod ≤ momentMaxFinite then
        have hmem (xs : List (Nat × Array FloatArray)) (hx : Domain.member d xs)
            (x : Array FloatArray × Array FloatArray) (hm : x ∈ pairs xs) :
            Domain.member d.row x.1 ∧ Domain.member d.row x.2 := by
          obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
          exact ⟨momentCalendarSlot_member d zero hz xs hx i,
            momentCalendarSlot_member d zero hz xs hx (i+lag)⟩
        have hL : (MomentBounds.exact L).Valid := ⟨hLR.1,hLR.1,le_rfl⟩
        have hR : (MomentBounds.exact R).Valid := ⟨hLR.2,hLR.2,le_rfl⟩
        let budget := prod.reduce n
        have hrow (xs : List (Nat × Array FloatArray)) (hx : Domain.member d xs)
            (i : Fin (p*q)) :
            |ideal xs i| ≤ budget.ideal ∧
              ∃ t : Rat, decodeFloat (coord xs i) = some t ∧
                |t| ≤ budget.rounded ∧ |t-ideal xs i| ≤ budget.error := by
          let a := (finProdFinEquiv.symm i).1
          let b := (finProdFinEquiv.symm i).2
          have hm (x : Array FloatArray × Array FloatArray) (hxm : x ∈ pairs xs) :=
            hmem xs hx x hxm
          have hprod (x : Array FloatArray × Array FloatArray) (hxm : x ∈ pairs xs) :
              |f x a*g x b| ≤ prod.ideal ∧
                ∃ t : Rat, decodeFloat (l x a*r x b) = some t ∧
                  |t| ≤ prod.rounded ∧ |t-f x a*g x b| ≤ prod.error := by
            have hl := momentRow_decode (d.row.fields[left.val]'left.isLt)
              (momentField x.1 left.val) ((hm x hxm).1.2 left) a
            have hr := momentRow_decode (d.row.fields[right.val]'right.isLt)
              (momentField x.2 right.val) ((hm x hxm).2.2 right) b
            exact ((MomentBounds.exact L).mul_sound (MomentBounds.exact R) prod hL hR hp
              (l x a) (r x b) (f x a) (g x b) (f x a) (g x b)
              hl.1 hr.1 hl.2 hr.2 hl.2 hr.2 (by simp [MomentBounds.exact])
              (by simp [MomentBounds.exact])).2
          have hs : (pairs xs).length ≤ n := by simp [pairs]
          have cert := prod.reduce_sound n
            ((MomentBounds.exact L).mul_valid (MomentBounds.exact R) prod hL hR hp)
            (pairs xs) hs (fun x => l x a*r x b) (fun x => f x a*g x b) hprod h.1 h.2
          change |exactGram xs a b| ≤ budget.ideal ∧
            ∃ t : Rat, decodeFloat (Tensor.get2 (gram xs) a b) = some t ∧
              |t| ≤ budget.rounded ∧ |t-exactGram xs a b| ≤ budget.error
          rw [show Tensor.get2 (gram xs) a b =
            nativeMomentCoordinate (fun x => l x a*r x b) (pairs xs) from
              torchCrossMoments_get l r (pairs xs) a b]
          exact cert.2
        have hnorm (xs : List (Nat × Array FloatArray)) (hx : Domain.member d xs) :
            (List.ofFn (fun i => (ideal xs i)^2)).sum ≤ C2 := by
          let w (_ : Fin (pairs xs).length) : Rat := 1
          let F (i : Fin (pairs xs).length) := f (pairs xs)[i.val]
          let G (i : Fin (pairs xs).length) := g (pairs xs)[i.val]
          have hleft : momentModeTrace w F ≤ (n : Rat)*L^2 := by
            unfold momentModeTrace
            rw [Finset.sum_comm]
            calc
              _ ≤ ∑ _ : Fin (pairs xs).length, L^2 := by
                apply Finset.sum_le_sum
                intro i _
                have hm := hmem xs hx (pairs xs)[i.val] (List.getElem_mem i.isLt)
                have he := (hm.1.2 left).2.2.2.1
                rw [List.sum_ofFn] at he
                simpa [w,F,f,l,momentRowRat] using he
              _ = _ := by simp [pairs]
          have hright : momentModeTrace w G ≤ (n : Rat)*R^2 := by
            unfold momentModeTrace
            rw [Finset.sum_comm]
            calc
              _ ≤ ∑ _ : Fin (pairs xs).length, R^2 := by
                apply Finset.sum_le_sum
                intro i _
                have hm := hmem xs hx (pairs xs)[i.val] (List.getElem_mem i.isLt)
                have he := (hm.2.2 right).2.2.2.1
                rw [List.sum_ofFn] at he
                simpa [w,G,g,r,momentRowRat] using he
              _ = _ := by simp [pairs]
          have he (a : Fin p) (b : Fin q) :
              exactGram xs a b = momentModeCross w F G a b := by
            unfold exactGram momentModeCross
            rw [momentListMap_sum]
            simp [w,F,G]
          change (List.ofFn (fun i : Fin (p*q) =>
            (exactGram xs (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)^2)).sum ≤ C2
          rw [momentProduct_sum (fun a b => (exactGram xs a b)^2)]
          simp only [he]
          exact (momentModeCross_energy_le w F G (fun _ => by decide)).trans
            ((mul_le_mul hleft hright (momentModeTrace_nonneg w G (fun _ => by decide))
              (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))).trans (by dsimp [C2]; ring_nf; rfl))
        have hdiam (xs ys : List (Nat × Array FloatArray))
            (hx : Domain.member d xs) (hy : Domain.member d ys) :
            (List.ofFn (fun i => (ideal xs i-ideal ys i)^2)).sum ≤ 4*C2 := by
          have h1 := hnorm xs hx
          have h2 := hnorm ys hy
          rw [List.sum_ofFn] at h1 h2 ⊢
          calc
            _ ≤ ∑ i : Fin (p*q), (2*(ideal xs i)^2+2*(ideal ys i)^2) := by
              apply Finset.sum_le_sum
              intro i _
              nlinarith only [sq_nonneg (ideal xs i+ideal ys i)]
            _ ≤ 4*C2 := by
              rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
              linarith only [h1,h2]
        let compute (xs : List (List (Nat × Array FloatArray))) :=
          torchMoments (fun t (i : Fin (p*q)) =>
            Tensor.get2 t (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) (xs.map gram)
        have hcompute (xs : List (List (Nat × Array FloatArray))) :
            compute xs = nativeMoments coord xs := by
          unfold compute
          rw [torchMoments_eq, nativeMoments_map]
        let block : CertifiedUnitBlock d := CertifiedUnitBlock.ofFn (d := d) (k := p*q)
          (fun i => ⟨fun xs => coord xs i,fun xs => ideal xs i,budget,
            fun xs hx => hrow xs hx i⟩) C2 (4*C2) hnorm hdiam compute hcompute
        let layout : CalendarLagLayout block := ⟨calendarLagCoordinates d left right lag false,
          fun xs => by
            simp only [block,CertifiedUnitBlock.ofFn,calendarLagCoordinates,List.map_ofFn,
              Function.comp_def,Bool.false_eq_true,ite_false]
            apply congrArg List.ofFn
            funext i
            unfold ideal exactGram pairs CalendarLagCoordinate.exact
            rw [List.map_map]
            rfl⟩
        let nativeLag : {l : CalendarNativeLag d // ∀ xs, (l.run xs).toList = block.run xs} :=
          ⟨⟨left,right,lag⟩,fun _ => rfl⟩
        if hz0 : (∀ a : Fin p, momentRowRat (momentField zero left.val) a.val = 0) ∧
            (∀ b : Fin q, momentRowRat (momentField zero right.val) b.val = 0) then
          have hcanon (xs : List (Nat × Array FloatArray)) (a : Fin p) (b : Fin q) :
              exactGram (momentCalendarRecords d.slots xs) a b =
                momentCalendarLagExact d left right lag zero xs a b := by
            unfold exactGram pairs momentCalendarLagExact
            rw [List.map_map]
            congr 1
            apply List.map_congr_left
            intro j hj
            have hj' := List.mem_range.mp hj
            have h1 : j < d.slots := by omega
            have h2 : j+lag < d.slots := by omega
            simp only [Function.comp_def,f,g,l,r,momentRowRat,momentCalendarSlot,
              momentCalendarSelect_records d.slots xs j h1,
              momentCalendarSelect_records d.slots xs (j+lag) h2]
          return ⟨block,(momentLagDegree lag*L*R)^2,fun r xs hx => by
            simp only [block,CertifiedUnitBlock.ofFn,List.map_ofFn,Function.comp_def]
            change ((List.ofFn (fun i : Fin (p*q) =>
              (ideal (momentCalendarRecords d.slots (r::xs)) i -
                ideal (momentCalendarRecords d.slots xs) i)^2)).sum) ≤ _
            -- The coordinate map of the joint block is the row-major Gram.
            rw [momentProduct_sum (fun a b =>
              (exactGram (momentCalendarRecords d.slots (r::xs)) a b -
                exactGram (momentCalendarRecords d.slots xs) a b)^2)]
            simp only [hcanon]
            exact momentCalendarLagCons_energy_le d left right lag zero hz hz0.1 hz0.2 r xs hx,
              some layout,none,some nativeLag,none,none⟩
        else return { CertifiedCalendarBlock.ofUnit block with lagLayout := some layout, nativeLag := some nativeLag }
      else none
  else none

end OpenDP
