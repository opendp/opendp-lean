module

public import OpenDP.Metrics
public import OpenDP.Measurements.ZeroScale
public import OpenDP.Numerics.ScoreUnits
import all Init.Data.FloatArray.Basic
public import OpenDP.Samplers.Selection
public import OpenDP.Samplers.PermuteAndFlipLaw
public import OpenDP.Samplers.Peeling
public import OpenDP.Measures.BoundedRange

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

def orientedScore (negate : Bool) (s : Int) : Int :=
  if negate then -s else s

def scoreAt (x : Array Int) (i : Fin n) : Int :=
  x[i.val]?.getD 0

def scoreUpper (negate : Bool) (x : List Int) : Int :=
  ((x.map (orientedScore negate)).max?).getD 0

private theorem scoreAt_mem (x : List Int) (h : x.length = n) (i : Fin n) :
    scoreAt x.toArray i ∈ x := by
  have hi : i.val < x.length := by rw [h]; exact i.isLt
  unfold scoreAt
  rw [List.getElem?_toArray, List.getElem?_eq_getElem hi]
  exact List.getElem_mem _

private theorem scorePair_mem (x y : List Int) (hx : x.length = n)
    (hy : y.length = n) (i : Fin n) :
    (scoreAt x.toArray i, scoreAt y.toArray i) ∈ x.zip y := by
  have hi : i.val < x.length := by rw [hx]; exact i.isLt
  have hj : i.val < y.length := by rw [hy]; exact i.isLt
  apply List.mem_of_getElem? (i := i.val)
  apply List.getElem?_zip_eq_some.mpr
  unfold scoreAt
  rw [List.getElem?_toArray, List.getElem?_toArray,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  exact ⟨rfl,rfl⟩

private theorem scoreUpper_bound (negate : Bool) (x : List Int)
    (s : Int) (hs : s ∈ x) : orientedScore negate s ≤ scoreUpper negate x := by
  have hm : orientedScore negate s ∈ x.map (orientedScore negate) :=
    List.mem_map_of_mem hs
  unfold scoreUpper
  cases he : (x.map (orientedScore negate)).max? with
  | none => rw [List.max?_eq_none_iff.mp he] at hm; simp at hm
  | some m => exact (List.max?_le_iff he).1 (le_refl m) _ hm

def gapNum (negate : Bool) (x : Array Int) (upper : Int)
    (den : Nat) (i : Fin n) : Nat :=
  (upper - orientedScore negate (scoreAt x i)).toNat * den

private theorem gapNum_real (negate : Bool) (x : List Int) (hx : x.length = n)
    (den : Nat) (i : Fin n) :
    (gapNum negate x.toArray (scoreUpper negate x) den i : ℝ) =
      ((scoreUpper negate x : ℝ) - (orientedScore negate (scoreAt x.toArray i) : ℝ)) * den := by
  have h := scoreUpper_bound negate x _ (scoreAt_mem x hx i)
  unfold gapNum
  have he : (((scoreUpper negate x - orientedScore negate (scoreAt x.toArray i)).toNat : Nat) : Int) =
      scoreUpper negate x - orientedScore negate (scoreAt x.toArray i) :=
    Int.toNat_of_nonneg (sub_nonneg.mpr h)
  have hr : (((scoreUpper negate x - orientedScore negate (scoreAt x.toArray i)).toNat : Nat) : ℝ) =
      (scoreUpper negate x : ℝ) - (orientedScore negate (scoreAt x.toArray i) : ℝ) := by
    exact_mod_cast he
  rw [Nat.cast_mul,hr]

/-- One linear preprocessing pass to find an offset and convert to a
    random-access array. Proposals then access a single score in O(1). -/
def integerExponentialChoice (n : Nat) (hn : 0 < n)
    (num den : Nat) (hp : 0 < num) (negate : Bool) (x : List Int) : Sampler (Fin n) :=
  let scores := x.toArray
  let upper := scoreUpper negate x
  Sampler.exponentialChoice n hn (gapNum negate scores upper den) (fun _ => num) (fun _ => hp)

theorem integerExponentialChoice_normalized (n : Nat) (hn : 0 < n)
    (num den : Nat) (hp : 0 < num) (negate : Bool) (x : List Int) :
    (integerExponentialChoice n hn num den hp negate x).Normalized :=
  Sampler.exponentialChoice_normalized _ _ _ _ _

/-- Offsets cancel in the pairwise log-weight changes, even when the
    two datasets have different maxima. Negation reverses the range. -/
theorem integerExponentialChoice_logRange (n : Nat) (_hn : 0 < n)
    (num den : Nat) (hp : 0 < num) (negate : Bool) (x y : List Int)
    (hx : x.length = n) (hy : y.length = n) (D : Nat)
    (hRange : ∀ i j : Fin n,
      (scoreAt x.toArray i - scoreAt y.toArray i) -
      (scoreAt x.toArray j - scoreAt y.toArray j) ≤ (D : Int))
    (i j : Fin n) :
    (-(gapNum negate x.toArray (scoreUpper negate x) den i : ℝ)/num -
       (-(gapNum negate y.toArray (scoreUpper negate y) den i : ℝ)/num)) -
    (-(gapNum negate x.toArray (scoreUpper negate x) den j : ℝ)/num -
       (-(gapNum negate y.toArray (scoreUpper negate y) den j : ℝ)/num)) ≤
       (den : ℝ)*(D : ℝ)/num := by
  simp only [gapNum_real negate x hx, gapNum_real negate y hy]
  have h (a b : Fin n) :
      ((scoreAt x.toArray a : ℝ) - (scoreAt y.toArray a : ℝ)) -
      ((scoreAt x.toArray b : ℝ) - (scoreAt y.toArray b : ℝ)) ≤ (D : ℝ) := by
    exact_mod_cast hRange a b
  have hs : (0 : ℝ) < num := by exact_mod_cast hp
  have hr :
      ((orientedScore negate (scoreAt x.toArray i) : ℝ) -
       (orientedScore negate (scoreAt y.toArray i) : ℝ)) -
      ((orientedScore negate (scoreAt x.toArray j) : ℝ) -
       (orientedScore negate (scoreAt y.toArray j) : ℝ)) ≤ (D : ℝ) := by
    cases negate
    · simpa only [orientedScore, Bool.false_eq_true, ite_false] using h i j
    · simp only [orientedScore, ite_true, Int.cast_neg]
      linarith [h j i]
  have hmul := mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ den by positivity)
  field_simp
  nlinarith

theorem integerExponentialChoice_bound (n : Nat) (hn : 0 < n)
    (num den : Nat) (hp : 0 < num) (negate : Bool) (x y : List Int)
    (hx : x.length = n) (hy : y.length = n) (D : Nat)
    (hRange : ∀ i j : Fin n,
      (scoreAt x.toArray i - scoreAt y.toArray i) -
      (scoreAt x.toArray j - scoreAt y.toArray j) ≤ (D : Int))
    (event : Fin n → Bool) :
    Law.mass (integerExponentialChoice n hn num den hp negate x).law event ≤
      ENNReal.ofReal (Real.exp ((den : ℝ)*(D : ℝ)/num)) *
        Law.mass (integerExponentialChoice n hn num den hp negate y).law event := by
  unfold integerExponentialChoice
  apply Sampler.exponentialChoice_range
  exact integerExponentialChoice_logRange n hn num den hp negate x y hx hy D hRange


/-- The same log-weight range controls the width of the privacy loss:
    the two log normalizers add a constant independent of the candidate. -/
theorem exponentialChoice_zCDP (n : Nat) (hn : 0 < n)
    (num den num' den' : Fin n → Nat)
    (hd : ∀ i, 0 < den i) (hd' : ∀ i, 0 < den' i)
    (D : Rat) (hD : 0 ≤ D)
    (hRange : ∀ i j,
      (-(num i : ℝ)/(den i : ℝ) - (-(num' i : ℝ)/(den' i : ℝ))) -
      (-(num j : ℝ)/(den j : ℝ) - (-(num' j : ℝ)/(den' j : ℝ))) ≤ (D : ℝ)) :
    ZCDP.Holds (D^2/8) (Sampler.exponentialChoice n hn num den hd).law
      (Sampler.exponentialChoice n hn num' den' hd').law := by
  classical
  let p := Sampler.exponentialChoice n hn num den hd
  let q := Sampler.exponentialChoice n hn num' den' hd'
  let u (i : Fin n) : ℝ := -(num i : ℝ)/(den i : ℝ)
  let v (i : Fin n) : ℝ := -(num' i : ℝ)/(den' i : ℝ)
  obtain ⟨a, ha, hp⟩ := Sampler.exponentialChoice_proportional n hn num den hd
  obtain ⟨b, hb, hq⟩ := Sampler.exponentialChoice_proportional n hn num' den' hd'
  let loss (i : Fin n) : ℝ := Real.log a - Real.log b + u i - v i
  change ∀ i, (p.law i).toReal = a * Real.exp (u i) at hp
  change ∀ i, (q.law i).toReal = b * Real.exp (v i) at hq
  have hr (i j : Fin n) : loss i - loss j ≤ (D : ℝ) := by
    change Real.log a - Real.log b + u i - v i -
      (Real.log a - Real.log b + u j - v j) ≤ (D : ℝ)
    have h : u i - v i - (u j - v j) ≤ (D : ℝ) := hRange i j
    linarith
  let losses := Finset.univ.image loss
  have hne : losses.Nonempty := ⟨loss ⟨0,hn⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  let lo := losses.min' hne
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem losses hne)
  have hRange' (i : Fin n) : lo ≤ loss i ∧ loss i ≤ lo+(D : ℝ) := by
    constructor
    · exact Finset.min'_le losses _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · have h := hr i j
      change loss j = lo at hj
      linarith
  refine boundedRange_zCDP p.law q.law
    (Sampler.exponentialChoice_normalized n hn num den hd)
    (Sampler.exponentialChoice_normalized n hn num' den' hd') ?_ loss lo D hD hRange' ?_
  · intro i hz
    have h := hp i
    rw [hz, ENNReal.toReal_zero] at h
    exact (mul_pos ha (Real.exp_pos _)).ne' h.symm
  · intro i
    rw [hp, hq]
    change b * Real.exp (v i) = a * Real.exp (u i) * Real.exp (-(Real.log a - Real.log b + u i - v i))
    rw [mul_assoc a, ← Real.exp_add]
    rw [show u i + -(Real.log a - Real.log b + u i - v i) =
      Real.log b - Real.log a + v i by ring, Real.exp_add,
      Real.exp_sub, Real.exp_log hb, Real.exp_log ha]
    field_simp

theorem integerExponentialChoice_zCDP (n : Nat) (hn : 0 < n)
    (num den : Nat) (hp : 0 < num) (negate : Bool) (x y : List Int)
    (hx : x.length = n) (hy : y.length = n) (D : Nat)
    (hRange : ∀ i j : Fin n,
      (scoreAt x.toArray i - scoreAt y.toArray i) -
      (scoreAt x.toArray j - scoreAt y.toArray j) ≤ (D : Int)) :
    ZCDP.Holds (((den : Rat)*(D : Rat)/num)^2/8)
      (integerExponentialChoice n hn num den hp negate x).law
      (integerExponentialChoice n hn num den hp negate y).law := by
  unfold integerExponentialChoice
  apply exponentialChoice_zCDP
  · positivity
  · intro i j
    push_cast
    exact integerExponentialChoice_logRange n hn num den hp negate x y hx hy D hRange i j


inductive SelectionAlgorithm where
  | exponential
  | permuteAndFlip
  deriving DecidableEq

private theorem gapNum_has_zero (n : Nat) (hn : 0 < n) (negate : Bool)
    (x : List Int) (hx : x.length = n) (den : Nat) :
    ∃ i : Fin n, gapNum negate x.toArray (scoreUpper negate x) den i = 0 := by
  unfold scoreUpper
  cases he : (x.map (orientedScore negate)).max? with
  | none =>
    have h := List.max?_eq_none_iff.mp he
    have hl := congrArg List.length h
    simp [hx] at hl
    omega
  | some m =>
    obtain ⟨a,ha,hm⟩ := List.mem_map.mp (List.max?_mem he)
    obtain ⟨i,hi,ha'⟩ := List.mem_iff_getElem.mp ha
    let j : Fin n := ⟨i,by omega⟩
    refine ⟨j,?_⟩
    have hs : scoreAt x.toArray j = a := by
      unfold scoreAt
      rw [List.getElem?_toArray, List.getElem?_eq_getElem hi]
      exact ha'
    simp only [Option.getD_some,gapNum,hs,hm,sub_self,Int.toNat_zero,zero_mul]

/-- Both algorithms share exact normalized score gaps. A total fallback
    index is used only outside the valid score domain (exhaustion has
    zero probability on every nonempty input of the specified size). -/
def integerSelectionChoice (algorithm : SelectionAlgorithm) (n : Nat) (hn : 0 < n)
    (num den : Nat) (hp : 0 < num) (negate : Bool) (x : List Int) : Sampler (Fin n) :=
  match algorithm with
  | .exponential => integerExponentialChoice n hn num den hp negate x
  | .permuteAndFlip =>
    let scores := x.toArray
    let upper := scoreUpper negate x
    Sampler.map (fun i : Option (Fin n) => i.getD ⟨0,hn⟩)
      (Sampler.permuteAndFlip n (gapNum negate scores upper den) (fun _ => num) (fun _ => hp))

theorem integerSelectionChoice_normalized (algorithm : SelectionAlgorithm) (n : Nat)
    (hn : 0 < n) (num den : Nat) (hp : 0 < num) (negate : Bool) (x : List Int) :
    (integerSelectionChoice algorithm n hn num den hp negate x).Normalized := by
  cases algorithm
  · exact integerExponentialChoice_normalized _ _ _ _ _ _ _
  · unfold integerSelectionChoice
    apply Sampler.map_normalized
    exact Sampler.permuteAndFlipAux_normalized _ _ _ _ _

theorem integerSelectionChoice_bound (algorithm : SelectionAlgorithm) (n : Nat) (hn : 0 < n)
    (num den : Nat) (hp : 0 < num) (negate : Bool) (x y : List Int)
    (hx : x.length = n) (hy : y.length = n) (D : Nat)
    (hRange : ∀ i j : Fin n,
      (scoreAt x.toArray i - scoreAt y.toArray i) -
      (scoreAt x.toArray j - scoreAt y.toArray j) ≤ (D : Int))
    (event : Fin n → Bool) :
    Law.mass (integerSelectionChoice algorithm n hn num den hp negate x).law event ≤
      ENNReal.ofReal (Real.exp ((den : ℝ)*(D : ℝ)/num)) *
        Law.mass (integerSelectionChoice algorithm n hn num den hp negate y).law event := by
  cases algorithm
  · exact integerExponentialChoice_bound n hn num den hp negate x y hx hy D hRange event
  · unfold integerSelectionChoice Sampler.map
    rw [mass_bind_pure,mass_bind_pure]
    apply Sampler.permuteAndFlip_range
    · exact gapNum_has_zero n hn negate x hx den
    · exact gapNum_has_zero n hn negate y hy den
    · exact integerExponentialChoice_logRange n hn num den hp negate x y hx hy D hRange

def selectionGuarantee (algorithm : SelectionAlgorithm) (e : Rat) : DirectionalGuarantee :=
  match algorithm with
  | .exponential => { DirectionalGuarantee.pureDP (Numerics.roundUp e) with
      zcdp := some ⟨e^2/8,0⟩ }
  | .permuteAndFlip => DirectionalGuarantee.pureDP (Numerics.roundUp e)

/-- Zero-scale selection uses the last index to break score ties, as in
    the original OpenDP implementation. -/
def scoreBetter (negate : Bool) (a b : Int × Nat) : Bool :=
  decide (orientedScore negate a.1 > orientedScore negate b.1 ∨
    (a.1 = b.1 ∧ a.2 ≥ b.2))

def deterministicMax (negate : Bool) (x : List Int) : Nat :=
  match x.zipIdx with
  | [] => 0
  | a :: rest => (rest.foldl (fun best b => if scoreBetter negate b best then b else best) a).2

def deterministicTopK (negate : Bool) (k : Nat) (x : List Int) : List Nat :=
  ((x.zipIdx.mergeSort (scoreBetter negate)).take k).map Prod.snd

theorem integerLInfClose_zero (metric : LInfDistance Nat) (x y : List Int)
    (h : integerLInfClose metric x y 0) : x = y := by
  have hl := h.1
  have hc := h.2.1
  clear h
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a xs ih =>
    cases y with
    | nil => simp at hl
    | cons b ys =>
      have hb := hc (a,b) (by simp)
      have he : a = b := by simp at hb; omega
      have ht : xs = ys := ih ys (by simpa using hl)
        (fun p hp => hc p (List.mem_cons_of_mem _ hp))
      rw [he,ht]

def makeZeroIntegerSelection (domain : VectorDomain (IntDomain Int))
    (metric : LInfDistance Nat) (release : List Int → B) :
    VerifiedMeasurement (VectorDomain (IntDomain Int)) (LInfDistance Nat) B :=
  makeZeroScale domain metric True.intro release (fun (d : Nat) => d == 0) (by
    intro x y d hz h
    change Nat at d
    have hd : d = 0 := by simpa using hz
    subst d
    have h := (integralRadiusClose_nat 0 (integerLInfClose metric x y)).mp h
    rw [integerLInfClose_zero metric x y h])

/-- Fixed positive size is checked at construction; the measurement
    releases only an index, not a score. -/
def makeIntegerNoisyMaxPositive (domain : VectorDomain (IntDomain Int))
    (metric : LInfDistance Nat) (n : Nat) (hn : 0 < n)
    (hsize : domain.size = some n) (num den : Nat) (hp : 0 < num)
    (negate : Bool := false) (algorithm : SelectionAlgorithm := .exponential) :
    VerifiedMeasurement (VectorDomain (IntDomain Int)) (LInfDistance Nat) Nat :=
  let m : VerifiedMeasurement (VectorDomain (IntDomain Int)) (LInfDistance Nat) (Fin n) := {
    inputDomain := domain
    inputMetric := metric
    inputCompatible := True.intro
    eval := integerSelectionChoice algorithm n hn num den hp negate
    map d :=
      let e := (den : Rat)*(metric.rangeBound d : Rat)/num
      PrivacyGuarantee.symmetric (selectionGuarantee algorithm e)
    normalized x _ := integerSelectionChoice_normalized algorithm n hn num den hp negate x
    private' x y d hx hy h := by
      have h := (integralRadiusClose_nat d (integerLInfClose metric x y)).mp h
      have hx' : x.length = n := by simpa only [hsize] using hx.1
      have hy' : y.length = n := by simpa only [hsize] using hy.1
      have hR (i j : Fin n) :
          (scoreAt x.toArray i - scoreAt y.toArray i) -
          (scoreAt x.toArray j - scoreAt y.toArray j) ≤ (metric.rangeBound d : Int) :=
        integerLInfClose_range h (scorePair_mem x y hx' hy' i) (scorePair_mem x y hx' hy' j)
      have sound (u v : List Int) (hu : u.length = n) (hv : v.length = n)
          (hR' : ∀ i j : Fin n,
            (scoreAt u.toArray i - scoreAt v.toArray i) -
            (scoreAt u.toArray j - scoreAt v.toArray j) ≤ (metric.rangeBound d : Int)) :
          (let e := (den : Rat)*(metric.rangeBound d : Rat)/num
           selectionGuarantee algorithm e).Holds
            (integerSelectionChoice algorithm n hn num den hp negate u).law
            (integerSelectionChoice algorithm n hn num den hp negate v).law := by
        let e := (den : Rat)*(metric.rangeBound d : Rat)/num
        have pure : (DirectionalGuarantee.pureDP (Numerics.roundUp e)).Holds
            (integerSelectionChoice algorithm n hn num den hp negate u).law
            (integerSelectionChoice algorithm n hn num den hp negate v).law := by
          apply DirectionalGuarantee.pureDP_sound
          apply MaxDivergence.of_exp_bound
          · dsimp [e]; positivity
          · intro event
            dsimp [e]
            push_cast
            exact integerSelectionChoice_bound algorithm n hn num den hp negate u v hu hv _ hR' event
        cases algorithm with
        | permuteAndFlip => exact pure
        | exponential =>
          have z := DirectionalGuarantee.zCDP_sound (e^2/8) _ _
            (integerExponentialChoice_zCDP n hn num den hp negate u v hu hv _ hR')
          exact ⟨pure.1,pure.2.1,pure.2.2.1,z.2.2.2.1,pure.2.2.2.2⟩
      constructor
      · exact sound x y hx' hy' hR
      · apply sound y x hy' hx'
        intro i j
        have hh := hR j i
        omega
  }
  m.postprocess Fin.val

def makeIntegerNoisyMax (domain : VectorDomain (IntDomain Int))
    (metric : LInfDistance Nat) (n : Nat) (hn : 0 < n)
    (hsize : domain.size = some n) (num den : Nat)
    (negate : Bool) (algorithm : SelectionAlgorithm) :
    VerifiedMeasurement (VectorDomain (IntDomain Int)) (LInfDistance Nat) (Nat) :=
  let positive (hp : 0 < num) := makeIntegerNoisyMaxPositive domain metric n hn hsize num den hp negate algorithm
  let zero := makeZeroIntegerSelection domain metric (deterministicMax negate)
  {
    inputDomain := domain
    inputMetric := metric
    inputCompatible := True.intro
    eval x := if hp : 0 < num then (positive hp).eval x else zero.eval x
    map d := if hp : 0 < num then (positive hp).map d else zero.map d
    normalized x hx := by
      by_cases hp : 0 < num
      · simp only [dite_eq_left hp]
        exact (positive hp).normalized x hx
      · simp only [dite_eq_right hp]
        exact zero.normalized x hx
    private' x y d hx hy h := by
      by_cases hp : 0 < num
      · simp only [dite_eq_left hp]
        exact (positive hp).private' x y d hx hy h
      · simp only [dite_eq_right hp]
        exact zero.private' x y d hx hy h
  }

/-- Decode scale exactly; no rational interchange is required by callers. -/
def makeNoisyMax (domain : VectorDomain (IntDomain Int))
    (metric : LInfDistance Nat) (scale : Float) (negate : Bool := false) (algorithm : SelectionAlgorithm := .exponential) :
    Option (VerifiedMeasurement (VectorDomain (IntDomain Int)) (LInfDistance Nat) Nat) := do
  let s ← decodeFloat scale
  match hs : domain.size with
  | none => none
  | some n =>
    if hn : 0 < n then
      if 0 ≤ s then
        some (makeIntegerNoisyMax domain metric n hn hs s.num.toNat s.den negate algorithm)
      else none
    else none

def makeNoisyMaxFloatDistance [ExactRatCast Q] (domain : VectorDomain (IntDomain Int))
    (metric : LInfDistance Q) (scale : Float) (negate : Bool := false) (algorithm : SelectionAlgorithm := .exponential) :
    Option (VerifiedMeasurement (VectorDomain (IntDomain Int)) (LInfDistance Q) Nat) := do
  let s ← decodeFloat scale
  match hs : domain.size with
  | none => none
  | some n =>
    if hn : 0 < n then
      if 0 ≤ s then
        let m := makeIntegerNoisyMax domain {monotonic := metric.monotonic}
          n hn hs s.num.toNat s.den negate algorithm
        some (m.withDistance metric integralRadius True.intro
          (by
            intro x y d r hr h
            change Q at d
            change Nat at r
            change integralRadiusClose d (integerLInfClose metric x y) at h
            change integralRadiusClose r (integerLInfClose metric x y)
            exact (integralRadiusClose_nat r _).2 (integralRadiusClose_of_some hr h)))
      else none
    else none

/-- Unsigned scores embed exactly into signed integer scores. -/
def embedUnsignedScores (domain : VectorDomain (IntDomain Nat))
    (metric : LInfDistance Nat) (n : Nat) (hsize : domain.size = some n) :
    VerifiedTransformation (VectorDomain (IntDomain Nat)) (LInfDistance Nat)
      (VectorDomain (IntDomain Int)) (LInfDistance Nat) :=
  let target : VectorDomain (IntDomain Int) := {size := some n, elementDomain := {}}
  show VerifiedTransformation (VectorDomain (IntDomain Nat)) (LInfDistance Nat)
      (VectorDomain (IntDomain Int)) (LInfDistance Nat) from {
    inputDomain := domain
    inputMetric := metric
    outputDomain := target
    outputMetric := metric
    eval := List.map Int.ofNat
    map := id
    inputCompatible := True.intro
    outputCompatible := True.intro
    valid := by
      intro xs hx
      have h : xs.length = n := by simpa only [hsize] using hx.1
      exact ⟨by simpa only [List.length_map] using h,
        fun _ _ => ⟨⟨True.intro,True.intro⟩,⟨True.intro,True.intro⟩⟩⟩
    stable _ _ _ _ _ h := h }

def makeNatIntegerNoisyMax (domain : VectorDomain (IntDomain Nat))
    (metric : LInfDistance Nat) (n : Nat) (hn : 0 < n)
    (hsize : domain.size = some n) (num den : Nat) 
    (negate : Bool := false) (algorithm : SelectionAlgorithm := .exponential) :
    VerifiedMeasurement (VectorDomain (IntDomain Nat)) (LInfDistance Nat) Nat :=
  let f := embedUnsignedScores domain metric n hsize
  thenMeasurementCompatible f
    (makeIntegerNoisyMax f.outputDomain metric n hn rfl num den negate algorithm) rfl rfl

def makeNatNoisyMax (domain : VectorDomain (IntDomain Nat))
    (metric : LInfDistance Nat) (scale : Float) (negate : Bool := false) (algorithm : SelectionAlgorithm := .exponential) :
    Option (VerifiedMeasurement (VectorDomain (IntDomain Nat)) (LInfDistance Nat) Nat) := do
  let s ← decodeFloat scale
  match hs : domain.size with
  | none => none
  | some n =>
    if hn : 0 < n then
      if 0 ≤ s then
        some (makeNatIntegerNoisyMax domain metric n hn hs s.num.toNat s.den negate algorithm)
      else none
    else none

def makeNatNoisyMaxFloatDistance [ExactRatCast Q] (domain : VectorDomain (IntDomain Nat))
    (metric : LInfDistance Q) (scale : Float) (negate : Bool := false) (algorithm : SelectionAlgorithm := .exponential) :
    Option (VerifiedMeasurement (VectorDomain (IntDomain Nat)) (LInfDistance Q) Nat) := do
  let s ← decodeFloat scale
  match hs : domain.size with
  | none => none
  | some n =>
    if hn : 0 < n then
      if 0 ≤ s then
        let m := makeNatIntegerNoisyMax domain {monotonic := metric.monotonic}
          n hn hs s.num.toNat s.den negate algorithm
        some (m.withDistance metric integralRadius True.intro
          (by
            intro x y d r hr h
            change Q at d
            change Nat at r
            change integralRadiusClose d (integerLInfClose metric (x.map Int.ofNat) (y.map Int.ofNat)) at h
            change integralRadiusClose r (integerLInfClose metric (x.map Int.ofNat) (y.map Int.ofNat))
            exact (integralRadiusClose_nat r _).2 (integralRadiusClose_of_some hr h)))
      else none
    else none

/-- Select among the remaining original candidate indices. The
    conditional range bound is unchanged by restriction to a subset. -/
def integerSelectionDraw (algorithm : SelectionAlgorithm) (num den : Nat)
    (hp : 0 < num) (negate : Bool) (scores : Array Int)
    (n : Nat) (xs : Vector (Fin m) (n+1)) : Sampler (Fin (n+1)) :=
  integerSelectionChoice algorithm (n+1) (Nat.succ_pos n) num den hp negate
    (xs.toList.map (scoreAt scores))

private theorem scoreAt_candidates (scores : Array Int)
    (xs : Vector (Fin m) n) (i : Fin n) :
    scoreAt (xs.toList.map (scoreAt scores)).toArray i =
      scoreAt scores xs[i.val] := by
  have hi : i.val < (xs.toList.map (scoreAt scores)).length := by
    simp
  change ((xs.toList.map (scoreAt scores)).toArray[i.val]?).getD 0 = _
  rw [List.getElem?_toArray,List.getElem?_eq_getElem hi,List.getElem_map,Vector.getElem_toList]
  rfl

def integerTopK (algorithm : SelectionAlgorithm) (n k : Nat)
    (num den : Nat) (hp : 0 < num) (negate : Bool) (x : List Int) :
    Sampler (List (Fin n)) :=
  Sampler.peel (integerSelectionDraw algorithm num den hp negate x.toArray)
    k n (Vector.ofFn id)

theorem integerTopK_normalized (algorithm : SelectionAlgorithm) (n k : Nat)
    (num den : Nat) (hp : 0 < num) (negate : Bool) (x : List Int) :
    (integerTopK algorithm n k num den hp negate x).Normalized := by
  apply Sampler.peel_normalized
  intro j xs
  exact integerSelectionChoice_normalized _ _ _ _ _ _ _ _

theorem integerTopK_bound (algorithm : SelectionAlgorithm) (n k : Nat)
    (hk : k ≤ n) (num den : Nat) (hp : 0 < num) (negate : Bool)
    (x y : List Int) (D : Nat)
    (hRange : ∀ i j : Fin n,
      (scoreAt x.toArray i-scoreAt y.toArray i) -
      (scoreAt x.toArray j-scoreAt y.toArray j) ≤ (D : Int))
    (event : List (Fin n) → Bool) :
    Law.mass (integerTopK algorithm n k num den hp negate x).law event ≤
      (ENNReal.ofReal (Real.exp ((den : ℝ)*(D : ℝ)/num)))^k *
        Law.mass (integerTopK algorithm n k num den hp negate y).law event := by
  apply Law.mass_le_mul
  apply Sampler.peel_point_bound _ _ _ _ k n _ hk
  intro j xs i
  apply Law.point_le_mul
  intro ev
  unfold integerSelectionDraw
  apply integerSelectionChoice_bound
  · simp
  · simp
  · intro a b
    simp only [scoreAt_candidates]
    exact hRange xs[a.val] xs[b.val]


theorem integerTopK_zCDP (n k : Nat) (hk : k ≤ n)
    (num den : Nat) (hp : 0 < num) (negate : Bool) (x y : List Int) (D : Nat)
    (hRange : ∀ i j : Fin n,
      (scoreAt x.toArray i-scoreAt y.toArray i) -
      (scoreAt x.toArray j-scoreAt y.toArray j) ≤ (D : Int)) :
    ZCDP.Holds ((k : Rat)*(((den : Rat)*(D : Rat)/num)^2/8))
      (integerTopK .exponential n k num den hp negate x).law
      (integerTopK .exponential n k num den hp negate y).law := by
  unfold integerTopK
  apply Sampler.peel_zCDP
  · intro j xs
    exact integerSelectionChoice_normalized _ _ _ _ _ _ _ _
  · intro j xs
    exact integerSelectionChoice_normalized _ _ _ _ _ _ _ _
  · positivity
  · intro j xs
    unfold integerSelectionDraw integerSelectionChoice
    apply integerExponentialChoice_zCDP
    · simp
    · simp
    · intro a b
      simp only [scoreAt_candidates]
      exact hRange xs[a.val] xs[b.val]
  · exact hk

def topKGuarantee (algorithm : SelectionAlgorithm) (k : Nat) (e : Rat) :
    DirectionalGuarantee :=
  match algorithm with
  | .exponential => { DirectionalGuarantee.pureDP (Numerics.roundUp ((k : Rat)*e)) with
      zcdp := some ⟨(k : Rat)*(e^2/8),0⟩ }
  | .permuteAndFlip => DirectionalGuarantee.pureDP (Numerics.roundUp ((k : Rat)*e))

/-- Privacy certificate for adaptive peeling. Both orientations and
    both algorithms use the same range-sensitive per-round bound. -/
def makeIntegerNoisyTopKPositive (domain : VectorDomain (IntDomain Int))
    (metric : LInfDistance Nat) (n k : Nat) (hk : k ≤ n)
    (hsize : domain.size = some n) (num den : Nat) (hp : 0 < num)
    (negate : Bool) (algorithm : SelectionAlgorithm) :
    VerifiedMeasurement (VectorDomain (IntDomain Int)) (LInfDistance Nat) (List Nat) :=
  let m : VerifiedMeasurement (VectorDomain (IntDomain Int)) (LInfDistance Nat) (List (Fin n)) := {
    inputDomain := domain
    inputMetric := metric
    inputCompatible := True.intro
    eval := integerTopK algorithm n k num den hp negate
    map d := PrivacyGuarantee.symmetric
      (topKGuarantee algorithm k ((den : Rat)*(metric.rangeBound d : Rat)/num))
    normalized x _ := integerTopK_normalized algorithm n k num den hp negate x
    private' x y d hx hy h := by
      have h := (integralRadiusClose_nat d (integerLInfClose metric x y)).mp h
      have hx' : x.length = n := by simpa only [hsize] using hx.1
      have hy' : y.length = n := by simpa only [hsize] using hy.1
      have hR (i j : Fin n) :
          (scoreAt x.toArray i - scoreAt y.toArray i) -
          (scoreAt x.toArray j - scoreAt y.toArray j) ≤ (metric.rangeBound d : Int) :=
        integerLInfClose_range h (scorePair_mem x y hx' hy' i) (scorePair_mem x y hx' hy' j)
      have sound (u v : List Int)
          (hr : ∀ i j : Fin n,
            (scoreAt u.toArray i - scoreAt v.toArray i) -
            (scoreAt u.toArray j - scoreAt v.toArray j) ≤ (metric.rangeBound d : Int)) :
          (topKGuarantee algorithm k ((den : Rat)*(metric.rangeBound d : Rat)/num)).Holds
            (integerTopK algorithm n k num den hp negate u).law
            (integerTopK algorithm n k num den hp negate v).law := by
        let e := (den : Rat)*(metric.rangeBound d : Rat)/num
        have pure : (DirectionalGuarantee.pureDP (Numerics.roundUp ((k : Rat)*e))).Holds
            (integerTopK algorithm n k num den hp negate u).law
            (integerTopK algorithm n k num den hp negate v).law := by
          apply DirectionalGuarantee.pureDP_sound
          apply MaxDivergence.of_exp_bound
          · dsimp [e]; positivity
          · intro event
            dsimp [e]
            push_cast
            have he : (ENNReal.ofReal (Real.exp ((den : ℝ)*(metric.rangeBound d : ℝ)/num)))^k =
                ENNReal.ofReal (Real.exp ((k : ℝ)*((den : ℝ)*(metric.rangeBound d : ℝ)/num))) := by
              rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
            rw [← he]
            exact integerTopK_bound algorithm n k hk num den hp negate u v _ hr event
        cases algorithm with
        | permuteAndFlip => exact pure
        | exponential =>
          have z := DirectionalGuarantee.zCDP_sound ((k : Rat)*(e^2/8)) _ _
            (integerTopK_zCDP n k hk num den hp negate u v _ hr)
          exact ⟨pure.1,pure.2.1,pure.2.2.1,z.2.2.2.1,pure.2.2.2.2⟩
      constructor
      · exact sound x y hR
      · apply sound y x
        intro i j
        have hh := hR j i
        omega }
  m.postprocess (List.map Fin.val)

def makeIntegerNoisyTopK (domain : VectorDomain (IntDomain Int))
    (metric : LInfDistance Nat) (n k : Nat) (hk : k ≤ n)
    (hsize : domain.size = some n) (num den : Nat)
    (negate : Bool) (algorithm : SelectionAlgorithm) :
    VerifiedMeasurement (VectorDomain (IntDomain Int)) (LInfDistance Nat) (List Nat) :=
  let positive (hp : 0 < num) := makeIntegerNoisyTopKPositive domain metric n k hk hsize num den hp negate algorithm
  let zero := makeZeroIntegerSelection domain metric (deterministicTopK negate k)
  {
    inputDomain := domain
    inputMetric := metric
    inputCompatible := True.intro
    eval x := if hp : 0 < num then (positive hp).eval x else zero.eval x
    map d := if hp : 0 < num then (positive hp).map d else zero.map d
    normalized x hx := by
      by_cases hp : 0 < num
      · simp only [dite_eq_left hp]
        exact (positive hp).normalized x hx
      · simp only [dite_eq_right hp]
        exact zero.normalized x hx
    private' x y d hx hy h := by
      by_cases hp : 0 < num
      · simp only [dite_eq_left hp]
        exact (positive hp).private' x y d hx hy h
      · simp only [dite_eq_right hp]
        exact zero.private' x y d hx hy h
  }

def makeNoisyTopK (domain : VectorDomain (IntDomain Int))
    (metric : LInfDistance Nat) (scale : Float) (k : Nat) (negate : Bool)
    (algorithm : SelectionAlgorithm) :
    Option (VerifiedMeasurement (VectorDomain (IntDomain Int)) (LInfDistance Nat) (List Nat)) := do
  let s ← decodeFloat scale
  match hs : domain.size with
  | none => none
  | some n =>
    if hk : k ≤ n then
      if 0 ≤ s then
        some (makeIntegerNoisyTopK domain metric n k hk hs s.num.toNat s.den negate algorithm)
      else none
    else none

def makeNoisyTopKFloatDistance [ExactRatCast Q] (domain : VectorDomain (IntDomain Int))
    (metric : LInfDistance Q) (scale : Float) (k : Nat) (negate : Bool)
    (algorithm : SelectionAlgorithm) :
    Option (VerifiedMeasurement (VectorDomain (IntDomain Int)) (LInfDistance Q) (List Nat)) := do
  let s ← decodeFloat scale
  match hs : domain.size with
  | none => none
  | some n =>
    if hk : k ≤ n then
      if 0 ≤ s then
        let m := makeIntegerNoisyTopK domain {monotonic := metric.monotonic}
          n k hk hs s.num.toNat s.den negate algorithm
        some (m.withDistance metric integralRadius True.intro
          (by
            intro x y d r hr h
            change Q at d
            change Nat at r
            change integralRadiusClose d (integerLInfClose metric x y) at h
            change integralRadiusClose r (integerLInfClose metric x y)
            exact (integralRadiusClose_nat r _).2 (integralRadiusClose_of_some hr h)))
      else none
    else none

def makeNatIntegerNoisyTopK (domain : VectorDomain (IntDomain Nat))
    (metric : LInfDistance Nat) (n k : Nat) (hk : k ≤ n)
    (hsize : domain.size = some n) (num den : Nat) 
    (negate : Bool) (algorithm : SelectionAlgorithm) :
    VerifiedMeasurement (VectorDomain (IntDomain Nat)) (LInfDistance Nat) (List Nat) :=
  let f := embedUnsignedScores domain metric n hsize
  thenMeasurementCompatible f
    (makeIntegerNoisyTopK f.outputDomain metric n k hk rfl num den negate algorithm) rfl rfl

def makeNatNoisyTopK (domain : VectorDomain (IntDomain Nat))
    (metric : LInfDistance Nat) (scale : Float) (k : Nat) (negate : Bool)
    (algorithm : SelectionAlgorithm) :
    Option (VerifiedMeasurement (VectorDomain (IntDomain Nat)) (LInfDistance Nat) (List Nat)) := do
  let s ← decodeFloat scale
  match hs : domain.size with
  | none => none
  | some n =>
    if hk : k ≤ n then
      if 0 ≤ s then
        some (makeNatIntegerNoisyTopK domain metric n k hk hs s.num.toNat s.den negate algorithm)
      else none
    else none

def makeNatNoisyTopKFloatDistance [ExactRatCast Q] (domain : VectorDomain (IntDomain Nat))
    (metric : LInfDistance Q) (scale : Float) (k : Nat) (negate : Bool)
    (algorithm : SelectionAlgorithm) :
    Option (VerifiedMeasurement (VectorDomain (IntDomain Nat)) (LInfDistance Q) (List Nat)) := do
  let s ← decodeFloat scale
  match hs : domain.size with
  | none => none
  | some n =>
    if hk : k ≤ n then
      if 0 ≤ s then
        let m := makeNatIntegerNoisyTopK domain {monotonic := metric.monotonic}
          n k hk hs s.num.toNat s.den negate algorithm
        some (m.withDistance metric integralRadius True.intro
          (by
            intro x y d r hr h
            change Q at d
            change Nat at r
            change integralRadiusClose d (integerLInfClose metric (x.map Int.ofNat) (y.map Int.ofNat)) at h
            change integralRadiusClose r (integerLInfClose metric (x.map Int.ofNat) (y.map Int.ofNat))
            exact (integralRadiusClose_nat r _).2 (integralRadiusClose_of_some hr h)))
      else none
    else none

/-- Decode finite scores exactly; saturate infinities to the carrier's
    finite extrema. NaNs are excluded by the selection metric. -/
def floatScoreUnits [FloatCarrier A] (x : A) : Int :=
  let v := FloatCarrier.encode x
  (Numerics.modelScoreUnits v).getD
    (let hi := (Numerics.modelScoreUnits
        (FloatLib.Floats.Formats.BinaryInterchange.Model.posMaxFinite
          (FloatCarrier.format (A := A)).val)).getD 0
     if FloatLib.Floats.Formats.BinaryInterchange.Model.signBit v then -hi else hi)

open FloatLib.Floats.Formats.BinaryInterchange in
theorem floatScoreChange_units [FloatCarrier A]
    (hs : -1074 ≤ FloatFormat.ieeeMinSubnormalExponent (FloatCarrier.format (A := A)).val)
    (ho : FloatFormat.ieeeNormalMantissaExpOffset (FloatCarrier.format (A := A)).val ≤ 1075)
    (x y : A) (h : (floatCoordinateRadius x y).isSome = true) :
    ((floatScoreUnits x : Rat)-(floatScoreUnits y : Rat))*Numerics.scoreUnit =
      floatScoreChange x y := by
  have hx := Numerics.modelScoreUnits_exact (FloatCarrier.encode x)
    (FloatCarrier.format (A := A)).property hs ho
  have hy := Numerics.modelScoreUnits_exact (FloatCarrier.encode y)
    (FloatCarrier.format (A := A)).property hs ho
  change _ = decodeLocation x at hx
  change _ = decodeLocation y at hy
  cases ex : Numerics.modelScoreUnits (FloatCarrier.encode x) with
  | none =>
    cases ey : Numerics.modelScoreUnits (FloatCarrier.encode y) with
    | none =>
      simp only [ex,ey] at hx hy
      change none = decodeLocation x at hx
      change none = decodeLocation y at hy
      have he : FloatCarrier.encode x = FloatCarrier.encode y := by
        simpa [floatCoordinateRadius,← hx,← hy] using h
      simp [floatScoreUnits,he,floatScoreChange,← hx,← hy]
    | some v =>
      simp only [ex,ey] at hx hy
      change none = decodeLocation x at hx
      change some ((v : Rat)*Numerics.scoreUnit) = decodeLocation y at hy
      simp [floatCoordinateRadius,← hx,← hy] at h
  | some u =>
    cases ey : Numerics.modelScoreUnits (FloatCarrier.encode y) with
    | none =>
      simp only [ex,ey] at hx hy
      change some ((u : Rat)*Numerics.scoreUnit) = decodeLocation x at hx
      change none = decodeLocation y at hy
      simp [floatCoordinateRadius,← hx,← hy] at h
    | some v =>
      simp only [ex,ey] at hx hy
      change some ((u : Rat)*Numerics.scoreUnit) = decodeLocation x at hx
      change some ((v : Rat)*Numerics.scoreUnit) = decodeLocation y at hy
      simp only [floatScoreUnits,ex,ey,Option.getD_some,floatScoreChange,← hx,← hy]
      ring

/-- Finite public radii use the same unit as the scores. Infinity
    returns no finite certificate. -/
def floatScoreRadius (d : Float) : Option Nat :=
  (Numerics.modelScoreUnits (Numerics.ofFloat d)).map Int.toNat

theorem floatScoreRadius_exact {d : Float} {r : Nat}
    (hr : floatScoreRadius d = some r) :
    ∃ q : Rat, decodeFloat d = some q ∧ (0 ≤ q → (r : Rat)*Numerics.scoreUnit = q) := by
  have h := Numerics.binary64ScoreUnits_exact (Numerics.ofFloat d)
  change _ = decodeFloat d at h
  cases he : Numerics.modelScoreUnits (Numerics.ofFloat d) with
  | none => simp [floatScoreRadius,he] at hr
  | some z =>
    simp only [floatScoreRadius,he,Option.map_some,Option.some.injEq] at hr
    subst r
    simp only [he] at h
    refine ⟨(z : Rat)*Numerics.scoreUnit,h.symm,?_⟩
    intro hz
    have hzn : (0 : Rat) ≤ z := nonneg_of_mul_nonneg_left hz Numerics.scoreUnit_pos
    have hzi : 0 ≤ z := by exact_mod_cast hzn
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hzi]

open FloatLib.Floats.Formats.BinaryInterchange in
theorem floatLInfClose_units [FloatCarrier A]
    (hs : -1074 ≤ FloatFormat.ieeeMinSubnormalExponent (FloatCarrier.format (A := A)).val)
    (ho : FloatFormat.ieeeNormalMantissaExpOffset (FloatCarrier.format (A := A)).val ≤ 1075)
    (metric : LInfDistance Float) (x y : List A) (d : Float) (r : Nat)
    (hr : floatScoreRadius d = some r) (h : floatLInfClose metric x y d) :
    integerLInfClose metric (x.map floatScoreUnits) (y.map floatScoreUnits) r := by
  obtain ⟨q,hq,he⟩ := floatScoreRadius_exact hr
  rw [floatLInfClose,hq] at h
  have hrad := he h.1
  have hunit := Numerics.scoreUnit_pos
  have pairs (a b : A) (hm : (a,b) ∈ x.zip y) :
      ((floatScoreUnits a : Rat)-(floatScoreUnits b : Rat))*Numerics.scoreUnit =
        floatScoreChange a b :=
    floatScoreChange_units hs ho a b (h.2.2.1 a b hm)
  refine ⟨by simpa only [List.length_map] using h.2.1,?_,?_⟩
  · intro p hp
    rw [List.zip_map] at hp
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp hp
    have hpair := pairs a b hab
    have hb := h.2.2.2.1 (a,b) hab
    change -q ≤ floatScoreChange a b ∧ floatScoreChange a b ≤ q at hb
    constructor
    · have hh : -(r : Rat) ≤ (floatScoreUnits a : Rat)-(floatScoreUnits b : Rat) := by
        apply le_of_mul_le_mul_right _ hunit
        rw [hpair,neg_mul,hrad]
        exact hb.1
      exact_mod_cast hh
    · have hh : (floatScoreUnits a : Rat)-(floatScoreUnits b : Rat) ≤ (r : Rat) := by
        apply le_of_mul_le_mul_right _ hunit
        rw [hpair,hrad]
        exact hb.2
      exact_mod_cast hh
  · intro hm
    rcases h.2.2.2.2 hm with hneg | hpos
    · left
      intro p hp
      rw [List.zip_map] at hp
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp hp
      have hh : (floatScoreUnits a : Rat)-(floatScoreUnits b : Rat) ≤ 0 := by
        apply le_of_mul_le_mul_right _ hunit
        rw [pairs a b hab,zero_mul]
        exact hneg (a,b) hab
      exact_mod_cast sub_nonpos.mp hh
    · right
      intro p hp
      rw [List.zip_map] at hp
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp hp
      have hh : 0 ≤ (floatScoreUnits a : Rat)-(floatScoreUnits b : Rat) := by
        apply le_of_mul_le_mul_right _ hunit
        rw [pairs a b hab,zero_mul]
        exact hpos (a,b) hab
      exact_mod_cast sub_nonneg.mp hh

/-- Lift either integer selection measurement through a stable exact
    score conversion. Infinite radii give no finite certificate. -/
def liftFloatSelection [Domain D] [MetricSpace D (LInfDistance Float)]
    (domain : D) (metric : LInfDistance Float)
    (hc : MetricSpace.compatible domain metric)
    (encode : Domain.Carrier D → List Int)
    (m : VerifiedMeasurement (VectorDomain (IntDomain Int)) (LInfDistance Nat) B)
    (valid : ∀ x, Domain.member domain x → Domain.member m.inputDomain (encode x))
    (stable : ∀ x y d r, floatScoreRadius d = some r →
      MetricSpace.close domain metric x y d →
      MetricSpace.close m.inputDomain m.inputMetric (encode x) (encode y) r) :
    VerifiedMeasurement D (LInfDistance Float) B where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := hc
  eval x := m.eval (encode x)
  map d := match floatScoreRadius d with
    | some r => m.map r
    | none => .symmetric {}
  normalized x hx := m.normalized _ (valid x hx)
  private' x y d hx hy h := by
    cases hr : floatScoreRadius d with
    | none =>
      simp only
      constructor <;> repeat' first | constructor | intro b hb; contradiction
    | some r =>
      simp only
      exact m.private' _ _ r (valid x hx) (valid y hy) (stable x y d r hr h)

open FloatLib.Floats.Formats.BinaryInterchange in
/-- The same public size and metric are used by max and top-k. -/
def makeFloatSelection [FloatCarrier A] [Domain D] [MetricSpace D (LInfDistance Float)]
    (domain : D) (metric : LInfDistance Float)
    (hc : MetricSpace.compatible domain metric)
    (scores : Domain.Carrier D → List A) (n : Nat)
    (hlen : ∀ x, Domain.member domain x → (scores x).length = n)
    (hclose : ∀ x y d, MetricSpace.close domain metric x y d →
      floatLInfClose metric (scores x) (scores y) d)
    (hs : -1074 ≤ FloatFormat.ieeeMinSubnormalExponent (FloatCarrier.format (A := A)).val)
    (ho : FloatFormat.ieeeNormalMantissaExpOffset (FloatCarrier.format (A := A)).val ≤ 1075)
    (m : VerifiedMeasurement (VectorDomain (IntDomain Int)) (LInfDistance Nat) B)
    (hd : m.inputDomain = {size := some n, elementDomain := {}})
    (hm : m.inputMetric = {monotonic := metric.monotonic}) :
    VerifiedMeasurement D (LInfDistance Float) B :=
  liftFloatSelection domain metric hc (fun x => (scores x).map floatScoreUnits) m
    (by
      intro x hx
      rw [hd]
      exact ⟨by simpa only [List.length_map] using hlen x hx,
        fun _ _ => ⟨⟨True.intro,True.intro⟩,⟨True.intro,True.intro⟩⟩⟩)
    (by
      intro x y d r hr h
      rw [hm]
      exact (integralRadiusClose_nat r _).2
        (floatLInfClose_units hs ho metric (scores x) (scores y) d r hr (hclose x y d h)))

/-- A public float scale is expressed in the same exact units as the scores. -/
def floatSelectionScale (scale : Float) : Option Nat := do
  let q ← decodeFloat scale
  if 0 ≤ q then floatScoreRadius scale else none

private theorem floatArray_length (x : FloatArray) :
    x.data.toList.length = x.size := by
  cases x
  rw [Array.length_toList]
  rfl

def makeFloatArrayNoisyMax (domain : FloatArrayDomain) (metric : LInfDistance Float)
    (scale : Float) (negate : Bool) (algorithm : SelectionAlgorithm) :
    Option (VerifiedMeasurement FloatArrayDomain (LInfDistance Float) Nat) := do
  let num ← floatSelectionScale scale
  match hs : domain.size with
  | none => none
  | some n =>
    if hn : 0 < n then
      if hc : domain.elementDomain.nan = false then
        let m := makeIntegerNoisyMax {size := some n, elementDomain := {}}
          {monotonic := metric.monotonic} n hn rfl num 1 negate algorithm
        some (makeFloatSelection domain metric hc (fun x => x.data.toList) n
          (by
            intro x hx
            have hsize : x.size = n := by simpa only [hs] using hx.1
            exact (floatArray_length x).trans hsize)
          (fun _ _ _ h => h) (by decide) (by decide) m rfl rfl)
      else none

    else none

def makeFloatArrayNoisyTopK (domain : FloatArrayDomain) (metric : LInfDistance Float)
    (scale : Float) (k : Nat) (negate : Bool) (algorithm : SelectionAlgorithm) :
    Option (VerifiedMeasurement FloatArrayDomain (LInfDistance Float) (List Nat)) := do
  let num ← floatSelectionScale scale
  match hs : domain.size with
  | none => none
  | some n =>
    if hk : k ≤ n then
      if hc : domain.elementDomain.nan = false then
        let m := makeIntegerNoisyTopK {size := some n, elementDomain := {}}
          {monotonic := metric.monotonic} n k hk rfl num 1 negate algorithm
        some (makeFloatSelection domain metric hc (fun x => x.data.toList) n
          (by
            intro x hx
            have hsize : x.size = n := by simpa only [hs] using hx.1
            exact (floatArray_length x).trans hsize)
          (fun _ _ _ h => h) (by decide) (by decide) m rfl rfl)
      else none

    else none

def makeFloat32NoisyMax (domain : VectorDomain (FloatDomain Float32))
    (metric : LInfDistance Float) (scale : Float) (negate : Bool)
    (algorithm : SelectionAlgorithm) :
    Option (VerifiedMeasurement (VectorDomain (FloatDomain Float32)) (LInfDistance Float) Nat) := do
  let num ← floatSelectionScale scale
  match hs : domain.size with
  | none => none
  | some n =>
    if hn : 0 < n then
      if hc : domain.elementDomain.nan = false then
        let m := makeIntegerNoisyMax {size := some n, elementDomain := {}}
          {monotonic := metric.monotonic} n hn rfl num 1 negate algorithm
        some (makeFloatSelection (A := Float32) domain metric hc (fun x => x) n
          (by intro x hx; simpa only [hs] using hx.1)
          (fun _ _ _ h => h) (by decide) (by decide) m rfl rfl)
      else none

    else none

def makeFloat32NoisyTopK (domain : VectorDomain (FloatDomain Float32))
    (metric : LInfDistance Float) (scale : Float) (k : Nat) (negate : Bool)
    (algorithm : SelectionAlgorithm) :
    Option (VerifiedMeasurement (VectorDomain (FloatDomain Float32)) (LInfDistance Float) (List Nat)) := do
  let num ← floatSelectionScale scale
  match hs : domain.size with
  | none => none
  | some n =>
    if hk : k ≤ n then
      if hc : domain.elementDomain.nan = false then
        let m := makeIntegerNoisyTopK {size := some n, elementDomain := {}}
          {monotonic := metric.monotonic} n k hk rfl num 1 negate algorithm
        some (makeFloatSelection (A := Float32) domain metric hc (fun x => x) n
          (by intro x hx; simpa only [hs] using hx.1)
          (fun _ _ _ h => h) (by decide) (by decide) m rfl rfl)
      else none

    else none

end OpenDP
