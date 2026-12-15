module

public import OpenDP.Measurements.Threshold.Accounting
public import OpenDP.Measurements.Vector

@[expose] public section

open scoped ENNReal

namespace OpenDP

set_option warningAsError true

open Compact (Sampler)
open FloatLib.Floats.Formats.BinaryInterchange

/-- Integer thresholding takes place before any carrier saturation.
    A negative threshold retains the strict lower tail. -/
def integerThresholdKeep (threshold z : Int) : Bool :=
  if threshold < 0 then decide (z < threshold) else decide (threshold < z)

def integerThresholdAt (noise : Int → Sampler Int) (threshold x : Int) :
    Sampler (Option Int) :=
  thresholdCoordinate noise (integerThresholdKeep threshold) x

theorem integerThresholdAt_normalized (noise : Int → Sampler Int)
    (hn : ∀ x, (noise x).Normalized) (threshold x : Int) :
    (integerThresholdAt noise threshold x).Normalized :=
  thresholdCoordinate_normalized noise hn _ x

theorem integerThresholdAt_suppression (noise : Int → Sampler Int)
    (hn : ∀ x, (noise x).Normalized) (threshold x : Int) :
    1 - Law.mass (noise x).law (integerThresholdKeep threshold) ≤
      (integerThresholdAt noise threshold x).law none := by
  classical
  unfold integerThresholdAt thresholdCoordinate
  split
  · simp only [Sampler.law_pure, ite_true]
    exact tsub_le_self
  · exact thresholdOutput_suppression (noise x) (hn x) _

/-- Integer-valued lookup, with zero at missing coordinates. -/
def integerMapValue [DecidableEq K] [IntegerCarrier A] (xs : List (K × A)) (k : K) : Int :=
  alignedMapValue IntegerCarrier.embed 0 xs k

theorem integerMapValue_cast [DecidableEq K] [IntegerCarrier A]
    (xs : List (K × A)) (k : K) :
    (integerMapValue xs k : Rat) =
      mapValue (fun x : A => (IntegerCarrier.embed x : Rat)) xs k := by
  unfold integerMapValue alignedMapValue mapValue
  cases mapLookup xs k <;> rfl

/-- Extract the finite Lp radius independently of the L0 and Linf bounds. -/
theorem integerMapClose_alignedNorm [LinearOrder K] [IntegerCarrier A] [ExactRatCast Q]
    (power : Nat) (xs ys : List (K × A)) (d : Nat × Q × Q) (lp : Rat)
    (h1 : ExactRatCast.toRat? d.2.1 = some lp)
    (h : integerMapClose power xs ys d) :
    0 ≤ lp ∧
    (((mapKeys xs ys).sort.map (fun k =>
      (integerMapValue xs k-integerMapValue ys k).natAbs ^ power)).sum : Rat) ≤ lp^power := by
  classical
  let S := mapKeys xs ys
  let keys := S.sort
  let left := integerMapValue xs
  let right := integerMapValue ys
  let cost (k : K) : Nat := (left k-right k).natAbs
  let r (k : K) : Rat := |mapValue (fun x : A => (IntegerCarrier.embed x : Rat)) xs k -
    mapValue (fun x : A => (IntegerCarrier.embed x : Rat)) ys k|
  have hr (k : K) : (cost k : Rat) = r k := by
    unfold r cost left right
    rw [← integerMapValue_cast xs k,← integerMapValue_cast ys k,← Int.cast_sub]
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  change partitionClose power S (fun k => some (r k)) d at h
  obtain ⟨_,h1',_⟩ := h
  rw [partitionRadius,h1] at h1'
  have hsum : ((keys.map (fun k => cost k ^ power)).sum : Rat) = ∑ k ∈ S, r k ^ power := by
    have h := List.sum_toFinset (fun k => cost k ^ power) (Finset.sort_nodup S (· ≤ ·))
    rw [Finset.sort_toFinset] at h
    rw [← h,Nat.cast_sum]
    exact Finset.sum_congr rfl (fun k _ => by rw [Nat.cast_pow,hr])
  have hsum' : ((keys.map (fun k => cost k ^ power)).sum : Rat) ≤ lp^power := by
    rw [hsum]
    simpa only [Option.getD_some] using h1'.2.2
  exact ⟨h1'.1,hsum'⟩

/-- The worst exclusive-key retention probability uses the largest allowed
    magnitude, and strict integer retention adds one to the tail offset. -/
theorem discreteLaplaceThreshold_suppression_exact
    (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (threshold x : Int) (d : Nat) (hx : x.natAbs ≤ d)
    (ht : d ≤ threshold.natAbs) :
    1 - Law.mass (laplaceAt num den hn hd x).law
      (fun z => decide (x+((threshold.natAbs-d+1 : Nat) : Int) ≤ z)) ≤
      (integerThresholdAt (laplaceAt num den hn hd) threshold x).law none := by
  let k := threshold.natAbs-d+1
  let p : Law Int := (laplaceAt num den hn hd x).law
  have hk : (k : Int) = (threshold.natAbs : Int)-(d : Int)+1 := by
    dsimp [k]
    omega
  have hret : p.mass (integerThresholdKeep threshold) ≤
      Law.mass p (fun z => decide (x+(k : Int) ≤ z)) := by
    by_cases hs : threshold < 0
    · have he : p.mass (fun z => decide (z ≤ x-(k : Int))) =
          p.mass (fun z => decide (x+(k : Int) ≤ z)) := by
        dsimp [p]
        rw [laplaceAt_lower_tail,laplaceAt_upper_tail]
      refine le_trans ?_ he.le
      unfold Law.mass
      apply tsum_le_tsum
      intro z
      by_cases hz : z < threshold
      · have hh : z ≤ x-(k : Int) := by omega
        simp [integerThresholdKeep,hs,hz,hh]
      · simp [integerThresholdKeep,hs,hz]
    · unfold Law.mass
      apply tsum_le_tsum
      intro z
      by_cases hz : threshold < z
      · have hh : x+(k : Int) ≤ z := by omega
        simp [integerThresholdKeep,hs,hz,hh]
      · simp [integerThresholdKeep,hs,hz]
  exact (tsub_le_tsub_left hret 1).trans
    (integerThresholdAt_suppression _ (laplaceAt_normalized num den hn hd) threshold x)

theorem discreteLaplaceThreshold_suppression
    (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (threshold x : Int) (d : Nat) (hx : x.natAbs ≤ d)
    (ht : d ≤ threshold.natAbs) :
    1 - slack (discreteLaplaceTailUpper num den (threshold.natAbs-d+1)) ≤
      (integerThresholdAt (laplaceAt num den hn hd) threshold x).law none :=
  (tsub_le_tsub_left (discreteLaplaceTailUpper_sound num den hn hd x _) 1).trans
    (discreteLaplaceThreshold_suppression_exact num den hn hd threshold x d hx ht)

/-- A one-sided Gaussian tail is bounded by translating the entire
    normalized law toward the tail. This works for either signed threshold
    without evaluating a Gaussian partition function. -/
def discreteGaussianThresholdTailUpper (num den k : Nat) : Rat :=
  min 1 (max 0 (Numerics.shiftedExpUpper (-gaussianRho num den k)))

/-- A signed threshold is contained in the corresponding translated
    Gaussian upper tail, by reflection for negative thresholds. -/
theorem discreteGaussianThresholdTail_le
    (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (threshold x : Int) (d : Nat) (hx : x.natAbs ≤ d)
    (ht : d ≤ threshold.natAbs) :
    Law.mass (gaussianAt num den hn hd x).law (integerThresholdKeep threshold) ≤
      Law.mass (gaussianAt num den hn hd x).law
        (fun z => decide (x+((threshold.natAbs-d+1 : Nat) : Int) ≤ z)) := by
  let p := gaussianAt num den hn hd x
  by_cases hs : threshold < 0
  · have he := gaussianAt_lower_tail num den hn hd x (threshold.natAbs-d+1)
    apply le_trans _ he.le
    unfold Law.mass
    apply tsum_le_tsum
    intro z
    by_cases hz : z < threshold
    · have hh : z ≤ x-((threshold.natAbs-d+1 : Nat) : Int) := by omega
      change (if integerThresholdKeep threshold z then p.law z else 0) ≤
        (if decide (z ≤ x-((threshold.natAbs-d+1 : Nat) : Int)) then p.law z else 0)
      rw [show integerThresholdKeep threshold z = true by simp [integerThresholdKeep,hs,hz],
        decide_eq_true hh]
    · simp [integerThresholdKeep,hs,hz]
  · unfold Law.mass
    apply tsum_le_tsum
    intro z
    by_cases hz : threshold < z
    · have hh : x+((threshold.natAbs-d+1 : Nat) : Int) ≤ z := by omega
      change (if integerThresholdKeep threshold z then p.law z else 0) ≤
        (if decide (x+((threshold.natAbs-d+1 : Nat) : Int) ≤ z) then p.law z else 0)
      rw [show integerThresholdKeep threshold z = true by simp [integerThresholdKeep,hs,hz],
        decide_eq_true hh]
    · simp [integerThresholdKeep,hs,hz]

theorem gaussianUpperTail_exp_bound (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (x : Int) (k : Nat) :
    Law.mass (gaussianAt num den hn hd x).law (fun z => decide (x+(k : Int) ≤ z)) ≤
      ENNReal.ofReal (Real.exp (-(gaussianRho num den k : ℝ))) := by
  have h := gaussianAt_upper_tail_shift num den hn hd x 0 k
  have hnorm := Law.mass_le_one_of_probability (gaussianAt num den hn hd x).law
    (Sampler.map_normalized _ _ (Sampler.discreteGaussian_normalized _ _ _ _))
    (fun z => decide (x+((0 : Nat) : Int) ≤ z))
  have he : -((den : ℝ)^2/(2*(num : ℝ)^2))*(2*(0 : ℝ)*(k : ℝ)+(k : ℝ)^2) =
      -(gaussianRho num den k : ℝ) := by
    unfold gaussianRho gaussianSquaredCost
    push_cast
    ring
  simp only [Nat.zero_add,Nat.cast_zero,he] at h
  exact h.trans ((mul_le_mul' le_rfl hnorm).trans_eq (mul_one _))

private theorem thresholdShared_point (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (threshold x y : Int) (hx : x ≠ 0) (hy : y ≠ 0)
    (z : Option Int) :
    (integerThresholdAt (laplaceAt num den hn hd) threshold x).law z ≤
      ENNReal.ofReal (Real.exp ((den : ℝ)*((x-y).natAbs : ℝ)/num)) *
      (integerThresholdAt (laplaceAt num den hn hd) threshold y).law z := by
  classical
  simp only [integerThresholdAt,thresholdCoordinate,hx,hy,ite_false,Sampler.map_law_push]
  apply Law.push_le_mul
  exact Law.point_le_mul _ _ _
    (laplaceAt_bound num den hn hd x y (x-y).natAbs (by omega) (by omega))

/-- The shared-support good laws spend at most the ordinary L1 Laplace
    cost. The index list need not be the executable map representation. -/
theorem thresholdSharedLaplace_bound (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (threshold : Int) (xs : List A) (left right : A → Int) (d : Nat)
    (hcost : (xs.map (fun a => (left a-right a).natAbs)).sum ≤ d) :
    let shared (a : A) := decide (left a ≠ 0 ∧ right a ≠ 0)
    let good (f : A → Int) (a : A) :=
      if shared a then integerThresholdAt (laplaceAt num den hn hd) threshold (f a)
      else Sampler.pure none
    ∀ event, Law.mass (vectorNoise (good left) xs).law event ≤
      ENNReal.ofReal (Real.exp ((den : ℝ)*(d : ℝ)/num)) *
        Law.mass (vectorNoise (good right) xs).law event := by
  classical
  let cost (a : A) : ℝ := (den : ℝ)*((left a-right a).natAbs : ℝ)/num
  have hsum (ys : List A) : (ys.map cost).sum =
      (den : ℝ)*((ys.map (fun a => (left a-right a).natAbs)).sum : ℝ)/num := by
    simp only [cost,div_eq_mul_inv,List.sum_map_mul_right,List.sum_map_mul_left,
      Nat.cast_list_sum,List.map_map]
    rfl
  refine thresholdSharedDP_bound
    (integerThresholdAt (laplaceAt num den hn hd) threshold ∘ left)
    (integerThresholdAt (laplaceAt num den hn hd) threshold ∘ right)
    (fun a => decide (left a ≠ 0 ∧ right a ≠ 0)) xs cost _
    (fun _ _ => by unfold cost; positivity) ?_ ?_
  · rw [hsum]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hcost) (by positivity)) (by positivity)
  · intro a _ ha z
    obtain ⟨hl,hr⟩ : left a ≠ 0 ∧ right a ≠ 0 := of_decide_eq_true ha
    exact thresholdShared_point num den hn hd threshold (left a) (right a) hl hr z

/-- Shared-support Gaussian releases spend the sum of the coordinate
    zCDP costs; suppression is ordinary postprocessing on shared keys. -/
theorem thresholdSharedGaussian_bound (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (threshold : Int) (xs : List A) (left right : A → Int) (rho : Rat)
    (hcost : (xs.map (fun a => gaussianRho num den (left a-right a).natAbs)).sum ≤ rho) :
    let shared (a : A) := decide (left a ≠ 0 ∧ right a ≠ 0)
    let good (f : A → Int) (a : A) :=
      if shared a then integerThresholdAt (gaussianAt num den hn hd) threshold (f a)
      else Sampler.pure none
    ZCDP.Holds rho (vectorNoise (good left) xs).law (vectorNoise (good right) xs).law := by
  classical
  let shared (a : A) := decide (left a ≠ 0 ∧ right a ≠ 0)
  let p (a : A) := integerThresholdAt (gaussianAt num den hn hd) threshold (left a)
  let q (a : A) := integerThresholdAt (gaussianAt num den hn hd) threshold (right a)
  refine thresholdSharedZCDP_bound p q shared xs
    (fun a => gaussianRho num den (left a-right a).natAbs) rho
    (fun a _ => by unfold gaussianRho gaussianSquaredCost; positivity) hcost ?_
  intro a _ h
  obtain ⟨hl,hr⟩ : left a ≠ 0 ∧ right a ≠ 0 := of_decide_eq_true h
  let u := gaussianAt num den hn hd (left a)
  let v := gaussianAt num den hn hd (right a)
  let f := thresholdOutput (integerThresholdKeep threshold)
  have hu : u.Normalized := Sampler.map_normalized _ _ (Sampler.discreteGaussian_normalized _ _ _ _)
  have hv : v.Normalized := Sampler.map_normalized _ _ (Sampler.discreteGaussian_normalized _ _ _ _)
  have hz := gaussianAt_zCDP num den hn hd (left a) (right a)
    (left a-right a).natAbs (by omega) (by omega)
  simp only [p,q,integerThresholdAt,thresholdCoordinate,hl,hr,ite_false,Sampler.map_law_push]
  exact ZCDP.push _ u.law v.law hu hv f hz

/-- The discrete Laplace envelope is exact. -/
noncomputable def laplaceThresholdSuppression (num den T a : Nat) : ℝ :=
  1-Real.exp (-((den : ℝ)/num)*((T-a+1 : Nat) : ℝ))/
    (1+Real.exp (-(den : ℝ)/num))

private noncomputable def laplaceThresholdAmplitude (num den : Nat) : ℝ :=
  Real.exp (-(den : ℝ)/num)/(1+Real.exp (-(den : ℝ)/num))

private theorem laplaceThresholdAmplitude_bounds (num den : Nat) :
    0 ≤ laplaceThresholdAmplitude num den ∧ laplaceThresholdAmplitude num den < 1 := by
  have h := Real.exp_pos (-(den : ℝ)/num)
  unfold laplaceThresholdAmplitude
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

private theorem laplaceThresholdSuppression_eq (num den T a : Nat) :
    laplaceThresholdSuppression num den T a =
      geometricThresholdSuppression (laplaceThresholdAmplitude num den) ((den : ℝ)/num) T a := by
  unfold laplaceThresholdSuppression geometricThresholdSuppression laplaceThresholdAmplitude
  push_cast
  rw [mul_add,Real.exp_add,mul_one,neg_div]
  ring

theorem laplaceThresholdSuppression_bounds (num den T a : Nat)
    (_hn : 0 < num) :
    0 < laplaceThresholdSuppression num den T a ∧
      laplaceThresholdSuppression num den T a ≤ 1 := by
  rw [laplaceThresholdSuppression_eq]
  exact geometricThresholdSuppression_bounds _ _ _ _
    (laplaceThresholdAmplitude_bounds _ _).1 (laplaceThresholdAmplitude_bounds _ _).2 (by positivity)

theorem laplaceThresholdSuppression_antitone (num den T i j : Nat)
    (_hn : 0 < num) (hij : i ≤ j) :
    laplaceThresholdSuppression num den T j ≤ laplaceThresholdSuppression num den T i := by
  simp only [laplaceThresholdSuppression_eq]
  exact geometricThresholdSuppression_antitone _ _ _ _ _
    (laplaceThresholdAmplitude_bounds _ _).1 (by positivity) hij

theorem laplaceThresholdSuppression_convex (num den T i j : Nat)
    (_hn : 0 < num) (hij : i ≤ j) (hj : j < T) :
    -Real.log (laplaceThresholdSuppression num den T (i+1))+
      Real.log (laplaceThresholdSuppression num den T i) ≤
    -Real.log (laplaceThresholdSuppression num den T (j+1))+
      Real.log (laplaceThresholdSuppression num den T j) := by
  simp only [laplaceThresholdSuppression_eq]
  exact geometricThresholdSuppression_convex _ _ _ _ _
    (laplaceThresholdAmplitude_bounds _ _).1 (laplaceThresholdAmplitude_bounds _ _).2
    (by positivity) hij hj

/-- Numerical privacy map for the exclusive-key retention event. -/
def discreteLaplaceThresholdDelta (num den T l0 l1 linf : Nat) : Rat :=
  discreteThresholdSlackCandidate (fun a => discreteLaplaceTailUpper num den (T-a+1))
    l0 l1 linf

theorem discreteLaplaceThresholdDelta_sound (num den T l0 l1 linf : Nat)
    (hn : 0 < num) (hd : 0 < den) (ht : linf ≤ T)
    (xs : List Nat) (hcap : ∀ a ∈ xs, 0 < a ∧ a ≤ linf)
    (hlen : xs.length ≤ l0) (hsum : xs.sum ≤ l1) :
    let d := discreteLaplaceThresholdDelta num den T l0 l1 linf
    0 ≤ d ∧ d ≤ 1 ∧
      1-(d : ℝ) ≤ (xs.map (laplaceThresholdSuppression num den T)).prod := by
  let f := laplaceThresholdSuppression num den T
  let p (a : Nat) := discreteLaplaceTailUpper num den (T-a+1)
  have hp (a : Nat) : 0 ≤ p a ∧ p a ≤ 1 := by
    unfold p discreteLaplaceTailUpper
    exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
  have hf (a : Nat) : 1-(p a : ℝ) ≤ f a := by
    let e : Int → Bool := fun z => decide (((T-a+1 : Nat) : Int) ≤ z)
    let v := Law.mass (laplaceAt num den hn hd 0).law e
    have htail : v ≤ slack (p a) := by
      simpa [v,e,p] using discreteLaplaceTailUpper_sound num den hn hd 0 (T-a+1)
    have hv : v ≠ ∞ := ne_top_of_le_ne_top (by simp [slack]) htail
    have hh := (ENNReal.toReal_le_toReal hv (by simp [slack])).mpr htail
    rw [show v.toReal = Real.exp (-((den : ℝ)/num)*((T-a+1 : Nat) : ℝ))/
      (1+Real.exp (-(den : ℝ)/num)) by
        simpa [v,e] using laplaceAt_upper_tail_real num den hn hd 0 (T-a+1),
      slack,ENNReal.toReal_ofReal (by exact_mod_cast (hp a).1)] at hh
    unfold f laplaceThresholdSuppression
    linarith
  have hpos (a : Nat) : 0 < f a := (laplaceThresholdSuppression_bounds num den T a hn).1
  have hf1 (a : Nat) : f a ≤ 1 := (laplaceThresholdSuppression_bounds num den T a hn).2
  have hm (a : Nat) (ha : 1 ≤ a) (_ : a ≤ linf) : -Real.log (f 1) ≤ -Real.log (f a) :=
    neg_le_neg (Real.log_le_log (hpos a)
      (laplaceThresholdSuppression_antitone num den T 1 a hn ha))
  exact discreteThresholdSlackCandidate_sound p f xs l0 l1 linf hp hf hpos hf1 hm
    (fun i j _ hij hj => laplaceThresholdSuppression_convex num den T i j hn hij (hj.trans_le ht))
    hcap hlen hsum

private theorem laplaceThresholdSuppression_le (num den : Nat)
    (hn : 0 < num) (hd : 0 < den) (threshold x : Int)
    (hx : x.natAbs ≤ threshold.natAbs) :
    ENNReal.ofReal (laplaceThresholdSuppression num den threshold.natAbs x.natAbs) ≤
      (integerThresholdAt (laplaceAt num den hn hd) threshold x).law none := by
  let k := threshold.natAbs-x.natAbs+1
  let v := Law.mass (laplaceAt num den hn hd x).law
    (fun z => decide (x+(k : Int) ≤ z))
  have hv : v ≠ ∞ := ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ∞)
    (Law.mass_le_one_of_probability _ (laplaceAt_normalized num den hn hd x) _)
  have he : v.toReal = Real.exp (-((den : ℝ)/num)*(k : ℝ))/
      (1+Real.exp (-(den : ℝ)/num)) :=
    laplaceAt_upper_tail_real num den hn hd x k
  have hf : ENNReal.ofReal
      (laplaceThresholdSuppression num den threshold.natAbs x.natAbs) = 1-v := by
    unfold laplaceThresholdSuppression
    change ENNReal.ofReal (1-Real.exp (-((den : ℝ)/num)*(k : ℝ))/
      (1+Real.exp (-(den : ℝ)/num))) = _
    rw [← he,ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hv]
  rw [hf]
  exact discreteLaplaceThreshold_suppression_exact num den hn hd threshold x x.natAbs le_rfl hx

theorem thresholdAlignedLaplace_mixture (num den : Nat) (hn : 0 < num) (hd : 0 < den)
    (threshold : Int) (xs : List A) (left right : A → Int)
    (l0 l1 linf : Nat) (ht : linf ≤ threshold.natAbs)
    (hcost : (xs.map (fun a => (left a-right a).natAbs)).sum ≤ l1)
    (hcount : (xs.filter (fun a => decide (left a ≠ right a))).length ≤ l0)
    (hcap : ∀ a ∈ xs, (left a-right a).natAbs ≤ linf) :
    let p (f : A → Int) (a : A) :=
      integerThresholdAt (laplaceAt num den hn hd) threshold (f a)
    let d := discreteLaplaceThresholdDelta num den threshold.natAbs l0 l1 linf
    WithMixture d (vectorNoise (p left) xs).law (vectorNoise (p right) xs).law
      (fun u v => ∀ event, u.mass event ≤
        ENNReal.ofReal (Real.exp ((den : ℝ)*(l1 : ℝ)/num))*v.mass event) := by
  let noise := integerThresholdAt (laplaceAt num den hn hd) threshold
  exact thresholdAlignedMajorized_mixture noise Int.natAbs (fun x y : Int => (x-y).natAbs) id
    (fun x => by simp) (fun x y => by omega) (fun _ _ => Nat.zero_le _)
    (fun x hx => by omega) xs left right l0 l1 linf
    (laplaceThresholdSuppression num den threshold.natAbs)
    (discreteLaplaceThresholdDelta num den threshold.natAbs l0 l1 linf)
    (fun _ => integerThresholdAt_normalized _ (laplaceAt_normalized num den hn hd) _ _)
    (by simp [noise,integerThresholdAt,thresholdCoordinate,Sampler.law_pure])
    (fun _ _ => (laplaceThresholdSuppression_bounds num den threshold.natAbs _ hn).1.le)
    (fun x hx => laplaceThresholdSuppression_le num den hn hd threshold x (hx.trans ht))
    (fun mags hm hl hs => discreteLaplaceThresholdDelta_sound num den threshold.natAbs
      l0 l1 linf hn hd ht mags hm hl (by simpa only [List.map_id] using hs))
    hcost hcount hcap _
    (thresholdSharedLaplace_bound num den hn hd threshold xs left right l1 hcost)

/-- A tangent bound on the squared Gaussian tail exponent gives a
    geometric retention envelope, equal to the existing bound at the
    contribution cap. This shares the Laplace majorization argument. -/
def gaussianThresholdRate (num den T b : Nat) : Rat :=
  2*gaussianRho num den 1*((T-b+1 : Nat) : Rat)

/-- At the maximum contribution use the smaller of the integral and
    exponential tail certificates. Below it use the same geometric decay
    as the original tangent envelope. -/
def gaussianThresholdAmplitude (num den T b : Nat) : Rat :=
  min (discreteGaussianThresholdTailUpper num den (T-b+1))
    (gaussianTailUpper ((T-b : Nat)*(den : Rat)/num))

noncomputable def gaussianThresholdSuppression (num den T b : Nat) : Nat → ℝ :=
  geometricThresholdSuppression
    (gaussianThresholdAmplitude num den T b : ℝ)
    (gaussianThresholdRate num den T b : ℝ) b

def gaussianThresholdEnvelope (num den T b : Nat) : Nat → Rat :=
  let A := gaussianThresholdAmplitude num den T b
  let rate := gaussianThresholdRate num den T b
  fun a => geometricRetentionUpper A (-(rate*(b-a : Nat)))

private theorem gaussianThresholdEnvelope_params (num den T b : Nat) :
    0 ≤ (gaussianThresholdAmplitude num den T b : ℝ) ∧
    (gaussianThresholdAmplitude num den T b : ℝ) < 1 ∧
    0 ≤ (gaussianThresholdRate num den T b : ℝ) := by
  have h (r : Rat) : 0 ≤ Numerics.shiftedExpUpper r := by
    exact_mod_cast (Real.exp_nonneg _).trans (Numerics.shiftedExpUpper_sound r)
  have hn : 0 ≤ gaussianThresholdAmplitude num den T b := by
    unfold gaussianThresholdAmplitude discreteGaussianThresholdTailUpper gaussianTailUpper
    exact le_min (le_min (by norm_num) (le_max_left _ _))
      (le_min (by norm_num) (div_nonneg (mul_nonneg (h _) (le_max_left _ _)) (by norm_num)))
  have hb : gaussianThresholdAmplitude num den T b ≤ 1/2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨by exact_mod_cast hn,by exact_mod_cast (hb.trans_lt (by norm_num : (1/2 : Rat) < 1)),?_⟩
  unfold gaussianThresholdRate gaussianRho gaussianSquaredCost
  positivity

def discreteGaussianThresholdDelta (num den T l0 l1 b : Nat) : Rat :=
  discreteThresholdSlackCandidate (gaussianThresholdEnvelope num den T b) l0 l1 b

theorem discreteGaussianThresholdDelta_sound (num den T l0 l1 b : Nat)
    (xs : List Nat) (hcap : ∀ a ∈ xs, 0 < a ∧ a ≤ b)
    (hlen : xs.length ≤ l0) (hsum : xs.sum ≤ l1) :
    let d := discreteGaussianThresholdDelta num den T l0 l1 b
    0 ≤ d ∧ d ≤ 1 ∧
      1-(d : ℝ) ≤ (xs.map (gaussianThresholdSuppression num den T b)).prod := by
  let A := (gaussianThresholdAmplitude num den T b : ℝ)
  let rate := (gaussianThresholdRate num den T b : ℝ)
  let f := geometricThresholdSuppression A rate b
  let p := gaussianThresholdEnvelope num den T b
  obtain ⟨ha,ha1,hr⟩ := gaussianThresholdEnvelope_params num den T b
  have hp (a : Nat) : 0 ≤ p a ∧ p a ≤ 1 := geometricRetentionUpper_bounds _ _
  have hf (a : Nat) : 1-(p a : ℝ) ≤ f a := by
    have h := geometricRetentionUpper_sound (gaussianThresholdAmplitude num den T b)
      (-(gaussianThresholdRate num den T b*(b-a : Nat)))
      (by exact_mod_cast ha) (by exact_mod_cast ha1.le)
      (neg_nonpos.mpr (mul_nonneg (by exact_mod_cast hr) (by positivity)))
    change _ ≤ (p a : ℝ) at h
    push_cast at h
    rw [← neg_mul] at h
    unfold f geometricThresholdSuppression A rate
    linarith only [h]
  have hpos (a : Nat) : 0 < f a :=
    (geometricThresholdSuppression_bounds A rate b a ha ha1 hr).1
  have hf1 (a : Nat) : f a ≤ 1 :=
    (geometricThresholdSuppression_bounds A rate b a ha ha1 hr).2
  have hm (a : Nat) (h1 : 1 ≤ a) (_ : a ≤ b) :
      -Real.log (f 1) ≤ -Real.log (f a) :=
    neg_le_neg (Real.log_le_log (hpos a)
      (geometricThresholdSuppression_antitone A rate b 1 a ha hr h1))
  exact discreteThresholdSlackCandidate_sound p f xs l0 l1 b hp hf hpos hf1 hm
    (fun i j _ hij hj => geometricThresholdSuppression_convex A rate b i j ha ha1 hr hij hj)
    hcap hlen hsum

private theorem gaussianThresholdSuppression_le (num den : Nat)
    (hn : 0 < num) (hd : 0 < den) (threshold x : Int) (b : Nat)
    (hx : x.natAbs ≤ b) (hb : b ≤ threshold.natAbs) :
    ENNReal.ofReal (gaussianThresholdSuppression num den threshold.natAbs b x.natAbs) ≤
      (integerThresholdAt (gaussianAt num den hn hd) threshold x).law none := by
  let T := threshold.natAbs
  let k := T-b+1
  let r := b-x.natAbs
  let A := gaussianThresholdAmplitude num den T b
  let rate := gaussianThresholdRate num den T b
  let p := gaussianAt num den hn hd x
  let tail (n : Nat) := Law.mass p.law (fun z => decide (x+(n : Int) ≤ z))
  have hkr : T-x.natAbs+1 = k+r := by dsimp [k,r]; omega
  have hret : Law.mass p.law (integerThresholdKeep threshold) ≤ tail (k+r) := by
    rw [← hkr]
    exact discreteGaussianThresholdTail_le num den hn hd threshold x x.natAbs le_rfl (hx.trans hb)
  have hshift : tail (k+r) ≤
      ENNReal.ofReal (Real.exp (-(2*((den : ℝ)^2/(2*(num : ℝ)^2))*(k : ℝ)*(r : ℝ)))) * tail k := by
    apply (gaussianAt_upper_tail_shift num den hn hd x k r).trans
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hc : 0 ≤ (den : ℝ)^2/(2*(num : ℝ)^2) := by positivity
    nlinarith only [mul_nonneg hc (sq_nonneg (r : ℝ))]
  have he : (rate : ℝ) * (r : ℝ) =
      2*((den : ℝ)^2/(2*(num : ℝ)^2))*(k : ℝ)*(r : ℝ) := by
    unfold rate gaussianThresholdRate gaussianRho gaussianSquaredCost
    push_cast
    dsimp [k]
    push_cast
    ring
  have hcap : tail k ≤ slack A := by
    unfold A gaussianThresholdAmplitude slack
    rw [Rat.cast_min,ENNReal.ofReal_min]
    apply le_min
    · apply (gaussianUpperTail_exp_bound num den hn hd x k).trans
      apply ENNReal.ofReal_le_ofReal
      unfold discreteGaussianThresholdTailUpper
      push_cast
      apply le_min
      · rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (neg_nonpos.mpr (by unfold gaussianRho gaussianSquaredCost; positivity))
      · simpa only [Rat.cast_neg,k] using
          (Numerics.shiftedExpUpper_sound (-gaussianRho num den k)).trans (le_max_right (0 : ℝ) _)
    · have h := gaussianAt_upper_tail_integral num den hn hd x (T-b)
      have harg : Real.sqrt ((den : ℝ)^2/(2*(num : ℝ)^2))*((T-b : Nat) : ℝ) =
          Real.sqrt (1/2)*(((T-b : Nat)*(den : Rat)/num : Rat) : ℝ) := by
        have hn' : 0 < (num : ℝ) := by exact_mod_cast hn
        have hd' : 0 ≤ (den : ℝ) := by positivity
        have hform : (den : ℝ)^2/(2*(num : ℝ)^2) =
            (1/2)*((den : ℝ)/num)^2 := by ring
        rw [hform,Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1/2),
          Real.sqrt_sq (div_nonneg hd' hn'.le)]
        push_cast
        ring
      rw [harg] at h
      exact h.trans (ENNReal.ofReal_le_ofReal (gaussianTailUpper_sound _
        (by positivity)))
  have htail : Law.mass p.law (integerThresholdKeep threshold) ≤
      ENNReal.ofReal ((A : ℝ)*Real.exp (-(rate : ℝ)*(r : ℝ))) := by
    apply hret.trans
    apply le_trans hshift
    rw [← he,show -((rate : ℝ)*(r : ℝ)) = -(rate : ℝ)*(r : ℝ) by ring,
      ENNReal.ofReal_mul (by exact_mod_cast (gaussianThresholdEnvelope_params num den T b).1 :
        0 ≤ (A : ℝ)),mul_comm]
    exact mul_le_mul' hcap le_rfl
  have hsup := integerThresholdAt_suppression
    (gaussianAt num den hn hd) (fun _ =>
      Sampler.map_normalized _ _ (Sampler.discreteGaussian_normalized _ _ _ _)) threshold x
  have h := (tsub_le_tsub_left htail 1).trans hsup
  unfold gaussianThresholdSuppression geometricThresholdSuppression
  rw [ENNReal.ofReal_sub _ (mul_nonneg (gaussianThresholdEnvelope_params num den T b).1
    (Real.exp_nonneg _)),ENNReal.ofReal_one]
  exact h


theorem thresholdAlignedGaussianMajorized_mixture (num den : Nat)
    (hn : 0 < num) (hd : 0 < den) (threshold : Int)
    (xs : List A) (left right : A → Int)
    (l0 l1 linf : Nat) (rho : Rat) (ht : linf ≤ threshold.natAbs)
    (hcost : (xs.map (fun a => gaussianRho num den (left a-right a).natAbs)).sum ≤ rho)
    (hL1 : (xs.map (fun a => (left a-right a).natAbs)).sum ≤ l1)
    (hcount : (xs.filter (fun a => decide (left a ≠ right a))).length ≤ l0)
    (hcap : ∀ a ∈ xs, (left a-right a).natAbs ≤ linf) :
    let noise := integerThresholdAt (gaussianAt num den hn hd) threshold
    WithMixture (discreteGaussianThresholdDelta num den threshold.natAbs l0 l1 linf)
      (vectorNoise (noise ∘ left) xs).law (vectorNoise (noise ∘ right) xs).law
      (ZCDP.Holds rho) := by
  let noise := integerThresholdAt (gaussianAt num den hn hd) threshold
  obtain ⟨ha,ha1,hr⟩ := gaussianThresholdEnvelope_params num den threshold.natAbs linf
  exact thresholdAlignedMajorized_mixture noise Int.natAbs (fun x y : Int => (x-y).natAbs) id
    (fun x => by simp) (fun x y => by omega) (fun _ _ => Nat.zero_le _)
    (fun x hx => by omega) xs left right l0 l1 linf
    (gaussianThresholdSuppression num den threshold.natAbs linf)
    (discreteGaussianThresholdDelta num den threshold.natAbs l0 l1 linf)
    (fun _ => integerThresholdAt_normalized _ (fun _ =>
      Sampler.map_normalized _ _ (Sampler.discreteGaussian_normalized _ _ _ _)) _ _)
    (by simp [noise,integerThresholdAt,thresholdCoordinate,Sampler.law_pure])
    (fun a _ => (geometricThresholdSuppression_bounds _ _ _ a ha ha1 hr).1.le)
    (fun x hx => gaussianThresholdSuppression_le num den hn hd threshold x linf hx ht)
    (fun mags hm hl hs => discreteGaussianThresholdDelta_sound num den threshold.natAbs
      l0 l1 linf mags hm hl (by simpa only [List.map_id] using hs))
    hL1 hcount hcap _ (thresholdSharedGaussian_bound num den hn hd threshold xs left right rho hcost)

def integerThresholdCost (x y : Int) : Option Rat :=
  some ((x-y).natAbs : Rat)

def integerThresholdNoise (gaussian : Bool) (num den : Nat) (hd : 0 < den)
    (threshold : Int) : Int → Sampler (Option Int) :=
  if hn : 0 < num then integerThresholdAt
    (if gaussian then gaussianAt num den hn hd else laplaceAt num den hn hd) threshold
  else integerThresholdAt Sampler.pure threshold

def integerThresholdCalibration (gaussian : Bool) (power num den : Nat) (threshold : Int)
    (n : Nat) (b : PartitionBounds) : Option (Rat × Rat) :=
  let norms := integerPartitionNorms power n ⌊b.powered⌋₊ ⌊b.cap⌋₊
  let l1 := norms.1
  let sq := norms.2.1
  let cap := norms.2.2
  if num = 0 then none
  else if cap ≤ threshold.natAbs then
    if gaussian then some (gaussianSquaredCost num den sq,
      discreteGaussianThresholdDelta num den threshold.natAbs n l1 cap)
    else some ((den : Rat)*l1/num,
      discreteLaplaceThresholdDelta num den threshold.natAbs n l1 cap)
  else none

theorem integerThresholdCalibration_sound (gaussian : Bool) (power num den : Nat)
    (hpower : power = 1 ∨ power = 2) (hd : 0 < den)
    (threshold : Int) (keys : List K) (left right : K → Int) (n : Nat)
    (b : PartitionBounds) (e delta : Rat)
    (he : integerThresholdCalibration gaussian power num den threshold n b = some (e,delta))
    (hcount : (keys.filter (fun k => decide (left k ≠ right k))).length ≤ n)
    (hcost : (keys.map (fun k => (integerThresholdCost (left k) (right k)).getD 0 ^
      power)).sum ≤ b.powered)
    (hcap : ∀ k ∈ keys, ∃ v, integerThresholdCost (left k) (right k) = some v ∧ v ≤ b.cap) :
    let noise := integerThresholdNoise gaussian num den hd threshold
    0 ≤ e ∧ WithMixture delta (vectorNoise (noise ∘ left) keys).law
      (vectorNoise (noise ∘ right) keys).law (thresholdCore gaussian e) := by
  let total := ⌊b.powered⌋₊
  let rawCap := ⌊b.cap⌋₊
  let norms := integerPartitionNorms power n total rawCap
  let l1 := norms.1
  let sq := norms.2.1
  let cap := norms.2.2
  have hsum (ys : List K) : ((ys.map (fun k => (left k-right k).natAbs ^ power)).sum : Rat) =
      (ys.map (fun k => (integerThresholdCost (left k) (right k)).getD 0 ^ power)).sum := by
    simp only [Nat.cast_list_sum,List.map_map,Function.comp_def,Nat.cast_pow,
      integerThresholdCost,Option.getD_some]
  have hc : (keys.map (fun k => (left k-right k).natAbs ^ power)).sum ≤ total :=
    Nat.le_floor (by rw [hsum]; exact hcost)
  have hb (k : K) (hk : k ∈ keys) : (left k-right k).natAbs ≤ rawCap := by
    obtain ⟨v,hv,hvle⟩ := hcap k hk
    have hv' : ((left k-right k).natAbs : Rat) = v := Option.some.inj hv
    exact Nat.le_floor (hv'.trans_le hvle)
  let mag (k : K) := (left k-right k).natAbs
  have hfilter : ((keys.map mag).filter (fun a => decide (a ≠ 0))).length ≤ n := by
    rw [List.filter_map,List.length_map]
    simpa [Function.comp_def,mag,Int.natAbs_eq_zero,sub_eq_zero] using hcount
  have hnorms := integerPartitionNorms_sound power n total rawCap hpower (keys.map mag)
    hfilter (by simpa only [List.map_map,Function.comp_def,mag] using hc)
    (fun a ha => by obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha; exact hb k hk)
  have hL1 : (keys.map mag).sum ≤ l1 := hnorms.1
  have hSq : (keys.map (fun k => mag k^2)).sum ≤ sq := by
    simpa only [List.map_map,Function.comp_def] using hnorms.2.1
  have hCap (k : K) (hk : k ∈ keys) : mag k ≤ cap :=
    hnorms.2.2 _ (List.mem_map.mpr ⟨k,hk,rfl⟩)
  by_cases hnum : num = 0
  · simp [integerThresholdCalibration,hnum] at he
  · have hn : 0 < num := Nat.pos_of_ne_zero hnum
    by_cases ht : cap ≤ threshold.natAbs
    · cases gaussian
      · have heq := Option.some.inj (show some ((den : Rat)*l1/num,
          discreteLaplaceThresholdDelta num den threshold.natAbs n l1 cap) = some (e,delta) from by
          simpa [integerThresholdCalibration,hnum,ht,total,rawCap,norms,l1,sq,cap] using he)
        rcases Prod.mk.inj heq with ⟨rfl,rfl⟩
        refine ⟨by positivity,?_⟩
        have h := thresholdAlignedLaplace_mixture num den hn hd threshold keys left right
          n l1 cap ht hL1 hcount hCap
        change WithMixture (discreteLaplaceThresholdDelta num den threshold.natAbs n l1 cap)
          (vectorNoise (integerThresholdNoise false num den hd threshold ∘ left) keys).law
          (vectorNoise (integerThresholdNoise false num den hd threshold ∘ right) keys).law
          (fun u v => ∀ event, u.mass event ≤
            ENNReal.ofReal (Real.exp (((den : Rat)*l1/num : Rat) : ℝ))*v.mass event)
        unfold integerThresholdNoise
        rw [dite_eq_left hn]
        push_cast
        exact h
      · have heq := Option.some.inj (show some (gaussianSquaredCost num den sq,
          discreteGaussianThresholdDelta num den threshold.natAbs n l1 cap) = some (e,delta) from by
          simpa [integerThresholdCalibration,hnum,ht,total,rawCap,norms,l1,sq,cap] using he)
        rcases Prod.mk.inj heq with ⟨rfl,rfl⟩
        have hsum' (ys : List K) :
            (ys.map (fun k => gaussianRho num den (left k-right k).natAbs)).sum =
              gaussianSquaredCost num den (ys.map (fun k => (left k-right k).natAbs^2)).sum := by
          induction ys with
          | nil => simp [gaussianSquaredCost]
          | cons k ys ih =>
            simp only [List.map_cons,List.sum_cons]
            rw [ih]
            unfold gaussianRho gaussianSquaredCost
            push_cast
            ring
        have hcost' : (keys.map (fun k => gaussianRho num den (left k-right k).natAbs)).sum ≤
            gaussianSquaredCost num den sq := by
          rw [hsum']
          unfold gaussianSquaredCost
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (by exact_mod_cast hSq) (by positivity)) (by positivity)) (by positivity)
        refine ⟨by unfold gaussianSquaredCost; positivity,?_⟩
        change WithMixture (discreteGaussianThresholdDelta num den threshold.natAbs n l1 cap)
          (vectorNoise (integerThresholdNoise true num den hd threshold ∘ left) keys).law
          (vectorNoise (integerThresholdNoise true num den hd threshold ∘ right) keys).law
          (ZCDP.Holds (gaussianSquaredCost num den sq))
        unfold integerThresholdNoise
        rw [dite_eq_left hn]
        exact thresholdAlignedGaussianMajorized_mixture num den hn hd threshold keys left right
          n l1 cap (gaussianSquaredCost num den sq) ht hcost' hL1 hcount hCap
    · simp [integerThresholdCalibration,hnum,ht,total,rawCap,norms,cap] at he

def makeIntegerThreshold [Domain K] [LinearOrder (Domain.Carrier K)]
    [LE A] [IntegerCarrier A] [ExactRatCast Q] (gaussian : Bool)
    {power : Nat} (hpower : power = 1 ∨ power = 2)
    (domain : MapDomain K (IntDomain A))
    (metric : L0PInfDistance power (AbsoluteDistance Q))
    (num den : Nat) (hd : 0 < den) (threshold : Int) :
    VerifiedMeasurement (MapDomain K (IntDomain A))
      (L0PInfDistance power (AbsoluteDistance Q)) (List (Domain.Carrier K × A)) :=
  let noise := integerThresholdNoise gaussian num den hd threshold
  let m := makeThresholdMap (power := power)
    hpower gaussian true domain metric
    (show 0 < power from by rcases hpower with rfl | rfl <;> decide)
    IntegerCarrier.embed noise
    (by
      intro z
      unfold noise integerThresholdNoise
      split
      next hn =>
        cases gaussian
        · exact integerThresholdAt_normalized _ (laplaceAt_normalized num den hn hd) _ _
        · exact integerThresholdAt_normalized _ (fun _ =>
            Sampler.map_normalized _ _ (Sampler.discreteGaussian_normalized _ _ _ _)) _ _
      next => exact integerThresholdAt_normalized _ Sampler.pure_normalized _ _)
    (by intro c; unfold noise integerThresholdNoise; split <;>
      simp [integerThresholdAt,thresholdCoordinate,Sampler.run_pure])
    integerThresholdCost
    (by intro x y; simp only [integerThresholdCost,Option.some.injEq,Nat.cast_eq_zero]; omega)
    (fun _ _ => by unfold integerThresholdCost; exact Nat.cast_nonneg _)
    (fun x y => by unfold integerThresholdCost; congr 2; omega)
    (fun _ x y => ⟨(x-y).natAbs,rfl⟩)
    (by
      intro x y d h
      have hc : (letI : DecidableEq (Domain.Carrier K) := Classical.decEq _;
          integerMapClose power x y d) := h
      have he : Classical.decEq (Domain.Carrier K) = (inferInstance : DecidableEq (Domain.Carrier K)) :=
        Subsingleton.elim _ _
      rw [he] at hc
      change partitionClose power (mapKeys x y)
        (fun k => some |mapValue (fun v : A => (IntegerCarrier.embed v : Rat)) x k -
          mapValue (fun v : A => (IntegerCarrier.embed v : Rat)) y k|) d at hc
      have hcost : (fun k => some |mapValue (fun v : A => (IntegerCarrier.embed v : Rat)) x k -
          mapValue (fun v : A => (IntegerCarrier.embed v : Rat)) y k|) =
          fun k => integerThresholdCost (integerMapValue x k) (integerMapValue y k) := by
        funext k
        have hx : ((integerMapValue x k : Int) : Rat) =
            mapValue (fun v : A => (IntegerCarrier.embed v : Rat)) x k :=
          integerMapValue_cast x k
        have hy : ((integerMapValue y k : Int) : Rat) =
            mapValue (fun v : A => (IntegerCarrier.embed v : Rat)) y k :=
          integerMapValue_cast y k
        rw [← hx,← hy,← Int.cast_sub,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
        rfl
      rwa [hcost] at hc)
    (integerThresholdCalibration gaussian power num den threshold)
    (fun keys left right n b e delta _ _ he hcnt hsum hcap =>
      integerThresholdCalibration_sound gaussian power num den hpower hd threshold keys left right n b e delta
        he hcnt hsum hcap)
  m.postprocess (List.map (fun kv => (kv.1,IntegerCarrier.release domain.valueDomain.carrierBounds kv.2)))

def makeIntegerLaplaceThreshold [Domain K] [LinearOrder (Domain.Carrier K)]
    [LE A] [IntegerCarrier A] [ExactRatCast Q]
    (domain : MapDomain K (IntDomain A)) (metric : L01InfDistance (AbsoluteDistance Q))
    (num den : Nat) (_hn : 0 < num) (hd : 0 < den) (threshold : Int) :
    VerifiedMeasurement (MapDomain K (IntDomain A))
      (L01InfDistance (AbsoluteDistance Q)) (List (Domain.Carrier K × A)) :=
  makeIntegerThreshold false (by decide) domain metric num den hd threshold

def makeIntegerGaussianThreshold [Domain K] [LinearOrder (Domain.Carrier K)]
    [LE A] [IntegerCarrier A] [ExactRatCast Q]
    (domain : MapDomain K (IntDomain A)) (metric : L02InfDistance (AbsoluteDistance Q))
    (num den : Nat) (_hn : 0 < num) (hd : 0 < den) (threshold : Int) :
    VerifiedMeasurement (MapDomain K (IntDomain A))
      (L02InfDistance (AbsoluteDistance Q)) (List (Domain.Carrier K × A)) :=
  makeIntegerThreshold true (by decide) domain metric num den hd threshold

def makeIntegerThresholdFloat [Domain K] [LinearOrder (Domain.Carrier K)]
    [LE A] [IntegerCarrier A] [ExactRatCast Q] (gaussian : Bool)
    {power : Nat} (hpower : power = 1 ∨ power = 2)
    (domain : MapDomain K (IntDomain A)) (metric : L0PInfDistance power (AbsoluteDistance Q))
    (scale : Float) (threshold : Int) :
    Option (VerifiedMeasurement (MapDomain K (IntDomain A))
      (L0PInfDistance power (AbsoluteDistance Q)) (List (Domain.Carrier K × A))) :=
  match decodeFloat scale with
  | none => none
  | some s =>
    if 0 ≤ s then
      some (makeIntegerThreshold gaussian hpower domain metric s.num.toNat s.den s.den_pos threshold)
    else none

def makeIntegerLaplaceThresholdFloat [Domain K] [LinearOrder (Domain.Carrier K)]
    [LE A] [IntegerCarrier A] [ExactRatCast Q]
    (domain : MapDomain K (IntDomain A)) (metric : L01InfDistance (AbsoluteDistance Q))
    (scale : Float) (threshold : Int) :
    Option (VerifiedMeasurement (MapDomain K (IntDomain A))
      (L01InfDistance (AbsoluteDistance Q)) (List (Domain.Carrier K × A))) :=
  makeIntegerThresholdFloat false (by decide) domain metric scale threshold

def makeIntegerGaussianThresholdFloat [Domain K] [LinearOrder (Domain.Carrier K)]
    [LE A] [IntegerCarrier A] [ExactRatCast Q]
    (domain : MapDomain K (IntDomain A)) (metric : L02InfDistance (AbsoluteDistance Q))
    (scale : Float) (threshold : Int) :
    Option (VerifiedMeasurement (MapDomain K (IntDomain A))
      (L02InfDistance (AbsoluteDistance Q)) (List (Domain.Carrier K × A))) :=
  makeIntegerThresholdFloat true (by decide) domain metric scale threshold

end OpenDP
