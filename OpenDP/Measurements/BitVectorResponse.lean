module

public import OpenDP.Measurements.RandomizedResponse
public import OpenDP.Measurements.Vector

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)
open Compact.Sampler (bernoulliGrid)
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- Count differing coordinates. Used only on equal-length inputs. -/
def rrHamming (x y : List Bool) : Nat :=
  (List.zipWith (fun a b => if a = b then 0 else 1) x y).sum

theorem rrHamming_le_length (x y : List Bool) : rrHamming x y ≤ x.length := by
  induction x generalizing y with
  | nil => simp [rrHamming]
  | cons a xs ih =>
    cases y with
    | nil => simp [rrHamming]
    | cons b ys =>
      have h := ih ys
      change (if a = b then 0 else 1) + rrHamming xs ys ≤ xs.length + 1
      split <;> omega

theorem rrHamming_le_weight (x y : List Bool) :
    rrHamming x y ≤ rrWeight x + rrWeight y := by
  induction x generalizing y with
  | nil => simp [rrHamming]
  | cons a xs ih =>
    cases y with
    | nil => simp [rrHamming]
    | cons b ys =>
      have h := ih ys
      cases a <;> cases b <;>
        simp [rrHamming,rrWeight,List.zipWith] at * <;> omega

/-- A common cost per differing coordinate scales by Hamming distance. -/
theorem rrHamming_cost (x y : List Bool) (c : ℝ) :
    (List.zipWith (fun a b => if a = b then (0 : ℝ) else c) x y).sum =
      (rrHamming x y : ℝ) * c := by
  induction x generalizing y with
  | nil => simp [rrHamming]
  | cons a xs ih =>
    cases y with
    | nil => simp [rrHamming]
    | cons b ys =>
      change (if a = b then 0 else c) +
        (List.zipWith (fun a b => if a = b then (0 : ℝ) else c) xs ys).sum =
        (((if a = b then 0 else 1) + rrHamming xs ys : Nat) : ℝ) * c
      rw [ih,Nat.cast_add]
      by_cases h : a = b <;> simp [h,add_mul]

/-- Flip with grid probability num/G. The existing boolean sampler and
    canonical independent traversal are sufficient for the entire kernel. -/
def rrBitVector (num : Nat) (x : List Bool) : Sampler (List Bool) :=
  vectorNoise (rrExact (bernoulliGrid-num)) x

theorem rrBitVector_normalized (num : Nat) (x : List Bool) :
    (rrBitVector num x).Normalized :=
  vectorNoise_normalized _ (rrExact_normalized _) x

/-- The Hamming-distance likelihood bound follows from the shared
    coordinate-product lemma. Equal coordinates incur zero cost. -/
theorem rrBitVector_point (num : Nat) (hp : 0 < num)
    (hh : 2*num ≤ bernoulliGrid) (x y : List Bool) (hlen : x.length = y.length)
    (z : List Bool) :
    (rrBitVector num x).law z ≤
      ENNReal.ofReal (Real.exp ((rrHamming x y : ℝ) *
        Real.log (rrRatio (bernoulliGrid-num) bernoulliGrid : ℝ))) *
        (rrBitVector num y).law z := by
  let t := bernoulliGrid-num
  have hlo : bernoulliGrid ≤ 2*t := by dsimp [t]; omega
  have hhi : t < bernoulliGrid := by dsimp [t]; omega
  let r := rrRatio t bernoulliGrid
  have hr : 1 ≤ r := rrRatio_ge_one _ _ hlo hhi
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    have h : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  let cost (a b : Bool) : ℝ := if a = b then 0 else Real.log (r : ℝ)
  change (vectorNoise (rrExact t) x).law z ≤
    ENNReal.ofReal (Real.exp ((rrHamming x y : ℝ) * Real.log (r : ℝ))) *
      (vectorNoise (rrExact t) y).law z
  rw [← rrHamming_cost x y (Real.log (r : ℝ))]
  apply vectorPointBound (rrExact t) cost x y hlen
  intro a b _ c
  by_cases hab : a = b
  · subst b
    simp [cost]
  · rw [show cost a b = Real.log (r : ℝ) by simp [cost,hab],Real.exp_log hrpos]
    exact Law.point_le_mul _ _ _ (rrExact_bound t hlo hhi a b) c

/-- Equal coordinates contribute zero log moment. Every differing
    coordinate uses the same certified Boolean log-moment bound. -/
theorem rrBitVector_logMoment (num : Nat) (x y : List Bool)
    (hlen : x.length = y.length) (h : Nat) (hd : rrHamming x y ≤ h)
    (alpha c : ℝ) (ha : 1 < alpha) (hc : 0 ≤ c)
    (bound : ∀ a b : Bool, a ≠ b →
      (∑' z, (rrExact (bernoulliGrid-num) a).law z^alpha *
        (rrExact (bernoulliGrid-num) b).law z^(1-alpha)) ≤
        ENNReal.ofReal (Real.exp c)) :
    (∑' z, (rrBitVector num x).law z^alpha *
      (rrBitVector num y).law z^(1-alpha)) ≤
      ENNReal.ofReal (Real.exp ((h : ℝ)*c)) := by
  let cost (a b : Bool) : ℝ := if a = b then 0 else c
  have hm := vectorLogMoment (rrExact (bernoulliGrid-num)) cost x y hlen alpha ha
    (by
      intro a b _
      by_cases hab : a = b
      · subst b
        have hn : Law.IsProbability (rrExact (bernoulliGrid-num) a).law :=
          rrExact_normalized _ _
        simpa [cost] using pureRenyiMoment _ _ hn hn 0 (fun _ => by simp) alpha ha
      · simpa [cost,hab] using bound a b hab)
  change (∑' z, (rrBitVector num x).law z^alpha *
      (rrBitVector num y).law z^(1-alpha)) ≤ _ at hm
  rw [show (List.zipWith cost x y).sum = (rrHamming x y : ℝ)*c
    from rrHamming_cost x y c] at hm
  exact hm.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hc)))

/-- Both construction and debiasing use this exact upward grid rounding.
    In particular, a positive subnormal f cannot yield a zero threshold. -/
def rrBitVectorThreshold (f : Float) : Option Nat := do
  let p ← Model.toRat? (Numerics.ofFloat f)
  if p ≤ 0 ∨ 1 < p then none else
    let scaled := p * (bernoulliGrid : Rat) / 2
    let num := (scaled.num.toNat + scaled.den - 1) / scaled.den
    if 0 < num ∧ 2*num ≤ bernoulliGrid then some num else none


/-- A certified logarithmic cost, scaled before binary64 rounding.
    The fair-coin endpoint is exactly zero. -/
def rrBitCost (num : Nat) : Rat :=
  let r := rrRatio (bernoulliGrid-num) bernoulliGrid
  if r = 1 then 0 else max 0 (Numerics.logUpper r)

theorem rrBitCost_nonneg (num : Nat) : 0 ≤ rrBitCost num := by
  dsimp [rrBitCost]
  split
  · exact le_rfl
  · exact le_max_left _ _

theorem rrBitCost_sound (num : Nat) (hp : 0 < num) (hh : 2*num ≤ bernoulliGrid) :
    Real.log (rrRatio (bernoulliGrid-num) bernoulliGrid : ℝ) ≤ (rrBitCost num : ℝ) := by
  let r := rrRatio (bernoulliGrid-num) bernoulliGrid
  have hr : 1 ≤ r := rrRatio_ge_one _ _ (by omega) (by omega)
  have hpos : 0 < r := by linarith
  change Real.log (r : ℝ) ≤ ((if r = 1 then 0 else max 0 (Numerics.logUpper r) : Rat) : ℝ)
  split
  next h => simp [h]
  next =>
    have h : Real.log (r : ℝ) ≤ (Numerics.logUpper r : ℝ) := by
      apply Real.exp_le_exp.mp
      rw [Real.exp_log (by exact_mod_cast hpos)]
      exact Numerics.logUpper_sound r hpos
    exact h.trans (by exact_mod_cast le_max_right (0 : Rat) (Numerics.logUpper r))

theorem rrBitVector_bound (num : Nat) (hp : 0 < num) (hh : 2*num ≤ bernoulliGrid)
    (x y : List Bool) (hlen : x.length = y.length) (h : Nat) (hd : rrHamming x y ≤ h) :
    MaxDivergence.Holds (Numerics.roundUp ((h : Rat) * rrBitCost num))
      (rrBitVector num x).law (rrBitVector num y).law := by
  have hc := rrBitCost_nonneg num
  have hcr : (0 : ℝ) ≤ (rrBitCost num : ℝ) := by exact_mod_cast hc
  apply MaxDivergence.of_exp_bound
  · positivity
  · intro event
    apply Law.mass_le_mul
    intro z
    apply (rrBitVector_point num hp hh x y hlen z).trans
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    push_cast
    calc
      _ ≤ (rrHamming x y : ℝ) * (rrBitCost num : ℝ) :=
        mul_le_mul_of_nonneg_left (rrBitCost_sound num hp hh) (by positivity)
      _ ≤ (h : ℝ) * (rrBitCost num : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hcr

/-- Scale the rational log moment before rounding the Rényi divergence,
    using the actual fixed-width Bernoulli probability. -/
def rrBitVectorRenyi (num h : Nat) : Curve :=
  rrRenyiCurve (fun alpha =>
    (h : Rat) * max 0 (rrBooleanLogMoment (bernoulliGrid-num) alpha))

theorem rrBitVectorRenyi_sound (num : Nat) (hp : 0 < num) (hh : 2*num ≤ bernoulliGrid)
    (x y : List Bool) (hlen : x.length = y.length) (h : Nat) (hd : rrHamming x y ≤ h) :
    RenyiCoreHolds (rrBitVectorRenyi num h) (rrBitVector num x).law (rrBitVector num y).law := by
  apply rrRenyiCurve_sound
  · intro z
    exact ⟨Law.point_ne_top _ (rrBitVector_normalized num x) z,
      Law.point_ne_top _ (rrBitVector_normalized num y) z⟩
  · intro alpha ha
    let c := max 0 (rrBooleanLogMoment (bernoulliGrid-num) alpha)
    have hc : 0 ≤ c := le_max_left _ _
    have ha' : (1 : ℝ) < alpha := by exact_mod_cast ha
    have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
    have hb := rrBitVector_logMoment num x y hlen h hd (alpha : ℝ) (c : ℝ) ha' hc'
      (by
        intro a b hab
        apply (rrBooleanLogMoment_sound (bernoulliGrid-num) (by omega) (by omega) a b hab alpha ha).trans
        apply ENNReal.ofReal_le_ofReal
        exact Real.exp_le_exp.mpr (by exact_mod_cast (le_max_right (0 : Rat)
          (rrBooleanLogMoment (bernoulliGrid-num) alpha))))
    simpa only [Rat.cast_mul,Rat.cast_natCast] using hb

def makeRandomizedResponseBitVector64 (domain : BitVectorDomain) (num : Nat)
    (hp : 0 < num) (hh : 2*num ≤ bernoulliGrid) :
    VerifiedMeasurement BitVectorDomain DiscreteDistance (List Bool) :=
  let h := min domain.size (2*domain.maxWeight)
  let eps := Numerics.roundUp ((h : Rat) * rrBitCost num)
  { inputDomain := domain
    inputMetric := .unit
    inputCompatible := True.intro
    eval := rrBitVector num
    map := fun (d : Bool) => if d then rrPureAndRenyi eps (rrBitVectorRenyi num h)
      else PrivacyGuarantee.pureDP (Model.posZero FloatFormat.binary64)
    normalized := fun x _ => rrBitVector_normalized num x
    private' := fun x y d hx hy hd => by
      change x.length = domain.size ∧ rrWeight x ≤ domain.maxWeight at hx
      change y.length = domain.size ∧ rrWeight y ≤ domain.maxWeight at hy
      have hlen := hx.1.trans hy.1.symm
      have bound (u v : List Bool)
          (hu : u.length = domain.size ∧ rrWeight u ≤ domain.maxWeight)
          (hv : v.length = domain.size ∧ rrWeight v ≤ domain.maxWeight) :
          rrHamming u v ≤ h := by
        apply Nat.le_min.mpr
        exact ⟨(rrHamming_le_length u v).trans_eq hu.1,
          (rrHamming_le_weight u v).trans (by omega)⟩
      cases d with
      | false =>
        have he : x = y := hd.resolve_left Bool.false_ne_true
        subst y
        exact PrivacyGuarantee.pureDP_sound _ _ _
          (MaxDivergence.reflexive _) (MaxDivergence.reflexive _)
      | true =>
        exact rrPureAndRenyi_sound _ _ _ _
          (rrBitVector_bound num hp hh x y hlen h (bound x y hx hy))
          (rrBitVector_bound num hp hh y x hlen.symm h (bound y x hy hx))
          (rrBitVectorRenyi_sound num hp hh x y hlen h (bound x y hx hy))
          (rrBitVectorRenyi_sound num hp hh y x hlen.symm h (bound y x hy hx)) }

def makeRandomizedResponseBitVector (domain : BitVectorDomain) (f : Float) :
    Option (VerifiedMeasurement BitVectorDomain DiscreteDistance (List Bool)) := do
  let some num := rrBitVectorThreshold f | none
  if h : 0 < num ∧ 2*num ≤ bernoulliGrid then
    some (makeRandomizedResponseBitVector64 domain num h.1 h.2)
  else none

/-- Unclipped estimates from the sufficient statistics, using the actual
    grid probability. The report count must be positive. -/
def debiasBitVectorCounts (counts : List Nat) (n : Nat) (f : Float) :
    Option (List Rat) := do
  let num ← rrBitVectorThreshold f
  if n = 0 ∨ 2*num ≥ bernoulliGrid then none else
    if counts.any (fun c => decide (n < c)) then none else
      let q := (num : Rat) / (bernoulliGrid : Rat)
      some (counts.map fun c => ((c : Rat) - (n : Rat)*q) / (1-2*q))

/-- Reject ragged reports before aggregating their sufficient statistics. -/
def debiasRandomizedResponseBitVector (answers : List (List Bool)) (f : Float) :
    Option (List Rat) := do
  let first :: _ := answers | none
  if answers.any (fun xs => xs.length != first.length) then none else
    let counts := answers.foldl
      (fun cs xs => List.zipWith (fun c b => c + if b then 1 else 0) cs xs)
      (List.replicate first.length (0 : Nat))
    debiasBitVectorCounts counts answers.length f

end OpenDP
