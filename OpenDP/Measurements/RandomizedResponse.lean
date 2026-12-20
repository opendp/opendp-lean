module

public import OpenDP.Metrics
public import OpenDP.Measures
public import OpenDP.Samplers.Block

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)
open Compact.Sampler (bernoulliGrid)
open FloatLib.Floats.Formats.BinaryInterchange

/-- The fixed-width Bernoulli draw depends only on public parameters.
    This is the boolean specialization of the Rust PR #3329 algorithm. -/
def rrExact (num : Nat) (x : Bool) : Sampler Bool :=
  Sampler.map (fun b => Bool.xor x (!b)) (Sampler.bernoulli64 num)

theorem rrExact_normalized (num : Nat) (x : Bool) :
    (rrExact num x).Normalized :=
  Sampler.map_normalized _ _ (Sampler.bernoulli64_normalized _)

theorem rrExact_point (num : Nat) (hnum : num ≤ bernoulliGrid) (x y : Bool) :
    (rrExact num x).law y =
      (if x = y then (num : ℝ≥0∞) else ((bernoulliGrid-num : Nat) : ℝ≥0∞)) /
        (bernoulliGrid : ℝ≥0∞) := by
  unfold rrExact Sampler.map
  rw [Sampler.law_bind, tsum_fintype, Fintype.sum_bool]
  cases x <;> cases y <;> simp [Sampler.law_pure,
    Sampler.bernoulli64_true _ hnum, Sampler.bernoulli64_false _ hnum]

def rrRatio (num den : Nat) : Rat := (num : Rat) / ((den-num : Nat) : Rat)

theorem rrRatio_ge_one (num den : Nat) (hlo : den ≤ 2*num) (hhi : num < den) :
    1 ≤ rrRatio num den := by
  have hp : 0 < den-num := by omega
  have hle : den-num ≤ num := by omega
  unfold rrRatio
  apply (le_div_iff₀ (by exact_mod_cast hp)).2
  simpa using (show ((den-num : Nat) : Rat) ≤ (num : Rat) by exact_mod_cast hle)

theorem rrExact_bound (num : Nat) (hlo : bernoulliGrid ≤ 2*num) (hhi : num < bernoulliGrid)
    (x y : Bool) (event : Bool → Bool) :
    Law.mass (rrExact num x).law event ≤
      ENNReal.ofReal (rrRatio num bernoulliGrid : ℝ) *
        Law.mass (rrExact num y).law event := by
  let p := (num : ℝ≥0∞) / (bernoulliGrid : ℝ≥0∞)
  let q := ((bernoulliGrid-num : Nat) : ℝ≥0∞) / (bernoulliGrid : ℝ≥0∞)
  let r := (num : ℝ≥0∞) / ((bernoulliGrid-num : Nat) : ℝ≥0∞)
  have hpq : q ≤ p := by
    unfold p q
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (by exact_mod_cast (show bernoulliGrid-num ≤ num by omega)) le_rfl
  have hzero : ((bernoulliGrid-num : Nat) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show bernoulliGrid-num ≠ 0 by omega)
  have hscale : r*q = p := by
    unfold r q p
    simp only [div_eq_mul_inv]
    calc
      _ = (num : ℝ≥0∞) * (((bernoulliGrid-num : Nat) : ℝ≥0∞)⁻¹ * ((bernoulliGrid-num : Nat) : ℝ≥0∞)) *
          (bernoulliGrid : ℝ≥0∞)⁻¹ := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel hzero (ENNReal.natCast_ne_top _), mul_one]
  have hratio : ENNReal.ofReal (rrRatio num bernoulliGrid : ℝ) = r := by
    have hc : (rrRatio num bernoulliGrid : ℝ) = (num : ℝ) / ((bernoulliGrid-num : Nat) : ℝ) := by
      unfold rrRatio
      push_cast
      rfl
    rw [hc, ENNReal.ofReal_div_of_pos (by exact_mod_cast (show 0 < bernoulliGrid-num by omega))]
    simp [r]
  rw [hratio]
  apply Law.mass_le_mul
  intro a
  rw [rrExact_point num hhi.le, rrExact_point num hhi.le]
  have hu : (if x = a then (num : ℝ≥0∞) else ((bernoulliGrid-num : Nat) : ℝ≥0∞)) /
      (bernoulliGrid : ℝ≥0∞) ≤ p := by
    split <;> first | exact le_rfl | exact hpq
  have hl : q ≤ (if y = a then (num : ℝ≥0∞) else ((bernoulliGrid-num : Nat) : ℝ≥0∞)) /
      (bernoulliGrid : ℝ≥0∞) := by
    split <;> first | exact le_rfl | exact hpq
  calc
    _ ≤ p := hu
    _ = r*q := hscale.symm
    _ ≤ _ := mul_le_mul' le_rfl hl

/-- Compute the privacy constant once, at construction. -/
def rrEpsilon (num : Nat) : Numerics.Binary64 :=
  if num = bernoulliGrid then Model.posInf FloatFormat.binary64
  else epsilonOfRatio (rrRatio num bernoulliGrid)

theorem rrEpsilon_sound (num : Nat) (hlo : bernoulliGrid ≤ 2*num)
    (hhi : num ≤ bernoulliGrid) (x y : Bool) :
    MaxDivergence.Holds (rrEpsilon num) (rrExact num x).law (rrExact num y).law := by
  unfold rrEpsilon
  split
  next => exact MaxDivergence.infinite (rrExact num x).law (rrExact num y).law
  next hne =>
    have hlt : num < bernoulliGrid := lt_of_le_of_ne hhi hne
    exact MaxDivergence.of_ratio (rrRatio num bernoulliGrid)
      (rrRatio_ge_one num bernoulliGrid hlo hlt)
      (rrExact num x).law (rrExact num y).law (rrExact_bound num hlo hlt x y)

theorem rrPrivacy (num : Nat) (hlo : bernoulliGrid ≤ 2*num)
    (hhi : num ≤ bernoulliGrid) (x y d : Bool) (h : d = true ∨ x = y) :
    MaxDivergence.Holds (if d then rrEpsilon num else Model.posZero FloatFormat.binary64)
      (rrExact num x).law (rrExact num y).law := by
  cases d with
  | false =>
    have he : x = y := h.resolve_left Bool.false_ne_true
    subst y
    exact MaxDivergence.reflexive (rrExact num x).law
  | true => exact rrEpsilon_sound num hlo hhi x y

/-- All grid thresholds corresponding to binary64 probabilities in [1/2,1]. -/
def makeRandomizedResponse64 (num : Nat) (hlo : bernoulliGrid ≤ 2*num)
    (hhi : num ≤ bernoulliGrid) :
    Measurement BoolDomain DiscreteDistance Bool Id Compact.Sampler :=
  let eps := rrEpsilon num
  { inputDomain := .all
    inputMetric := .unit
    inputCompatible := True.intro
    eval := rrExact num
    map := fun (d : Bool) => PrivacyGuarantee.pureDP (if d then eps else Model.posZero FloatFormat.binary64)
    checked := fun _ _ => {
      normalized := fun x _ => rrExact_normalized num x
      private' := fun x y d _ _ h => PrivacyGuarantee.pureDP_sound _ _ _
        (rrPrivacy num hlo hhi x y d h)
        (rrPrivacy num hlo hhi y x d (h.imp id Eq.symm))
    }
    }

/-- Decode the public probability exactly; reject invalid inputs and
    check grid representability, rather than relying on floating arithmetic.
    Completeness of the grid check for every binary64 in [1/2,1] is a
    separate representation lemma, not an assumption of privacy. -/
def makeRandomizedResponseBool (prob : Float) :
    Option (Measurement BoolDomain DiscreteDistance Bool Id Compact.Sampler) :=
  match Model.toRat? (Numerics.ofFloat prob) with
  | none => none
  | some p =>
    let scaled := p * (bernoulliGrid : Rat)
    let num := scaled.num.toNat
    if h : scaled = (num : Rat) ∧ bernoulliGrid ≤ 2*num ∧ num ≤ bernoulliGrid then
      some (makeRandomizedResponse64 num h.2.1 h.2.2)
    else none

end OpenDP
