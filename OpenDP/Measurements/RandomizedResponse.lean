module

public import OpenDP.Metrics
public import OpenDP.Measures
public import OpenDP.Samplers.Uniform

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
    VerifiedMeasurement BoolDomain DiscreteDistance Bool :=
  let eps := rrEpsilon num
  { inputDomain := .all
    inputMetric := .unit
    inputCompatible := True.intro
    eval := rrExact num
    map := fun (d : Bool) => PrivacyGuarantee.pureDP (if d then eps else Model.posZero FloatFormat.binary64)
    normalized := fun x _ => rrExact_normalized num x
    private' := fun x y d _ _ h => PrivacyGuarantee.pureDP_sound _ _ _
      (rrPrivacy num hlo hhi x y d h)
      (rrPrivacy num hlo hhi y x d (h.imp id Eq.symm)) }

/-- Decode the public probability exactly; reject invalid inputs and
    check grid representability, rather than relying on floating arithmetic.
    Completeness of the grid check for every binary64 in [1/2,1] is a
    separate representation lemma, not an assumption of privacy. -/
def makeRandomizedResponseBool (prob : Float) :
    Option (VerifiedMeasurement BoolDomain DiscreteDistance Bool) :=
  match Model.toRat? (Numerics.ofFloat prob) with
  | none => none
  | some p =>
    let scaled := p * (bernoulliGrid : Rat)
    let num := scaled.num.toNat
    if h : scaled = (num : Rat) ∧ bernoulliGrid ≤ 2*num ∧ num ≤ bernoulliGrid then
      some (makeRandomizedResponse64 num h.2.1 h.2.2)
    else none

/-- Uniform-mixture randomized response. `none` represents any input outside
    the public category set. Both branches draw a uniform candidate, so
    entropy consumption does not depend on category membership. -/
def rrCategorical (k : Nat) (hk : 0 < k) (num : Nat)
    (x : Option (Fin k)) : Sampler (Fin k) :=
  let u := Sampler.uniformBelow k hk
  (Sampler.bernoulli64 num).bind fun randomize =>
    if randomize then u else
      match x with
      | none => u
      | some a => Sampler.map (fun _ => a) u

theorem rrCategorical_normalized (k : Nat) (hk : 0 < k) (num : Nat)
    (x : Option (Fin k)) : (rrCategorical k hk num x).Normalized := by
  unfold rrCategorical
  apply Sampler.normalized_bind _ _ (Sampler.bernoulli64_normalized _)
  intro b
  cases b
  · cases x with
    | none => exact Sampler.uniformBelow_normalized _ _
    | some a => exact Sampler.map_normalized _ _ (Sampler.uniformBelow_normalized _ _)
  · exact Sampler.uniformBelow_normalized _ _

private theorem rrUniformConstant_point (k : Nat) (hk : 0 < k) (a y : Fin k) :
    (Sampler.map (fun _ => a) (Sampler.uniformBelow k hk)).law y =
      if y = a then 1 else 0 := by
  unfold Sampler.map
  rw [Sampler.law_bind]
  have hn : (∑' z, (Sampler.uniformBelow k hk).law z) = 1 :=
    Sampler.uniformBelow_normalized k hk
  rw [tsum_fintype] at hn
  by_cases h : y = a <;> simp [Sampler.law_pure, h, hn]

/-- The actual grid probability, rather than the requested floating
    parameter, determines every output mass. -/
theorem rrCategorical_point (k : Nat) (hk : 0 < k) (num : Nat)
    (hnum : num ≤ bernoulliGrid) (x : Option (Fin k)) (y : Fin k) :
    (rrCategorical k hk num x).law y =
      ((num : ℝ≥0∞) / (bernoulliGrid : ℝ≥0∞)) * (k : ℝ≥0∞)⁻¹ +
      (((bernoulliGrid-num : Nat) : ℝ≥0∞) / (bernoulliGrid : ℝ≥0∞)) *
        (match x with
         | none => (k : ℝ≥0∞)⁻¹
         | some a => if y = a then 1 else 0) := by
  unfold rrCategorical
  rw [Sampler.law_bind, tsum_fintype, Fintype.sum_bool]
  cases x <;> simp [Sampler.bernoulli64_true _ hnum, Sampler.bernoulli64_false _ hnum,
    Sampler.uniformBelow_law, rrUniformConstant_point]


def rrCategoricalRatio (k num : Nat) : Rat :=
  1 + (k : Rat) * ((bernoulliGrid-num : Nat) : Rat) / (num : Rat)

theorem rrCategoricalRatio_ge_one (k num : Nat) : 1 ≤ rrCategoricalRatio k num := by
  unfold rrCategoricalRatio
  have h : 0 ≤ (k : Rat) * ((bernoulliGrid-num : Nat) : Rat) / (num : Rat) := by
    positivity
  linarith

/-- Every output mass is between q/k and q/k + (1-q), including
    the uniform law for unrecognized inputs. -/
theorem rrCategorical_bound (k : Nat) (hk : 0 < k) (num : Nat)
    (hpos : 0 < num) (hnum : num ≤ bernoulliGrid)
    (x y : Option (Fin k)) (event : Fin k → Bool) :
    Law.mass (rrCategorical k hk num x).law event ≤
      ENNReal.ofReal (rrCategoricalRatio k num : ℝ) *
        Law.mass (rrCategorical k hk num y).law event := by
  let a := (num : ℝ≥0∞) / (bernoulliGrid : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹
  let b := ((bernoulliGrid-num : Nat) : ℝ≥0∞) / (bernoulliGrid : ℝ≥0∞)
  let r := 1 + (k : ℝ≥0∞) * ((bernoulliGrid-num : Nat) : ℝ≥0∞) / (num : ℝ≥0∞)
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hn0 : (num : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos)
  have hscale : r * a = a + b := by
    unfold r a b
    rw [add_mul, one_mul]
    congr 1
    simp only [div_eq_mul_inv]
    calc
      _ = ((bernoulliGrid-num : Nat) : ℝ≥0∞) *
          ((num : ℝ≥0∞)⁻¹ * (num : ℝ≥0∞)) *
          ((k : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹) * (bernoulliGrid : ℝ≥0∞)⁻¹ := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top _),
          ENNReal.mul_inv_cancel hk0 (ENNReal.natCast_ne_top _), mul_one, mul_one]
  have hr : ENNReal.ofReal (rrCategoricalRatio k num : ℝ) = r := by
    have hc : (rrCategoricalRatio k num : ℝ) =
        1 + (k : ℝ) * ((bernoulliGrid-num : Nat) : ℝ) / (num : ℝ) := by
      unfold rrCategoricalRatio
      push_cast
      rfl
    rw [hc, ENNReal.ofReal_add (by norm_num) (by positivity),
      ENNReal.ofReal_div_of_pos (by exact_mod_cast hpos),
      ENNReal.ofReal_mul (by positivity)]
    simp [r]
  have hpoint (z : Option (Fin k)) (w : Fin k) :
      a ≤ (rrCategorical k hk num z).law w ∧
        (rrCategorical k hk num z).law w ≤ a+b := by
    rw [rrCategorical_point k hk num hnum]
    change a ≤ a + b * _ ∧ a + b * _ ≤ a + b
    constructor
    · exact le_self_add
    · apply add_le_add_right
      calc
        _ ≤ b * 1 := by
          apply mul_le_mul' le_rfl
          cases z with
          | none =>
            exact ENNReal.inv_le_one.mpr (by exact_mod_cast (show 1 ≤ k by omega))
          | some v =>
            change (if w = v then (1 : ℝ≥0∞) else 0) ≤ 1
            by_cases he : w = v <;> simp [he]
        _ = b := mul_one _
  rw [hr]
  apply Law.mass_le_mul
  intro w
  calc
    _ ≤ a+b := (hpoint x w).2
    _ = r*a := hscale.symm
    _ ≤ _ := mul_le_mul' le_rfl (hpoint y w).1

def rrCategoricalEpsilon (k num : Nat) : Numerics.Binary64 :=
  if num = 0 then Model.posInf FloatFormat.binary64
  else epsilonOfRatio (rrCategoricalRatio k num)

theorem rrCategoricalPrivacy (k : Nat) (hk : 0 < k) (num : Nat)
    (hnum : num ≤ bernoulliGrid) (x y : Option (Fin k)) (d : Bool)
    (h : d = true ∨ x = y) :
    MaxDivergence.Holds (if d then rrCategoricalEpsilon k num else Model.posZero FloatFormat.binary64)
      (rrCategorical k hk num x).law (rrCategorical k hk num y).law := by
  cases d with
  | false =>
    have he : x = y := h.resolve_left Bool.false_ne_true
    subst y
    exact MaxDivergence.reflexive _
  | true =>
    change MaxDivergence.Holds (rrCategoricalEpsilon k num) _ _
    unfold rrCategoricalEpsilon
    split
    · exact MaxDivergence.infinite _ _
    next hn =>
      exact MaxDivergence.of_ratio _ (rrCategoricalRatio_ge_one k num) _ _
        (rrCategorical_bound k hk num (Nat.pos_of_ne_zero hn) hnum x y)

/-- Indices at least k are treated as unrecognized categories, not rejected. -/
def rrCategoryIndex (k x : Nat) : Option (Fin k) :=
  if h : x < k then some ⟨x,h⟩ else none

def rrCategoricalEncoded64 [LE A] (domain : IntDomain A) (k : Nat) (hk : 0 < k)
    (num : Nat) (hnum : num ≤ bernoulliGrid) (encode : A → Option (Fin k)) :
    VerifiedMeasurement (IntDomain A) DiscreteDistance (Fin k) :=
    { inputDomain := domain
      inputMetric := .unit
      inputCompatible := True.intro
      eval := fun x => rrCategorical k hk num (encode x)
      map := fun (d : Bool) => PrivacyGuarantee.pureDP
        (if d then rrCategoricalEpsilon k num else Model.posZero FloatFormat.binary64)
      normalized := fun x _ => rrCategorical_normalized k hk num (encode x)
      private' := fun x y d _ _ h => by
        have hxy : d = true ∨ encode x = encode y :=
          h.imp id (congrArg encode)
        exact PrivacyGuarantee.pureDP_sound _ _ _
          (rrCategoricalPrivacy k hk num hnum _ _ d hxy)
          (rrCategoricalPrivacy k hk num hnum _ _ d (hxy.imp id Eq.symm)) }



def makeRandomizedResponseCategorical64 (k : Nat) (hk : 0 < k)
    (num : Nat) (hnum : num ≤ bernoulliGrid) (domain : IntDomain Nat := {}) :
    VerifiedMeasurement (IntDomain Nat) DiscreteDistance Nat :=
  (rrCategoricalEncoded64 domain k hk num hnum (rrCategoryIndex k)).postprocess Fin.val


/-- The nearest-even binary64 value of 1/k is the public uniform
    endpoint, as in Rust. Other accepted probabilities are decoded
    exactly before rounding the mixture threshold toward uniformity. -/
def rrCategoricalThreshold (k : Nat) (prob : Float) :
    Option {num : Nat // num ≤ bernoulliGrid} := do
  if k < 2 then none else
    let p ← Model.toRat? (Numerics.ofFloat prob)
    let lower ← Model.toRat? (Model.ofRat FloatFormat.binary64 (1 / (k : Rat)))
    if p < lower ∨ 1 < p then none
    else if p = lower then some ⟨bernoulliGrid, le_rfl⟩
    else
      let scaled := (k : Rat) * (1-p) / ((k-1 : Nat) : Rat) * (bernoulliGrid : Rat)
      let num := (scaled.num.toNat + scaled.den - 1) / scaled.den
      if h : num ≤ bernoulliGrid then some ⟨num,h⟩ else none

/-- Public index-based categorical randomized response. The entire Nat
    carrier is accepted; indices outside [0,k) receive a uniform report. -/
def makeRandomizedResponseCategorical (k : Nat) (prob : Float) (domain : IntDomain Nat := {}) :
    Option (VerifiedMeasurement (IntDomain Nat) DiscreteDistance Nat) := do
  let some num := rrCategoricalThreshold k prob | none
  if hk : 0 < k then
    some (makeRandomizedResponseCategorical64 k hk num.val num.property domain)
  else none

/-- Public integer labels need not be consecutive or sorted. An unknown
    input is mapped to none, so it receives the same uniform fallback. -/
def makeRandomizedResponseCategoricalLabels [LE A] [DecidableEq A]
    (domain : IntDomain A) (categories : Array A) (prob : Float) :
    Option (VerifiedMeasurement (IntDomain A) DiscreteDistance A) := do
  if !decide categories.toList.Nodup then none else
    let some num := rrCategoricalThreshold categories.size prob | none
    if hk : 0 < categories.size then
      let label (i : Fin categories.size) : A := categories[i.val]'i.isLt
      let encode (x : A) := (List.finRange categories.size).find? (fun i => decide (label i = x))
      some ((rrCategoricalEncoded64 domain categories.size hk num.val num.property encode).postprocess label)
    else none

/-- Debias the public category histogram using its actual mixture probability.
    Counts are ordered as the public categories; all reports must be counted. -/
def debiasRandomizedResponseCategorical (counts : List Nat) (prob : Float) :
    Option (List Rat) := do
  let some num := rrCategoricalThreshold counts.length prob | none
  if num.val = bernoulliGrid then none else
    let q := (num.val : Rat) / (bernoulliGrid : Rat)
    let baseline := (counts.sum : Rat) * q / (counts.length : Rat)
    some (counts.map fun c => ((c : Rat) - baseline) / (1-q))

end OpenDP
