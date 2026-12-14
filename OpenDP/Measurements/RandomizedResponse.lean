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

/-- Debias the public category histogram using its actual mixture probability.
    Counts are ordered as the public categories; all reports must be counted. -/
def debiasRandomizedResponseCategorical (counts : List Nat) (prob : Float) :
    Option (List Rat) := do
  let some num := rrCategoricalThreshold counts.length prob | none
  if num.val = bernoulliGrid then none else
    let q := (num.val : Rat) / (bernoulliGrid : Rat)
    let baseline := (counts.sum : Rat) * q / (counts.length : Rat)
    some (counts.map fun c => ((c : Rat) - baseline) / (1-q))

/-- For distinct boolean inputs the two terms are exchanged. This
    identity concerns the actual fixed-width sampling law. -/
theorem rrExact_renyiMoment (num : Nat) (hnum : num ≤ bernoulliGrid)
    (x y : Bool) (hxy : x ≠ y) (alpha : ℝ) :
    (∑' z, (rrExact num x).law z ^ alpha * (rrExact num y).law z ^ (1-alpha)) =
      let p := (num : ℝ≥0∞) / (bernoulliGrid : ℝ≥0∞)
      let q := ((bernoulliGrid-num : Nat) : ℝ≥0∞) / (bernoulliGrid : ℝ≥0∞)
      p^alpha*q^(1-alpha) + q^alpha*p^(1-alpha) := by
  rw [tsum_fintype,Fintype.sum_bool]
  cases x <;> cases y <;> simp_all [rrExact_point num hnum,add_comm]

/-- Finite sums with one exceptional point. Keeping the ordinary
    contribution in nonnegative arithmetic avoids subtraction of mass. -/
private theorem sum_one_exception (k : Nat) (x : Fin k)
    (f : Fin k → ℝ≥0∞) (c : ℝ≥0∞) (h : ∀ z, z ≠ x → f z = c) :
    (∑ z, f z) = f x + (k-1 : Nat) * c := by
  classical
  let s := (Finset.univ : Finset (Fin k)).erase x
  have hs : ∑ z ∈ s, f z = (k-1 : Nat) * c := by
    calc
      _ = ∑ _z ∈ s, c := by
        apply Finset.sum_congr rfl
        intro z hz
        exact h z (Finset.mem_erase.mp hz).1
      _ = _ := by simp [s,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem]
  calc
    _ = (∑ z ∈ s, f z) + f x := (Finset.sum_erase_add _ f (Finset.mem_univ x)).symm
    _ = _ := by rw [hs,add_comm]

private theorem sum_two_exceptions (k : Nat) (x y : Fin k) (hxy : x ≠ y)
    (f : Fin k → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ z, z ≠ x → z ≠ y → f z = c) :
    (∑ z, f z) = f x + f y + (k-2 : Nat) * c := by
  classical
  let s := (Finset.univ : Finset (Fin k)).erase x
  have hy : y ∈ s := Finset.mem_erase.mpr ⟨Ne.symm hxy,Finset.mem_univ _⟩
  have hs : ∑ z ∈ s.erase y, f z = (k-2 : Nat) * c := by
    calc
      _ = ∑ _z ∈ s.erase y, c := by
        apply Finset.sum_congr rfl
        intro z hz
        exact h z (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
          (Finset.mem_erase.mp hz).1
      _ = _ := by
        rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem hy]
        simp [s,Finset.card_erase_of_mem,Nat.sub_sub]
  calc
    _ = (∑ z ∈ s, f z) + f x := (Finset.sum_erase_add _ f (Finset.mem_univ x)).symm
    _ = ((∑ z ∈ s.erase y, f z) + f y) + f x := by
      rw [Finset.sum_erase_add _ f hy]
    _ = _ := by rw [hs]; ac_rfl

/-- The three possible output masses: background, truthful, and
    the uniform fallback for inputs outside the public category set. -/
noncomputable def rrCategoricalMasses (k num : Nat) : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ :=
  let a := (num : ℝ≥0∞) / (bernoulliGrid : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹
  let b := ((bernoulliGrid-num : Nat) : ℝ≥0∞) / (bernoulliGrid : ℝ≥0∞)
  (a, a+b, a+b*(k : ℝ≥0∞)⁻¹)

theorem rrCategorical_known_mass (k : Nat) (hk : 0 < k) (num : Nat)
    (hnum : num ≤ bernoulliGrid) (x z : Fin k) :
    (rrCategorical k hk num (some x)).law z =
      if z = x then (rrCategoricalMasses k num).2.1 else (rrCategoricalMasses k num).1 := by
  rw [rrCategorical_point k hk num hnum]
  by_cases h : z = x <;> simp [rrCategoricalMasses,h]

theorem rrCategorical_unknown_mass (k : Nat) (hk : 0 < k) (num : Nat)
    (hnum : num ≤ bernoulliGrid) (z : Fin k) :
    (rrCategorical k hk num none).law z = (rrCategoricalMasses k num).2.2 := by
  rw [rrCategorical_point k hk num hnum]
  rfl

/-- Distinct recognized categories have exactly two exceptional terms. -/
theorem rrCategorical_renyiMoment_distinct (k : Nat) (hk : 0 < k) (num : Nat)
    (hnum : num ≤ bernoulliGrid) (x y : Fin k) (hxy : x ≠ y) (alpha : ℝ) :
    (∑' z, (rrCategorical k hk num (some x)).law z ^ alpha *
      (rrCategorical k hk num (some y)).law z ^ (1-alpha)) =
      let (a,b,_) := rrCategoricalMasses k num
      b^alpha*a^(1-alpha) + a^alpha*b^(1-alpha) + (k-2 : Nat)*(a^alpha*a^(1-alpha)) := by
  rw [tsum_fintype]
  simp only [rrCategorical_known_mass k hk num hnum]
  rw [sum_two_exceptions k x y hxy _
    ((rrCategoricalMasses k num).1^alpha*(rrCategoricalMasses k num).1^(1-alpha))
    (fun z hx hy => by simp [hx,hy])]
  simp [hxy,Ne.symm hxy]

/-- A recognized input versus the uniform fallback. -/
theorem rrCategorical_renyiMoment_known_unknown (k : Nat) (hk : 0 < k) (num : Nat)
    (hnum : num ≤ bernoulliGrid) (x : Fin k) (alpha : ℝ) :
    (∑' z, (rrCategorical k hk num (some x)).law z ^ alpha *
      (rrCategorical k hk num none).law z ^ (1-alpha)) =
      let (a,b,u) := rrCategoricalMasses k num
      b^alpha*u^(1-alpha) + (k-1 : Nat)*(a^alpha*u^(1-alpha)) := by
  rw [tsum_fintype]
  simp only [rrCategorical_known_mass k hk num hnum,rrCategorical_unknown_mass k hk num hnum]
  rw [sum_one_exception k x _
    ((rrCategoricalMasses k num).1^alpha*(rrCategoricalMasses k num).2.2^(1-alpha))
    (fun z hx => by simp [hx])]
  simp

/-- The reverse direction is different and must not be omitted. -/
theorem rrCategorical_renyiMoment_unknown_known (k : Nat) (hk : 0 < k) (num : Nat)
    (hnum : num ≤ bernoulliGrid) (x : Fin k) (alpha : ℝ) :
    (∑' z, (rrCategorical k hk num none).law z ^ alpha *
      (rrCategorical k hk num (some x)).law z ^ (1-alpha)) =
      let (a,b,u) := rrCategoricalMasses k num
      u^alpha*b^(1-alpha) + (k-1 : Nat)*(u^alpha*a^(1-alpha)) := by
  rw [tsum_fintype]
  simp only [rrCategorical_known_mass k hk num hnum,rrCategorical_unknown_mass k hk num hnum]
  rw [sum_one_exception k x _
    ((rrCategoricalMasses k num).2.2^alpha*(rrCategoricalMasses k num).1^(1-alpha))
    (fun z hx => by simp [hx])]
  simp


/-- Certified upper bound on a single log-moment summand. The negative
    coefficient of log q requires its lower, not upper, enclosure. -/
def rrLogTermUpper (alpha p q : Rat) : Rat :=
  alpha * Numerics.logUpper p + (1-alpha) * Numerics.logLower q

theorem rrLogTermUpper_sound (alpha p q : Rat) (ha : 1 < alpha)
    (hp : 0 < p) (hq : 0 < q) :
    (p : ℝ)^(alpha : ℝ) * (q : ℝ)^(1-(alpha : ℝ)) ≤
      Real.exp (rrLogTermUpper alpha p q : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ha' : (1 : ℝ) < alpha := by exact_mod_cast ha
  have hpu := Real.exp_le_exp.mp ((Real.exp_log hp').trans_le (Numerics.logUpper_sound p hp))
  have hql := Real.exp_le_exp.mp ((Numerics.logLower_sound q hq).trans_eq (Real.exp_log hq').symm)
  rw [Real.rpow_def_of_pos hp',Real.rpow_def_of_pos hq',← Real.exp_add]
  apply Real.exp_le_exp.mpr
  unfold rrLogTermUpper
  push_cast
  calc
    _ = (alpha : ℝ)*Real.log (p : ℝ) + (1-(alpha : ℝ))*Real.log (q : ℝ) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hpu (by linarith))
      (mul_le_mul_of_nonpos_left hql (by linarith))

/-- Include a public multiplicity in log space; zero multiplicity is
    omitted entirely. No exponentials of large positive arguments. -/
def rrLogMomentTwo (alpha p q : Rat) : Rat :=
  Numerics.logAddUpper (rrLogTermUpper alpha p q) (rrLogTermUpper alpha q p)

theorem rrLogMomentTwo_sound (alpha p q : Rat) (ha : 1 < alpha)
    (hp : 0 < p) (hq : 0 < q) :
    (p : ℝ)^(alpha : ℝ)*(q : ℝ)^(1-(alpha : ℝ)) +
      (q : ℝ)^(alpha : ℝ)*(p : ℝ)^(1-(alpha : ℝ)) ≤
      Real.exp (rrLogMomentTwo alpha p q : ℝ) :=
  (add_le_add (rrLogTermUpper_sound alpha p q ha hp hq)
    (rrLogTermUpper_sound alpha q p ha hq hp)).trans (Numerics.logAddUpper_sound _ _)

/-- For a positive background probability and k ≥ 2, the known-known
    moment has only two exceptional terms and one repeated term. -/
def rrLogMomentKnown (k : Nat) (alpha a b : Rat) : Rat :=
  let t := rrLogMomentTwo alpha a b
  if k ≤ 2 then t else
    Numerics.logAddUpper t (Numerics.logUpper ((k-2 : Nat) * a))

theorem rrLogMomentKnown_sound (k : Nat) (alpha a b : Rat) (ha : 1 < alpha)
    (hpa : 0 < a) (hpb : 0 < b) :
    (a : ℝ)^(alpha : ℝ)*(b : ℝ)^(1-(alpha : ℝ)) +
      (b : ℝ)^(alpha : ℝ)*(a : ℝ)^(1-(alpha : ℝ)) +
      ((k-2 : Nat) : ℝ)*(a : ℝ) ≤ Real.exp (rrLogMomentKnown k alpha a b : ℝ) := by
  have h := rrLogMomentTwo_sound alpha a b ha hpa hpb
  dsimp [rrLogMomentKnown]
  split
  next hk =>
    have hz : k-2 = 0 := by omega
    simpa [hz] using h
  next hk =>
    have hp : 0 < ((k-2 : Nat) : Rat)*a :=
      mul_pos (by exact_mod_cast (show 0 < k-2 by omega)) hpa
    have hu := Numerics.logUpper_sound _ hp
    push_cast at hu
    exact (add_le_add h hu).trans (Numerics.logAddUpper_sound _ _)

/-- A single exceptional output and n ordinary outputs. Both directed
    unknown-category moments have this form. -/
def rrLogMomentOne (n : Nat) (alpha p q r s : Rat) : Rat :=
  Numerics.logAddUpper (rrLogTermUpper alpha p q)
    (Numerics.logUpper (n : Rat) + rrLogTermUpper alpha r s)

theorem rrLogMomentOne_sound (n : Nat) (hn : 0 < n)
    (alpha p q r s : Rat) (ha : 1 < alpha)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) :
    (p : ℝ)^(alpha : ℝ)*(q : ℝ)^(1-(alpha : ℝ)) +
      (n : ℝ)*((r : ℝ)^(alpha : ℝ)*(s : ℝ)^(1-(alpha : ℝ))) ≤
      Real.exp (rrLogMomentOne n alpha p q r s : ℝ) := by
  have h := rrLogTermUpper_sound alpha p q ha hp hq
  have h' := rrLogTermUpper_sound alpha r s ha hr hs
  have hn' : (0 : Rat) < n := by exact_mod_cast hn
  have hc : (n : ℝ) ≤ Real.exp (Numerics.logUpper (n : Rat) : ℝ) := by
    exact_mod_cast Numerics.logUpper_sound (n : Rat) hn'
  have hrep : (n : ℝ)*((r : ℝ)^(alpha : ℝ)*(s : ℝ)^(1-(alpha : ℝ))) ≤
      Real.exp ((Numerics.logUpper (n : Rat) + rrLogTermUpper alpha r s : Rat) : ℝ) := by
    rw [Rat.cast_add,Real.exp_add]
    exact mul_le_mul hc h' (by positivity) (Real.exp_nonneg _)
  exact (add_le_add h hrep).trans (Numerics.logAddUpper_sound _ _)

/-- Convert a certified log-moment bound into an upward-rounded Rényi
    curve. Invalid orders get infinity, rather than a numeric estimate. -/
def rrRenyiCurve (logMoment : Rat → Rat) : Curve := fun xs =>
  some (Vector.ofFn fun i =>
    match Model.toRat? xs[i.val] with
    | some alpha =>
      if 1 < alpha then Numerics.roundUp (max 0 (logMoment alpha / (alpha-1)))
      else Model.posInf FloatFormat.binary64
    | none => Model.posInf FloatFormat.binary64)

theorem rrRenyiCurve_sound (p q : Law A) (logMoment : Rat → Rat)
    (hf : ∀ x, p x ≠ ∞ ∧ q x ≠ ∞)
    (h : ∀ alpha : Rat, 1 < alpha →
      (∑' x, p x^(alpha : ℝ)*q x^(1-(alpha : ℝ))) ≤
        ENNReal.ofReal (Real.exp (logMoment alpha : ℝ))) :
    RenyiCoreHolds (rrRenyiCurve logMoment) p q := by
  refine ⟨hf,?_⟩
  intro xs ys hy i a ha ha1
  have hys : (Vector.ofFn fun j : Fin xs.size =>
      match Model.toRat? xs[j.val] with
      | some alpha =>
        if 1 < alpha then Numerics.roundUp (max 0 (logMoment alpha / (alpha-1)))
        else Model.posInf FloatFormat.binary64
      | none => Model.posInf FloatFormat.binary64) = ys := Option.some.inj hy
  let e := max 0 (logMoment a / (a-1))
  have he : 0 ≤ e := le_max_left _ _
  have hyi : ys[i.val] = Numerics.roundUp e := by
    rw [← hys,Vector.getElem_ofFn]
    rw [show Model.toRat? xs[i.val] = some a from ha]
    simp [ha1,e]
  dsimp only
  rw [hyi]
  refine ⟨Model.isNaN_ofRat_up_eq_false _ _ (by decide),
    (show (0 : EReal) ≤ ((e : ℝ) : EReal) by exact_mod_cast he).trans
      (Numerics.roundUp_sound _),?_⟩
  intro g hg
  have hle : (e : ℝ) ≤ g := by exact_mod_cast (Numerics.roundUp_sound e).trans hg
  have hdiv : logMoment a / (a-1) ≤ e := le_max_right _ _
  have hlog : logMoment a ≤ e*(a-1) := (div_le_iff₀ (sub_pos.mpr ha1)).mp hdiv
  have hlog' : (logMoment a : ℝ) ≤ (e : ℝ)*((a : ℝ)-1) := by exact_mod_cast hlog
  have ha' : (1 : ℝ) < a := by exact_mod_cast ha1
  apply (h a ha1).trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (e : ℝ)*((a : ℝ)-1) := hlog'
    _ = ((a : ℝ)-1)*(e : ℝ) := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr ha'.le)

/-- Convert a real-valued term bound to the extended-real expression
    used by the law semantics. Only strictly positive masses are used. -/
theorem rrMomentTerm_ofReal (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (alpha : ℝ) :
    (ENNReal.ofReal p)^alpha*(ENNReal.ofReal q)^(1-alpha) =
      ENNReal.ofReal (p^alpha*q^(1-alpha)) := by
  rw [ENNReal.ofReal_rpow_of_pos hp,ENNReal.ofReal_rpow_of_pos hq,
    ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _)]


/-- Exact probabilities of the two Boolean outcomes, in rational arithmetic. -/
def rrBooleanLogMoment (num : Nat) (alpha : Rat) : Rat :=
  rrLogMomentTwo alpha ((num : Rat) / bernoulliGrid)
    (((bernoulliGrid-num : Nat) : Rat) / bernoulliGrid)

theorem rrBooleanLogMoment_sound (num : Nat) (hpos : 0 < num) (hlt : num < bernoulliGrid)
    (x y : Bool) (hxy : x ≠ y) (alpha : Rat) (ha : 1 < alpha) :
    (∑' z, (rrExact num x).law z^(alpha : ℝ)*(rrExact num y).law z^(1-(alpha : ℝ))) ≤
      ENNReal.ofReal (Real.exp (rrBooleanLogMoment num alpha : ℝ)) := by
  let p : Rat := (num : Rat) / bernoulliGrid
  let q : Rat := ((bernoulliGrid-num : Nat) : Rat) / bernoulliGrid
  have hg : 0 < bernoulliGrid := by decide
  have hp : 0 < p := div_pos (by exact_mod_cast hpos) (by exact_mod_cast hg)
  have hq : 0 < q := div_pos (by exact_mod_cast (show 0 < bernoulliGrid-num by omega))
    (by exact_mod_cast hg)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hpEq : ENNReal.ofReal (p : ℝ) = (num : ℝ≥0∞)/(bernoulliGrid : ℝ≥0∞) := by
    dsimp [p]
    push_cast
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hg)]
    simp
  have hqEq : ENNReal.ofReal (q : ℝ) =
      ((bernoulliGrid-num : Nat) : ℝ≥0∞)/(bernoulliGrid : ℝ≥0∞) := by
    dsimp [q]
    push_cast
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hg)]
    simp
  rw [rrExact_renyiMoment num hlt.le x y hxy]
  dsimp only
  rw [← hpEq,← hqEq,rrMomentTerm_ofReal _ _ hp' hq',
    rrMomentTerm_ofReal _ _ hq' hp',← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (rrLogMomentTwo_sound alpha p q ha hp hq)

def rrBooleanRenyi (num : Nat) : Curve :=
  rrRenyiCurve (fun alpha => max 0 (rrBooleanLogMoment num alpha))

theorem rrBooleanRenyi_sound (num : Nat) (hpos : 0 < num) (hlt : num < bernoulliGrid)
    (x y : Bool) : RenyiCoreHolds (rrBooleanRenyi num) (rrExact num x).law (rrExact num y).law := by
  have hx : Law.IsProbability (rrExact num x).law := rrExact_normalized num x
  have hy : Law.IsProbability (rrExact num y).law := rrExact_normalized num y
  apply rrRenyiCurve_sound _ _ _ (fun z => ⟨Law.point_ne_top _ hx z,Law.point_ne_top _ hy z⟩)
  intro alpha ha
  have hmax : (0 : ℝ) ≤ (max 0 (rrBooleanLogMoment num alpha) : Rat) := by
    exact_mod_cast (le_max_left (0 : Rat) (rrBooleanLogMoment num alpha))
  by_cases hxy : x = y
  · subst y
    have h : (∑' z, (rrExact num x).law z^(alpha : ℝ)*
        (rrExact num x).law z^(1-(alpha : ℝ))) ≤ 1 := by
      simpa using pureRenyiMoment _ _ hx hx 0 (fun _ => by simp) (alpha : ℝ)
        (by exact_mod_cast ha)
    exact h.trans (by
      rw [← ENNReal.ofReal_one,← Real.exp_zero]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hmax))
  · apply (rrBooleanLogMoment_sound num hpos hlt x y hxy alpha ha).trans
    apply ENNReal.ofReal_le_ofReal
    exact Real.exp_le_exp.mpr (by exact_mod_cast le_max_right (0 : Rat) (rrBooleanLogMoment num alpha))

/-- Attach a simultaneous exact-Rényi representation to a pure-DP certificate. -/
def rrPureAndRenyi (eps : Numerics.Binary64) (curve : Curve) : PrivacyGuarantee :=
  .symmetric { approxDP := some ⟨eps,0⟩, renyi := some ⟨curve,0,none⟩ }

theorem rrPureAndRenyi_sound (eps : Numerics.Binary64) (curve : Curve) (p q : Law A)
    (hp : MaxDivergence.Holds eps p q) (hq : MaxDivergence.Holds eps q p)
    (hr : RenyiCoreHolds curve p q) (hs : RenyiCoreHolds curve q p) :
    (rrPureAndRenyi eps curve).Holds p q := by
  have attach (p q : Law A) (h : MaxDivergence.Holds eps p q)
      (r : RenyiCoreHolds curve p q) :
      (DirectionalGuarantee.mk (some ⟨eps,0⟩) none (some ⟨curve,0,none⟩) none none).Holds p q := by
    have hp := DirectionalGuarantee.pureDP_sound eps p q h
    refine ⟨hp.1,hp.2.1,?_,hp.2.2.2.1,hp.2.2.2.2⟩
    intro b hb
    have he := (Option.some.inj hb).symm
    subst b
    simpa [RenyiRepresentation.Holds,WithMixture] using r
  exact ⟨attach p q hp hr,attach q p hq hs⟩

/-- Rational counterpart of the three categorical output masses. -/
def rrCategoricalRatMasses (k num : Nat) : Rat × Rat × Rat :=
  let a := (num : Rat) / bernoulliGrid / k
  let t := ((bernoulliGrid-num : Nat) : Rat) / bernoulliGrid
  (a,a+t,a+t/k)

theorem rrCategoricalRatMasses_pos (k num : Nat) (hk : 0 < k) (hn : 0 < num) :
    let (a,b,u) := rrCategoricalRatMasses k num
    0 < a ∧ 0 < b ∧ 0 < u := by
  have hg : 0 < bernoulliGrid := by decide
  have ha : 0 < (num : Rat) / bernoulliGrid / k :=
    div_pos (div_pos (by exact_mod_cast hn) (by exact_mod_cast hg)) (by exact_mod_cast hk)
  dsimp [rrCategoricalRatMasses]
  exact ⟨ha,add_pos_of_pos_of_nonneg ha (by positivity),
    add_pos_of_pos_of_nonneg ha (by positivity)⟩

theorem rrCategoricalRatMasses_sound (k num : Nat) (hk : 0 < k) :
    let (a,b,u) := rrCategoricalRatMasses k num
    let (a',b',u') := rrCategoricalMasses k num
    ENNReal.ofReal (a : ℝ) = a' ∧ ENNReal.ofReal (b : ℝ) = b' ∧
      ENNReal.ofReal (u : ℝ) = u' := by
  let a : Rat := (num : Rat) / bernoulliGrid / k
  let t : Rat := ((bernoulliGrid-num : Nat) : Rat) / bernoulliGrid
  have hg : 0 < bernoulliGrid := by decide
  have ha : 0 ≤ (a : ℝ) := by positivity
  have ht : 0 ≤ (t : ℝ) := by positivity
  have haEq : ENNReal.ofReal (a : ℝ) =
      (num : ℝ≥0∞) / (bernoulliGrid : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ := by
    dsimp [a]
    push_cast
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hk),
      ENNReal.ofReal_div_of_pos (by exact_mod_cast hg)]
    simp [div_eq_mul_inv]
  have htEq : ENNReal.ofReal (t : ℝ) =
      ((bernoulliGrid-num : Nat) : ℝ≥0∞) / (bernoulliGrid : ℝ≥0∞) := by
    dsimp [t]
    push_cast
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hg)]
    simp
  dsimp [rrCategoricalRatMasses,rrCategoricalMasses]
  change ENNReal.ofReal (a : ℝ) = _ ∧ ENNReal.ofReal ((a+t : Rat) : ℝ) = _ ∧
    ENNReal.ofReal ((a+t/k : Rat) : ℝ) = _
  refine ⟨haEq,?_,?_⟩
  · rw [Rat.cast_add,ENNReal.ofReal_add ha ht,haEq,htEq]
  · rw [Rat.cast_add]
    have hcast : ((t / (k : Rat) : Rat) : ℝ) = (t : ℝ) / (k : ℝ) := by push_cast; rfl
    rw [hcast,ENNReal.ofReal_add ha (div_nonneg ht (by positivity)),
      ENNReal.ofReal_div_of_pos (by exact_mod_cast hk),haEq,htEq]
    simp [div_eq_mul_inv]

/-- The maximum covers every ordered pair, including unrecognized
    inputs, and includes zero for identical input distributions. -/
def rrCategoricalLogMoment (k num : Nat) (alpha : Rat) : Rat :=
  let (a,b,u) := rrCategoricalRatMasses k num
  max 0 (max (rrLogMomentKnown k alpha a b)
    (max (rrLogMomentOne (k-1) alpha b u a u)
      (rrLogMomentOne (k-1) alpha u b u a)))

theorem rrCategoricalLogMoment_sound (k num : Nat) (hk : 2 ≤ k)
    (hn : 0 < num) (hnum : num ≤ bernoulliGrid)
    (x y : Option (Fin k)) (alpha : Rat) (ha : 1 < alpha) :
    (∑' z, (rrCategorical k (by omega) num x).law z^(alpha : ℝ) *
      (rrCategorical k (by omega) num y).law z^(1-(alpha : ℝ))) ≤
      ENNReal.ofReal (Real.exp (rrCategoricalLogMoment k num alpha : ℝ)) := by
  let a := (rrCategoricalRatMasses k num).1
  let b := (rrCategoricalRatMasses k num).2.1
  let u := (rrCategoricalRatMasses k num).2.2
  let m := rrCategoricalLogMoment k num alpha
  obtain ⟨ha0,hb0,hu0⟩ : 0 < a ∧ 0 < b ∧ 0 < u :=
    rrCategoricalRatMasses_pos k num (by omega) hn
  obtain ⟨haEq,hbEq,huEq⟩ :
      ENNReal.ofReal (a : ℝ) = (rrCategoricalMasses k num).1 ∧
      ENNReal.ofReal (b : ℝ) = (rrCategoricalMasses k num).2.1 ∧
      ENNReal.ofReal (u : ℝ) = (rrCategoricalMasses k num).2.2 :=
    rrCategoricalRatMasses_sound k num (by omega)
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha0
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb0
  have hupos : (0 : ℝ) < u := by exact_mod_cast hu0
  have liftBound (v : Rat) (hv : v ≤ m) :
      ENNReal.ofReal (Real.exp (v : ℝ)) ≤ ENNReal.ofReal (Real.exp (m : ℝ)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by exact_mod_cast hv))
  have hz : 0 ≤ m := le_max_left _ _
  have hkk : rrLogMomentKnown k alpha a b ≤ m :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hku : rrLogMomentOne (k-1) alpha b u a u ≤ m :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have huk : rrLogMomentOne (k-1) alpha u b u a ≤ m :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  by_cases hxy : x = y
  · subst y
    have hx : Law.IsProbability (rrCategorical k (by omega) num x).law :=
      rrCategorical_normalized k (by omega) num x
    have h : (∑' z, (rrCategorical k (by omega) num x).law z^(alpha : ℝ) *
        (rrCategorical k (by omega) num x).law z^(1-(alpha : ℝ))) ≤ 1 := by
      simpa using pureRenyiMoment _ _ hx hx 0 (fun _ => by simp) (alpha : ℝ)
        (by exact_mod_cast ha)
    exact h.trans (by simpa using liftBound 0 hz)
  · cases x with
    | none =>
      cases y with
      | none => exact (hxy rfl).elim
      | some y =>
        rw [rrCategorical_renyiMoment_unknown_known k (by omega) num hnum y]
        dsimp only
        rw [← haEq,← hbEq,← huEq,
          rrMomentTerm_ofReal _ _ hupos hbpos,rrMomentTerm_ofReal _ _ hupos hapos]
        rw [← show ENNReal.ofReal ((k-1 : Nat) : ℝ) = ((k-1 : Nat) : ℝ≥0∞) by simp,
          ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact (ENNReal.ofReal_le_ofReal (rrLogMomentOne_sound (k-1) (by omega)
          alpha u b u a ha hu0 hb0 hu0 ha0)).trans (liftBound _ huk)
    | some x =>
      cases y with
      | none =>
        rw [rrCategorical_renyiMoment_known_unknown k (by omega) num hnum x]
        dsimp only
        rw [← haEq,← hbEq,← huEq,
          rrMomentTerm_ofReal _ _ hbpos hupos,rrMomentTerm_ofReal _ _ hapos hupos]
        rw [← show ENNReal.ofReal ((k-1 : Nat) : ℝ) = ((k-1 : Nat) : ℝ≥0∞) by simp,
          ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact (ENNReal.ofReal_le_ofReal (rrLogMomentOne_sound (k-1) (by omega)
          alpha b u a u ha hb0 hu0 ha0 hu0)).trans (liftBound _ hku)
      | some y =>
        have hne : x ≠ y := fun h => hxy (congrArg some h)
        rw [rrCategorical_renyiMoment_distinct k (by omega) num hnum x y hne]
        dsimp only
        rw [← haEq,← hbEq,
          rrMomentTerm_ofReal _ _ hbpos hapos,rrMomentTerm_ofReal _ _ hapos hbpos,
          rrMomentTerm_ofReal _ _ hapos hapos]
        have hself : (a : ℝ)^(alpha : ℝ)*(a : ℝ)^(1-(alpha : ℝ)) = (a : ℝ) := by
          rw [← Real.rpow_add hapos,show (alpha : ℝ)+(1-(alpha : ℝ)) = 1 by ring,
            Real.rpow_one]
        rw [hself,← show ENNReal.ofReal ((k-2 : Nat) : ℝ) = ((k-2 : Nat) : ℝ≥0∞) by simp,
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply (ENNReal.ofReal_le_ofReal _).trans (liftBound _ hkk)
        convert rrLogMomentKnown_sound k alpha a b ha ha0 hb0 using 1; ac_rfl

def rrCategoricalRenyi (k num : Nat) : Curve :=
  rrRenyiCurve (rrCategoricalLogMoment k num)

theorem rrCategoricalRenyi_sound (k num : Nat) (hk : 2 ≤ k) (hn : 0 < num)
    (hnum : num ≤ bernoulliGrid) (x y : Option (Fin k)) :
    RenyiCoreHolds (rrCategoricalRenyi k num)
      (rrCategorical k (by omega) num x).law (rrCategorical k (by omega) num y).law := by
  apply rrRenyiCurve_sound
  · intro z
    exact ⟨Law.point_ne_top _ (rrCategorical_normalized k (by omega) num x) z,
      Law.point_ne_top _ (rrCategorical_normalized k (by omega) num y) z⟩
  · exact rrCategoricalLogMoment_sound k num hk hn hnum x y


/-- All grid thresholds corresponding to binary64 probabilities in [1/2,1]. -/
def makeRandomizedResponse64 (num : Nat) (hlo : bernoulliGrid ≤ 2*num)
    (hhi : num ≤ bernoulliGrid) :
    VerifiedMeasurement BoolDomain DiscreteDistance Bool :=
  let eps := rrEpsilon num
  { inputDomain := .all
    inputMetric := .unit
    inputCompatible := True.intro
    eval := rrExact num
    map := fun (d : Bool) => if d then
      if num < bernoulliGrid then rrPureAndRenyi eps (rrBooleanRenyi num)
      else PrivacyGuarantee.pureDP eps
      else PrivacyGuarantee.pureDP (Model.posZero FloatFormat.binary64)
    normalized := fun x _ => rrExact_normalized num x
    private' := fun x y d _ _ h => by
      have hp := rrPrivacy num hlo hhi x y d h
      have hq := rrPrivacy num hlo hhi y x d (h.imp id Eq.symm)
      cases d with
      | false => exact PrivacyGuarantee.pureDP_sound _ _ _ hp hq
      | true =>
        change (if num < bernoulliGrid then rrPureAndRenyi eps (rrBooleanRenyi num)
          else PrivacyGuarantee.pureDP eps).Holds _ _
        split
        next ht =>
          exact rrPureAndRenyi_sound _ _ _ _ hp hq
            (rrBooleanRenyi_sound num (by omega) ht x y)
            (rrBooleanRenyi_sound num (by omega) ht y x)
        next => exact PrivacyGuarantee.pureDP_sound _ _ _ hp hq }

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


def rrCategoricalEncoded64 [LE A] (domain : IntDomain A) (k : Nat) (hk : 0 < k)
    (num : Nat) (hnum : num ≤ bernoulliGrid) (encode : A → Option (Fin k)) :
    VerifiedMeasurement (IntDomain A) DiscreteDistance (Fin k) :=
    { inputDomain := domain
      inputMetric := .unit
      inputCompatible := True.intro
      eval := fun x => rrCategorical k hk num (encode x)
      map := fun (d : Bool) => if d then
        if 2 ≤ k ∧ 0 < num then rrPureAndRenyi (rrCategoricalEpsilon k num) (rrCategoricalRenyi k num)
        else PrivacyGuarantee.pureDP (rrCategoricalEpsilon k num)
        else PrivacyGuarantee.pureDP (Model.posZero FloatFormat.binary64)
      normalized := fun x _ => rrCategorical_normalized k hk num (encode x)
      private' := fun x y d _ _ h => by
        have hxy : d = true ∨ encode x = encode y :=
          h.imp id (congrArg encode)
        have hp := rrCategoricalPrivacy k hk num hnum _ _ d hxy
        have hq := rrCategoricalPrivacy k hk num hnum _ _ d (hxy.imp id Eq.symm)
        cases d with
        | false => exact PrivacyGuarantee.pureDP_sound _ _ _ hp hq
        | true =>
          change (if 2 ≤ k ∧ 0 < num then
            rrPureAndRenyi (rrCategoricalEpsilon k num) (rrCategoricalRenyi k num)
            else PrivacyGuarantee.pureDP (rrCategoricalEpsilon k num)).Holds _ _
          split
          next h =>
            exact rrPureAndRenyi_sound _ _ _ _ hp hq
              (rrCategoricalRenyi_sound k num h.1 h.2 hnum (encode x) (encode y))
              (rrCategoricalRenyi_sound k num h.1 h.2 hnum (encode y) (encode x))
          next => exact PrivacyGuarantee.pureDP_sound _ _ _ hp hq }



def makeRandomizedResponseCategorical64 (k : Nat) (hk : 0 < k)
    (num : Nat) (hnum : num ≤ bernoulliGrid) (domain : IntDomain Nat := {}) :
    VerifiedMeasurement (IntDomain Nat) DiscreteDistance Nat :=
  (rrCategoricalEncoded64 domain k hk num hnum (rrCategoryIndex k)).postprocess Fin.val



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


end OpenDP
