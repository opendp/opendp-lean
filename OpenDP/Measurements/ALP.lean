module

public import OpenDP.Measurements.Vector
public import OpenDP.Samplers.Uniform

@[expose] public section

open scoped ENNReal

namespace OpenDP.ALP

open Compact (Sampler)

set_option warningAsError true

variable {K : Type}

/-! Exact rational sparse projection and its unary proof representation,
    based on OpenDP PR #3252. -/

structure Parameters where
  alpha : Rat
  scale : Rat
  alpha_pos : 0 < alpha
  scale_pos : 0 < scale

def Parameters.rate (p : Parameters) : Rat := p.scale / p.alpha
def Parameters.rateNum (p : Parameters) : Nat := p.rate.num.toNat
def Parameters.rateDen (p : Parameters) : Nat := p.rate.den
def Parameters.flipNum (p : Parameters) : Nat := p.alpha.den
def Parameters.flipDen (p : Parameters) : Nat := p.alpha.num.toNat + 2 * p.alpha.den

def Parameters.ofRat (a s : Rat) : Option Parameters :=
  if ha : 0 < a then
    if hs : 0 < s then some ⟨a,s,ha,hs⟩ else none
  else none

def Parameters.ofFloat (alpha scale : Float) : Option Parameters := do
  let a ← decodeFloat alpha
  let s ← decodeFloat scale
  Parameters.ofRat a s

theorem Parameters.rateDen_pos (p : Parameters) : 0 < p.rateDen := by
  exact p.rate.den_pos

theorem Parameters.flipDen_pos (p : Parameters) : 0 < p.flipDen := by
  have h := p.alpha.den_pos
  unfold Parameters.flipDen
  omega

theorem Parameters.flipNum_le (p : Parameters) : p.flipNum ≤ p.flipDen := by
  unfold Parameters.flipNum Parameters.flipDen
  omega

/-- Exact rational randomized rounding with a cap. Nonpositive counts
    and capped counts do not need a random draw. -/
def roundCount (p : Parameters) (m : Nat) (x : Int) : Sampler Nat :=
  let n := x.toNat * p.rateNum
  let d := p.rateDen
  if m = 0 ∨ x ≤ 0 then Sampler.pure 0
  else if m*d ≤ n then Sampler.pure m
  else Sampler.map (fun b => n/d + if b then 1 else 0)
    (Sampler.bernoulli (n%d) d p.rateDen_pos (Nat.mod_lt _ p.rateDen_pos).le)

theorem roundCount_normalized (p : Parameters) (m : Nat) (x : Int) :
    (roundCount p m x).Normalized := by
  unfold roundCount
  dsimp only
  split
  · exact Sampler.pure_normalized _
  split
  · exact Sampler.pure_normalized _
  · exact Sampler.map_normalized _ _ (Sampler.bernoulli_normalized _ _ _ _)

/-- Independently flip the projected bits using the exact rational probability. -/
def flip (p : Parameters) (b : Bool) : Sampler Bool :=
  Sampler.map (Bool.xor b) (Sampler.bernoulli p.flipNum p.flipDen
    p.flipDen_pos p.flipNum_le)

theorem flip_normalized (p : Parameters) (b : Bool) : (flip p b).Normalized :=
  Sampler.map_normalized _ _ (Sampler.bernoulli_normalized _ _ _ _)

/-- Reference sparse implementation. A list is used so the proof does not
    depend on an array-update refinement theorem. Replace by an array only
    after establishing equality of the release laws. -/
def setPrefix (s : Nat) (hs : List (K → Nat)) (k : K) (n : Nat)
    (mask : List Bool) : List Bool :=
  (hs.take n).foldl (fun acc h => acc.set (h k % s) true) mask

def project (p : Parameters) (s : Nat) (hs : List (K → Nat))
    (xs : List (K × Int)) (mask : List Bool) : Sampler (List Bool) :=
  match xs with
  | [] => Sampler.pure mask
  | (k,x)::rest =>
    (roundCount p hs.length x).bind fun n =>
      project p s hs rest (setPrefix s hs k n mask)

theorem project_normalized (p : Parameters) (s : Nat) (hs : List (K → Nat))
    (xs : List (K × Int)) (mask : List Bool) :
    (project p s hs xs mask).Normalized := by
  induction xs generalizing mask with
  | nil => exact Sampler.pure_normalized _
  | cons kv rest ih =>
    rcases kv with ⟨k,x⟩
    exact Sampler.normalized_bind _ _ (roundCount_normalized p hs.length x)
      (fun n => ih _)

def release (p : Parameters) (s : Nat) (hs : List (K → Nat))
    (xs : List (K × Int)) : Sampler (List Bool) :=
  (project p s hs xs (List.replicate s false)).bind (vectorNoise (flip p))

theorem release_normalized (p : Parameters) (s : Nat) (hs : List (K → Nat))
    (xs : List (K × Int)) : (release p s hs xs).Normalized :=
  Sampler.normalized_bind _ _ (project_normalized _ _ _ _ _)
    (fun mask => vectorNoise_normalized _ (flip_normalized p) mask)

/-! Proof representation: a unary slot has a public address and a rational
    activation probability with a common denominator. At most one weight
    for each key is strictly between 0 and d. -/

structure Slot where
  address : Nat
  weight : Nat
  deriving DecidableEq, Repr

def gridWeights (d : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | m+1, n => min d n :: gridWeights d m (n-d)

theorem gridWeights_length (d m n : Nat) : (gridWeights d m n).length = m := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => simp [gridWeights, ih]

theorem gridWeights_le (d m n : Nat) : ∀ w ∈ gridWeights d m n, w ≤ d := by
  induction m generalizing n with
  | zero => simp [gridWeights]
  | succ m ih =>
    intro w hw
    simp only [gridWeights, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact min_le_left _ _
    · exact ih _ _ hw

/-- Integer numerator of the L1 distance between two activation vectors. -/
def gap (a b : Nat) : Nat := (a-b)+(b-a)

theorem gridWeights_gap (d m n n' : Nat) :
    (List.zipWith gap (gridWeights d m n) (gridWeights d m n')).sum ≤ gap n n' := by
  induction m generalizing n n' with
  | zero => simp [gridWeights]
  | succ m ih =>
    simp only [gridWeights, List.zipWith, List.sum_cons]
    have h := ih (n-d) (n'-d)
    have hs : gap (min d n) (min d n') + gap (n-d) (n'-d) = gap n n' := by
      unfold gap
      omega
    omega

/-- The clamping of signed counts is nonexpansive, and integer scaling
    multiplies L1 distances by the public numerator. -/
theorem scaledCount_gap (a : Nat) (x y : Int) :
    gap (x.toNat*a) (y.toNat*a) ≤ (x-y).natAbs*a := by
  have h : gap x.toNat y.toNat ≤ (x-y).natAbs := by
    unfold gap
    omega
  have he : gap (x.toNat*a) (y.toNat*a) = gap x.toNat y.toNat * a := by
    unfold gap
    rw [Nat.add_mul, Nat.sub_mul, Nat.sub_mul]
  rw [he]
  exact Nat.mul_le_mul_right a h

def keySlots (p : Parameters) (s : Nat) (hs : List (K → Nat))
    (k : K) (x : Int) : List Slot :=
  List.zipWith Slot.mk (hs.map (fun h => h k % s))
    (gridWeights p.rateDen hs.length (x.toNat*p.rateNum))

def slots (p : Parameters) (s : Nat) (hs : List (K → Nat))
    (xs : List (K × Int)) : List Slot :=
  xs.flatMap (fun (k,x) => keySlots p s hs k x)

/-- The point law is the same as the PR's single fractional coin per key.
    This reference sampler is a proof device, not the production algorithm. -/
def slotProject (d : Nat) (hd : 0 < d) : List Slot → List Bool → Sampler (List Bool)
  | [], mask => Sampler.pure mask
  | t::ts, mask =>
    (Sampler.bernoulli (min t.weight d) d hd (min_le_right _ _)).bind fun b =>
      slotProject d hd ts (if b then mask.set t.address true else mask)

def slotRelease (p : Parameters) : List Slot → List Bool → Sampler (List Bool)
  | [], mask => vectorNoise (flip p) mask
  | t::ts, mask =>
    (Sampler.bernoulli (min t.weight p.rateDen) p.rateDen p.rateDen_pos
      (min_le_right _ _)).bind fun b =>
      slotRelease p ts (if b then mask.set t.address true else mask)

/-! The key analytic lemma is elementary: changing one mixture weight from
    t to u costs at most alpha * |t-u|, rather than log(1+alpha) per slot. -/

noncomputable def mix (t a b : ℝ) : ℝ := (1-t)*a+t*b

theorem mix_exp_bound (alpha t u a b : ℝ)
    (ha : 0 ≤ alpha) (_ht : 0 ≤ t) (_ht' : t ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hA : 0 ≤ a) (hB : 0 ≤ b)
    (hab : a ≤ (1+alpha)*b) (hba : b ≤ (1+alpha)*a) :
    mix t a b ≤ Real.exp (alpha * |t-u|)*mix u a b := by
  have hm : 0 ≤ mix u a b := by
    unfold mix
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu') hA) (mul_nonneg hu hB)
  have hd : |b-a| ≤ alpha*mix u a b := by
    by_cases h : a ≤ b
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      have hmin : a ≤ mix u a b := by
        unfold mix
        nlinarith [mul_nonneg hu (sub_nonneg.mpr h)]
      calc
        b-a ≤ alpha*a := by linarith
        _ ≤ alpha*mix u a b := mul_le_mul_of_nonneg_left hmin ha
    · have h' : b ≤ a := le_of_lt (lt_of_not_ge h)
      rw [abs_of_nonpos (sub_nonpos.mpr h')]
      have hmin : b ≤ mix u a b := by
        unfold mix
        nlinarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr h')]
      calc
        -(b-a) ≤ alpha*b := by linarith
        _ ≤ alpha*mix u a b := mul_le_mul_of_nonneg_left hmin ha
  have hdiff : mix t a b - mix u a b = (t-u)*(b-a) := by
    unfold mix
    ring
  have hmul : (t-u)*(b-a) ≤ |t-u| * |b-a| := by
    rw [← abs_mul]
    exact le_abs_self _
  have hstep : mix t a b - mix u a b ≤ (alpha * |t-u|)*mix u a b := by
    rw [hdiff]
    calc
      _ ≤ |t-u| * |b-a| := hmul
      _ ≤ |t-u| * (alpha*mix u a b) := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
      _ = _ := by ring
  calc
    mix t a b ≤ (1+alpha * |t-u|)*mix u a b := by linarith
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hm
      simpa [add_comm] using Real.add_one_le_exp (alpha * |t-u|)

/-! Point masses are finite because they are sampler laws. Work over real
    numbers for the mixture calculation, then lift the result to ENNReal. -/

noncomputable def point (p : Sampler A) (z : A) : ℝ := (p.law z).toReal

theorem point_nonneg (p : Sampler A) (z : A) : 0 ≤ point p z := ENNReal.toReal_nonneg

theorem point_finite (p : Sampler A) (z : A) : p.law z ≠ ∞ :=
  ne_top_of_le_ne_top (by simp) (Sampler.law_le_one _ _)

theorem point_to_law (p q : Sampler A) (z : A) (c : ℝ) (hc : 0 ≤ c)
    (h : point p z ≤ c * point q z) : p.law z ≤ ENNReal.ofReal c * q.law z := by
  have hh := ENNReal.ofReal_le_ofReal h
  unfold point at hh
  rwa [ENNReal.ofReal_toReal (point_finite p z), ENNReal.ofReal_mul hc,
    ENNReal.ofReal_toReal (point_finite q z)] at hh

theorem mix_mono (t a b c d : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h₁ : a ≤ c) (h₂ : b ≤ d) : mix t a b ≤ mix t c d := by
  unfold mix
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left h₂ ht)

theorem mix_scale (t c a b : ℝ) : mix t (c*a) (c*b) = c*mix t a b := by
  unfold mix
  ring

noncomputable def slotProb (p : Parameters) (t : Slot) : ℝ :=
  ((min t.weight p.rateDen : Nat) : ℝ) / (p.rateDen : ℝ)

theorem slotProb_bounds (p : Parameters) (t : Slot) :
    0 ≤ slotProb p t ∧ slotProb p t ≤ 1 := by
  have hd : 0 < (p.rateDen : ℝ) := by exact_mod_cast p.rateDen_pos
  constructor
  · unfold slotProb
    positivity
  · unfold slotProb
    apply (div_le_iff₀ hd).2
    simp

theorem slotProb_gap (p : Parameters) (t u : Slot)
    (ht : t.weight ≤ p.rateDen) (hu : u.weight ≤ p.rateDen) :
    |slotProb p t - slotProb p u| = (gap t.weight u.weight : ℝ) / (p.rateDen : ℝ) := by
  have hd : 0 < (p.rateDen : ℝ) := by exact_mod_cast p.rateDen_pos
  unfold slotProb
  rw [min_eq_left ht, min_eq_left hu, ← sub_div, abs_div, abs_of_pos hd]
  congr 1
  unfold gap
  by_cases h : t.weight ≤ u.weight
  · have h' : (t.weight : ℝ) ≤ u.weight := by exact_mod_cast h
    rw [abs_of_nonpos (sub_nonpos.mpr h'), Nat.sub_eq_zero_of_le h,
      zero_add, Nat.cast_sub h]
    ring
  · have h' : u.weight ≤ t.weight := by omega
    have h'' : (u.weight : ℝ) ≤ t.weight := by exact_mod_cast h'
    rw [abs_of_nonneg (sub_nonneg.mpr h''), Nat.sub_eq_zero_of_le h',
      add_zero, Nat.cast_sub h']


end OpenDP.ALP
