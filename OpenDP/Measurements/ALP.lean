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


/-- Exact mixture formula for a rational Bernoulli followed by a sampler. -/
theorem bernoulli_bind_point (n d : Nat) (hd : 0 < d) (hn : n ≤ d)
    (f : Bool → Sampler A) (z : A) :
    point ((Sampler.bernoulli n d hd hn).bind f) z =
      mix ((n : ℝ)/d) (point (f false) z) (point (f true) z) := by
  unfold point
  rw [Sampler.law_bind,tsum_fintype,Fintype.sum_bool]
  rw [ENNReal.toReal_add
    (ENNReal.mul_ne_top (point_finite _ _) (point_finite _ _))
    (ENNReal.mul_ne_top (point_finite _ _) (point_finite _ _))]
  simp only [ENNReal.toReal_mul,Sampler.bernoulli_true,Sampler.bernoulli_false,
    ENNReal.toReal_div,ENNReal.toReal_natCast,Nat.cast_sub hn]
  have hden : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  rw [sub_div,div_self hden]
  unfold mix
  ring

theorem slotRelease_cons_point (p : Parameters) (t : Slot) (ts : List Slot)
    (mask z : List Bool) :
    point (slotRelease p (t::ts) mask) z = mix (slotProb p t)
      (point (slotRelease p ts mask) z)
      (point (slotRelease p ts (mask.set t.address true)) z) := by
  rw [slotRelease,bernoulli_bind_point]
  simp [slotProb]

noncomputable def flipProb (p : Parameters) : ℝ :=
  (p.flipNum : ℝ) / p.flipDen

theorem flip_point (p : Parameters) (x z : Bool) :
    point (flip p x) z = if x = z then 1-flipProb p else flipProb p := by
  unfold flip Sampler.map
  rw [bernoulli_bind_point]
  unfold mix point flipProb
  cases x <;> cases z <;> simp [Sampler.law_pure]

theorem flipProb_relation (p : Parameters) :
    0 ≤ flipProb p ∧ flipProb p ≤ 1-flipProb p ∧
      1-flipProb p = (1+(p.alpha : ℝ))*flipProb p := by
  have hn : 0 ≤ p.alpha.num := Rat.num_nonneg.mpr p.alpha_pos.le
  have ha : (p.alpha : ℝ) = (p.alpha.num.toNat : ℝ)/(p.alpha.den : ℝ) := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hn).symm
  have hd : 0 < (p.alpha.den : ℝ) := by exact_mod_cast p.alpha.den_pos
  have hfd : 0 < (p.flipDen : ℝ) := by exact_mod_cast p.flipDen_pos
  have hα : 0 ≤ (p.alpha : ℝ) := by exact_mod_cast p.alpha_pos.le
  have he : 1-flipProb p = (1+(p.alpha : ℝ))*flipProb p := by
    rw [ha]
    unfold flipProb Parameters.flipNum Parameters.flipDen
    push_cast
    field_simp [ne_of_gt hd, ne_of_gt (show 0 < (p.alpha.num.toNat : ℝ)+2*p.alpha.den by positivity)]
    ; ring
  have hq : 0 ≤ flipProb p := by unfold flipProb; positivity
  exact ⟨hq, by rw [he]; nlinarith [mul_nonneg hα hq], he⟩

private theorem flip_point_bound (p : Parameters) (a b z : Bool) :
    point (flip p a) z ≤ (1+(p.alpha : ℝ))*point (flip p b) z := by
  obtain ⟨hq,hle,he⟩ := flipProb_relation p
  have ha : 0 ≤ (p.alpha : ℝ) := by exact_mod_cast p.alpha_pos.le
  have hmin (x : Bool) : flipProb p ≤ point (flip p x) z := by
    rw [flip_point]
    split <;> first | exact hle | exact le_rfl
  have hmax (x : Bool) : point (flip p x) z ≤ 1-flipProb p := by
    rw [flip_point]
    split <;> first | exact hle | exact le_rfl
  exact (hmax a).trans (he ▸ mul_le_mul_of_nonneg_left (hmin b) (by positivity))

noncomputable def bitCost (p : Parameters) (a b : Bool) : ℝ :=
  if a = b then 0 else Real.log (1+(p.alpha : ℝ))

private theorem flip_law_bound (p : Parameters) (a b z : Bool) :
    (flip p a).law z ≤ ENNReal.ofReal (Real.exp (bitCost p a b)) * (flip p b).law z := by
  have ha : 0 ≤ (p.alpha : ℝ) := by exact_mod_cast p.alpha_pos.le
  by_cases h : a = b
  · subst b
    simp [bitCost]
  · rw [bitCost,ite_eq_right h,Real.exp_log (by positivity)]
    exact point_to_law _ _ _ _ (by positivity) (flip_point_bound p a b z)

private theorem bitCost_self (p : Parameters) (xs : List Bool) :
    (List.zipWith (bitCost p) xs xs).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.zipWith,bitCost]

private theorem bitCost_set (p : Parameters) (xs : List Bool) (i : Nat) :
    (List.zipWith (bitCost p) xs (xs.set i true)).sum ≤ Real.log (1+(p.alpha : ℝ)) ∧
    (List.zipWith (bitCost p) (xs.set i true) xs).sum ≤ Real.log (1+(p.alpha : ℝ)) := by
  have ha : 0 ≤ (p.alpha : ℝ) := by exact_mod_cast p.alpha_pos.le
  have hl : 0 ≤ Real.log (1+(p.alpha : ℝ)) := Real.log_nonneg (by linarith)
  induction xs generalizing i with
  | nil => simpa [List.set] using And.intro hl hl
  | cons a xs ih =>
    cases i with
    | zero =>
      simp only [List.set,List.zipWith,List.sum_cons,bitCost_self,add_zero]
      cases a <;> simp [bitCost,hl]
    | succ i =>
      simpa [List.set,List.zipWith,bitCost] using ih i

/-- A single OR update changes at most one randomized-response bit. -/
theorem rrVector_set_point (p : Parameters) (mask : List Bool) (i : Nat)
    (z : List Bool) :
    let c := 1+(p.alpha : ℝ)
    point (vectorNoise (flip p) mask) z ≤ c*point (vectorNoise (flip p) (mask.set i true)) z ∧
    point (vectorNoise (flip p) (mask.set i true)) z ≤ c*point (vectorNoise (flip p) mask) z := by
  have ha : 0 ≤ (p.alpha : ℝ) := by exact_mod_cast p.alpha_pos.le
  have bound (xs ys : List Bool) (hlen : xs.length = ys.length)
      (hc : (List.zipWith (bitCost p) xs ys).sum ≤ Real.log (1+(p.alpha : ℝ))) :
      point (vectorNoise (flip p) xs) z ≤
        (1+(p.alpha : ℝ))*point (vectorNoise (flip p) ys) z := by
    have hh := vectorPointBound (flip p) (bitCost p) xs ys hlen
      (fun a b _ w => flip_law_bound p a b w) z
    have hs : Real.exp (List.zipWith (bitCost p) xs ys).sum ≤ 1+(p.alpha : ℝ) := by
      rw [← Real.exp_log (show 0 < 1+(p.alpha : ℝ) by positivity)] at ⊢
      exact Real.exp_le_exp.mpr hc
    have h := hh.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hs) le_rfl)
    have hf : ENNReal.ofReal (1+(p.alpha : ℝ)) * (vectorNoise (flip p) ys).law z ≠ ∞ :=
      ENNReal.mul_ne_top (by simp) (point_finite _ _)
    simpa [point,ENNReal.toReal_mul,ENNReal.toReal_ofReal (show 0 ≤ 1+(p.alpha : ℝ) by positivity)] using
      ENNReal.toReal_mono hf h
  exact ⟨bound _ _ (by simp) (bitCost_set p mask i).1,
    bound _ _ (by simp) (bitCost_set p mask i).2⟩

/-- Setting two bits to true commutes, including when their addresses collide. -/
theorem setTrue_comm (mask : List Bool) (i j : Nat) :
    (mask.set i true).set j true = (mask.set j true).set i true := by
  induction mask generalizing i j with
  | nil => simp [List.set]
  | cons b bs ih =>
    cases i <;> cases j <;> simp [List.set, ih]

/-- One-bit changes of the initial mask remain one-bit changes under
    identical OR updates. Integrate over all other activation draws. -/
theorem slotRelease_set_point (p : Parameters) (ts : List Slot)
    (mask : List Bool) (i : Nat) (z : List Bool) :
    let c := 1+(p.alpha : ℝ)
    point (slotRelease p ts mask) z ≤ c*point (slotRelease p ts (mask.set i true)) z ∧
    point (slotRelease p ts (mask.set i true)) z ≤ c*point (slotRelease p ts mask) z := by
  induction ts generalizing mask with
  | nil => exact rrVector_set_point p mask i z
  | cons t ts ih =>
    dsimp only
    rw [slotRelease_cons_point, slotRelease_cons_point]
    have h₀ := ih mask
    have h₁ := ih (mask.set t.address true)
    dsimp only at h₀ h₁
    rw [setTrue_comm mask t.address i] at h₁
    have hp := slotProb_bounds p t
    constructor
    · rw [← mix_scale]
      exact mix_mono _ _ _ _ _ hp.1 hp.2 h₀.1 h₁.1
    · rw [← mix_scale]
      exact mix_mono _ _ _ _ _ hp.1 hp.2 h₀.2 h₁.2

noncomputable def slotCost (p : Parameters) (xs ys : List Slot) : ℝ :=
  (p.alpha : ℝ) * ((List.zipWith (fun a b => gap a.weight b.weight) xs ys).sum : ℝ) /
    (p.rateDen : ℝ)

theorem slotCost_cons (p : Parameters) (t u : Slot) (xs ys : List Slot)
    (ht : t.weight ≤ p.rateDen) (hu : u.weight ≤ p.rateDen) :
    slotCost p (t::xs) (u::ys) = (p.alpha : ℝ) * |slotProb p t-slotProb p u| + slotCost p xs ys := by
  unfold slotCost
  rw [slotProb_gap p t u ht hu, List.zipWith, List.sum_cons]
  push_cast
  ring

/-- General hybrid: replace the first activation weight, then replace the
    tail. The two branches of the first coin share the same tail bound. -/
theorem slotRelease_hybrid_point (p : Parameters) (xs ys : List Slot)
    (haddr : xs.map Slot.address = ys.map Slot.address)
    (hx : ∀ t ∈ xs, t.weight ≤ p.rateDen)
    (hy : ∀ t ∈ ys, t.weight ≤ p.rateDen)
    (mask z : List Bool) :
    point (slotRelease p xs mask) z ≤ Real.exp (slotCost p xs ys) *
      point (slotRelease p ys mask) z := by
  induction xs generalizing ys mask with
  | nil =>
    cases ys with
    | nil => simp [slotCost]
    | cons u ys => simp at haddr
  | cons t xs ih =>
    cases ys with
    | nil => simp at haddr
    | cons u ys =>
      simp only [List.map_cons, List.cons.injEq] at haddr
      have hxt := hx t (by simp)
      have hyu := hy u (by simp)
      have hxs : ∀ v ∈ xs, v.weight ≤ p.rateDen := fun v hv => hx v (List.mem_cons_of_mem _ hv)
      have hys : ∀ v ∈ ys, v.weight ≤ p.rateDen := fun v hv => hy v (List.mem_cons_of_mem _ hv)
      have ht := slotProb_bounds p t
      have hu := slotProb_bounds p u
      have ha : 0 ≤ (p.alpha : ℝ) := by exact_mod_cast p.alpha_pos.le
      have hbit := slotRelease_set_point p xs mask t.address z
      dsimp only at hbit
      have hhead := mix_exp_bound (p.alpha : ℝ) (slotProb p t) (slotProb p u)
        (point (slotRelease p xs mask) z)
        (point (slotRelease p xs (mask.set t.address true)) z)
        ha ht.1 ht.2 hu.1 hu.2 (point_nonneg _ _) (point_nonneg _ _) hbit.1 hbit.2
      have h₀ := ih ys haddr.2 hxs hys mask
      have h₁ := ih ys haddr.2 hxs hys (mask.set t.address true)
      let c := Real.exp (slotCost p xs ys)
      have htail : mix (slotProb p u) (point (slotRelease p xs mask) z)
          (point (slotRelease p xs (mask.set t.address true)) z) ≤
          c * mix (slotProb p u) (point (slotRelease p ys mask) z)
            (point (slotRelease p ys (mask.set t.address true)) z) := by
        rw [← mix_scale]
        exact mix_mono _ _ _ _ _ hu.1 hu.2 h₀ h₁
      rw [slotRelease_cons_point, slotRelease_cons_point, ← haddr.1]
      rw [slotCost_cons p t u xs ys hxt hyu, Real.exp_add]
      calc
        _ ≤ _ := hhead
        _ ≤ _ := mul_le_mul_of_nonneg_left htail (Real.exp_nonneg _)
        _ = _ := by dsimp only [c]; ring

theorem slotRelease_hybrid (p : Parameters) (xs ys : List Slot)
    (haddr : xs.map Slot.address = ys.map Slot.address)
    (hx : ∀ t ∈ xs, t.weight ≤ p.rateDen)
    (hy : ∀ t ∈ ys, t.weight ≤ p.rateDen)
    (mask z : List Bool) :
    (slotRelease p xs mask).law z ≤ ENNReal.ofReal (Real.exp (slotCost p xs ys)) *
      (slotRelease p ys mask).law z :=
  point_to_law _ _ _ _ (Real.exp_nonneg _) (slotRelease_hybrid_point p xs ys haddr hx hy mask z)


end OpenDP.ALP
