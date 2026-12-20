module

public import OpenDP.Measurements.Threshold
public import OpenDP.Samplers.Uniform

@[expose] public section

open scoped ENNReal

namespace OpenDP.ALP

open Compact (Sampler)

set_option warningAsError true

variable {K : Type}

/-! Approximate Laplace projection, based on OpenDP PR #3252.

    Use `withQueryable` for ordinary construction, `makeQueryableChecked`
    for deterministic seed injection, or `makeWithHashers` for custom hash
    functions. The list projection and unary slots below are proof models;
    the verified measurement executes `projectArray`. Existing low-level
    declarations remain available for proofs and compatibility. -/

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

/-- Exact capped rounding of a nonnegative numerator divided by a public denominator. -/
def roundNumerator (d : Nat) (hd : 0 < d) (m n : Nat) : Sampler Nat :=
  if m ≤ n/d then Sampler.pure m
  else Sampler.map (fun b => n/d + if b then 1 else 0)
    (Sampler.bernoulli (n%d) d hd (Nat.mod_lt _ hd).le)

theorem roundNumerator_normalized (d : Nat) (hd : 0 < d) (m n : Nat) :
    (roundNumerator d hd m n).Normalized := by
  unfold roundNumerator
  split
  · exact Sampler.pure_normalized _
  · exact Sampler.map_normalized _ _ (Sampler.bernoulli_normalized _ _ _ _)

/-- Nonpositive counts are clamped to zero. The public cap bounds the prefix. -/
def roundCount (p : Parameters) (m : Nat) (x : Int) : Sampler Nat :=
  roundNumerator p.rateDen p.rateDen_pos m (x.toNat*p.rateNum)

theorem roundCount_normalized (p : Parameters) (m : Nat) (x : Int) :
    (roundCount p m x).Normalized := roundNumerator_normalized _ _ _ _

/-- Independently flip the projected bits using the exact rational probability. -/
def flip (p : Parameters) (b : Bool) : Sampler Bool :=
  Sampler.map (Bool.xor b) (Sampler.bernoulli p.flipNum p.flipDen
    p.flipDen_pos p.flipNum_le)

theorem flip_normalized (p : Parameters) (b : Bool) : (flip p b).Normalized :=
  Sampler.map_normalized _ _ (Sampler.bernoulli_normalized _ _ _ _)

/-- List model for the capped projection, used in the refinement proof. -/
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

def keySlotsNum (d s : Nat) (hs : List (K → Nat)) (k : K) (n : Nat) : List Slot :=
  List.zipWith Slot.mk (hs.map (fun h => h k % s)) (gridWeights d hs.length n)

def keySlots (p : Parameters) (s : Nat) (hs : List (K → Nat))
    (k : K) (x : Int) : List Slot :=
  keySlotsNum p.rateDen s hs k (x.toNat*p.rateNum)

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

def slotRelease (p : Parameters) (xs : List Slot) (mask : List Bool) : Sampler (List Bool) :=
  (slotProject p.rateDen p.rateDen_pos xs mask).bind (vectorNoise (flip p))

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


/-- A full unary slot consumes no entropy. Peel it from the capped quotient. -/
theorem roundNumerator_succ_run (d : Nat) (hd : 0 < d) (m n : Nat)
    (h : d ≤ n) (c : Compact.Cursor) :
    (roundNumerator d hd (m+1) n).run c =
      ((roundNumerator d hd m (n-d)).run c).map (fun (r,e) => (r+1,e)) := by
  unfold roundNumerator
  simp only [Nat.div_eq_sub_div hd h,Nat.mod_eq_sub_mod h]
  by_cases hq : m ≤ (n-d)/d
  · have hs : m+1 ≤ (n-d)/d+1 := by omega
    simp [hq,hs]
  · have hs : ¬ m+1 ≤ (n-d)/d+1 := by omega
    simp only [ite_eq_right hq,ite_eq_right hs,Sampler.map,Sampler.run_bind]
    cases hr : (Sampler.bernoulli ((n-d)%d) d hd (Nat.mod_lt _ hd).le).run c with
    | none => rfl
    | some v =>
      rcases v with ⟨b,e⟩
      cases b <;> simp

theorem roundNumerator_small (d : Nat) (hd : 0 < d) (m n : Nat) (h : n < d) :
    roundNumerator d hd (m+1) n =
      Sampler.map (fun b => if b then 1 else 0)
        (Sampler.bernoulli n d hd h.le) := by
  unfold roundNumerator
  simp [Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]

theorem keySlotsNum_cons (d s : Nat) (h : K → Nat) (hs : List (K → Nat))
    (k : K) (n : Nat) :
    keySlotsNum d s (h::hs) k n =
      ⟨h k % s,min d n⟩ :: keySlotsNum d s hs k (n-d) := rfl

theorem slotProject_zero_run (d : Nat) (hd : 0 < d) (s : Nat) (hs : List (K → Nat))
    (k : K) (mask : List Bool) (c : Compact.Cursor) :
    (slotProject d hd (keySlotsNum d s hs k 0) mask).run c = some (mask,c) := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    rw [keySlotsNum_cons,slotProject]
    simpa [Sampler.bernoulli,Sampler.run_bind] using ih

/-- The proof representation and the capped quotient/remainder implementation
    agree even on a finite entropy tape, not only in distribution. -/
theorem keySlotsNum_run (d : Nat) (hd : 0 < d) (s : Nat) (hs : List (K → Nat))
    (k : K) (n : Nat) (mask : List Bool) (c : Compact.Cursor) :
    (slotProject d hd (keySlotsNum d s hs k n) mask).run c =
      (Sampler.map (fun r => setPrefix s hs k r mask) (roundNumerator d hd hs.length n)).run c := by
  induction hs generalizing n mask c with
  | nil =>
    simp [keySlotsNum,slotProject,roundNumerator,Sampler.map,Sampler.run_bind,setPrefix]
  | cons h hs ih =>
    rw [keySlotsNum_cons,slotProject]
    by_cases hn : d ≤ n
    · have hd0 : d ≠ 0 := Nat.ne_of_gt hd
      simp only [min_eq_left hn,min_self,Sampler.bernoulli,ite_eq_right hd0,
        Sampler.run_bind,Sampler.run_pure,Option.bind_eq_bind,Option.bind_some,ite_true]
      rw [ih (n-d) (mask.set (h k % s) true) c]
      simp only [Sampler.map,Sampler.run_bind,List.length_cons]
      rw [roundNumerator_succ_run d hd hs.length n hn c]
      cases hr : (roundNumerator d hd hs.length (n-d)).run c with
      | none => rfl
      | some v =>
        rcases v with ⟨r,e⟩
        simp [setPrefix,List.take_succ_cons]
    · have hn' : n < d := Nat.lt_of_not_ge hn
      simp only [min_eq_right hn'.le,min_eq_left hn'.le,Nat.sub_eq_zero_of_le hn'.le,
        Sampler.run_bind,List.length_cons]
      rw [roundNumerator_small d hd hs.length n hn']
      simp only [Sampler.map,Sampler.run_bind]
      cases hr : (Sampler.bernoulli n d hd hn'.le).run c with
      | none => rfl
      | some v =>
        rcases v with ⟨b,e⟩
        cases b <;> simp [slotProject_zero_run,setPrefix]

theorem slotProject_append_run (d : Nat) (hd : 0 < d) (xs ys : List Slot)
    (mask : List Bool) (c : Compact.Cursor) :
    (slotProject d hd (xs++ys) mask).run c =
      ((slotProject d hd xs mask).bind (slotProject d hd ys)).run c := by
  induction xs generalizing mask c with
  | nil => simp [slotProject,Sampler.run_bind]
  | cons t ts ih =>
    simp only [List.cons_append,slotProject,Sampler.run_bind]
    cases hr : (Sampler.bernoulli (min t.weight d) d hd (min_le_right _ _)).run c with
    | none => rfl
    | some v =>
      rcases v with ⟨b,e⟩
      simp only [Option.bind_eq_bind,Option.bind_some]
      simpa only [Sampler.run_bind,Option.bind_eq_bind] using ih (if b then mask.set t.address true else mask) e

theorem project_slot_run (p : Parameters) (s : Nat) (hs : List (K → Nat))
    (xs : List (K × Int)) (mask : List Bool) (c : Compact.Cursor) :
    (project p s hs xs mask).run c =
      (slotProject p.rateDen p.rateDen_pos (slots p s hs xs) mask).run c := by
  induction xs generalizing mask c with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k,x⟩
    simp only [project,slots,List.flatMap_cons,slotProject_append_run,Sampler.run_bind]
    rw [keySlots,keySlotsNum_run]
    simp only [Sampler.map,Sampler.run_bind,roundCount]
    cases hr : (roundNumerator p.rateDen p.rateDen_pos hs.length (x.toNat*p.rateNum)).run c with
    | none => rfl
    | some v =>
      rcases v with ⟨n,e⟩
      exact ih _ _

theorem slotRelease_run (p : Parameters) (xs : List Slot)
    (mask : List Bool) (c : Compact.Cursor) :
    (slotRelease p xs mask).run c =
      ((slotProject p.rateDen p.rateDen_pos xs mask).bind (vectorNoise (flip p))).run c := rfl

theorem release_slot_law (p : Parameters) (s : Nat) (hs : List (K → Nat))
    (xs : List (K × Int)) :
    (release p s hs xs).law =
      (slotRelease p (slots p s hs xs) (List.replicate s false)).law := by
  unfold Sampler.law
  congr 1
  funext tape
  unfold Sampler.logical
  rw [slotRelease_run,release,Sampler.run_bind,Sampler.run_bind,project_slot_run]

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
  have he : (slotRelease p (t::ts) mask).law =
      ((Sampler.bernoulli (min t.weight p.rateDen) p.rateDen p.rateDen_pos
        (min_le_right _ _)).bind fun b =>
          slotRelease p ts (if b then mask.set t.address true else mask)).law := by
    unfold Sampler.law
    congr 1
    funext tape
    unfold Sampler.logical slotRelease
    simp only [slotProject,Sampler.run_bind]
    cases h : (Sampler.bernoulli (min t.weight p.rateDen) p.rateDen p.rateDen_pos
        (min_le_right _ _)).run (Compact.cursor tape) <;> rfl
  have hp : point (slotRelease p (t::ts) mask) z =
      point ((Sampler.bernoulli (min t.weight p.rateDen) p.rateDen p.rateDen_pos
        (min_le_right _ _)).bind fun b =>
          slotRelease p ts (if b then mask.set t.address true else mask)) z := by
    unfold point
    rw [he]
  rw [hp,bernoulli_bind_point]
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
  | nil =>
    have he (m : List Bool) : (slotRelease p [] m).law = (vectorNoise (flip p) m).law := by
      unfold Sampler.law
      congr 1
      funext tape
      unfold Sampler.logical slotRelease
      simp [slotProject,Sampler.run_bind]
    simpa only [point,he] using rrVector_set_point p mask i z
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


/-- Execute OR updates in an array, rather than traversing the full projection
    for each active hash. The list projection remains the proof model. -/
def setPrefixArray (s : Nat) (hs : List (K → Nat)) (k : K) (n : Nat)
    (mask : Array Bool) : Array Bool :=
  (hs.take n).foldl (fun acc h => acc.setIfInBounds (h k % s) true) mask

private theorem foldSet_toList (s : Nat) (hs : List (K → Nat)) (k : K)
    (mask : Array Bool) :
    (hs.foldl (fun acc h => acc.setIfInBounds (h k % s) true) mask).toList =
      hs.foldl (fun acc h => acc.set (h k % s) true) mask.toList := by
  induction hs generalizing mask with
  | nil => rfl
  | cons h hs ih =>
    simp only [List.foldl_cons,ih,Array.toList_setIfInBounds]

theorem setPrefixArray_toList (s : Nat) (hs : List (K → Nat)) (k : K) (n : Nat)
    (mask : Array Bool) :
    (setPrefixArray s hs k n mask).toList = setPrefix s hs k n mask.toList :=
  foldSet_toList s (hs.take n) k mask

/-- Draw the independent rounded counts using the bounded bulk sampler,
    then project them in a pure array fold. No intermediate projection
    arrays are held by suspended sampling continuations. -/
def projectArray (p : Parameters) (s : Nat) (hs : List (K → Nat))
    (xs : List (K × Int)) (mask : Array Bool) : Sampler (List Bool) :=
  let m := hs.length
  let num := p.rateNum
  let den := p.rateDen
  let draw (kv : K × Int) :=
    Sampler.map (fun n => (kv.1,n)) (roundNumerator den p.rateDen_pos m (kv.2.toNat*num))
  Sampler.map (fun rs => (rs.foldl (fun acc (k,n) => setPrefixArray s hs k n acc) mask).toList)
    (vectorNoise draw xs)

theorem projectArray_run (p : Parameters) (s : Nat) (hs : List (K → Nat))
    (xs : List (K × Int)) (mask : Array Bool) (c : Compact.Cursor) :
    (projectArray p s hs xs mask).run c = (project p s hs xs mask.toList).run c := by
  induction xs generalizing mask c with
  | nil =>
    simp [projectArray,vectorNoise,Sampler.traverse_run_nil,Sampler.map,Sampler.run_bind,Sampler.run_pure,project]
  | cons kv rest ih =>
    rcases kv with ⟨k,x⟩
    let draw (kv : K × Int) :=
      Sampler.map (fun n => (kv.1,n)) (roundNumerator p.rateDen p.rateDen_pos hs.length (kv.2.toNat*p.rateNum))
    simp only [projectArray,vectorNoise,Sampler.traverse_run_cons,Sampler.map,Sampler.pair,
      Sampler.run_bind,Sampler.run_pure,project,roundCount]
    cases hr : (roundNumerator p.rateDen p.rateDen_pos hs.length (x.toNat*p.rateNum)).run c with
    | none => rfl
    | some v =>
      rcases v with ⟨n,e⟩
      simp only [Option.bind_eq_bind,Option.bind_some]
      have hh := ih (setPrefixArray s hs k n mask) e
      simp only [projectArray,vectorNoise,Sampler.map,Sampler.run_bind,Sampler.run_pure,
        Option.bind_eq_bind,setPrefixArray_toList] at hh
      cases ht : (Sampler.traverse draw rest).run e with
      | none =>
        simp only [draw,Sampler.map] at ht
        simp only [ht,Option.bind_none] at hh ⊢
        exact hh
      | some v =>
        rcases v with ⟨rs,d⟩
        simp only [draw,Sampler.map] at ht
        simp only [ht,Option.bind_some,List.foldl_cons] at hh ⊢
        exact hh

def releaseFast (p : Parameters) (s : Nat) (hs : List (K → Nat))
    (xs : List (K × Int)) : Sampler (List Bool) :=
  (projectArray p s hs xs (Array.replicate s false)).bind (vectorNoise (flip p))

theorem releaseFast_law (p : Parameters) (s : Nat) (hs : List (K → Nat))
    (xs : List (K × Int)) : (releaseFast p s hs xs).law = (release p s hs xs).law := by
  unfold Sampler.law
  congr 1
  funext tape
  unfold Sampler.logical releaseFast release
  rw [Sampler.run_bind,Sampler.run_bind,projectArray_run,Array.toList_replicate]

/-- Canonical ordering makes padding missing entries with zero a tape-level
    refinement, as in the sparse threshold mechanisms. -/
def releaseMap [LinearOrder K] [IntegerCarrier A] (p : Parameters) (s : Nat)
    (hs : List (K → Nat)) (xs : List (K × A)) : Sampler (List Bool) :=
  release p s hs ((xs.mergeSort (fun a b => decide (a.1 ≤ b.1))).map
    (fun kv => (kv.1,IntegerCarrier.embed kv.2)))

/-- Composing all hashes with a key encoding is equivalent to encoding each
    key once. Preserve the sorted entry sequence, even if encodings collide. -/
private theorem project_encode_run {H : Type} (p : Parameters) (s : Nat)
    (encode : K → H) (hs : List (H → Nat)) (xs : List (K × Int))
    (mask : List Bool) (c : Compact.Cursor) :
    (project p s hs (xs.map (fun kv => (encode kv.1,kv.2))) mask).run c =
      (project p s (hs.map (fun h => h ∘ encode)) xs mask).run c := by
  have hp (k : K) (n : Nat) (m : List Bool) :
      setPrefix s hs (encode k) n m =
        setPrefix s (hs.map (fun h => h ∘ encode)) k n m := by
    unfold setPrefix
    rw [← List.map_take,List.foldl_map]
    rfl
  induction xs generalizing mask c with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k,x⟩
    simp only [List.map_cons,project,Sampler.run_bind,List.length_map]
    cases hr : (roundCount p hs.length x).run c with
    | none => rfl
    | some v =>
      rcases v with ⟨n,e⟩
      change (project p s hs (rest.map (fun kv => (encode kv.1,kv.2)))
        (setPrefix s hs (encode k) n mask)).run e = _
      rw [hp]
      exact ih _ _

/-- Encode keys once, preserving the original key order and all entries. -/
@[no_expose] def releaseMapFastBy {H : Type} [LinearOrder K] [IntegerCarrier A]
    (p : Parameters) (s : Nat) (encode : K → H)
    (hs : List (H → Nat)) (xs : List (K × A)) : Sampler (List Bool) :=
  releaseFast p s hs ((xs.mergeSort (fun a b => decide (a.1 ≤ b.1))).map
    (fun kv => (encode kv.1,IntegerCarrier.embed kv.2)))

private theorem releaseMapFastBy_law {H : Type} [LinearOrder K] [IntegerCarrier A]
    (p : Parameters) (s : Nat) (encode : K → H)
    (hs : List (H → Nat)) (xs : List (K × A)) :
    (releaseMapFastBy p s encode hs xs).law = (releaseMap p s (hs.map (fun h => h ∘ encode)) xs).law := by
  rw [releaseMapFastBy,releaseFast_law,releaseMap]
  unfold Sampler.law
  congr 1
  funext tape
  unfold Sampler.logical release
  rw [Sampler.run_bind,Sampler.run_bind]
  let entries := (xs.mergeSort (fun a b => decide (a.1 ≤ b.1))).map
    (fun kv => (kv.1,IntegerCarrier.embed kv.2))
  have he := project_encode_run p s encode hs entries (List.replicate s false) (Compact.cursor tape)
  simp only [entries,List.map_map,Function.comp_def] at he
  rw [he]
  rfl

def releaseMapFast [LinearOrder K] [IntegerCarrier A] (p : Parameters) (s : Nat)
    (hs : List (K → Nat)) (xs : List (K × A)) : Sampler (List Bool) :=
  releaseMapFastBy p s id hs xs

theorem releaseMapFast_law [LinearOrder K] [IntegerCarrier A] (p : Parameters) (s : Nat)
    (hs : List (K → Nat)) (xs : List (K × A)) :
    (releaseMapFast p s hs xs).law = (releaseMap p s hs xs).law := by
  simpa [releaseMapFast,Function.comp_def] using releaseMapFastBy_law p s id hs xs

theorem releaseMap_normalized [LinearOrder K] [IntegerCarrier A] (p : Parameters)
    (s : Nat) (hs : List (K → Nat)) (xs : List (K × A)) :
    (releaseMap p s hs xs).Normalized := release_normalized _ _ _ _

theorem roundCount_zero_run (p : Parameters) (m : Nat) (c : Compact.Cursor) :
    (roundCount p m 0).run c = some (0,c) := by
  cases m <;> simp [roundCount,roundNumerator,Sampler.bernoulli,Sampler.map,Sampler.run_bind]

theorem project_filter_run (p : Parameters) (s : Nat) (hs : List (K → Nat))
    (xs : List (K × Int)) (keep : K × Int → Bool)
    (h : ∀ kv ∈ xs, keep kv = false → kv.2 = 0)
    (mask : List Bool) (c : Compact.Cursor) :
    (project p s hs xs mask).run c =
      (project p s hs (xs.filter keep) mask).run c := by
  induction xs generalizing mask c with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k,x⟩
    have ht := fun kv hk => h kv (List.mem_cons_of_mem _ hk)
    cases hk : keep (k,x) with
    | true =>
      simp only [List.filter_cons,hk,ite_true,project,Sampler.run_bind]
      cases hr : (roundCount p hs.length x).run c with
      | none => rfl
      | some v =>
        rcases v with ⟨n,e⟩
        exact ih ht _ _
    | false =>
      have hx := h (k,x) (by simp) hk
      change x = 0 at hx
      subst x
      simp only [List.filter_cons,hk,Bool.false_eq_true,ite_false,project,Sampler.run_bind,
        roundCount_zero_run]
      change (project p s hs rest (setPrefix s hs k 0 mask)).run c = _
      simpa [setPrefix] using ih ht mask c

theorem releaseMap_aligned [LinearOrder K] [IntegerCarrier A] (p : Parameters)
    (s : Nat) (hs : List (K → Nat)) (keys : Finset K) (xs : List (K × A))
    (hu : xs.Pairwise (fun a b => a.1 ≠ b.1))
    (hk : ∀ k ∈ xs.map Prod.fst, k ∈ keys) :
    (releaseMap p s hs xs).law =
      (release p s hs (alignedEntries keys IntegerCarrier.embed 0 xs)).law := by
  have hf := alignedEntries_filter keys IntegerCarrier.embed (0 : Int) xs hu hk
  have hz : ∀ kv ∈ alignedEntries keys IntegerCarrier.embed (0 : Int) xs,
      decide (kv.1 ∈ xs.map Prod.fst) = false → kv.2 = 0 := by
    intro kv hkv h
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hkv
    have hn : mapLookup xs k = none := mapLookup_none xs k (by simpa using h)
    simp [hn]
  unfold Sampler.law
  congr 1
  funext tape
  unfold Sampler.logical releaseMap release
  rw [Sampler.run_bind,Sampler.run_bind]
  rw [project_filter_run p s hs _ _ hz, hf]

theorem keySlotsNum_length (d s : Nat) (hs : List (K → Nat)) (k : K) (n : Nat) :
    (keySlotsNum d s hs k n).length = hs.length := by
  induction hs generalizing n with
  | nil => rfl
  | cons h hs ih => simp [keySlotsNum_cons,ih]

theorem keySlotsNum_addresses (d s : Nat) (hs : List (K → Nat)) (k : K) (n : Nat) :
    (keySlotsNum d s hs k n).map Slot.address = hs.map (fun h => h k % s) := by
  induction hs generalizing n with
  | nil => rfl
  | cons h hs ih => simp [keySlotsNum_cons,ih]

theorem keySlotsNum_weights (d s : Nat) (hs : List (K → Nat)) (k : K) (n : Nat) :
    ∀ t ∈ keySlotsNum d s hs k n, t.weight ≤ d := by
  induction hs generalizing n with
  | nil => simp [keySlotsNum]
  | cons h hs ih =>
    intro t ht
    rw [keySlotsNum_cons,List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact min_le_left _ _
    · exact ih _ _ ht

theorem keySlotsNum_gap (d s : Nat) (hs : List (K → Nat)) (k : K) (n n' : Nat) :
    (List.zipWith (fun a b => gap a.weight b.weight)
      (keySlotsNum d s hs k n) (keySlotsNum d s hs k n')).sum =
      (List.zipWith gap (gridWeights d hs.length n) (gridWeights d hs.length n')).sum := by
  induction hs generalizing n n' with
  | nil => rfl
  | cons h hs ih =>
    simp only [keySlotsNum_cons,List.length_cons,gridWeights,List.zipWith,List.sum_cons]
    rw [ih]

theorem slots_addresses (p : Parameters) (s : Nat) (hs : List (K → Nat))
    (keys : List K) (x y : K → Int) :
    (slots p s hs (keys.map (fun k => (k,x k)))).map Slot.address =
      (slots p s hs (keys.map (fun k => (k,y k)))).map Slot.address := by
  induction keys with
  | nil => rfl
  | cons k keys ih =>
    simp only [List.map_cons,slots,List.flatMap_cons,List.map_append,keySlots,keySlotsNum_addresses]
    exact congrArg (fun rest => (hs.map (fun h => h k % s)) ++ rest) ih

theorem slots_weights (p : Parameters) (s : Nat) (hs : List (K → Nat))
    (xs : List (K × Int)) : ∀ t ∈ slots p s hs xs, t.weight ≤ p.rateDen := by
  intro t ht
  obtain ⟨kv,_,ht⟩ := List.mem_flatMap.mp ht
  exact keySlotsNum_weights p.rateDen s hs kv.1 (kv.2.toNat*p.rateNum) t ht

theorem slots_gap (p : Parameters) (s : Nat) (hs : List (K → Nat))
    (keys : List K) (x y : K → Int) :
    (List.zipWith (fun a b => gap a.weight b.weight)
      (slots p s hs (keys.map (fun k => (k,x k))))
      (slots p s hs (keys.map (fun k => (k,y k))))).sum ≤
      (keys.map (fun k => (x k-y k).natAbs)).sum * p.rateNum := by
  induction keys with
  | nil => simp [slots]
  | cons k keys ih =>
    simp only [List.map_cons,slots,List.flatMap_cons,keySlots,List.sum_cons,Nat.add_mul]
    rw [List.zipWith_append (by simp [keySlotsNum_length]),List.sum_append,keySlotsNum_gap]
    exact Nat.add_le_add
      ((gridWeights_gap _ _ _ _).trans (scaledCount_gap _ _ _)) ih

theorem rate_identity (p : Parameters) :
    (p.alpha : ℝ) * (p.rateNum : ℝ) / (p.rateDen : ℝ) = (p.scale : ℝ) := by
  have hr : 0 ≤ p.rate := div_nonneg p.scale_pos.le p.alpha_pos.le
  have hn : 0 ≤ p.rate.num := Rat.num_nonneg.mpr hr
  have hc : (p.rate : ℝ) = (p.rateNum : ℝ)/(p.rateDen : ℝ) := by
    rw [Rat.cast_def]
    unfold Parameters.rateNum Parameters.rateDen
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hn).symm
  have ha : (p.alpha : ℝ) ≠ 0 := by exact_mod_cast p.alpha_pos.ne'
  calc
    _ = (p.alpha : ℝ)*(p.rate : ℝ) := by rw [hc]; ring
    _ = _ := by simp only [Parameters.rate,Rat.cast_div]; field_simp

theorem slotCost_bound (p : Parameters) (s : Nat) (hs : List (K → Nat))
    (keys : List K) (x y : K → Int) :
    slotCost p (slots p s hs (keys.map (fun k => (k,x k))))
      (slots p s hs (keys.map (fun k => (k,y k)))) ≤
      (p.scale : ℝ) * ((keys.map (fun k => (x k-y k).natAbs)).sum : ℝ) := by
  have hd : 0 < (p.rateDen : ℝ) := by exact_mod_cast p.rateDen_pos
  have ha : 0 ≤ (p.alpha : ℝ) := by exact_mod_cast p.alpha_pos.le
  have hg := slots_gap p s hs keys x y
  unfold slotCost
  calc
    _ ≤ (p.alpha : ℝ) * ((keys.map (fun k => (x k-y k).natAbs)).sum : ℝ) *
        (p.rateNum : ℝ) / (p.rateDen : ℝ) := by
      apply div_le_div_of_nonneg_right _ hd.le
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hg) ha
    _ = _ := by rw [← rate_identity p]; ring

/-- The fixed-family ALP projection has the exact claimed L1 privacy cost,
    irrespective of the collision pattern. -/
theorem releaseMap_point [LinearOrder K] [IntegerCarrier A] (p : Parameters)
    (s : Nat) (hs : List (K → Nat)) (xs ys : List (K × A))
    (hx : xs.Pairwise (fun a b => a.1 ≠ b.1))
    (hy : ys.Pairwise (fun a b => a.1 ≠ b.1)) (z : List Bool) :
    (releaseMap p s hs xs).law z ≤ ENNReal.ofReal (Real.exp ((p.scale : ℝ) *
      (((mapKeys xs ys).sort.map (fun k =>
        (integerMapValue xs k-integerMapValue ys k).natAbs)).sum : ℝ))) *
      (releaseMap p s hs ys).law z := by
  let S := mapKeys xs ys
  let keys := S.sort
  let x := integerMapValue xs
  let y := integerMapValue ys
  let a := slots p s hs (keys.map (fun k => (k,x k)))
  let b := slots p s hs (keys.map (fun k => (k,y k)))
  have hkx : ∀ k ∈ xs.map Prod.fst, k ∈ S := by
    intro k hk
    simp [S,mapKeys,hk]
  have hky : ∀ k ∈ ys.map Prod.fst, k ∈ S := by
    intro k hk
    simp [S,mapKeys,hk]
  rw [releaseMap_aligned p s hs S xs hx hkx,releaseMap_aligned p s hs S ys hy hky,
    release_slot_law,release_slot_law]
  change (slotRelease p a (List.replicate s false)).law z ≤ _ *
    (slotRelease p b (List.replicate s false)).law z
  apply (slotRelease_hybrid p a b (slots_addresses p s hs keys x y)
    (slots_weights _ _ _ _) (slots_weights _ _ _ _) _ _).trans
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  exact Real.exp_le_exp.mpr (slotCost_bound p s hs keys x y)

/-- A finite L1 radius bounds the integer map difference independently of Linf. -/
theorem integerMapL1 [LinearOrder K] [IntegerCarrier A] [ExactRatCast Q]
    (xs ys : List (K × A)) (d : Nat × Q × Q) (l1 : Rat)
    (h1 : ExactRatCast.toRat? d.2.1 = some l1)
    (h : integerMapClose 1 xs ys d) :
    0 ≤ l1 ∧ (((mapKeys xs ys).sort.map (fun k =>
      (integerMapValue xs k-integerMapValue ys k).natAbs)).sum : Rat) ≤ l1 := by
  simpa only [pow_one] using integerMapClose_alignedNorm 1 xs ys d l1 h1 h

/-- Construct with a public key encoding. The encoding need not be injective. -/
@[no_expose] def makeWithHashersBy {H : Type} [Domain D] [LinearOrder (Domain.Carrier D)]
    [LE A] [IntegerCarrier A] [ExactRatCast Q]
    (domain : MapDomain D (IntDomain A)) (metric : L01InfDistance (AbsoluteDistance Q))
    (p : Parameters) (s : Nat) (encode : Domain.Carrier D → H)
    (hashes : List (H → Nat)) (_hs : 0 < s) :
    Measurement (MapDomain D (IntDomain A))
      (L01InfDistance (AbsoluteDistance Q)) (List Bool) Id Compact.Sampler where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := show 0 < (1 : Nat) from by decide
  eval xs := releaseMapFastBy p s encode hashes xs
  map d := match ExactRatCast.toRat? d.2.1 with
    | some l1 => PrivacyGuarantee.pureDP (Numerics.roundUp (p.scale * max 0 l1))
    | none => .symmetric {}
  checked := fun _ _ => {
    normalized xs _ := by
      unfold Sampler.Normalized
      rw [releaseMapFastBy_law]
      exact releaseMap_normalized _ _ _ _
    private' xs ys d hx hy h := by
      simp only [releaseMapFastBy_law]
      let hs := hashes.map (fun h => h ∘ encode)
      have hclose : integerMapClose 1 xs ys d := by
        have hc : (letI : DecidableEq (Domain.Carrier D) := Classical.decEq _;
            integerMapClose 1 xs ys d) := h
        have he : Classical.decEq (Domain.Carrier D) = (inferInstance : DecidableEq (Domain.Carrier D)) :=
          Subsingleton.elim _ _
        rwa [he] at hc
      split
      next l1 h1 =>
        have hb := integerMapL1 xs ys d l1 h1 hclose
        rw [max_eq_right hb.1]
        have bound (u v : List (Domain.Carrier D × A))
            (hu : u.Pairwise (fun a b => a.1 ≠ b.1))
            (hv : v.Pairwise (fun a b => a.1 ≠ b.1))
            (hc : (((mapKeys u v).sort.map (fun k =>
              (integerMapValue u k-integerMapValue v k).natAbs)).sum : Rat) ≤ l1) :
            MaxDivergence.Holds (Numerics.roundUp (p.scale*l1))
              (releaseMap p s hs u).law (releaseMap p s hs v).law := by
          apply MaxDivergence.of_exp_bound
          · exact mul_nonneg p.scale_pos.le hb.1
          · intro event
            apply Law.mass_le_mul
            intro z
            apply (releaseMap_point p s hs u v hu hv z).trans
            apply mul_le_mul' _ le_rfl
            apply ENNReal.ofReal_le_ofReal
            apply Real.exp_le_exp.mpr
            have hc' : (((mapKeys u v).sort.map (fun k =>
              (integerMapValue u k-integerMapValue v k).natAbs)).sum : ℝ) ≤ (l1 : ℝ) := by
              exact_mod_cast hc
            rw [Rat.cast_mul]
            exact mul_le_mul_of_nonneg_left hc' (by exact_mod_cast p.scale_pos.le)
        have hkeys : mapKeys ys xs = mapKeys xs ys := by simp [mapKeys,Finset.union_comm]
        have hdist (k : Domain.Carrier D) : (integerMapValue ys k-integerMapValue xs k).natAbs =
            (integerMapValue xs k-integerMapValue ys k).natAbs := by omega
        exact PrivacyGuarantee.pureDP_sound _ _ _ (bound xs ys hx.1 hy.1 hb.2)
          (bound ys xs hy.1 hx.1 (by simpa only [hkeys,hdist] using hb.2))
      next _ =>
        constructor <;> repeat' first | constructor | intro b hb; contradiction
  }

def makeWithHashers [Domain D] [LinearOrder (Domain.Carrier D)]
    [LE A] [IntegerCarrier A] [ExactRatCast Q]
    (domain : MapDomain D (IntDomain A)) (metric : L01InfDistance (AbsoluteDistance Q))
    (p : Parameters) (s : Nat) (hs : List (Domain.Carrier D → Nat)) (hs_pos : 0 < s) :
    Measurement (MapDomain D (IntDomain A))
      (L01InfDistance (AbsoluteDistance Q)) (List Bool) Id Compact.Sampler :=
  makeWithHashersBy domain metric p s id hs hs_pos

/-! Public sizing and hash generation. Nat sizing deliberately does not
    silently emulate usize overflow. A native constructor must check limits. -/

def ceilDiv (n d : Nat) : Nat := (n+d-1)/d

def nextPow2 (n : Nat) : Nat := if n ≤ 1 then 1 else 2^(Nat.log2 (n-1)+1)

def sizes (p : Parameters) (valueLimit totalLimit sizeFactor : Nat) : Nat × Nat :=
  (ceilDiv (valueLimit*p.rateNum) p.rateDen,
   nextPow2 (ceilDiv (sizeFactor*totalLimit*p.rateNum) p.rateDen))

structure HashSeed where
  a : Nat
  b : Nat
  deriving Repr, DecidableEq

def sampleSeed : Sampler HashSeed :=
  (Sampler.uniformBelow (2^63) (by decide)).bind fun a =>
    Sampler.map (fun b => ⟨2*a.val+1,b.val⟩)
      (Sampler.uniformBelow (2^64) (by decide))

/-- Each odd 64-bit multiplier and each 64-bit offset occur jointly
    with probability 1/2^127. The coordinates are independent. -/
theorem sampleSeed_law (a : Fin (2^63)) (b : Fin (2^64)) :
    sampleSeed.law ⟨2*a.val+1,b.val⟩ =
      ((2^63 : ℕ) : ℝ≥0∞)⁻¹ * ((2^64 : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  unfold sampleSeed
  rw [Sampler.law_bind,tsum_eq_single a]
  · rw [Sampler.uniformBelow_law]
    unfold Sampler.map
    rw [Sampler.law_bind,tsum_eq_single b]
    · simp [Sampler.uniformBelow_law,Sampler.law_pure]
    · intro b' hb
      have hn : (⟨2*a.val+1,b.val⟩ : HashSeed) ≠ ⟨2*a.val+1,b'.val⟩ := by
        intro he
        apply hb
        apply Fin.ext
        exact (congrArg HashSeed.b he).symm
      simp [Sampler.law_pure,hn]
  · intro a' ha
    unfold Sampler.map
    rw [Sampler.law_bind]
    have hn (b' : Fin (2^64)) :
        (⟨2*a.val+1,b.val⟩ : HashSeed) ≠ ⟨2*a'.val+1,b'.val⟩ := by
      intro he
      apply ha
      apply Fin.ext
      have h := congrArg HashSeed.a he
      change 2*a.val+1 = 2*a'.val+1 at h
      omega
    simp [Sampler.law_pure,hn]

theorem sampleSeed_normalized : sampleSeed.Normalized :=
  Sampler.normalized_bind _ _ (Sampler.uniformBelow_normalized _ _)
    (fun _ => Sampler.map_normalized _ _ (Sampler.uniformBelow_normalized _ _))

/-- Multiply-shift on prehashed 64-bit keys. l=0 returns zero, as in PR. -/
def hash (l : Nat) (seed : HashSeed) : UInt64 → Nat :=
  if l = 0 then fun _ => 0 else
    let a := UInt64.ofNat seed.a
    let b := UInt64.ofNat seed.b
    let shift := UInt64.ofNat (64-l)
    fun x => ((a*x+b) >>> shift).toNat

/-- Machine-word arithmetic implements the mathematical multiply-shift hash. -/
theorem hash_eq (l : Nat) (seed : HashSeed) (x : UInt64) :
    hash l seed x = if l = 0 then 0 else ((seed.a*x.toNat+seed.b) % 2^64) / 2^(64-l) := by
  unfold hash
  split
  · simp_all
  · rename_i hl
    simp only [UInt64.toNat_shiftRight,UInt64.toNat_add,UInt64.toNat_mul,
      UInt64.toNat_ofNat',Nat.shiftRight_eq_div_pow]
    have hs : 64-l < 64 := by omega
    have hs' : 64-l < 2^64 := by omega
    have hx : x.toNat % 2^64 = x.toNat := Nat.mod_eq_of_lt x.toNat_lt
    rw [Nat.mod_eq_of_lt hs',Nat.mod_eq_of_lt hs,
      Nat.add_mod (seed.a*x.toNat) seed.b,Nat.mul_mod seed.a x.toNat,hx]

def sampleSeeds (m : Nat) : Sampler (List HashSeed) :=
  vectorNoise (fun _ : Unit => sampleSeed) (List.replicate m ())

theorem sampleSeeds_normalized (m : Nat) : (sampleSeeds m).Normalized :=
  vectorNoise_normalized _ (fun _ => sampleSeed_normalized) _

structure State where
  seeds : List HashSeed
  bits : Array Bool
  deriving Repr, DecidableEq

/-- All prefix heights, including the empty prefix. This directly implements
    the prefix-sum decoder in the Rust mechanism. -/
def prefixHeights (bits : List Bool) : List Int :=
  bits.scanl (fun h b => h + if b then 1 else -1) 0

theorem prefixHeights_getElem? (bits : List Bool) (i : Nat) :
    (prefixHeights bits)[i]? = if i ≤ bits.length then
      some ((bits.take i).foldl (fun h b => h + if b then 1 else -1) (0 : Int))
    else none := by
  exact List.getElem?_scanl

/-- The positions with maximal prefix height; ties are all retained. -/
def maximizingPrefixes (bits : List Bool) : List Nat :=
  let heights := prefixHeights bits
  let high := heights.max?.getD 0
  (heights.zipIdx.filter (fun v => v.1 == high)).map Prod.snd

def estimateUnary (bits : List Bool) : Rat :=
  let peaks := maximizingPrefixes bits
  (peaks.sum : Rat) / (peaks.length : Rat)

def estimate (p : Parameters) (l : Nat) (prehash : K → UInt64)
    (state : State) (key : K) : Rat :=
  let x := prehash key
  let bits := state.seeds.map fun seed =>
    state.bits[hash l seed x % state.bits.size]?.getD false
  estimateUnary bits * p.alpha / p.scale

/-! Constructor-level public randomness, as in the Rust PR. The hash family
    is drawn once when constructing the measurement, not on every release.
    The conditional pointwise bound for every family suffices for privacy. -/

structure Config where
  params : Parameters
  m : Nat
  s : Nat
  l : Nat
  s_pos : 0 < s

def config [Domain D] [LE A] [IntegerCarrier A]
    (domain : MapDomain D (IntDomain A)) (scale : Float) (totalLimit : A)
    (valueLimit : Option A) (sizeFactor alpha : Option UInt32) : Option Config := do
  let value ← valueLimit.orElse (fun _ => domain.valueDomain.bounds.upper)
  let v := IntegerCarrier.embed value
  let t := IntegerCarrier.embed totalLimit
  if v < 0 ∨ t < 0 then none else do
    let scale ← decodeFloat scale
    let p ← Parameters.ofRat ((alpha.getD 4).toNat : Rat) scale
    let (m,s) := sizes p v.toNat t.toNat (sizeFactor.getD 50).toNat
    -- Target a 64-bit usize interface. Allocation/resource limits are separate.
    if h : 0 < s ∧ s ≤ 2^63 ∧ m < 2^64 then
      some ⟨p,m,s,Nat.log2 s,h.1⟩
    else none

/-- Construct using a caller-supplied public hash family. The supplied seeds
    determine the actual hash count, regardless of c.m. For the configured
    count, use sampleHashFamily. Reuse with fresh projection randomness. -/
def makeStateWithSeeds [Domain D] [LinearOrder (Domain.Carrier D)]
    [LE A] [IntegerCarrier A] [ExactRatCast Q]
    (domain : MapDomain D (IntDomain A)) (metric : L01InfDistance (AbsoluteDistance Q))
    (c : Config) (prehash : Domain.Carrier D → UInt64) (seeds : List HashSeed) :
    Measurement (MapDomain D (IntDomain A))
      (L01InfDistance (AbsoluteDistance Q)) State Id Compact.Sampler :=
  (makeWithHashersBy domain metric c.params c.s prehash
    (seeds.map (hash c.l)) c.s_pos).postprocess (fun bits => State.mk seeds bits.toArray)

/-- Draw the public hash family before supplying private input. The verified
measurement itself is constructed purely from the resulting seeds. -/
def sampleHashFamily (c : Config) (entropy : IO.FS.Handle) (cursor : Compact.Cursor) :
    IO (List HashSeed × Compact.Cursor) :=
  (sampleSeeds c.m).runBuffered entropy cursor

/-- Low-level construction with an arbitrary public seed list. For validated
    configurations and seeds, use `makeQueryableChecked`. -/
def makeQueryableWithSeeds [Domain D] [LinearOrder (Domain.Carrier D)]
    [LE A] [IntegerCarrier A] [ExactRatCast Q]
    (domain : MapDomain D (IntDomain A)) (metric : L01InfDistance (AbsoluteDistance Q))
    (c : Config) (prehash : Domain.Carrier D → UInt64) (seeds : List HashSeed) :
    Measurement (MapDomain D (IntDomain A))
      (L01InfDistance (AbsoluteDistance Q)) (Domain.Carrier D → Rat) Id Compact.Sampler :=
  (makeStateWithSeeds domain metric c prehash seeds).postprocess
    (fun state key => estimate c.params c.l prehash state key)

/-- A well-formed sizing configuration, including the machine-word limit. -/
def Config.valid (c : Config) : Bool :=
  if c.l < 64 then decide (c.s = 2^c.l ∧ c.m < 2^64) else false

/-- The support of the ordinary random hash-seed sampler. -/
def HashSeed.valid (seed : HashSeed) : Bool :=
  decide (seed.a < 2^64 ∧ seed.a % 2 = 1 ∧ seed.b < 2^64)

/-- Deterministic construction for callers that supply their own seeds.
    Validating the support does not assert that these seeds were randomly drawn. -/
@[no_expose] def makeQueryableChecked [Domain D] [LinearOrder (Domain.Carrier D)]
    [LE A] [IntegerCarrier A] [ExactRatCast Q]
    (domain : MapDomain D (IntDomain A)) (metric : L01InfDistance (AbsoluteDistance Q))
    (c : Config) (prehash : Domain.Carrier D → UInt64) (seeds : List HashSeed) :
    Option (Measurement (MapDomain D (IntDomain A))
      (L01InfDistance (AbsoluteDistance Q)) (Domain.Carrier D → Rat) Id Compact.Sampler) :=
  if c.valid && seeds.length == c.m && seeds.all HashSeed.valid then
    some (makeQueryableWithSeeds domain metric c prehash seeds)
  else none

/-- Ordinary ALP construction: validate sizing, sample the public family
    once, and pass the verified measurement and remaining entropy cursor to
    the caller. The continuation is used because Measurement is
    universe-polymorphic above IO's result universe. No private input is
    needed during construction. -/
@[no_expose] def withQueryable [Domain D] [LinearOrder (Domain.Carrier D)]
    [LE A] [IntegerCarrier A] [ExactRatCast Q] {R : Type}
    (domain : MapDomain D (IntDomain A)) (metric : L01InfDistance (AbsoluteDistance Q))
    (scale : Float) (totalLimit : A) (valueLimit : Option A)
    (sizeFactor alpha : Option UInt32) (prehash : Domain.Carrier D → UInt64)
    (entropy : IO.FS.Handle) (cursor : Compact.Cursor)
    (use : Measurement (MapDomain D (IntDomain A))
      (L01InfDistance (AbsoluteDistance Q)) (Domain.Carrier D → Rat) Id Compact.Sampler → Compact.Cursor → IO R) :
    IO R := do
  let some c := config domain scale totalLimit valueLimit sizeFactor alpha
    | throw (IO.userError "invalid ALP parameters or sizing")
  let (seeds,next) ← sampleHashFamily c entropy cursor
  use (makeQueryableWithSeeds domain metric c prehash seeds) next

end OpenDP.ALP
