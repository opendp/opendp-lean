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
      cases b <;> simp <;> omega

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
      ((slotProject p.rateDen p.rateDen_pos xs mask).bind (vectorNoise (flip p))).run c := by
  induction xs generalizing mask c with
  | nil => simp [slotRelease,slotProject,Sampler.run_bind]
  | cons t ts ih =>
    simp only [slotRelease,slotProject,Sampler.run_bind]
    cases hr : (Sampler.bernoulli (min t.weight p.rateDen) p.rateDen p.rateDen_pos
        (min_le_right _ _)).run c with
    | none => rfl
    | some v =>
      rcases v with ⟨b,e⟩
      simp only [Option.bind_eq_bind,Option.bind_some]
      simpa only [Sampler.run_bind,Option.bind_eq_bind] using ih (if b then mask.set t.address true else mask) e

theorem release_slot_law (p : Parameters) (s : Nat) (hs : List (K → Nat))
    (xs : List (K × Int)) :
    (release p s hs xs).law =
      (slotRelease p (slots p s hs xs) (List.replicate s false)).law := by
  unfold Sampler.law
  congr 1
  funext tape
  unfold Sampler.logical
  rw [slotRelease_run,release,Sampler.run_bind,Sampler.run_bind,project_slot_run]

end OpenDP.ALP
