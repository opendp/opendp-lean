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

/-- Optimized unary encoding fixes the true-coordinate probability at
    one half. Quantize the false-positive probability toward one half. -/
def oueThreshold (prob : Float) : Option Nat := do
  let q ← Model.toRat? (Numerics.ofFloat prob)
  if q ≤ 0 ∨ 1/2 < q then none else
    let scaled := q * (bernoulliGrid : Rat)
    let num := (scaled.num.toNat + scaled.den - 1) / scaled.den
    if 0 < num ∧ 2*num ≤ bernoulliGrid then some num else none

/-- All indices, including unrecognized inputs, use the same public
    number of fixed-width Bernoulli draws. An unknown input encodes to
    all zeroes. -/
def oueCoin (num : Nat) (x i : Nat) : Sampler Bool :=
  Sampler.bernoulli64 (if x = i then bernoulliGrid / 2 else num)

def oueSample (k num x : Nat) : Sampler (List Bool) :=
  vectorNoise (oueCoin num x) (List.range k)

theorem oueSample_normalized (k num x : Nat) : (oueSample k num x).Normalized :=
  vectorNoise_normalized _ (fun _ => Sampler.bernoulli64_normalized _) _

/-- The fair and biased coins are represented as real probabilities,
    exactly matching their grid laws. -/
theorem oueCoin_mass (num : Nat) (hh : 2*num ≤ bernoulliGrid) (x i : Nat) (b : Bool) :
    (oueCoin num x i).law b = ENNReal.ofReal
      (if x = i then 1/2 else if b then (num : ℝ)/bernoulliGrid
        else ((bernoulliGrid-num : Nat) : ℝ)/bernoulliGrid) := by
  have hg : 0 < bernoulliGrid := by decide
  have hhalf : bernoulliGrid-bernoulliGrid/2 = bernoulliGrid/2 := by decide
  have hdouble : bernoulliGrid/2 + bernoulliGrid/2 = bernoulliGrid := by decide
  have hreal : ((bernoulliGrid/2 : Nat) : ℝ)/(bernoulliGrid : ℝ) = 1/2 := by
    have h : ((bernoulliGrid/2 : Nat) : ℝ) + ((bernoulliGrid/2 : Nat) : ℝ) =
        (bernoulliGrid : ℝ) := by exact_mod_cast hdouble
    apply (div_eq_iff (by exact_mod_cast (Nat.ne_of_gt hg))).2
    linarith
  have hcast (n : Nat) : ENNReal.ofReal ((n : ℝ)/(bernoulliGrid : ℝ)) =
      (n : ℝ≥0∞)/(bernoulliGrid : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hg)]
    simp
  unfold oueCoin
  by_cases hx : x = i
  · simp only [hx,ite_true]
    cases b
    · rw [Sampler.bernoulli64_false _ (by omega),hhalf,← hcast,hreal]
    · rw [Sampler.bernoulli64_true _ (by omega),← hcast,hreal]
  · simp only [hx,ite_false]
    cases b
    · rw [Sampler.bernoulli64_false _ (by omega),← hcast]
      rfl
    · rw [Sampler.bernoulli64_true _ (by omega),← hcast]
      rfl

/-- The directed bounds are asymmetric. Fair-to-biased has maximum
    likelihood ratio 1/(2q); biased-to-fair has ratio 2(1-q). -/
theorem oueCoin_bound (num : Nat) (hp : 0 < num) (hh : 2*num ≤ bernoulliGrid)
    (x y i : Nat) (b : Bool) :
    (oueCoin num x i).law b ≤
      ENNReal.ofReal (Real.exp
        ((if x = i then Real.log (1/(2*((num : ℝ)/bernoulliGrid))) else 0) +
          (if y = i then Real.log (2*(1-(num : ℝ)/bernoulliGrid)) else 0))) *
        (oueCoin num y i).law b := by
  let q : ℝ := (num : ℝ)/bernoulliGrid
  have hg : (0 : ℝ) < bernoulliGrid := by exact_mod_cast (show 0 < bernoulliGrid by decide)
  have hq : 0 < q := div_pos (by exact_mod_cast hp) hg
  have hq2 : q ≤ 1/2 := by
    apply (div_le_iff₀ hg).2
    have hh' : 2*(num : ℝ) ≤ (bernoulliGrid : ℝ) := by exact_mod_cast hh
    calc
      (num : ℝ) = (2*(num : ℝ))/2 := by ring
      _ ≤ (bernoulliGrid : ℝ)/2 := div_le_div_of_nonneg_right hh' (by norm_num)
      _ = _ := by ring
  have ht : ((bernoulliGrid-num : Nat) : ℝ)/(bernoulliGrid : ℝ) = 1-q := by
    rw [Nat.cast_sub (by omega : num ≤ bernoulliGrid),sub_div,div_self hg.ne']
  let r := 1/(2*q)
  let s := 2*(1-q)
  have hr : 1 ≤ r := by
    apply (le_div_iff₀ (by positivity : 0 < 2*q)).2
    linarith
  have hs : 1 ≤ s := by dsimp [s]; linarith
  have hrp : 0 < r := by linarith
  have hsp : 0 < s := by linarith
  have hrq : r*q = 1/2 := by dsimp [r]; field_simp
  have hsHalf : s*(1/2) = 1-q := by dsimp [s]; ring
  rw [oueCoin_mass num hh,oueCoin_mass num hh,ht]
  change ENNReal.ofReal (if x = i then 1/2 else if b then q else 1-q) ≤
    ENNReal.ofReal (Real.exp ((if x = i then Real.log r else 0) +
      (if y = i then Real.log s else 0))) *
      ENNReal.ofReal (if y = i then 1/2 else if b then q else 1-q)
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_add]
  by_cases hx : x = i <;> by_cases hy : y = i <;>
    cases b <;> simp [hx,hy,Real.exp_log hrp,Real.exp_log hsp]
  all_goals linarith [hrq,hsHalf]

/-- The two directed coordinate likelihood ratios multiply to the
    optimized unary encoding privacy ratio. -/
def oueRatio (num : Nat) : Rat :=
  ((bernoulliGrid-num : Nat) : Rat) / num

theorem oueRatio_ge_one (num : Nat) (hp : 0 < num) (hh : 2*num ≤ bernoulliGrid) :
    1 ≤ oueRatio num := by
  unfold oueRatio
  apply (le_div_iff₀ (by exact_mod_cast hp)).2
  simpa using (show (num : Rat) ≤ ((bernoulliGrid-num : Nat) : Rat) by
    exact_mod_cast (show num ≤ bernoulliGrid-num by omega))

/-- Each public index occurs at most once in the traversal. Hence
    each directed exceptional-coordinate cost is paid at most once. -/
private theorem oueCost_sum (xs : List Nat) (hn : xs.Nodup)
    (x y : Nat) (r s : ℝ) :
    (List.zipWith (fun i _ => (if x = i then r else 0) +
      (if y = i then s else 0)) xs xs).sum =
      (if x ∈ xs then r else 0) + (if y ∈ xs then s else 0) := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have ha := (List.nodup_cons.mp hn).1
    rw [List.zipWith,List.sum_cons,ih (List.nodup_cons.mp hn).2]
    by_cases hx : x = a <;> by_cases hy : y = a <;>
      simp [hx,hy,ha,List.mem_cons]; ring

private theorem oueZip_diag (xs : List Nat) (u v : Nat) (h : (u,v) ∈ xs.zip xs) : u = v := by
  induction xs with
  | nil => simp at h
  | cons i is ih =>
    simp only [List.zip_cons_cons,List.mem_cons,Prod.mk.injEq] at h
    rcases h with ⟨hu,hv⟩ | h
    · exact hu.trans hv.symm
    · exact ih h

theorem oueSample_bound (k num : Nat) (hp : 0 < num) (hh : 2*num ≤ bernoulliGrid)
    (x y : Nat) (event : List Bool → Bool) :
    Law.mass (oueSample k num x).law event ≤
      ENNReal.ofReal (oueRatio num : ℝ) * Law.mass (oueSample k num y).law event := by
  let q : ℝ := (num : ℝ)/bernoulliGrid
  let r := 1/(2*q)
  let s := 2*(1-q)
  have hg : (0 : ℝ) < bernoulliGrid := by exact_mod_cast (show 0 < bernoulliGrid by decide)
  have hq : 0 < q := div_pos (by exact_mod_cast hp) hg
  have hq2 : q ≤ 1/2 := by
    apply (div_le_iff₀ hg).2
    have hh' : 2*(num : ℝ) ≤ (bernoulliGrid : ℝ) := by exact_mod_cast hh
    calc
      (num : ℝ) = (2*(num : ℝ))/2 := by ring
      _ ≤ (bernoulliGrid : ℝ)/2 := div_le_div_of_nonneg_right hh' (by norm_num)
      _ = _ := by ring
  have hr : 1 ≤ r := by
    apply (le_div_iff₀ (by positivity : 0 < 2*q)).2
    linarith
  have hs : 1 ≤ s := by dsimp [s]; linarith
  have hlogr := Real.log_nonneg hr
  have hlogs := Real.log_nonneg hs
  have hratio : r*s = (oueRatio num : ℝ) := by
    dsimp [r,s,q,oueRatio]
    push_cast
    rw [Nat.cast_sub (by omega : num ≤ bernoulliGrid)]
    field_simp
    norm_num [bernoulliGrid]
  let cost (i _ : Nat) := (if x = i then Real.log r else 0) +
    (if y = i then Real.log s else 0)
  have hcost : (List.zipWith cost (List.range k) (List.range k)).sum ≤
      Real.log r + Real.log s := by
    rw [oueCost_sum _ List.nodup_range x y]
    split <;> split <;> linarith
  apply Law.mass_le_mul
  intro z
  apply (vectorPointBoundWith (oueCoin num x) (oueCoin num y) cost
    (List.range k) (List.range k) rfl ?_ z).trans
  · apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Real.exp (Real.log r + Real.log s) := Real.exp_le_exp.mpr hcost
      _ = _ := by
        rw [Real.exp_add,Real.exp_log (by linarith : 0 < r),
          Real.exp_log (by linarith : 0 < s),hratio]
  · intro a b hab c
    have he := oueZip_diag _ a b hab
    subst b
    exact oueCoin_bound num hp hh x y a c

/-- Upper log-moment for a biased coin against a fair coin, or vice versa.
    Reuse the certified two-term log-sum-exp computation. -/
def oueDirectedLogMoment (alpha p q : Rat) : Rat :=
  max 0 (Numerics.logAddUpper (rrLogTermUpper alpha p q)
    (rrLogTermUpper alpha (1-p) (1-q)))

def oueLogMoment (num : Nat) (alpha : Rat) : Rat :=
  let q := (num : Rat)/bernoulliGrid
  oueDirectedLogMoment alpha (1/2) q + oueDirectedLogMoment alpha q (1/2)

theorem oueDirectedLogMoment_sound (alpha p q : Rat) (ha : 1 < alpha)
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q < 1) :
    (p : ℝ)^(alpha : ℝ)*(q : ℝ)^(1-(alpha : ℝ)) +
      (1-(p : ℝ))^(alpha : ℝ)*(1-(q : ℝ))^(1-(alpha : ℝ)) ≤
        Real.exp (oueDirectedLogMoment alpha p q : ℝ) := by
  have h := rrLogTermUpper_sound alpha p q ha hp hq
  have h' := rrLogTermUpper_sound alpha (1-p) (1-q) ha
    (sub_pos.mpr hp1) (sub_pos.mpr hq1)
  push_cast at h'
  apply ((add_le_add h h').trans (Numerics.logAddUpper_sound _ _)).trans
  apply Real.exp_le_exp.mpr
  exact_mod_cast (le_max_right (0 : Rat)
    (Numerics.logAddUpper (rrLogTermUpper alpha p q)
      (rrLogTermUpper alpha (1-p) (1-q))))

def oueRenyi (num : Nat) : Curve := rrRenyiCurve (oueLogMoment num)


/-- Certify the sum of the two directed Bernoulli log moments, paying
    each cost at most once, regardless of the number of categories. -/
theorem oueRenyi_sound (k num : Nat) (hp : 0 < num) (hh : 2*num ≤ bernoulliGrid)
    (x y : Nat) : RenyiCoreHolds (oueRenyi num) (oueSample k num x).law
      (oueSample k num y).law := by
  apply rrRenyiCurve_sound
  · intro z
    exact ⟨Law.point_ne_top _ (oueSample_normalized k num x) z,
      Law.point_ne_top _ (oueSample_normalized k num y) z⟩
  · intro alpha ha
    let q : Rat := (num : Rat)/bernoulliGrid
    have hg : 0 < (bernoulliGrid : Rat) := by exact_mod_cast (show 0 < bernoulliGrid by decide)
    have hq : 0 < q := div_pos (by exact_mod_cast hp) hg
    have hq2 : q ≤ 1/2 := by
      apply (div_le_iff₀ hg).2
      have hh' : 2*(num : Rat) ≤ (bernoulliGrid : Rat) := by exact_mod_cast hh
      calc
        (num : Rat) = (2*(num : Rat))/2 := by ring
        _ ≤ (bernoulliGrid : Rat)/2 := div_le_div_of_nonneg_right hh' (by norm_num)
        _ = _ := by ring
    have hq1 : q < 1 := by linarith
    have hqr : (q : ℝ) = (num : ℝ)/bernoulliGrid := by dsimp [q]; push_cast; rfl
    have htr : ((bernoulliGrid-num : Nat) : ℝ)/(bernoulliGrid : ℝ) = 1-(q : ℝ) := by
      rw [hqr,Nat.cast_sub (by omega : num ≤ bernoulliGrid),sub_div,
        div_self (by exact_mod_cast (Nat.ne_of_gt (show 0 < bernoulliGrid by decide)))]
    let u := oueDirectedLogMoment alpha (1/2) q
    let v := oueDirectedLogMoment alpha q (1/2)
    have hu : 0 ≤ u := le_max_left _ _
    have hv : 0 ≤ v := le_max_left _ _
    have hur : (0 : ℝ) ≤ u := by exact_mod_cast hu
    have hvr : (0 : ℝ) ≤ v := by exact_mod_cast hv
    have ha' : (1 : ℝ) < alpha := by exact_mod_cast ha
    have hqp : (0 : ℝ) < q := by exact_mod_cast hq
    have hqc : (0 : ℝ) < 1-(q : ℝ) := sub_pos.mpr (by exact_mod_cast hq1)
    let cost (i _ : Nat) : ℝ := (if x = i then (u : ℝ) else 0) +
      (if y = i then (v : ℝ) else 0)
    have hcost : (List.zipWith cost (List.range k) (List.range k)).sum ≤
        (u : ℝ)+(v : ℝ) := by
      rw [oueCost_sum _ List.nodup_range x y]
      split <;> split <;> linarith
    have hb := vectorLogMomentWith (oueCoin num x) (oueCoin num y) cost
      (List.range k) (List.range k) rfl (alpha : ℝ) ha' (by
        intro i j hij
        have he := oueZip_diag _ i j hij
        subst j
        by_cases hx : x = i <;> by_cases hy : y = i
        · have he : oueCoin num x i = oueCoin num y i := by simp [oueCoin,hx,hy]
          rw [← he]
          have hn : Law.IsProbability (oueCoin num x i).law :=
            Sampler.bernoulli64_normalized _
          have hm : (∑' z, (oueCoin num x i).law z^(alpha : ℝ) *
              (oueCoin num x i).law z^(1-(alpha : ℝ))) ≤ 1 := by
            simpa using pureRenyiMoment _ _ hn hn 0 (fun _ => by simp) (alpha : ℝ) ha'
          exact hm.trans (by simp only [cost,hx,hy,ite_true]
                             rw [← ENNReal.ofReal_one,← Real.exp_zero]
                             exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith)))
        · rw [tsum_fintype,Fintype.sum_bool]
          simp only [oueCoin_mass num hh,hx,hy,ite_true,ite_false]
          rw [← hqr,htr]
          change ENNReal.ofReal (1/2 : ℝ)^(alpha : ℝ)*ENNReal.ofReal (q : ℝ)^(1-(alpha : ℝ)) +
            ENNReal.ofReal (1/2 : ℝ)^(alpha : ℝ)*ENNReal.ofReal (1-(q : ℝ))^(1-(alpha : ℝ)) ≤ _
          rw [rrMomentTerm_ofReal _ _ (by norm_num : (0 : ℝ) < 1/2) hqp,
            rrMomentTerm_ofReal _ _ (by norm_num : (0 : ℝ) < 1/2) hqc,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          have hm := oueDirectedLogMoment_sound alpha (1/2) q ha
            (by norm_num) (by norm_num) hq hq1
          have hhalf : (((1/2 : Rat) : ℝ)) = 1/2 := by norm_num
          rw [hhalf] at hm
          have hcomp : (1-(1/2 : ℝ)) = 1/2 := by norm_num
          rw [hcomp] at hm
          simpa [cost,hx,hy,u,v,add_comm] using ENNReal.ofReal_le_ofReal hm
        · rw [tsum_fintype,Fintype.sum_bool]
          simp only [oueCoin_mass num hh,hx,hy,ite_true,ite_false]
          rw [← hqr,htr]
          change ENNReal.ofReal (q : ℝ)^(alpha : ℝ)*ENNReal.ofReal (1/2 : ℝ)^(1-(alpha : ℝ)) +
            ENNReal.ofReal (1-(q : ℝ))^(alpha : ℝ)*ENNReal.ofReal (1/2 : ℝ)^(1-(alpha : ℝ)) ≤ _
          rw [rrMomentTerm_ofReal _ _ hqp (by norm_num : (0 : ℝ) < 1/2),
            rrMomentTerm_ofReal _ _ hqc (by norm_num : (0 : ℝ) < 1/2),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          have hm := oueDirectedLogMoment_sound alpha q (1/2) ha hq hq1
            (by norm_num) (by norm_num)
          have hhalf : (((1/2 : Rat) : ℝ)) = 1/2 := by norm_num
          rw [hhalf] at hm
          have hcomp : (1-(1/2 : ℝ)) = 1/2 := by norm_num
          rw [hcomp] at hm
          simpa [cost,hx,hy,u,v,add_comm] using ENNReal.ofReal_le_ofReal hm
        · have he : oueCoin num x i = oueCoin num y i := by simp [oueCoin,hx,hy]
          rw [← he]
          have hn : Law.IsProbability (oueCoin num x i).law :=
            Sampler.bernoulli64_normalized _
          simpa [cost,hx,hy] using pureRenyiMoment _ _ hn hn 0
            (fun _ => by simp) (alpha : ℝ) ha')
    apply hb.trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    simpa only [oueLogMoment,Rat.cast_add] using hcost

def makeOptimizedUnaryEncoding64 (k num : Nat) (hp : 0 < num)
    (hh : 2*num ≤ bernoulliGrid) (domain : IntDomain Nat := {}) :
    VerifiedMeasurement (IntDomain Nat) DiscreteDistance (List Bool) :=
  let eps := epsilonOfRatio (oueRatio num)
  { inputDomain := domain
    inputMetric := .unit
    inputCompatible := True.intro
    eval := oueSample k num
    map := fun d => if d then rrPureAndRenyi eps (oueRenyi num)
      else PrivacyGuarantee.pureDP (Model.posZero FloatFormat.binary64)
    normalized := fun x _ => oueSample_normalized k num x
    private' := fun x y d _ _ hd => by
      cases d with
      | false =>
        have he : x = y := hd.resolve_left Bool.false_ne_true
        subst y
        exact PrivacyGuarantee.pureDP_sound _ _ _
          (MaxDivergence.reflexive _) (MaxDivergence.reflexive _)
      | true =>
        exact rrPureAndRenyi_sound _ _ _ _
          (MaxDivergence.of_ratio _ (oueRatio_ge_one num hp hh) _ _
            (oueSample_bound k num hp hh x y))
          (MaxDivergence.of_ratio _ (oueRatio_ge_one num hp hh) _ _
            (oueSample_bound k num hp hh y x))
          (oueRenyi_sound k num hp hh x y) (oueRenyi_sound k num hp hh y x) }

def makeOptimizedUnaryEncoding (k : Nat) (prob : Float) (domain : IntDomain Nat := {}) :
    Option (VerifiedMeasurement (IntDomain Nat) DiscreteDistance (List Bool)) := do
  if k < 2 then none else
    let some num := oueThreshold prob | none
    if h : 0 < num ∧ 2*num ≤ bernoulliGrid then
      some (makeOptimizedUnaryEncoding64 k num h.1 h.2 domain)
    else none

/-- Unclipped estimates using the actual false-positive probability.
    The fair endpoint is not identifiable. -/
def debiasOUECounts (counts : List Nat) (n : Nat) (prob : Float) :
    Option (List Rat) := do
  let num ← oueThreshold prob
  if n = 0 ∨ 2*num ≥ bernoulliGrid then none else
    if counts.any (fun c => decide (n < c)) then none else
      let q := (num : Rat) / bernoulliGrid
      some (counts.map fun c => ((c : Rat) - (n : Rat)*q) / (1/2-q))


end OpenDP
