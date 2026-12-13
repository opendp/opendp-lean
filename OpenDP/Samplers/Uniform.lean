module

public import OpenDP.Samplers.Block
public meta import Mathlib.Logic.Equiv.Fin.Basic
public meta import Mathlib.Data.Fintype.Fin
public meta import Mathlib.Tactic.Linarith
public meta import Mathlib.Tactic.FieldSimp
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open scoped ENNReal

set_option warningAsError true

namespace OpenDP.Compact.Sampler

open OpenDP.Sampling (Byte)

/-- At least one byte; using log2 avoids a linear search for the width.
     -/
def byteWidth (n : Nat) : Nat := (n-1).log2 / 8 + 1

theorem byteWidth_bound (n : Nat) : n ≤ blockSize (byteWidth n) := by
  have h : (n-1).log2 + 1 ≤ 8 * byteWidth n := by
    unfold byteWidth
    omega
  calc
    n ≤ 2 ^ ((n-1).log2 + 1) := by
      have := Nat.lt_log2_self (n := n-1)
      omega
    _ ≤ 2 ^ (8 * byteWidth n) := Nat.pow_le_pow_right (by decide) h
    _ = blockSize (byteWidth n) := by rw [Nat.pow_mul, blockSize_eq_pow]

/-- Accept the largest whole multiple of n within the block range.
    Every residue has exactly m/n representatives. -/
def acceptBelow (n : Nat) (x : Fin m) : Sum (Fin n) Unit :=
  if h : 0 < n ∧ x.val / n < m / n then
    .inl ⟨x.val % n, Nat.mod_lt _ h.1⟩
  else .inr ()

/-- The accepted preimages of a residue are exactly a + n*i,
    for i < m/n. -/
private noncomputable def acceptFiber (a : Fin n) :
    Fin (m/n) ≃ {x : Fin m // Sum.inl a = acceptBelow n x} := by
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  let encode (i : Fin (m/n)) : Fin m :=
    ⟨a.val + n*i.val, by
      have h := Nat.mul_le_mul_left n (Nat.succ_le_of_lt i.isLt)
      rw [Nat.mul_succ] at h
      have hm := Nat.mul_div_le m n
      omega⟩
  have hdiv (i : Fin (m/n)) : (encode i).val / n = i.val := by
    change (a.val + n*i.val) / n = i.val
    rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt a.isLt, Nat.zero_add]
  have hmod (i : Fin (m/n)) : (encode i).val % n = a.val := by
    change (a.val + n*i.val) % n = a.val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
  have hfiber (x : {x : Fin m // Sum.inl a = acceptBelow n x}) :
      x.val.val / n < m/n ∧ x.val.val % n = a.val := by
    have hx := x.property
    unfold acceptBelow at hx
    split at hx
    next h => exact ⟨h.2, (congrArg Fin.val (Sum.inl.inj hx)).symm⟩
    next => contradiction
  refine
    { toFun := fun i => ⟨encode i, by
        have h : 0 < n ∧ (encode i).val / n < m/n := ⟨hn, by rw [hdiv]; exact i.isLt⟩
        unfold acceptBelow
        rw [dite_eq_left h]
        exact congrArg Sum.inl (Fin.ext (hmod i).symm)⟩
      invFun := fun x => ⟨x.val.val/n, (hfiber x).1⟩
      left_inv := fun i => Fin.ext (hdiv i)
      right_inv := fun x => ?_ }
  apply Subtype.ext
  apply Fin.ext
  change a.val + n*(x.val.val/n) = x.val.val
  rw [← (hfiber x).2, Nat.mod_add_div]


def uniformProposal (n : Nat) : Sampler (Sum (Fin n) Unit) :=
  map (acceptBelow n) (uniformBlock (byteWidth n))

theorem uniformProposal_consumes (n : Nat) (c : Cursor) (z : Sum (Fin n) Unit)
    (d : Cursor) (h : (uniformProposal n).run c = some (z,d)) :
    d.view.length < c.view.length := by
  change ((uniformBlock (byteWidth n)).run c >>= fun (x,e) =>
    some (acceptBelow n x,e)) = some (z,d) at h
  cases hb : (uniformBlock (byteWidth n)).run c with
  | none => simp [hb] at h
  | some r =>
    obtain ⟨x,e⟩ := r
    have hd : e = d := (show acceptBelow n x = z ∧ e = d from by simpa [hb] using h).2
    subst d
    exact uniformBlock_progress ((n-1).log2 / 8) c e x hb

theorem uniformProposal_progress (n : Nat) : Progress (fun _ : Unit => uniformProposal n) :=
  fun _ c _ d h => uniformProposal_consumes n c _ d h

theorem uniformProposal_accept (n : Nat) (a : Fin n) :
    (uniformProposal n).law (.inl a) =
      (↑(blockSize (byteWidth n) / n : Nat) : ℝ≥0∞) *
        (↑(blockSize (byteWidth n) : Nat) : ℝ≥0∞)⁻¹ := by
  classical
  let m := blockSize (byteWidth n)
  have hc : (Finset.univ.filter (fun x : Fin m => Sum.inl a = acceptBelow n x)).card = m/n := by
    have h := Fintype.card_congr (acceptFiber (m := m) a)
    rw [Fintype.card_fin, Fintype.card_subtype] at h
    exact h.symm
  unfold uniformProposal map
  rw [law_bind]
  simp only [uniformBlock_law, law_pure, tsum_fintype, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  exact congrArg (fun k : Nat => (k : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹) hc

theorem uniformProposal_normalized (n : Nat) : (uniformProposal n).Normalized :=
  map_normalized _ _ (uniformBlock_normalized _)

/-- Positivity of the range is checked at construction. -/
def uniformBelowRetry (n : Nat) (_hn : 0 < n) : Sampler (Fin n) :=
  retry (uniformProposal n) (uniformProposal_progress n)

private theorem proposal_mass (n : Nat) :
    ((n : ℝ≥0∞) * ((↑(blockSize (byteWidth n) / n : Nat) : ℝ≥0∞) *
      (↑(blockSize (byteWidth n) : Nat) : ℝ≥0∞)⁻¹)) +
      (uniformProposal n).law (.inr ()) = 1 := by
  have h := uniformProposal_normalized n
  change (∑' z, (uniformProposal n).law z) = 1 at h
  rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable] at h
  simpa [uniformProposal_accept, tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using h

private theorem proposal_reject_lt (n : Nat) (hn : 0 < n) :
    (uniformProposal n).law (.inr ()) < 1 := by
  let r := (uniformProposal n).law (.inr ())
  let m := blockSize (byteWidth n)
  let a := (n : ℝ≥0∞) * ((↑(m/n : Nat) : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹)
  have hr : r ≤ 1 := law_le_one _ _
  have hp : a + r = 1 := proposal_mass n
  have ha : a ≤ 1 := (le_self_add : a ≤ a+r).trans_eq hp
  have ht : a ≠ ∞ := ne_top_of_le_ne_top (by simp) ha
  have hrt : r ≠ ∞ := ne_top_of_le_ne_top (by simp) hr
  have he := congrArg ENNReal.toReal hp
  rw [ENNReal.toReal_add ht hrt, ENNReal.toReal_one] at he
  have hm : 0 < m := hn.trans_le (byteWidth_bound n)
  have hq : 0 < m/n := Nat.div_pos (byteWidth_bound n) hn
  have hpos : 0 < a.toReal := by
    dsimp only [a]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    positivity
  apply (ENNReal.toReal_lt_toReal hrt (by simp)).1
  simp only [ENNReal.toReal_one]
  linarith

theorem uniformBelowRetry_normalized (n : Nat) (hn : 0 < n) : (uniformBelowRetry n hn).Normalized :=
  retry_normalized _ _ (uniformProposal_normalized _) (proposal_reject_lt n hn)

theorem uniformBelowRetry_law (n : Nat) (hn : 0 < n) (a : Fin n) :
    (uniformBelowRetry n hn).law a = (n : ℝ≥0∞)⁻¹ := by
  let p := uniformBelowRetry n hn
  have he (b : Fin n) : p.law b = p.law a := by
    have ha := retry_law (uniformProposal n) (uniformProposal_progress n)
      (proposal_reject_lt n hn) a
    have hb := retry_law (uniformProposal n) (uniformProposal_progress n)
      (proposal_reject_lt n hn) b
    rw [uniformProposal_accept] at ha hb
    change (p.law a).toReal = _ at ha
    change (p.law b).toReal = _ at hb
    have hfa : p.law a ≠ ∞ := ne_top_of_le_ne_top (by simp) (law_le_one _ _)
    have hfb : p.law b ≠ ∞ := ne_top_of_le_ne_top (by simp) (law_le_one _ _)
    rw [← ENNReal.ofReal_toReal hfb, hb.trans ha.symm, ENNReal.ofReal_toReal hfa]
  have hnorm := uniformBelowRetry_normalized n hn
  change (∑' b, p.law b) = 1 at hnorm
  simp only [he, tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hnorm
  change p.law a = _
  rw [← one_div]
  apply (ENNReal.eq_div_iff (by simpa using Nat.ne_of_gt hn) (ENNReal.natCast_ne_top n)).2
  exact hnorm

theorem uniformBelowRetry_consumes (n : Nat) (hn : 0 < n)
    (c : Cursor) (a : Fin n) (d : Cursor)
    (hr : (uniformBelowRetry n hn).run c = some (a,d)) :
    d.view.length < c.view.length :=
  loop_consumes (fun _ : Unit => uniformProposal n) (uniformProposal_progress n)
    (fun _ => uniformProposal_consumes n) () c a d hr

/-- A singleton range has no entropy requirement. -/
def uniformBelow (n : Nat) (hn : 0 < n) : Sampler (Fin n) :=
  if n = 1 then pure ⟨0, hn⟩ else uniformBelowRetry n hn

theorem uniformBelow_normalized (n : Nat) (hn : 0 < n) : (uniformBelow n hn).Normalized := by
  unfold uniformBelow
  split
  · exact pure_normalized _
  · exact uniformBelowRetry_normalized n hn

theorem uniformBelow_law (n : Nat) (hn : 0 < n) (a : Fin n) :
    (uniformBelow n hn).law a = (n : ℝ≥0∞)⁻¹ := by
  unfold uniformBelow
  split
  next h =>
    subst n
    have he : a = (⟨0, hn⟩ : Fin 1) := Fin.ext (by
      have hv := a.isLt
      change a.val = 0
      omega)
    simp [law_pure, he]
  next => exact uniformBelowRetry_law n hn a

/-- One fair bit from a byte, with no rejection or wide integer draw. -/
def lazyFair : Sampler Bool := threshold 128 (uniformBlock 1)

theorem lazyFair_law (a : Bool) : lazyFair.law a = 1/2 := by
  have hh : (128 : ℝ≥0∞) / 256 = 2⁻¹ := by
    rw [show (256 : ℝ≥0∞) = 128 * 2 by norm_num, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inr (by norm_num)) (Or.inr (by norm_num)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  cases a
  · unfold lazyFair
    rw [threshold_false _ _ _ (by decide) (by decide) (uniformBlock_law 1)
      (uniformBlock_normalized 1)]
    norm_num [blockSize]
    exact hh
  · unfold lazyFair
    rw [threshold_true _ _ _ (by decide) (uniformBlock_law 1)]
    norm_num [blockSize]
    exact hh

theorem lazyFair_consumes (c : Cursor) (a : Bool) (d : Cursor)
    (h : lazyFair.run c = some (a,d)) : d.view.length < c.view.length := by
  exact bind_left_consumes (uniformBlock 1) (fun x => pure (decide (x.val < 128)))
    (fun c a d h => uniformBlock_progress 0 c d a h) c a d
    (by simpa only [lazyFair,threshold,map] using h)

/-- Extract a binary digit of n/den and retain the numerator of its tail.
    The invariant n ≤ den is preserved, including at the endpoints. -/
def lazyDigit (den n : Nat) : Bool := decide (den ≤ 2*n)

def lazyRemainder (den n : Nat) : Nat :=
  if den ≤ 2*n then 2*n-den else 2*n

def lazyCoinStep (den n : Nat) (b : Bool) : Sum Bool Nat :=
  if b then .inr (lazyRemainder den n) else .inl (lazyDigit den n)

abbrev lazyCoinBody (den n : Nat) : Sampler (Sum Bool Nat) :=
  map (lazyCoinStep den n) lazyFair

theorem lazyCoinBody_consumes (den n : Nat) (c : Cursor) (z : Sum Bool Nat) (d : Cursor)
    (h : (lazyCoinBody den n).run c = some (z,d)) : d.view.length < c.view.length :=
  bind_left_consumes _ _ lazyFair_consumes c z d h

theorem lazyCoinProgress (den : Nat) : Progress (lazyCoinBody den) :=
  fun n c t d h => lazyCoinBody_consumes den n c (.inr t) d h

/-- Choose a binary digit at a geometric index. Each step either emits the
    current digit or advances to the tail, each with probability 1/2.
    The expected number of bytes is two, independent of denominator size. -/
def lazyBernoulli (num den : Nat) : Sampler Bool :=
  loop (lazyCoinBody den) (lazyCoinProgress den) num

theorem lazyBernoulli_consumes (num den : Nat) (c : Cursor) (a : Bool) (d : Cursor)
    (h : (lazyBernoulli num den).run c = some (a,d)) : d.view.length < c.view.length :=
  loop_consumes _ _ (lazyCoinBody_consumes den) num c a d h

/-- The executable recurrence and the desired probabilities satisfy the
    same equation. Their bounded difference contracts by 1/2 at each step. -/
theorem lazyBernoulli_real (num den : Nat) (hd : 0 < den) (hn : num ≤ den) (a : Bool) :
    ((lazyBernoulli num den).law a).toReal =
      if a then (num : ℝ)/den else ((den : ℝ)-num)/den := by
  let F (n : Nat) := ((lazyBernoulli n den).law a).toReal
  let T (n : Nat) : ℝ := if a then (n : ℝ)/den else ((den : ℝ)-n)/den
  have hf (p : Sampler Bool) : p.law a ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one p a)
  have hhalf : (1/2 : ℝ≥0∞).toReal = (1/2 : ℝ) := by norm_num [ENNReal.toReal_div]
  have hstep (n : Nat) : F n = 1/2 * F (lazyRemainder den n) +
      1/2 * (if a = lazyDigit den n then 1 else 0) := by
    have he := loop_map_law (fun _ : Nat => lazyFair) (lazyCoinStep den)
      (lazyCoinProgress den) n a
    rw [tsum_fintype,Fintype.sum_bool] at he
    change (lazyBernoulli n den).law a =
      lazyFair.law true * (lazyBernoulli (lazyRemainder den n) den).law a +
        lazyFair.law false * (pure (lazyDigit den n)).law a at he
    rw [lazyFair_law true,lazyFair_law false] at he
    have hr := congrArg ENNReal.toReal he
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) (hf _))
        (ENNReal.mul_ne_top (by norm_num) (hf _)),ENNReal.toReal_mul,
      ENNReal.toReal_mul,hhalf,law_pure] at hr
    by_cases h : a = lazyDigit den n <;> simpa [F,h] using hr
  have hd' : (0 : ℝ) < den := by exact_mod_cast hd
  have hnext (n : Nat) (h : n ≤ den) : lazyRemainder den n ≤ den := by
    unfold lazyRemainder
    split <;> omega
  have htarget (n : Nat) (h : n ≤ den) : T n = 1/2 * T (lazyRemainder den n) +
      1/2 * (if a = lazyDigit den n then 1 else 0) := by
    cases a <;> by_cases he : den ≤ 2*n <;>
      simp [T,lazyDigit,lazyRemainder,he,Nat.cast_sub] <;>
      field_simp [hd'.ne'] <;> ring
  have hF (n : Nat) : 0 ≤ F n ∧ F n ≤ 1 :=
    ⟨ENNReal.toReal_nonneg,by
      simpa [F] using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞)
        (law_le_one (lazyBernoulli n den) a)⟩
  have hT (n : Nat) (h : n ≤ den) : 0 ≤ T n ∧ T n ≤ 1 := by
    have h' : (n : ℝ) ≤ den := by exact_mod_cast h
    have hz : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    cases a
    · exact ⟨div_nonneg (sub_nonneg.mpr h') hd'.le,
        (div_le_iff₀ hd').2 (by linarith)⟩
    · exact ⟨div_nonneg hz hd'.le,(div_le_iff₀ hd').2 (by linarith)⟩
  have hb (k n : Nat) (h : n ≤ den) : |F n-T n| ≤ (1/2 : ℝ)^k := by
    induction k generalizing n with
    | zero =>
      rw [pow_zero]
      exact abs_le.mpr ⟨by linarith [(hF n).1,(hT n h).2],
        by linarith [(hF n).2,(hT n h).1]⟩
    | succ k ih =>
      rw [show F n-T n = 1/2*(F (lazyRemainder den n)-T (lazyRemainder den n)) by
        linarith [hstep n,htarget n h],abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2),pow_succ']
      exact mul_le_mul_of_nonneg_left (ih _ (hnext n h)) (by norm_num)
  change F num = T num
  by_contra h
  have hp : 0 < |F num-T num| := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hp (by norm_num : (1/2 : ℝ) < 1)
  exact (not_lt_of_ge (hb k num hn)) hk

theorem lazyBernoulli_true (num den : Nat) (hd : 0 < den) (hn : num ≤ den) :
    (lazyBernoulli num den).law true = (num : ℝ≥0∞)/(den : ℝ≥0∞) := by
  have hf : (lazyBernoulli num den).law true ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one _ _)
  have hg : (num : ℝ≥0∞)/(den : ℝ≥0∞) ≠ ∞ := by
    simp [ENNReal.div_eq_top,Nat.ne_of_gt hd]
  rw [← ENNReal.ofReal_toReal hf,← ENNReal.ofReal_toReal hg]
  congr 1
  simpa [ENNReal.toReal_div,ENNReal.toReal_natCast] using lazyBernoulli_real num den hd hn true

theorem lazyBernoulli_false (num den : Nat) (hd : 0 < den) (hn : num ≤ den) :
    (lazyBernoulli num den).law false = ((den-num : Nat) : ℝ≥0∞)/(den : ℝ≥0∞) := by
  have hf : (lazyBernoulli num den).law false ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one _ _)
  have hg : ((den-num : Nat) : ℝ≥0∞)/(den : ℝ≥0∞) ≠ ∞ := by
    simp [ENNReal.div_eq_top,Nat.ne_of_gt hd]
  rw [← ENNReal.ofReal_toReal hf,← ENNReal.ofReal_toReal hg]
  congr 1
  rw [ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast,Nat.cast_sub hn]
  exact lazyBernoulli_real num den hd hn false

theorem lazyBernoulli_normalized (num den : Nat) (hd : 0 < den) (hn : num ≤ den) :
    (lazyBernoulli num den).Normalized := by
  change (∑' a, (lazyBernoulli num den).law a) = 1
  have he : num + (den-num) = den := by omega
  rw [tsum_fintype,Fintype.sum_bool,lazyBernoulli_true _ _ hd hn,
    lazyBernoulli_false _ _ hd hn,← ENNReal.add_div,← Nat.cast_add,he]
  exact ENNReal.div_self (by simpa using Nat.ne_of_gt hd) (ENNReal.natCast_ne_top den)

/-- A one-byte uniform threshold is cheaper for small ranges. For larger
    denominators use the bounded-expected-length binary expansion. Both
    paths consume entropy, as required by the exponential sampler. -/
def bernoulliConsuming (num den : Nat) (hd : 0 < den) : Sampler Bool :=
  if den ≤ 256 then threshold num (uniformBelowRetry den hd)
  else lazyBernoulli num den

theorem bernoulliConsuming_consumes (num den : Nat) (hd : 0 < den)
    (c : Cursor) (a : Bool) (d : Cursor)
    (h : (bernoulliConsuming num den hd).run c = some (a,d)) : d.view.length < c.view.length := by
  unfold bernoulliConsuming at h
  split at h
  · exact bind_left_consumes (uniformBelowRetry den hd)
      (fun x => pure (decide (x.val < num))) (uniformBelowRetry_consumes den hd) c a d
      (by simpa only [threshold,map] using h)
  · exact lazyBernoulli_consumes _ _ c a d h

theorem bernoulliConsuming_true (num den : Nat) (hd : 0 < den) (hn : num ≤ den) :
    (bernoulliConsuming num den hd).law true = (num : ℝ≥0∞)/(den : ℝ≥0∞) := by
  unfold bernoulliConsuming
  split
  · exact threshold_true _ _ _ hn (uniformBelowRetry_law _ _)
  · exact lazyBernoulli_true _ _ hd hn

theorem bernoulliConsuming_false (num den : Nat) (hd : 0 < den) (hn : num ≤ den) :
    (bernoulliConsuming num den hd).law false = ((den-num : Nat) : ℝ≥0∞)/(den : ℝ≥0∞) := by
  unfold bernoulliConsuming
  split
  · exact threshold_false _ _ _ hd hn (uniformBelowRetry_law _ _) (uniformBelowRetry_normalized _ _)
  · exact lazyBernoulli_false _ _ hd hn

theorem bernoulliConsuming_normalized (num den : Nat) (hd : 0 < den) (hn : num ≤ den) :
    (bernoulliConsuming num den hd).Normalized := by
  unfold bernoulliConsuming
  split
  · exact map_normalized _ _ (uniformBelowRetry_normalized _ _)
  · exact lazyBernoulli_normalized _ _ hd hn

/-- Exact Bernoulli for arbitrary rational probabilities. -/
def bernoulli (num den : Nat) (hden : 0 < den) (_hnum : num ≤ den) : Sampler Bool :=
  if num = 0 then pure false
  else if num = den then pure true
  else bernoulliConsuming num den hden

theorem bernoulli_normalized (num den : Nat) (hden : 0 < den) (hnum : num ≤ den) :
    (bernoulli num den hden hnum).Normalized := by
  unfold bernoulli
  split
  · exact pure_normalized _
  split
  · exact pure_normalized _
  · exact bernoulliConsuming_normalized _ _ hden hnum

theorem bernoulli_true (num den : Nat) (hden : 0 < den) (hnum : num ≤ den) :
    (bernoulli num den hden hnum).law true = (num : ℝ≥0∞) / (den : ℝ≥0∞) := by
  unfold bernoulli
  split
  next h => subst num; simp [law_pure]
  split
  next h =>
    subst num
    simp [law_pure, ENNReal.div_self (by simpa using Nat.ne_of_gt hden) (ENNReal.natCast_ne_top den)]
  next => exact bernoulliConsuming_true _ _ hden hnum

theorem bernoulli_false (num den : Nat) (hden : 0 < den) (hnum : num ≤ den) :
    (bernoulli num den hden hnum).law false =
      ((den-num : Nat) : ℝ≥0∞) / (den : ℝ≥0∞) := by
  unfold bernoulli
  split
  next h =>
    subst num
    simp [law_pure, ENNReal.div_self (by simpa using Nat.ne_of_gt hden) (ENNReal.natCast_ne_top den)]
  split
  next h => subst num; simp [law_pure]
  next => exact bernoulliConsuming_false _ _ hden hnum

end OpenDP.Compact.Sampler
