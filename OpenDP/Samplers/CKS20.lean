module

public import OpenDP.Samplers.Uniform
public meta import Mathlib.Analysis.SpecificLimits.Basic
public meta import Mathlib.Analysis.SpecialFunctions.Exponential
public meta import Mathlib.Tactic.FieldSimp
public meta import Mathlib.Tactic.Linarith
public meta import Mathlib.Tactic.NormNum

@[expose] public section

open scoped ENNReal Topology BigOperators

namespace OpenDP.Compact.Sampler

set_option warningAsError true

/-- Algorithm 1 of CKS20, in exact natural-number coordinates. The k-th
    trial succeeds with probability (num/den)/(k+1). Use a consuming
    Bernoulli primitive inside the loop to ensure finite-tape progress. -/
def expTrial (num den : Nat) (hden : 0 < den) (k : Nat) : Sampler Bool :=
  bernoulliConsuming num (den*(k+1)) (by positivity)

theorem expTrial_consumes (num den : Nat) (hden : 0 < den) (k : Nat)
    (c : Cursor) (b : Bool) (d : Cursor)
    (h : (expTrial num den hden k).run c = some (b,d)) :
    d.view.length < c.view.length :=
  bernoulliConsuming_consumes _ _ _ c b d h

theorem expTrial_normalized (num den : Nat) (hden : 0 < den) (hnum : num ≤ den)
    (k : Nat) : (expTrial num den hden k).Normalized :=
  bernoulliConsuming_normalized _ _ _ (hnum.trans (by
    simpa using Nat.mul_le_mul_left den (show 1 ≤ k+1 by omega)))

theorem expTrial_true (num den : Nat) (hden : 0 < den) (hnum : num ≤ den)
    (k : Nat) :
    (expTrial num den hden k).law true =
      (num : ℝ≥0∞) / ((den*(k+1) : Nat) : ℝ≥0∞) := by
  have hk : num ≤ den*(k+1) := hnum.trans (by
    simpa using Nat.mul_le_mul_left den (show 1 ≤ k+1 by omega))
  exact bernoulliConsuming_true _ _ _ hk

theorem expTrial_false (num den : Nat) (hden : 0 < den) (hnum : num ≤ den)
    (k : Nat) :
    (expTrial num den hden k).law false =
      ((den*(k+1)-num : Nat) : ℝ≥0∞) / ((den*(k+1) : Nat) : ℝ≥0∞) := by
  have hk : num ≤ den*(k+1) := hnum.trans (by
    simpa using Nat.mul_le_mul_left den (show 1 ≤ k+1 by omega))
  exact bernoulliConsuming_false _ _ _ hk

def expUnitBody (num den : Nat) (hden : 0 < den) (k : Nat) :
    Sampler (Sum Bool Nat) :=
  map (fun b => if b then .inr (k+1) else .inl (k % 2 == 0))
    (expTrial num den hden k)

theorem expUnitBody_consumes (num den : Nat) (hden : 0 < den)
    (k : Nat) (c : Cursor) (z : Sum Bool Nat) (d : Cursor)
    (h : (expUnitBody num den hden k).run c = some (z,d)) :
    d.view.length < c.view.length :=
  bind_left_consumes (expTrial num den hden k)
    (fun b => pure (if b then Sum.inr (k+1) else Sum.inl (k % 2 == 0) : Sum Bool Nat))
    (expTrial_consumes num den hden k) c z d (by simpa only [expUnitBody, map] using h)

theorem expUnitProgress (num den : Nat) (hden : 0 < den) :
    Progress (expUnitBody num den hden) :=
  fun k c t d h => expUnitBody_consumes num den hden k c (.inr t) d h

def expUnitFrom (num den : Nat) (hden : 0 < den) (k : Nat) : Sampler Bool :=
  loop (expUnitBody num den hden) (expUnitProgress num den hden) k

/-- exp(-num/den) for num ≤ den. Skip the zero-probability loop and
    the guaranteed first success at num = den. -/
def expUnit (num den : Nat) (hden : 0 < den) (_hnum : num ≤ den) : Sampler Bool :=
  if num = 0 then pure true
  else expUnitFrom num den hden (if num = den then 1 else 0)

theorem expUnit_refillBound (num den : Nat) (hd : 0 < den) (hn : num ≤ den) :
    (expUnit num den hd hn).RefillBound 4096 := by
  unfold expUnit
  split
  · exact pure_refillBound _ _
  · apply RefillBound.loop _ (expUnitProgress num den hd)
    intro k
    exact (bernoulliConsuming_refillBound num (den*(k+1)) (by positivity)).map _

theorem expUnitFrom_run (num den : Nat) (hden : 0 < den) (k : Nat) (c : Cursor) :
    (expUnitFrom num den hden k).run c =
      ((expTrial num den hden k).run c >>= fun (b,d) =>
        if b then (expUnitFrom num den hden (k+1)).run d
        else some (k % 2 == 0,d)) := by
  change loopRun _ (expUnitProgress num den hden) k c = _
  rw [loopRun_eq]
  cases hr : (expTrial num den hden k).run c with
  | none =>
    have hb : (expUnitBody num den hden k).run c = none := by
      unfold expUnitBody map
      simp only [run_bind,run_pure]
      simp [hr]
    rw [hb]
    rfl
  | some r =>
    obtain ⟨b,d⟩ := r
    have hb : (expUnitBody num den hden k).run c =
        some ((if b then Sum.inr (k+1) else Sum.inl (k % 2 == 0)),d) := by
      unfold expUnitBody map
      simp only [run_bind,run_pure]
      simp [hr]
    cases b <;> rw [hb] <;> rfl

/-- Exact recurrence of the executable loop's law. This is a one-step
    probability identity, not yet the closed exponential-series theorem. -/
theorem expUnitFrom_step (num den : Nat) (hden : 0 < den) (k : Nat) (a : Bool) :
    (expUnitFrom num den hden k).law a =
      (expTrial num den hden k).law false * (pure (k % 2 == 0)).law a +
      (expTrial num den hden k).law true * (expUnitFrom num den hden (k+1)).law a := by
  let p := expTrial num den hden k
  let next : Bool → Sampler Bool := fun b =>
    if b then expUnitFrom num den hden (k+1) else pure (k % 2 == 0)
  have he : (expUnitFrom num den hden k).logical = (p.bind next).logical := by
    funext xs
    unfold logical
    rw [expUnitFrom_run,run_bind]
    change viewResult (p.run (cursor xs) >>= fun (b,d) =>
      if b then (expUnitFrom num den hden (k+1)).run d else some (k % 2 == 0,d)) =
      viewResult (p.run (cursor xs) >>= fun (b,d) => (next b).run d)
    cases hr : p.run (cursor xs) with
    | none => rfl
    | some r =>
      obtain ⟨b,d⟩ := r
      cases b <;> simp [next]
  have hl : (expUnitFrom num den hden k).law a = (p.bind next).law a := by
    unfold law
    rw [he]
  rw [hl,law_bind,tsum_fintype,Fintype.sum_bool]
  simp [p,next,add_comm]

/-- Mathematical contraction lemma for the tail of an almost-surely
    terminating loop. A bounded nonnegative defect cannot persist when
    each continuation has probability at most one half. -/
theorem defect_zero (f q : Nat → ℝ)
    (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1)
    (hq : ∀ k, 0 ≤ q k ∧ q k ≤ 1/2)
    (hstep : ∀ k, f k = q k * f (k+1)) (k : Nat) : f k = 0 := by
  have hb (n : Nat) (j : Nat) : f j ≤ (1/2 : ℝ)^n := by
    induction n generalizing j with
    | zero => simpa using (hf j).2
    | succ n ih =>
      rw [hstep j,pow_succ']
      exact mul_le_mul (hq j).2 (ih (j+1)) (hf (j+1)).1 (by norm_num)
  apply le_antisymm _ (hf k).1
  by_contra! h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h (by norm_num : (1/2 : ℝ) < 1)
  exact (not_lt_of_ge (hb n k)) hn

/-- Express the recurrence in ordinary real arithmetic. All point masses
    are finite, even before proving almost-sure termination. -/
theorem expUnitFrom_real_step (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (k : Nat) (a : Bool) :
    ((expUnitFrom num den hd k).law a).toReal =
      (1 - (num : ℝ) / ((den : ℝ)*(k+1))) *
        (if a = (k % 2 == 0) then 1 else 0) +
      (num : ℝ) / ((den : ℝ)*(k+1)) *
        ((expUnitFrom num den hd (k+1)).law a).toReal := by
  have finite (p : Sampler Bool) (b : Bool) : p.law b ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one p b)
  have h := congrArg ENNReal.toReal (expUnitFrom_step num den hd k a)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (finite _ _) (finite _ _))
      (ENNReal.mul_ne_top (finite _ _) (finite _ _)), ENNReal.toReal_mul,
      ENNReal.toReal_mul, expTrial_true num den hd hn, expTrial_false num den hd hn,
      ENNReal.toReal_div, ENNReal.toReal_div] at h
  simp only [ENNReal.toReal_natCast] at h
  have hk : num ≤ den*(k+1) := hn.trans (by
    simpa using Nat.mul_le_mul_left den (show 1 ≤ k+1 by omega))
  rw [Nat.cast_sub hk, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  have hpos : (0 : ℝ) < (den : ℝ)*(k+1) := by positivity
  have hfrac : ((den : ℝ)*(k+1) - num) / ((den : ℝ)*(k+1)) =
      1 - (num : ℝ) / ((den : ℝ)*(k+1)) := by
    rw [sub_div, div_self hpos.ne']
  rw [hfrac] at h
  by_cases ha : a = (k % 2 == 0)
  · simpa [law_pure,ha] using h
  · simpa [law_pure,ha] using h

theorem expUnitFrom_normalized (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (k : Nat) : (expUnitFrom num den hd k).Normalized := by
  let p (j : Nat) := expUnitFrom num den hd j
  let total (j : Nat) := ((p j).law true).toReal + ((p j).law false).toReal
  let q (j : Nat) : ℝ := (num : ℝ) / ((den : ℝ)*(j+1))
  have hfinite (j : Nat) (a : Bool) : (p j).law a ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one _ _)
  have ht (j : Nat) : (p j).law true + (p j).law false ≤ 1 := by
    have h := (p j).subprobability
    simpa [tsum_fintype,Fintype.sum_bool,add_comm] using h
  have htotal (j : Nat) : 0 ≤ total j ∧ total j ≤ 1 := by
    refine ⟨add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
    have h := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) (ht j)
    rw [ENNReal.toReal_add (hfinite j true) (hfinite j false), ENNReal.toReal_one] at h
    exact h
  have hstep (j : Nat) : total j = 1 - q j + q j * total (j+1) := by
    have h1 := expUnitFrom_real_step num den hd hn j true
    have h0 := expUnitFrom_real_step num den hd hn j false
    change ((p j).law true).toReal = _ at h1
    change ((p j).law false).toReal = _ at h0
    dsimp [total,q]
    cases he : (j % 2 == 0) <;> simp [he] at h1 h0 <;> linarith
  have hq (j : Nat) : 0 ≤ q (j+1) ∧ q (j+1) ≤ 1/2 := by
    have hd' : (0 : ℝ) < den := by exact_mod_cast hd
    have hn' : (num : ℝ) ≤ den := by exact_mod_cast hn
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    refine ⟨by dsimp [q]; positivity, ?_⟩
    dsimp [q]
    apply (div_le_iff₀ (by positivity)).2
    push_cast
    nlinarith
  have htail (j : Nat) : total (j+1) = 1 := by
    have hz := defect_zero (fun i => 1 - total (i+1)) (fun i => q (i+1))
      (fun i => ⟨sub_nonneg.mpr (htotal _).2, by linarith [(htotal (i+1)).1]⟩)
      hq (fun i => by rw [hstep (i+1)]; ring) j
    linarith
  have hk : total k = 1 := by
    rw [hstep k,htail k]
    ring
  change (∑' a, (p k).law a) = 1
  rw [tsum_fintype,Fintype.sum_bool]
  have htop : (p k).law true + (p k).law false ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hfinite k true,hfinite k false⟩
  rw [← ENNReal.ofReal_toReal htop, ENNReal.toReal_add (hfinite k true) (hfinite k false)]
  change ENNReal.ofReal (total k) = 1
  rw [hk,ENNReal.ofReal_one]

/-- The alternating recurrence, after accounting for the parity of the
    current counter, yields the exponential Taylor series. -/
theorem expUnitFrom_zero_true (num den : Nat) (hd : 0 < den) (hn : num ≤ den) :
    ((expUnitFrom num den hd 0).law true).toReal =
      Real.exp (-(num : ℝ) / (den : ℝ)) := by
  let p (k : Nat) := expUnitFrom num den hd k
  let F (k : Nat) := ((p k).law (k % 2 == 0)).toReal
  let x : ℝ := -(num : ℝ) / den
  let t (k : Nat) := x^k / (k.factorial : ℝ)
  have hsum (k : Nat) : ((p k).law true).toReal + ((p k).law false).toReal = 1 := by
    have h := expUnitFrom_normalized num den hd hn k
    change (∑' a, (p k).law a) = 1 at h
    rw [tsum_fintype,Fintype.sum_bool] at h
    have hf (a : Bool) : (p k).law a ≠ ∞ :=
      ne_top_of_le_ne_top (by simp) (law_le_one _ _)
    have he := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_add (hf true) (hf false),ENNReal.toReal_one] at he
  have hF (k : Nat) : 0 ≤ F k ∧ F k ≤ 1 := by
    exact ⟨ENNReal.toReal_nonneg, by
      simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞)
        (law_le_one (p k) (k % 2 == 0))⟩
  have hrec (k : Nat) : F k = 1 + x/(k+1) * F (k+1) := by
    have h := expUnitFrom_real_step num den hd hn k (k % 2 == 0)
    have hp : ((k+1) % 2 == 0) = !(k % 2 == 0) := by
      by_cases he : k % 2 = 0
      · have ho : (k+1) % 2 ≠ 0 := by omega
        simp [he,ho]
      · have ho : (k+1) % 2 = 0 := by omega
        simp [he,ho]
    have hc : ((p (k+1)).law (k % 2 == 0)).toReal = 1 - F (k+1) := by
      dsimp only [F]
      rw [hp]
      cases (k % 2 == 0) <;> simp <;> linarith [hsum (k+1)]
    change F k = _ at h
    rw [ite_eq_left rfl] at h
    change F k = (1 - (num : ℝ) / ((den : ℝ)*(k+1))) * 1 +
      (num : ℝ) / ((den : ℝ)*(k+1)) * ((p (k+1)).law (k % 2 == 0)).toReal at h
    rw [hc] at h
    have hcoef : x/(k+1) = -((num : ℝ) / ((den : ℝ)*(k+1))) := by
      dsimp [x]
      rw [div_div, neg_div]
    rw [hcoef]
    linarith [h]
  have hterm (k : Nat) : t (k+1) = t k * (x/(k+1)) := by
    dsimp [t]
    rw [pow_succ,Nat.factorial_succ]
    push_cast
    rw [div_mul_div_comm]
    ring
  have hprefix (n : Nat) : F 0 = (∑ k ∈ Finset.range n, t k) + t n * F n := by
    induction n with
    | zero => simp [t]
    | succ n ih =>
      rw [Finset.sum_range_succ,hterm]
      calc
        F 0 = (∑ k ∈ Finset.range n, t k) + t n * F n := ih
        _ = _ := by rw [hrec n]; ring
  have hseries : HasSum t (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hlim := hseries.tendsto_sum_nat
  have hz : Filter.Tendsto (fun n => |t n|) Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa using hseries.summable.tendsto_atTop_zero.abs
  have hb (n : Nat) : |F 0 - (∑ k ∈ Finset.range n, t k)| ≤ |t n| := by
    rw [show F 0 - (∑ k ∈ Finset.range n, t k) = t n * F n by linarith [hprefix n],
      abs_mul,abs_of_nonneg (hF n).1]
    simpa using mul_le_mul_of_nonneg_left (hF n).2 (abs_nonneg (t n))
  have hlo : Real.exp x ≤ F 0 := by
    have h := le_of_tendsto_of_tendsto' (hlim.sub hz)
      (tendsto_const_nhds : Filter.Tendsto (fun _ : Nat => F 0) Filter.atTop (𝓝 (F 0)))
      (fun n => by linarith [(abs_le.mp (hb n)).1])
    simpa using h
  have hhi : F 0 ≤ Real.exp x := by
    have h := le_of_tendsto_of_tendsto'
      (tendsto_const_nhds : Filter.Tendsto (fun _ : Nat => F 0) Filter.atTop (𝓝 (F 0)))
      (hlim.add hz) (fun n => by linarith [(abs_le.mp (hb n)).2])
    simpa using h
  exact le_antisymm hhi hlo

theorem expUnit_normalized (num den : Nat) (hd : 0 < den) (hn : num ≤ den) :
    (expUnit num den hd hn).Normalized := by
  unfold expUnit
  split
  · exact pure_normalized _
  · exact expUnitFrom_normalized num den hd hn _

theorem expUnit_true (num den : Nat) (hd : 0 < den) (hn : num ≤ den) :
    (expUnit num den hd hn).law true =
      ENNReal.ofReal (Real.exp (-(num : ℝ) / (den : ℝ))) := by
  have h0 := expUnitFrom_zero_true num den hd hn
  have hf : (expUnit num den hd hn).law true ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one _ _)
  rw [← ENNReal.ofReal_toReal hf]
  congr 1
  unfold expUnit
  split
  next h => subst num; simp [law_pure]
  next h =>
    split
    next he =>
      subst num
      have hstep := expUnitFrom_real_step den den hd le_rfl 0 true
      have hden : (den : ℝ) ≠ 0 := by positivity
      simp [hden] at hstep
      exact hstep.symm.trans h0
    next => exact h0

/-- Short-circuit conjunction of independent coins. No entropy is
    consumed by the second coin when the first returns false. -/
def andThen (p q : Sampler Bool) : Sampler Bool :=
  p.bind fun b => if b then q else pure false

theorem andThen_normalized (p q : Sampler Bool)
    (hp : p.Normalized) (hq : q.Normalized) : (andThen p q).Normalized :=
  normalized_bind _ _ hp (fun b => by cases b; exact pure_normalized _; exact hq)

theorem andThen_true (p q : Sampler Bool) :
    (andThen p q).law true = p.law true * q.law true := by
  unfold andThen
  rw [law_bind, tsum_fintype, Fintype.sum_bool]
  simp [law_pure]

/-- Repeat one coin up to n times, then execute the final coin. -/
def repeatCoin (p q : Sampler Bool) : Nat → Sampler Bool
  | 0 => q
  | n+1 => p.bind fun b => if b then repeatCoin p q n else pure false

theorem RefillBound.repeatCoin {p q : Sampler Bool} {cap : Nat}
    (hp : p.RefillBound cap) (hq : q.RefillBound cap) (n : Nat) : (repeatCoin p q n).RefillBound cap := by
  induction n with
  | zero => exact hq
  | succ n ih =>
    apply hp.bind
    intro b
    cases b
    · exact pure_refillBound false cap
    · exact ih

theorem repeatCoin_normalized (p q : Sampler Bool)
    (hp : p.Normalized) (hq : q.Normalized) (n : Nat) :
    (repeatCoin p q n).Normalized := by
  induction n with
  | zero => exact hq
  | succ n ih =>
    change (andThen p (repeatCoin p q n)).Normalized
    exact andThen_normalized _ _ hp ih

theorem repeatCoin_true (p q : Sampler Bool) (n : Nat) :
    (repeatCoin p q n).law true = (p.law true)^n * q.law true := by
  induction n with
  | zero => simp [repeatCoin]
  | succ n ih =>
    change (andThen p (repeatCoin p q n)).law true = _
    rw [andThen_true,ih,pow_succ',mul_assoc]

/-- CKS20 exponential Bernoulli for arbitrary nonnegative rational
    parameters. Integer trials are short-circuited on failure. -/
def expCoin (num den : Nat) (hd : 0 < den) : Sampler Bool :=
  repeatCoin (expUnit 1 1 (by decide) (by decide))
    (expUnit (num%den) den hd (Nat.mod_lt _ hd).le) (num/den)

theorem expCoin_refillBound (num den : Nat) (hd : 0 < den) : (expCoin num den hd).RefillBound 4096 :=
  (expUnit_refillBound 1 1 (by decide) (by decide)).repeatCoin (expUnit_refillBound _ _ _ _) _

theorem expCoin_normalized (num den : Nat) (hd : 0 < den) :
    (expCoin num den hd).Normalized :=
  repeatCoin_normalized _ _ (expUnit_normalized _ _ _ _) (expUnit_normalized _ _ _ _) _

private theorem exp_one_pow (n : Nat) :
    (ENNReal.ofReal (Real.exp (-1)))^n = ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    congr 2
    push_cast
    ring

theorem expCoin_true (num den : Nat) (hd : 0 < den) :
    (expCoin num den hd).law true =
      ENNReal.ofReal (Real.exp (-(num : ℝ) / (den : ℝ))) := by
  have hden : (den : ℝ) ≠ 0 := by positivity
  unfold expCoin
  rw [repeatCoin_true,expUnit_true,expUnit_true]
  simp only [Nat.cast_one,div_one]
  rw [exp_one_pow,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  congr 2
  have h := congrArg (fun n : Nat => (n : ℝ)) (Nat.mod_add_div num den)
  push_cast at h
  apply (eq_div_iff hden).2
  rw [add_mul, div_mul_cancel₀ _ hden, neg_mul]
  linarith [h]

theorem expUnit_consumes (num den : Nat) (hd : 0 < den) (hn : num ≤ den)
    (hp : 0 < num) (c : Cursor) (b : Bool) (d : Cursor)
    (h : (expUnit num den hd hn).run c = some (b,d)) :
    d.view.length < c.view.length := by
  unfold expUnit at h
  rw [ite_eq_right (Nat.ne_of_gt hp)] at h
  exact loop_consumes _ _ (expUnitBody_consumes num den hd) _ c b d h

theorem expCoin_consumes (num den : Nat) (hd : 0 < den) (hp : 0 < num)
    (c : Cursor) (b : Bool) (d : Cursor)
    (h : (expCoin num den hd).run c = some (b,d)) :
    d.view.length < c.view.length := by
  unfold expCoin at h
  cases he : num/den with
  | zero =>
    rw [he,repeatCoin] at h
    have hm := Nat.mod_add_div num den
    rw [he,Nat.mul_zero,Nat.add_zero] at hm
    exact expUnit_consumes _ _ _ _ (by omega) c b d h
  | succ n =>
    rw [he,repeatCoin] at h
    exact bind_left_consumes _ _
      (expUnit_consumes 1 1 (by decide) (by decide) (by decide)) c b d h

/-- Accept a draw with a value-dependent coin, retaining the original draw. -/
def gate (p : Sampler A) (coin : A → Sampler Bool) : Sampler (Sum A Unit) :=
  p.bind fun a => map (fun b => if b then Sum.inl a else Sum.inr ()) (coin a)

theorem gate_progress (p : Sampler A) (coin : A → Sampler Bool)
    (hp : ∀ c a d, p.run c = some (a,d) → d.view.length < c.view.length) :
    Progress (fun _ : Unit => gate p coin) :=
  fun _ c t d h => bind_left_consumes p
    (fun a => map (fun b => if b then Sum.inl a else Sum.inr ()) (coin a))
    hp c (Sum.inr t : Sum A Unit) d (by
      change (gate p coin).run c = some (.inr t,d) at h
      exact h)

theorem gate_normalized (p : Sampler A) (coin : A → Sampler Bool)
    (hp : p.Normalized) (hc : ∀ a, (coin a).Normalized) :
    (gate p coin).Normalized :=
  normalized_bind _ _ hp fun a => map_normalized _ _ (hc a)

theorem gate_accept (p : Sampler A) (coin : A → Sampler Bool) (a : A) :
    (gate p coin).law (.inl a) = p.law a * (coin a).law true := by
  classical
  unfold gate
  rw [law_bind,tsum_eq_single a]
  · congr 1
    unfold map
    rw [law_bind,tsum_fintype,Fintype.sum_bool]
    simp [law_pure]
  · intro b hb
    unfold map
    rw [law_bind,tsum_fintype,Fintype.sum_bool]
    simp [law_pure,Ne.symm hb]

end OpenDP.Compact.Sampler
