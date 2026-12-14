module

public import OpenDP.Samplers.CKS20

@[expose] public section

open scoped ENNReal

namespace OpenDP.Compact.Sampler

set_option warningAsError true

/-- One exponential-mechanism proposal. The nonnegative rational gaps
    are already divided by the scale and measured from a common offset. -/
def exponentialProposal (n : Nat) (hn : 0 < n)
    (num den : Fin n → Nat) (hd : ∀ i, 0 < den i) : Sampler (Sum (Fin n) Unit) :=
  (uniformBelowRetry n hn).bind fun i =>
    map (fun b => if b then Sum.inl i else Sum.inr ())
      (expCoin (num i) (den i) (hd i))

theorem exponentialProposal_progress (n : Nat) (hn : 0 < n)
    (num den : Fin n → Nat) (hd : ∀ i, 0 < den i) :
    Progress (fun _ : Unit => exponentialProposal n hn num den hd) := by
  intro _ c t d h
  exact bind_left_consumes (uniformBelowRetry n hn)
    (fun i => map (fun b => if b then Sum.inl i else Sum.inr ())
      (expCoin (num i) (den i) (hd i)))
    (uniformBelowRetry_consumes n hn) c (Sum.inr t : Sum (Fin n) Unit) d
    (by change (exponentialProposal n hn num den hd).run c = some (.inr t,d) at h; simpa only [exponentialProposal] using h)

theorem exponentialProposal_normalized (n : Nat) (hn : 0 < n)
    (num den : Fin n → Nat) (hd : ∀ i, 0 < den i) :
    (exponentialProposal n hn num den hd).Normalized :=
  normalized_bind _ _ (uniformBelowRetry_normalized n hn) fun i =>
    map_normalized _ _ (expCoin_normalized (num i) (den i) (hd i))

theorem exponentialProposal_accept (n : Nat) (hn : 0 < n)
    (num den : Fin n → Nat) (hd : ∀ i, 0 < den i) (a : Fin n) :
    (exponentialProposal n hn num den hd).law (.inl a) =
      (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (-(num a : ℝ)/(den a : ℝ))) := by
  classical
  unfold exponentialProposal
  rw [law_bind, tsum_eq_single a]
  · rw [uniformBelowRetry_law]
    congr 1
    unfold map
    rw [law_bind, tsum_fintype, Fintype.sum_bool]
    simp [law_pure, expCoin_true]
  · intro i hi
    unfold map
    rw [law_bind, tsum_fintype, Fintype.sum_bool]
    simp [law_pure, Ne.symm hi]

private theorem exponentialProposal_reject_lt (n : Nat) (hn : 0 < n)
    (num den : Fin n → Nat) (hd : ∀ i, 0 < den i) :
    (exponentialProposal n hn num den hd).law (.inr ()) < 1 := by
  let p := exponentialProposal n hn num den hd
  let a := ∑' i : Fin n, p.law (.inl i)
  let r := p.law (.inr ())
  have hs : a + r = 1 := by
    have h := exponentialProposal_normalized n hn num den hd
    change (∑' z, p.law z) = 1 at h
    rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable] at h
    simpa [a,r] using h
  have hp : 0 < p.law (.inl ⟨0,hn⟩) := by
    have hf : p.law (.inl ⟨0,hn⟩) ≠ ∞ :=
      ne_top_of_le_ne_top (by simp) (law_le_one p _)
    apply (ENNReal.toReal_lt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞) hf).1
    rw [ENNReal.toReal_zero]
    change 0 < ((exponentialProposal n hn num den hd).law (.inl ⟨0,hn⟩)).toReal
    rw [exponentialProposal_accept, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    positivity
  have ha : 0 < a := hp.trans_le (le_tsum (fun i => p.law (.inl i)) ⟨0,hn⟩)
  have haf : a ≠ ∞ := ne_top_of_le_ne_top (by simp)
    ((le_self_add : a ≤ a+r).trans_eq hs)
  have hrf : r ≠ ∞ := ne_top_of_le_ne_top (by simp) (law_le_one p (.inr ()))
  have he := congrArg ENNReal.toReal hs
  rw [ENNReal.toReal_add haf hrf, ENNReal.toReal_one] at he
  have hap := (ENNReal.toReal_lt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞) haf).2 ha
  simp only [ENNReal.toReal_zero] at hap
  apply (ENNReal.toReal_lt_toReal hrf (by simp)).1
  simp only [ENNReal.toReal_one]
  linarith

/-- Independent uniform proposals, retried on rejection. All finite
    gaps give positive acceptance probabilities. -/
def exponentialChoice (n : Nat) (hn : 0 < n)
    (num den : Fin n → Nat) (hd : ∀ i, 0 < den i) : Sampler (Fin n) :=
  retry (exponentialProposal n hn num den hd)
    (exponentialProposal_progress n hn num den hd)

theorem exponentialChoice_normalized (n : Nat) (hn : 0 < n)
    (num den : Fin n → Nat) (hd : ∀ i, 0 < den i) :
    (exponentialChoice n hn num den hd).Normalized :=
  retry_normalized _ _ (exponentialProposal_normalized n hn num den hd)
    (exponentialProposal_reject_lt n hn num den hd)

/-- The normalized law is proportional to the exact exponential weights.
    No approximate exponentials or probability table are computed. -/
theorem exponentialChoice_proportional (n : Nat) (hn : 0 < n)
    (num den : Fin n → Nat) (hd : ∀ i, 0 < den i) :
    ∃ c : ℝ, 0 < c ∧ ∀ i,
      ((exponentialChoice n hn num den hd).law i).toReal =
        c * Real.exp (-(num i : ℝ)/(den i : ℝ)) := by
  let p := exponentialProposal n hn num den hd
  have hr := exponentialProposal_reject_lt n hn num den hd
  have hrf : p.law (.inr ()) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one p (.inr ()))
  have hr' := (ENNReal.toReal_lt_toReal hrf (by simp : (1 : ℝ≥0∞) ≠ ∞)).2 hr
  rw [ENNReal.toReal_one] at hr'
  have hpos : 0 < 1 - (p.law (.inr ())).toReal := by linarith
  refine ⟨(n : ℝ)⁻¹/(1 - (p.law (.inr ())).toReal), by positivity, ?_⟩
  intro i
  unfold exponentialChoice
  rw [retry_law _ _ hr, exponentialProposal_accept, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  change (n : ℝ)⁻¹ * Real.exp (-(num i : ℝ)/(den i : ℝ)) /
    (1 - (p.law (.inr ())).toReal) = _
  ring

/-- The exponential mechanism's privacy loss is bounded by the range of
    the changes in its log weights, not their absolute magnitudes.
    Cross-multiplication and normalization eliminate the partition functions. -/
theorem exponentialChoice_range (n : Nat) (hn : 0 < n)
    (num den num' den' : Fin n → Nat)
    (hd : ∀ i, 0 < den i) (hd' : ∀ i, 0 < den' i)
    (D : ℝ)
    (hRange : ∀ i j,
      (-(num i : ℝ)/(den i : ℝ) - (-(num' i : ℝ)/(den' i : ℝ))) -
      (-(num j : ℝ)/(den j : ℝ) - (-(num' j : ℝ)/(den' j : ℝ))) ≤ D)
    (event : Fin n → Bool) :
    Law.mass (exponentialChoice n hn num den hd).law event ≤
      ENNReal.ofReal (Real.exp D) *
        Law.mass (exponentialChoice n hn num' den' hd').law event := by
  let p := exponentialChoice n hn num den hd
  let q := exponentialChoice n hn num' den' hd'
  let u (i : Fin n) : ℝ := -(num i : ℝ)/(den i : ℝ)
  let v (i : Fin n) : ℝ := -(num' i : ℝ)/(den' i : ℝ)
  let c := ENNReal.ofReal (Real.exp D)
  obtain ⟨a, ha, hp⟩ := exponentialChoice_proportional n hn num den hd
  obtain ⟨b, hb, hq⟩ := exponentialChoice_proportional n hn num' den' hd'
  change ∀ i, (p.law i).toReal = a * Real.exp (u i) at hp
  change ∀ i, (q.law i).toReal = b * Real.exp (v i) at hq
  have hf (s : Sampler (Fin n)) (i : Fin n) : s.law i ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one s i)
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hcross (i j : Fin n) : p.law i * q.law j ≤ c * (q.law i * p.law j) := by
    apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (hf p i) (hf q j))
      (ENNReal.mul_ne_top hc (ENNReal.mul_ne_top (hf q i) (hf p j)))).1
    simp only [ENNReal.toReal_mul, hp, hq]
    change (a * Real.exp (u i)) * (b * Real.exp (v j)) ≤
      (ENNReal.ofReal (Real.exp D)).toReal * ((b * Real.exp (v i)) * (a * Real.exp (u j)))
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    have hr : u i - v i - (u j - v j) ≤ D := hRange i j
    calc
      _ = (a*b) * Real.exp (u i + v j) := by rw [Real.exp_add]; ring
      _ ≤ (a*b) * Real.exp (D + (v i + u j)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = _ := by rw [Real.exp_add, Real.exp_add (v i) (u j)]; ring
  have hpSum : (∑' j, p.law j) = 1 :=
    exponentialChoice_normalized n hn num den hd
  have hqSum : (∑' j, q.law j) = 1 :=
    exponentialChoice_normalized n hn num' den' hd'
  change Law.mass p.law event ≤ c * Law.mass q.law event
  apply Law.mass_le_mul
  intro i
  calc
    p.law i = ∑' j, p.law i * q.law j := by
      rw [ENNReal.tsum_mul_left, hqSum, mul_one]
    _ ≤ ∑' j, (c * q.law i) * p.law j :=
      tsum_le_tsum (fun j => by simpa only [mul_assoc] using hcross i j)
    _ = c * q.law i := by rw [ENNReal.tsum_mul_left, hpSum, mul_one]

end OpenDP.Compact.Sampler
