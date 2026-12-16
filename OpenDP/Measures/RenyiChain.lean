module

public import OpenDP.Measures
public import OpenDP.Measures.BoundedRange
public meta import Mathlib.Analysis.MeanInequalities
public meta import Mathlib.MeasureTheory.Integral.MeanInequalities
public meta import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Two composition rules for unlogged Rényi moments with real parameters.

`renyi_chain` is the Hölder chain (PRIVACY.md Lemma 5.3): moment bounds with
parameters `s₁²` and `s₂²` along `p → q → r` give `(s₁ + s₂)²` along `p → r`.
`renyi_failure` is the common-failure lemma (Lemma 5.5). -/

open scoped ENNReal
open MeasureTheory

namespace OpenDP

set_option warningAsError true

/-- Integrating over a rounding cell contracts its contribution to the
    Renyi moment. Zero-mass cells contribute zero, even at negative
    exponents. This lemma requires strictly positive finite densities,
    as supplied by Gaussian noise. -/
theorem cellMoment (mu : Measure ℝ) (f g : ℝ → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g)
    (hg0 : ∀ z, g z ≠ 0) (hgt : ∀ z, g z ≠ ∞)
    (alpha : ℝ) (ha : 1 < alpha)
    (hQ : lintegral mu g ≠ ∞) :
    (lintegral mu f)^alpha * (lintegral mu g)^(1-alpha) ≤
      lintegral mu (fun z => (f z)^alpha*(g z)^(1-alpha)) := by
  let m (z : ℝ) := (f z)^alpha*(g z)^(1-alpha)
  let P := lintegral mu f
  let Q := lintegral mu g
  let M := lintegral mu m
  have hα : 0 < alpha := by linarith
  have hβ : 0 ≤ 1-1/alpha := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ hα).2 (by linarith)
  have hm : Measurable m := (hf.pow_const _).mul (hg.pow_const _)
  have he (z : ℝ) : (m z)^(1/alpha)*(g z)^(1-1/alpha) = f z := by
    dsimp [m]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul,mul_assoc,← ENNReal.rpow_add _ _ (hg0 z) (hgt z)]
    have h1 : alpha*(1/alpha) = 1 := by field_simp
    have h2 : (1-alpha)*(1/alpha)+(1-1/alpha) = 0 := by field_simp; ring
    rw [h1,h2,ENNReal.rpow_one,ENNReal.rpow_zero,mul_one]
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := mu) hm.aemeasurable hg.aemeasurable
    (show 0 ≤ 1/alpha by positivity) hβ (by ring : 1/alpha+(1-1/alpha) = 1)
  simp_rw [he] at h
  change P ≤ M^(1/alpha)*Q^(1-1/alpha) at h
  have hp := (ENNReal.rpow_le_rpow_iff hα).2 h
  rw [ENNReal.mul_rpow_of_nonneg _ _ hα.le,← ENNReal.rpow_mul,← ENNReal.rpow_mul,
    show (1/alpha)*alpha = 1 by field_simp,
    show (1-1/alpha)*alpha = alpha-1 by field_simp,
    ENNReal.rpow_one] at hp
  change P^alpha*Q^(1-alpha) ≤ M
  by_cases hQ0 : Q = 0
  · rw [hQ0,ENNReal.zero_rpow_of_pos (show 0 < alpha-1 by linarith),mul_zero] at hp
    rw [le_antisymm hp bot_le,zero_mul]
    exact bot_le
  · calc
      _ ≤ (M*Q^(alpha-1))*Q^(1-alpha) := mul_le_mul' hp le_rfl
      _ = M := by
        rw [mul_assoc,← ENNReal.rpow_add _ _ hQ0 hQ,
          show alpha-1+(1-alpha) = 0 by ring,ENNReal.rpow_zero,mul_one]

/-- A Rényi moment bounded by `exp(ρ α (α-1))` is finite, so the first law is
    absolutely continuous with respect to the second. -/
theorem renyi_abs_cont (p q : Law (Fin n)) (ρ : ℝ)
    (h : ∀ β : ℝ, 1 < β → (∑' i, p i ^ β * q i ^ (1-β)) ≤ ENNReal.ofReal (Real.exp (ρ*β*(β-1))))
    (i : Fin n) (hq : q i = 0) : p i = 0 := by
  by_contra hp
  have h2 := h 2 (by norm_num)
  have hi : p i ^ (2:ℝ) * q i ^ (1-(2:ℝ)) = ∞ := by
    rw [hq,ENNReal.zero_rpow_of_neg (by norm_num)]
    exact ENNReal.mul_top (by simpa using hp)
  have : (∞ : ℝ≥0∞) ≤ ∑' i, p i ^ (2:ℝ) * q i ^ (1-(2:ℝ)) := hi ▸ le_tsum (fun i => p i ^ (2:ℝ) * q i ^ (1-(2:ℝ))) i
  exact ENNReal.ofReal_ne_top (top_le_iff.mp (this.trans h2))

/-- Lemma 5.3 (Hölder chain) for laws on a finite type with finite masses. -/
theorem renyi_chain (p q r : Law (Fin n)) (s₁ s₂ : ℝ) (h₁ : 0 < s₁) (h₂ : 0 < s₂)
    (hqt : ∀ i, q i ≠ ∞)
    (hpq : ∀ β : ℝ, 1 < β →
      (∑' i, p i ^ β * q i ^ (1-β)) ≤ ENNReal.ofReal (Real.exp (s₁^2*β*(β-1))))
    (hqr : ∀ β : ℝ, 1 < β →
      (∑' i, q i ^ β * r i ^ (1-β)) ≤ ENNReal.ofReal (Real.exp (s₂^2*β*(β-1))))
    (α : ℝ) (hα : 1 < α) :
    (∑' i, p i ^ α * r i ^ (1-α)) ≤ ENNReal.ofReal (Real.exp ((s₁+s₂)^2*α*(α-1))) := by
  set x := (α-1)*s₂/(α*s₁)
  have hx : 0 < x := by positivity
  set P := 1 + x
  set Q := (1+x)/x
  have hP : 0 < P := by positivity
  have hQ : 0 < Q := by positivity
  have hPQ : P.HolderConjugate Q := by
    rw [Real.holderConjugate_iff]
    refine ⟨by simp only [P]; linarith,?_⟩
    simp only [P,Q]
    field_simp
  set γ := α*P
  set β := 1 + Q*(α-1)
  have hγ : 1 < γ := by simp only [γ,P]; nlinarith
  have hβ : 1 < β := by simp only [β]; nlinarith
  -- Pointwise factorization through `q`.
  let f (i : Fin n) := p i ^ α * q i ^ (-(β/Q))
  let g (i : Fin n) := q i ^ (β/Q) * r i ^ (1-α)
  have hfP (i : Fin n) : f i ^ P = p i ^ γ * q i ^ (1-γ) := by
    simp only [f]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hP.le,← ENNReal.rpow_mul,← ENNReal.rpow_mul]
    congr 2
    simp only [β,γ,Q,P]
    field_simp
    ring
  have hgQ (i : Fin n) : g i ^ Q = q i ^ β * r i ^ (1-β) := by
    simp only [g]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hQ.le,← ENNReal.rpow_mul,← ENNReal.rpow_mul]
    congr 2
    · field_simp
    · simp only [β]; ring
  have hpt' (i : Fin n) : p i ^ α * r i ^ (1-α) ≤ f i * g i := by
    by_cases hq0 : q i = 0
    · have hp0 := renyi_abs_cont p q _ (fun β hb => hpq β hb) i hq0
      rw [hp0,ENNReal.zero_rpow_of_pos (by linarith),zero_mul]
      exact bot_le
    · apply le_of_eq
      simp only [f,g]
      rw [mul_assoc,← mul_assoc (q i ^ _),← ENNReal.rpow_add _ _ hq0 (hqt i),neg_add_cancel,
        ENNReal.rpow_zero,one_mul]
  have hfp := hpq γ hγ
  have hgq := hqr β hβ
  simp only [tsum_fintype] at hfp hgq ⊢
  calc ∑ i, p i ^ α * r i ^ (1-α) ≤ ∑ i, f i * g i := Finset.sum_le_sum fun i _ => hpt' i
    _ ≤ (∑ i, f i ^ P) ^ (1/P) * (∑ i, g i ^ Q) ^ (1/Q) := ENNReal.inner_le_Lp_mul_Lq _ f g hPQ
    _ ≤ (ENNReal.ofReal (Real.exp (s₁^2*γ*(γ-1)))) ^ (1/P) *
          (ENNReal.ofReal (Real.exp (s₂^2*β*(β-1)))) ^ (1/Q) := by
      simp only [hfP,hgQ]
      gcongr
    _ = ENNReal.ofReal (Real.exp ((s₁+s₂)^2*α*(α-1))) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by positivity),
        ← Real.exp_mul,← Real.exp_mul,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      congr 2
      simp only [γ,β,P,Q,x]
      field_simp
      ring

/-- Lemma 5.5: a failure outcome with the same probability under both laws
    costs nothing, as long as the success moment bound is at least one. -/
theorem renyi_failure (P Q : Law (Option X)) (p q : Law X) (f Λ E : ℝ≥0∞)
    (hf : f ≠ ∞) (hΛ : Λ ≠ ∞) (hqt : ∀ x, q x ≠ ∞) (htot : f + Λ ≤ 1) (hE : 1 ≤ E)
    (hPn : P none = f) (hQn : Q none = f)
    (hPs : ∀ x, P (some x) = Λ * p x) (hQs : ∀ x, Q (some x) = Λ * q x)
    (α : ℝ) (hα : 1 < α) (hm : (∑' x, p x ^ α * q x ^ (1-α)) ≤ E) :
    (∑' o, P o ^ α * Q o ^ (1-α)) ≤ E := by
  have hsplit := (Equiv.optionEquivSumPUnit.{0} X).symm.tsum_eq (fun o => P o ^ α * Q o ^ (1-α))
  rw [← hsplit,Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  have hself (a : ℝ≥0∞) (ha : a ≠ ∞) : a ^ α * a ^ (1-α) = a := by
    by_cases h0 : a = 0
    · rw [h0,ENNReal.zero_rpow_of_pos (by linarith),zero_mul]
    · rw [← ENNReal.rpow_add _ _ h0 ha,add_sub_cancel,ENNReal.rpow_one]
  have hsome (x : X) : P (some x) ^ α * Q (some x) ^ (1-α) = Λ * (p x ^ α * q x ^ (1-α)) := by
    rw [hPs,hQs,ENNReal.mul_rpow_of_nonneg _ _ (by linarith),
      ENNReal.mul_rpow_of_ne_top hΛ (hqt x)]
    · calc Λ ^ α * p x ^ α * (Λ ^ (1-α) * q x ^ (1-α))
          = (Λ ^ α * Λ ^ (1-α)) * (p x ^ α * q x ^ (1-α)) := by ring
        _ = _ := by rw [hself Λ hΛ]
  simp only [Equiv.optionEquivSumPUnit_symm_inl,Equiv.optionEquivSumPUnit_symm_inr,hsome,
    ENNReal.tsum_mul_left,hPn,hQn,hself f hf,tsum_fintype,Finset.univ_unique,Finset.sum_singleton]
  calc Λ * (∑' x, p x ^ α * q x ^ (1-α)) + f ≤ Λ * E + f * E := by
        gcongr
        exact le_mul_of_one_le_right' hE
    _ = (f + Λ) * E := by ring
    _ ≤ 1 * E := by gcongr
    _ = E := one_mul E

/-- Lemma 5.2 in ratio form: if `r q ≤ c p ≤ q` pointwise, the log-likelihood ratio
    has width `-log r`, and both moments are bounded with parameter `(log r)²/8`. -/
theorem ratio_moment (p q : Law (Fin n)) (hp : p.IsProbability) (hq : q.IsProbability)
    (r c : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (hc : 0 < c)
    (hrat : ∀ i, r * (q i).toReal ≤ c * (p i).toReal ∧ c * (p i).toReal ≤ (q i).toReal)
    (α : ℝ) (hα : 1 < α) :
    (∑' i, p i ^ α * q i ^ (1-α)) ≤ ENNReal.ofReal (Real.exp ((Real.log r)^2/8*α*(α-1))) ∧
      (∑' i, q i ^ α * p i ^ (1-α)) ≤ ENNReal.ofReal (Real.exp ((Real.log r)^2/8*α*(α-1))) := by
  have hw : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr.le hr1)
  have hsq : (-Real.log r)^2 = (Real.log r)^2 := neg_sq _
  have hpos (i : Fin n) (hb : (q i).toReal ≠ 0) :
      0 < (p i).toReal ∧ 0 < (q i).toReal ∧
        Real.log r ≤ Real.log (c * (p i).toReal / (q i).toReal) ∧
          Real.log (c * (p i).toReal / (q i).toReal) ≤ 0 := by
    have hb' : 0 < (q i).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hb)
    obtain ⟨h1,h2⟩ := hrat i
    have ha : 0 < (p i).toReal := by
      have := mul_pos hr hb'
      exact pos_of_mul_pos_right (lt_of_lt_of_le this h1) hc.le
    refine ⟨ha,hb',Real.log_le_log hr ?_,Real.log_nonpos (by positivity) ?_⟩
    · rw [le_div_iff₀ hb']; exact h1
    · rw [div_le_one hb']; exact h2
  have hzero (i : Fin n) (hb : (q i).toReal = 0) : (p i).toReal = 0 := by
    obtain ⟨_,h2⟩ := hrat i
    rw [hb] at h2
    exact le_antisymm (by nlinarith [ENNReal.toReal_nonneg (a := p i)]) ENNReal.toReal_nonneg
  have hlog (i : Fin n) (hb : (q i).toReal ≠ 0) :
      Real.log (p i).toReal - Real.log (q i).toReal =
        Real.log (c * (p i).toReal / (q i).toReal) - Real.log c := by
    obtain ⟨ha,hb',_,_⟩ := hpos i hb
    rw [Real.log_div (by positivity) hb'.ne',Real.log_mul hc.ne' ha.ne']
    ring
  constructor
  · let loss (i : Fin n) : ℝ := if (q i).toReal = 0 then Real.log r - Real.log c
      else Real.log (p i).toReal - Real.log (q i).toReal
    have h := boundedRange_moment p q hp hq loss (Real.log r - Real.log c) (-Real.log r) hw
      (fun i => by
        simp only [loss]
        split
        · constructor <;> linarith
        · rename_i hb
          obtain ⟨_,_,h3,h4⟩ := hpos i hb
          rw [hlog i hb]
          constructor <;> linarith)
      (fun i => by
        simp only [loss]
        split
        · rename_i hb
          rw [hb,hzero i hb,zero_mul]
        · rename_i hb
          obtain ⟨ha,hb',_,_⟩ := hpos i hb
          rw [neg_sub,Real.exp_sub,Real.exp_log hb',Real.exp_log ha]
          field_simp) α hα
    rwa [hsq] at h
  · let loss (i : Fin n) : ℝ := if (q i).toReal = 0 then Real.log c
      else Real.log (q i).toReal - Real.log (p i).toReal
    have h := boundedRange_moment q p hq hp loss (Real.log c) (-Real.log r) hw
      (fun i => by
        simp only [loss]
        split
        · constructor <;> linarith
        · rename_i hb
          obtain ⟨_,_,h3,h4⟩ := hpos i hb
          have := hlog i hb
          constructor <;> linarith)
      (fun i => by
        simp only [loss]
        split
        · rename_i hb
          rw [hzero i hb,hb,zero_mul]
        · rename_i hb
          obtain ⟨ha,hb',_,_⟩ := hpos i hb
          rw [neg_sub,Real.exp_sub,Real.exp_log hb',Real.exp_log ha]
          field_simp) α hα
    rwa [hsq] at h

end OpenDP
