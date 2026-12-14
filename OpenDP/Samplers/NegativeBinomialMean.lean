module

public import OpenDP.Samplers.NegativeBinomial
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

open scoped ENNReal

namespace OpenDP.Compact.Sampler

set_option warningAsError true

/-- The proposal weights are a shifted rising factorial divided by
    (n+1)!. The real coefficient is used only in the analysis. -/
theorem negativeBinomialWeight_choose (shift den : Nat) (hd : 0 < den) (n : Nat) :
    (negativeBinomialWeight shift den n).toReal =
      Ring.choose ((shift : ℝ)/(den : ℝ)-1+n) n / (n+1 : ℝ) := by
  let eta : ℝ := (shift : ℝ)/(den : ℝ)-1
  have hd' : (0 : ℝ) < den := by exact_mod_cast hd
  change _ = Ring.choose (eta+n) n / (n+1 : ℝ)
  induction n with
  | zero => simp [negativeBinomialWeight]
  | succ n ih =>
    have h := Ring.choose_smul_choose (eta+(n+1 : Nat)) (n := n+1) (k := 1) (by omega)
    have hchoose : (n+1 : ℝ)*Ring.choose (eta+(n+1 : Nat)) (n+1) =
        (eta+(n+1 : Nat))*Ring.choose (eta+n) n := by
      simpa [Nat.choose_one_right,nsmul_eq_mul,Ring.choose_one_right,
        show eta+((n : ℝ)+1)-1 = eta+n by ring] using h
    have hc : Ring.choose (eta+(n+1 : Nat)) (n+1) =
        (eta+(n+1 : Nat))*Ring.choose (eta+n) n/(n+1 : ℝ) :=
      (eq_div_iff (by positivity)).2 (by linarith only [hchoose])
    rw [negativeBinomialWeight,ENNReal.toReal_mul,ENNReal.toReal_div,
      ENNReal.toReal_natCast,ENNReal.toReal_natCast,ih,hc]
    push_cast
    dsimp [eta]
    field_simp
    ring

/-- The ordinary binomial series, in a form suitable for the first
    moment of the positive repetition count. -/
theorem negativeBinomial_choose_hasSum (a q : ℝ) (hq : |q| < 1) :
    HasSum (fun n : Nat => Ring.choose (a+n-1) n*q^n) (1/(1-q)^a) := by
  have hball : q ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one,Metric.eball_ofReal]
    simpa [Real.dist_eq] using hq
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum_sub hball
  simpa [FormalMultilinearSeries.ofScalars,smul_eq_mul] using h

/-- The unnormalized first moment has a closed form, including eta=0.
    The index n corresponds to the positive count n+1. -/
theorem negativeBinomial_firstMoment_hasSum (shift den : Nat) (hd : 0 < den)
    (q : ℝ) (hq : |q| < 1) :
    HasSum (fun n : Nat => (n+1 : ℝ)*(negativeBinomialWeight shift den n).toReal*q^n)
      (1/(1-q)^((shift : ℝ)/(den : ℝ))) := by
  convert negativeBinomial_choose_hasSum ((shift : ℝ)/(den : ℝ)) q hq using 1
  funext n
  rw [negativeBinomialWeight_choose shift den hd n]
  rw [show (shift : ℝ)/(den : ℝ)-1+n = (shift : ℝ)/(den : ℝ)+n-1 by ring]
  have hn : (n+1 : ℝ) ≠ 0 := by positivity
  field_simp

/-- Removing the constant term of the binomial series yields the
    normalizer for nonzero eta. At eta=0 this identity degenerates,
    and the logarithmic series is required instead. -/
theorem negativeBinomial_normalizer_hasSum (shift den : Nat) (hd : 0 < den)
    (q : ℝ) (hq : |q| < 1) (hq0 : q ≠ 0)
    (heta : (shift : ℝ)/(den : ℝ)-1 ≠ 0) :
    HasSum (fun n : Nat => (negativeBinomialWeight shift den n).toReal*q^n)
      ((1/(1-q)^((shift : ℝ)/(den : ℝ)-1)-1) /
        (((shift : ℝ)/(den : ℝ)-1)*q)) := by
  let eta : ℝ := (shift : ℝ)/(den : ℝ)-1
  have h := negativeBinomial_choose_hasSum eta q hq
  have ht : HasSum (fun n : Nat => Ring.choose (eta+(n+1 : Nat)-1) (n+1)*q^(n+1))
      (1/(1-q)^eta-1) := by
    simpa using (hasSum_nat_add_iff' 1).2 h
  have hs := ht.mul_left (eta*q)⁻¹
  convert hs using 1
  · funext n
    have hc := Ring.choose_smul_choose (eta+n) (n := n+1) (k := n) (by omega)
    have hc' : (n+1 : ℝ)*Ring.choose (eta+n) (n+1) =
        Ring.choose (eta+n) n*eta := by
      simpa [Nat.choose_succ_self_right,nsmul_eq_mul,
        show eta+(n : ℝ)-n = eta by ring,Ring.choose_one_right] using hc
    have he : Ring.choose (eta+n) (n+1) = Ring.choose (eta+n) n*eta/(n+1 : ℝ) :=
      (eq_div_iff (by positivity)).2 (by linarith only [hc'])
    rw [negativeBinomialWeight_choose shift den hd n,
      show eta+((n+1 : Nat) : ℝ)-1 = eta+n by push_cast; ring,he,pow_succ]
    change Ring.choose (eta+n) n/(n+1 : ℝ)*q^n = _
    have he0 : eta ≠ 0 := heta
    field_simp [he0,hq0]
  · change _ = (eta*q)⁻¹*(1/(1-q)^eta-1)
    ring


/-- At eta=0 the acceptance product telescopes to 1/(n+1). -/
theorem negativeBinomialWeight_zeroShape (den : Nat) (hd : 0 < den) (n : Nat) :
    (negativeBinomialWeight den den n).toReal = 1/(n+1 : ℝ) := by
  rw [negativeBinomialWeight_choose den den hd n]
  have hd' : (den : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  rw [div_self hd',sub_self,zero_add,Ring.choose_natCast,Nat.choose_self,Nat.cast_one]

theorem negativeBinomial_normalizer_zeroShape_hasSum (den : Nat) (hd : 0 < den)
    (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    HasSum (fun n : Nat => (negativeBinomialWeight den den n).toReal*q^n)
      (-Real.log (1-q)/q) := by
  have hcomplex : ‖(q : ℂ)‖ < 1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq] using hq1
  have hc := Complex.hasSum_taylorSeries_neg_log' hcomplex
  have hlog : HasSum (fun n : Nat => q^(n+1)/(n+1 : ℝ)) (-Real.log (1-q)) := by
    apply Complex.hasSum_ofReal.mp
    push_cast
    rw [Complex.ofReal_log (sub_nonneg.mpr hq1.le)]
    simpa only [Complex.ofReal_sub,Complex.ofReal_one] using hc
  have h := hlog.mul_left q⁻¹
  convert h using 1
  · funext n
    rw [negativeBinomialWeight_zeroShape den hd n,pow_succ]
    field_simp [ne_of_gt hq]
  · ring


/-- A common proportionality constant cancels between the normalizer
    and first moment. Derive it from normalization of the actual sampler,
    not from a separately assumed probability mass function. -/
theorem positiveCount_expected (p : Sampler Nat) (hp : p.Normalized)
    (h0 : p.law 0 = 0) (w : Nat → ℝ) (c Z M : ℝ)
    (hlaw : ∀ n, (p.law (n+1)).toReal = c*w n)
    (hZ : HasSum w Z) (hM : HasSum (fun n : Nat => (n+1 : ℝ)*w n) M) :
    HasSum (fun n : Nat => (n : ℝ)*(p.law n).toReal) (M/Z) := by
  change (∑' n, p.law n) = 1 at hp
  have hfinite (n : Nat) : p.law n ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one p n)
  have htotal := ENNReal.hasSum_toReal (f := p.law) (by rw [hp]; simp)
  rw [← ENNReal.tsum_toReal_eq hfinite,hp,ENNReal.toReal_one] at htotal
  have htail : HasSum (fun n : Nat => (p.law (n+1)).toReal) 1 := by
    simpa [h0] using (hasSum_nat_add_iff' 1).2 htotal
  have hscaled : HasSum (fun n : Nat => (p.law (n+1)).toReal) (c*Z) := by
    simpa only [hlaw] using hZ.mul_left c
  have hcZ := hscaled.unique htail
  have hZ0 : Z ≠ 0 := by
    intro hz
    simp [hz] at hcZ
  have hmean : c*M = M/Z := by
    apply (eq_div_iff hZ0).2
    calc
      c*M*Z = (c*Z)*M := by ring
      _ = M := by rw [hcZ,one_mul]
  have ht : HasSum (fun n : Nat => ((n+1 : Nat) : ℝ)*(p.law (n+1)).toReal)
      (M/Z) := by
    rw [← hmean]
    convert hM.mul_left c using 1
    funext n
    rw [hlaw,Nat.cast_succ]
    ring
  simpa using (hasSum_nat_add_iff (f := fun n : Nat => (n : ℝ)*(p.law n).toReal) 1).1 ht

/-- Convert the exponential proposal's accepted mass into the weights
    used in the analytic series. The normalization constant is shared
    across all positive counts. -/
theorem negativeBinomialExp_proportional (num rateDen shift shapeDen : Nat)
    (hr : 0 < rateDen) (hn : 0 < num) (hs : 0 < shapeDen) (hle : shift ≤ 2*shapeDen) :
    ∃ c : ℝ, ∀ n : Nat,
      ((negativeBinomialExp num rateDen shift shapeDen hr hn hs).law (n+1)).toReal =
        c*((negativeBinomialWeight shift shapeDen n).toReal*
          (Real.exp (-(num : ℝ)/(rateDen : ℝ)))^n) := by
  refine ⟨((laplaceMagnitude rateDen num hr hn).law 0).toReal /
      (1-((negativeBinomialTrial (laplaceMagnitude rateDen num hr hn) shift shapeDen hs).law
        (.inr ())).toReal),?_⟩
  intro n
  rw [negativeBinomialExp_law num rateDen shift shapeDen hr hn hs hle,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  ring


/-- Expected count at a nonzero shape, stated directly in terms of the
    exact exponential rate passed to the executable sampler. -/
theorem negativeBinomialExp_mean_nonzero (num rateDen shift shapeDen : Nat)
    (hr : 0 < rateDen) (hn : 0 < num) (hs : 0 < shapeDen) (hle : shift ≤ 2*shapeDen)
    (heta : (shift : ℝ)/(shapeDen : ℝ)-1 ≠ 0) :
    let q := Real.exp (-(num : ℝ)/(rateDen : ℝ))
    let eta := (shift : ℝ)/(shapeDen : ℝ)-1
    HasSum (fun n : Nat => (n : ℝ)*
      ((negativeBinomialExp num rateDen shift shapeDen hr hn hs).law n).toReal)
      (eta*q/((1-q)*(1-(1-q)^eta))) := by
  dsimp only
  let q := Real.exp (-(num : ℝ)/(rateDen : ℝ))
  let eta := (shift : ℝ)/(shapeDen : ℝ)-1
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    dsimp [q]
    rw [← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hn)) (by exact_mod_cast hr)
  have habs : |q| < 1 := by rwa [abs_of_pos hq]
  obtain ⟨c,hc⟩ := negativeBinomialExp_proportional num rateDen shift shapeDen hr hn hs hle
  have h := positiveCount_expected _
    (negativeBinomialExp_normalized num rateDen shift shapeDen hr hn hs hle)
    (negativeBinomialExp_zero num rateDen shift shapeDen hr hn hs hle)
    _ c _ _ hc
    (negativeBinomial_normalizer_hasSum shift shapeDen hs q habs (ne_of_gt hq) heta)
    (by simpa only [mul_assoc] using negativeBinomial_firstMoment_hasSum shift shapeDen hs q habs)
  have hg : 0 < 1-q := sub_pos.mpr hq1
  have hp : 0 < (1-q)^eta := Real.rpow_pos_of_pos hg _
  have hpow : (1-q)^((shift : ℝ)/(shapeDen : ℝ)) = (1-q)^eta*(1-q) := by
    rw [show (shift : ℝ)/(shapeDen : ℝ) = eta+1 by dsimp [eta]; ring,
      Real.rpow_add hg,Real.rpow_one]
  rw [hpow] at h
  have he : 1/( (1-q)^eta*(1-q)) / ((1/(1-q)^eta-1)/(eta*q)) =
      eta*q/((1-q)*(1-(1-q)^eta)) := by
    have hne : (1-q)^eta ≠ 1 := by
      intro hh
      have hz : Real.log ((1-q)^eta) = 0 := by rw [hh,Real.log_one]
      rw [Real.log_rpow hg] at hz
      rcases mul_eq_zero.mp hz with hh' | hh'
      · exact heta hh'
      · exact (ne_of_lt (Real.log_neg hg (by linarith))) hh'
    have hne' : 1/(1-q)^eta-1 ≠ 0 := by
      intro hh
      apply hne
      have hh' : 1/(1-q)^eta = 1 := by linarith
      have := (div_eq_iff (ne_of_gt hp)).mp hh'
      linarith
    field_simp [ne_of_gt hg,ne_of_gt hp,ne_of_gt hq,heta,hne',sub_ne_zero.mpr (Ne.symm hne)]
  rw [he] at h
  exact h

theorem negativeBinomialExp_mean_zero (num rateDen shapeDen : Nat)
    (hr : 0 < rateDen) (hn : 0 < num) (hs : 0 < shapeDen) :
    let q := Real.exp (-(num : ℝ)/(rateDen : ℝ))
    HasSum (fun n : Nat => (n : ℝ)*
      ((negativeBinomialExp num rateDen shapeDen shapeDen hr hn hs).law n).toReal)
      (-q/((1-q)*Real.log (1-q))) := by
  dsimp only
  let q := Real.exp (-(num : ℝ)/(rateDen : ℝ))
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    dsimp [q]
    rw [← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hn)) (by exact_mod_cast hr)
  have habs : |q| < 1 := by rwa [abs_of_pos hq]
  have hle : shapeDen ≤ 2*shapeDen := by omega
  obtain ⟨c,hc⟩ := negativeBinomialExp_proportional num rateDen shapeDen shapeDen hr hn hs hle
  have h := positiveCount_expected _
    (negativeBinomialExp_normalized num rateDen shapeDen shapeDen hr hn hs hle)
    (negativeBinomialExp_zero num rateDen shapeDen shapeDen hr hn hs hle)
    _ c _ _ hc
    (negativeBinomial_normalizer_zeroShape_hasSum shapeDen hs q hq hq1)
    (by simpa only [mul_assoc] using negativeBinomial_firstMoment_hasSum shapeDen shapeDen hs q habs)
  have hd : (shapeDen : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hs
  rw [div_self hd,Real.rpow_one] at h
  change HasSum _ (-q/((1-q)*Real.log (1-q)))
  convert h using 1
  have hg : 0 < 1-q := sub_pos.mpr hq1
  have hl : Real.log (1-q) ≠ 0 := ne_of_lt (Real.log_neg hg (by linarith))
  field_simp [ne_of_gt hq,ne_of_gt hg,hl]

end OpenDP.Compact.Sampler
