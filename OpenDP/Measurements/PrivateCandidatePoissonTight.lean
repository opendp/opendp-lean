module

public import OpenDP.Measurements.PrivateCandidatePoisson
public import OpenDP.Measurements.PrivateCandidateWeight
public import OpenDP.Measurements.PrivateCandidatePure
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Logic.Equiv.Option

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

theorem poissonCount_derivative (num den : Nat) (hd : 0 < den) (t : ℝ) :
    HasSum (fun n : Nat => (n+1 : ℝ)*((Sampler.poissonCount num den hd).law (n+1)).toReal*t^n)
      (((num : ℝ)/den)*Real.exp (((num : ℝ)/den)*(t-1))) := by
  let m : ℝ := (num : ℝ)/den
  have h := (Sampler.poissonCount_pgf num den hd t).mul_left m
  convert h using 1
  funext n
  rw [Sampler.poissonCount_law,Sampler.poissonCount_law,Nat.factorial_succ,pow_succ]
  push_cast
  dsimp [m]
  field_simp

private theorem expIntegral_pos (f : ℝ → ℝ) (hf : Continuous f) :
    0 < ∫ t in (0 : ℝ)..1, Real.exp (f t) :=
  intervalIntegral.integral_pos (by norm_num) (Real.continuous_exp.comp hf).continuousOn
    (fun _ _ => Real.exp_nonneg _) ⟨0,by norm_num,Real.exp_pos _⟩

/-- Weighted AM-GM integrates the pointwise bound along the two tie
    intervals without introducing any random tie-breakers. -/
theorem expIntegral_moment_le (a k : ℝ) (ha : 1 < a) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, a*f t+(1-a)*g t ≤ k) :
    (∫ t in (0 : ℝ)..1, Real.exp (f t))^a *
      (∫ t in (0 : ℝ)..1, Real.exp (g t))^(1-a) ≤ Real.exp k := by
  let F := ∫ t in (0 : ℝ)..1, Real.exp (f t)
  let G := ∫ t in (0 : ℝ)..1, Real.exp (g t)
  let r := (a-1)/a
  have ha0 : 0 < a := by linarith
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := (div_le_one ha0).2 (by linarith)
  have hra : r*a = a-1 := by dsimp [r]; field_simp
  have hF : 0 < F := expIntegral_pos f hf
  have hG : 0 < G := expIntegral_pos g hg
  have hfi := (Real.continuous_exp.comp hf).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have hgi := (Real.continuous_exp.comp hg).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      Real.exp (f t)*G^(1-r) ≤ Real.exp (k/a)*(r*Real.exp (g t)+(1-r)*G) := by
    have hlin : f t ≤ k/a+r*g t := by
      rw [show k/a+r*g t = (k+(a-1)*g t)/a by
        dsimp [r]
        ring]
      apply (le_div_iff₀ ha0).2
      linarith [h t ht]
    have hex := Real.exp_le_exp.mpr hlin
    rw [Real.exp_add,mul_comm r (g t),Real.exp_mul] at hex
    calc
      _ ≤ (Real.exp (k/a)*(Real.exp (g t))^r)*G^(1-r) :=
        mul_le_mul_of_nonneg_right hex (Real.rpow_nonneg hG.le _)
      _ = Real.exp (k/a)*((Real.exp (g t))^r*G^(1-r)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.geom_mean_le_arith_mean2_weighted hr (sub_nonneg.mpr hr1)
          (Real.exp_nonneg _) hG.le (by ring)) (Real.exp_nonneg _)
  have hi := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (hfi.mul_const (G^(1-r)))
    ((hgi.const_mul r).add intervalIntegrable_const |>.const_mul (Real.exp (k/a))) hpoint
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hgi.const_mul r) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at hi
  have hi' : F*G^(1-r) ≤ Real.exp (k/a)*G := by
    change F*G^(1-r) ≤ Real.exp (k/a)*(r*G+((1 : ℝ)-0) • ((1-r)*G)) at hi
    simpa only [sub_zero,one_smul,show r*G+(1-r)*G = G by ring] using hi
  have hlog := Real.log_le_log (mul_pos hF (Real.rpow_pos_of_pos hG _)) hi'
  rw [Real.log_mul hF.ne' (Real.rpow_pos_of_pos hG _).ne',Real.log_rpow hG,
    Real.log_mul (Real.exp_pos _).ne' hG.ne',Real.log_exp] at hlog
  have hfin : Real.log F*a+Real.log G*(1-a) ≤ k := by
    have hh := mul_le_mul_of_nonneg_right hlog ha0.le
    rw [add_mul,add_mul,div_mul_cancel₀ _ ha0.ne',
      show (1-r)*Real.log G*a = Real.log G by
        calc
          _ = (a-r*a)*Real.log G := by ring
          _ = Real.log G := by rw [hra]; ring] at hh
    linarith
  change F^a*G^(1-a) ≤ _
  rw [Real.rpow_def_of_pos hF,Real.rpow_def_of_pos hG,← Real.exp_add]
  exact Real.exp_le_exp.mpr hfin

/-- The derivative of the Poisson PGF gives a uniform bound on the
    nonempty maximum weights. The endpoint inequalities are sufficient
    because their logarithms interpolate linearly. -/
theorem poissonWeight_moment_le (num den : Nat) (hd : 0 < den) (hn : 0 < num)
    (a delta : ℝ) (ha : 1 < a) (lp up lq uq : ℝ≥0∞)
    (hp : lp ≤ up ∧ up ≤ 1) (hq : lq ≤ uq ∧ uq ≤ 1)
    (hl : (a-1)*(1-lq.toReal)-a*(1-lp.toReal) ≤ (a-1)*delta)
    (hu : (a-1)*(1-uq.toReal)-a*(1-up.toReal) ≤ (a-1)*delta) :
    let count := Sampler.poissonCount num den hd
    let m : ℝ := (num : ℝ)/den
    randomMaximumWeight count lp up ≠ ∞ ∧ randomMaximumWeight count lq uq ≠ ∞ ∧
      (randomMaximumWeight count lp up)^a*(randomMaximumWeight count lq uq)^(1-a) ≤
        ENNReal.ofReal (m*Real.exp (m*(a-1)*delta)) := by
  dsimp only
  let count := Sampler.poissonCount num den hd
  let m : ℝ := (num : ℝ)/den
  have hm : 0 < m := by dsimp [m]; positivity
  have hderiv (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasSum (fun n : Nat => (n+1 : ℝ)*(count.law (n+1)).toReal*t^n)
        (m*Real.exp (m*(t-1))) := poissonCount_derivative num den hd t
  obtain ⟨hpf,hpi⟩ := randomMaximumWeight_integral count lp up hp.1 hp.2 _ hderiv
  obtain ⟨hqf,hqi⟩ := randomMaximumWeight_integral count lq uq hq.1 hq.2 _ hderiv
  let f : ℝ → ℝ := fun t => m*(lp.toReal+(up.toReal-lp.toReal)*t-1)
  let g : ℝ → ℝ := fun t => m*(lq.toReal+(uq.toReal-lq.toReal)*t-1)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hbound := expIntegral_moment_le a (m*(a-1)*delta) ha f g hf hg (fun t ht => by
    have h0 := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr ht.2)
    have h1 := mul_le_mul_of_nonneg_right hu ht.1
    have h := add_le_add h0 h1
    dsimp [f,g]
    have h' := mul_le_mul_of_nonneg_left h hm.le
    nlinarith only [h'])
  change (randomMaximumWeight count lp up).toReal =
    ∫ t in (0 : ℝ)..1, m*Real.exp (f t) at hpi
  change (randomMaximumWeight count lq uq).toReal =
    ∫ t in (0 : ℝ)..1, m*Real.exp (g t) at hqi
  rw [intervalIntegral.integral_const_mul] at hpi hqi
  have hF := expIntegral_pos f hf
  have hG := expIntegral_pos g hg
  have hwp : 0 < (randomMaximumWeight count lp up).toReal := by rw [hpi]; positivity
  have hwq : 0 < (randomMaximumWeight count lq uq).toReal := by rw [hqi]; positivity
  have hreal : (randomMaximumWeight count lp up).toReal^a *
      (randomMaximumWeight count lq uq).toReal^(1-a) ≤ m*Real.exp (m*(a-1)*delta) := by
    rw [hpi,hqi,Real.mul_rpow hm.le hF.le,Real.mul_rpow hm.le hG.le]
    calc
      _ = (m^a*m^(1-a))*((∫ t in (0 : ℝ)..1, Real.exp (f t))^a *
          (∫ t in (0 : ℝ)..1, Real.exp (g t))^(1-a)) := by ring
      _ = m*((∫ t in (0 : ℝ)..1, Real.exp (f t))^a *
          (∫ t in (0 : ℝ)..1, Real.exp (g t))^(1-a)) := by
        rw [← Real.rpow_add hm,show a+(1-a)=1 by ring,Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hbound hm.le
  have h := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hwp.le _),
    ← ENNReal.ofReal_rpow_of_pos hwp,← ENNReal.ofReal_rpow_of_pos hwq,
    ENNReal.ofReal_toReal hpf,ENNReal.ofReal_toReal hqf] at h
  exact ⟨hpf,hqf,h⟩

/-- Unlike a positive count, Poisson selection contributes an additional
    common atom at zero. Retain it explicitly in the moment calculation. -/
theorem poissonMaximum_tailMoment [LinearOrder S] (num den : Nat) (hd : 0 < den)
    (hn : 0 < num) (p q : Sampler A) (score : A → S) (a delta : ℝ) (ha : 1 < a)
    (htail : ∀ e : A → Bool,
      (a-1)*(1-(Law.mass q.law e).toReal)-a*(1-(Law.mass p.law e).toReal) ≤ (a-1)*delta) :
    let count := Sampler.poissonCount num den hd
    let m : ℝ := (num : ℝ)/den
    (∑' z, (randomMaximum count p score).law z^a*
      (randomMaximum count q score).law z^(1-a)) ≤
      ENNReal.ofReal (m*Real.exp (m*(a-1)*delta))*(∑' z,p.law z^a*q.law z^(1-a)) +
      ENNReal.ofReal (Real.exp (-m)) := by
  dsimp only
  let count := Sampler.poissonCount num den hd
  let m : ℝ := (num : ℝ)/den
  have hf : count.law 0 ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (Sampler.law_le_one count 0)
  have hzero : count.law 0 = ENNReal.ofReal (Real.exp (-m)) := by
    rw [← ENNReal.ofReal_toReal hf]
    simp [count,m,Sampler.poissonCount_law]
  have hnz : count.law 0 ≠ 0 := by
    rw [hzero]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  rw [← (Equiv.optionEquivSumPUnit.{0,0} A).symm.tsum_eq
    (fun z => (randomMaximum count p score).law z^a*(randomMaximum count q score).law z^(1-a))]
  rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  simp only [Equiv.optionEquivSumPUnit_symm_inl,Equiv.optionEquivSumPUnit_symm_inr,
    randomMaximum_none]
  have he : (∑' _ : PUnit, count.law 0^a*count.law 0^(1-a)) =
      ENNReal.ofReal (Real.exp (-m)) := by
    rw [tsum_eq_single PUnit.unit]
    · rw [← ENNReal.rpow_add _ _ hnz hf,show a+(1-a)=1 by ring,ENNReal.rpow_one,hzero]
    · intro x hx
      exact (hx (Subsingleton.elim _ _)).elim
  rw [he]
  apply add_le_add _ le_rfl
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro z
  let el : A → Bool := fun x => decide (score x < score z)
  let eu : A → Bool := fun x => decide (score x ≤ score z)
  let l (v : Sampler A) := Law.mass v.law el
  let u (v : Sampler A) := Law.mass v.law eu
  let w (v : Sampler A) := randomMaximumWeight count (l v) (u v)
  have hlu (v : Sampler A) : l v ≤ u v := by
    unfold l u Law.mass
    apply tsum_le_tsum
    intro x
    by_cases hx : score x < score z
    · simp [el,eu,hx,hx.le]
    · simp [el,hx]
  obtain ⟨hpf,hqf,hw⟩ := poissonWeight_moment_le num den hd hn a delta ha
    (l p) (u p) (l q) (u q) ⟨hlu p,candidateMass_le_one p eu⟩
    ⟨hlu q,candidateMass_le_one q eu⟩ (htail el) (htail eu)
  change (randomMaximum count p score).law (some z)^a *
    (randomMaximum count q score).law (some z)^(1-a) ≤ _
  rw [randomMaximum_some,randomMaximum_some]
  change (p.law z*w p)^a*(q.law z*w q)^(1-a) ≤ _
  rw [ENNReal.mul_rpow_of_ne_top (ne_top_of_le_ne_top (by simp) (Sampler.law_le_one p z)) hpf,
    ENNReal.mul_rpow_of_ne_top (ne_top_of_le_ne_top (by simp) (Sampler.law_le_one q z)) hqf]
  calc
    _ = (w p^a*w q^(1-a))*(p.law z^a*q.law z^(1-a)) := by dsimp only [w,count]; ac_rfl
    _ ≤ _ := mul_le_mul' hw le_rfl

/-- The reverse Rényi moment gives the required tail inequalities.
    No admissibility threshold on the reverse cost is needed: above
    the threshold the exponential correction simply becomes larger. -/
theorem poissonMaximum_renyiTailMoment [LinearOrder S] (num den : Nat) (hd : 0 < den)
    (hn : 0 < num) (p q : Sampler A) (score : A → S)
    (hp : p.Normalized) (hq : q.Normalized) (a er : ℝ) (ha : 1 < a)
    (hr : (∑' z,q.law z^a*p.law z^(1-a)) ≤ ENNReal.ofReal (Real.exp ((a-1)*er))) :
    let count := Sampler.poissonCount num den hd
    let m : ℝ := (num : ℝ)/den
    let delta := Real.exp ((a-1)*(er+2*Real.log ((a-1)/a))-Real.log a)
    (∑' z, (randomMaximum count p score).law z^a*
      (randomMaximum count q score).law z^(1-a)) ≤
      ENNReal.ofReal (m*Real.exp (m*(a-1)*delta))*(∑' z,p.law z^a*q.law z^(1-a)) +
      ENNReal.ofReal (Real.exp (-m)) := by
  dsimp only
  apply poissonMaximum_tailMoment num den hd hn p q score a _ ha
  intro e
  let r := (a-1)/a
  have ha0 : 0 < a := by linarith
  have hr0 : 0 < r := div_pos (by linarith) ha0
  have hc : Real.exp (-Real.log r) = a/(a-1) := by
    rw [Real.exp_neg,Real.exp_log hr0]
    dsimp [r]
    field_simp
  have h := renyiMoment_event_bound q.law p.law a (-Real.log r) ((a-1)*er) ha
    (fun z => ⟨ne_top_of_le_ne_top (by simp) (Sampler.law_le_one q z),
      ne_top_of_le_ne_top (by simp) (Sampler.law_le_one p z)⟩) hr (fun z => !e z)
  rw [hc,show (a-1)*er+renyiLogFactor a (-Real.log r) =
    (a-1)*(er+2*Real.log r)-Real.log a by unfold renyiLogFactor r; ring] at h
  have hpfin := ne_top_of_le_ne_top (by simp) (candidateMass_le_one p (fun z => !e z))
  have hmul : ENNReal.ofReal (a/(a-1))*Law.mass p.law (fun z => !e z) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hpfin
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hmul,ENNReal.ofReal_ne_top⟩) h
  rw [ENNReal.toReal_add hmul ENNReal.ofReal_ne_top,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ a/(a-1)),
    ENNReal.toReal_ofReal (Real.exp_nonneg _),
    candidateMass_complement q hq e,candidateMass_complement p hp e] at hreal
  have hh := mul_le_mul_of_nonneg_left hreal (show 0 ≤ a-1 by linarith)
  have hcancel : (a-1)*(a/(a-1)) = a := by field_simp
  rw [mul_add,← mul_assoc,hcancel] at hh
  linarith

end OpenDP
