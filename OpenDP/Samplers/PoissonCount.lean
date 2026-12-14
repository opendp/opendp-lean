module

public import OpenDP.Samplers.Geometric
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

open scoped ENNReal

namespace OpenDP.Compact.Sampler

set_option warningAsError true

/-- Exact geometric proposal with rational continuation probability. -/
def geometricRat (num den : Nat) (hd : 0 < den) : Sampler Nat :=
  geometric (bernoulliConsuming num den hd) (bernoulliConsuming_consumes num den hd)

theorem geometricRat_lt_one (num den : Nat) (hd : 0 < den) (hn : num < den) :
    (bernoulliConsuming num den hd).law true < 1 := by
  rw [bernoulliConsuming_true _ _ _ hn.le]
  have hf : (den : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hz : (den : ℝ≥0∞) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
  have h : ((num : ℝ≥0∞)/(den : ℝ≥0∞)) * (den : ℝ≥0∞) < 1 * (den : ℝ≥0∞) := by
    rw [ENNReal.div_mul_cancel hz hf,one_mul]
    exact_mod_cast hn
  exact lt_of_not_ge (fun he => not_le_of_gt h (mul_le_mul' he le_rfl))

theorem geometricRat_normalized (num den : Nat) (hd : 0 < den) (hn : num < den) :
    (geometricRat num den hd).Normalized :=
  geometric_normalized _ _ (bernoulliConsuming_normalized _ _ _ hn.le)
    (geometricRat_lt_one num den hd hn)

theorem geometricRat_law (num den : Nat) (hd : 0 < den) (hn : num < den) (k : Nat) :
    (geometricRat num den hd).law k =
      ((den-num : Nat) : ℝ≥0∞)/(den : ℝ≥0∞) * ((num : ℝ≥0∞)/(den : ℝ≥0∞))^k := by
  unfold geometricRat
  rw [geometric_law _ _ (geometricRat_lt_one num den hd hn),
    bernoulliConsuming_true _ _ _ hn.le, bernoulliConsuming_false _ _ _ hn.le]

theorem geometricRat_consumes (num den : Nat) (hd : 0 < den) :
    ∀ c k d, (geometricRat num den hd).run c = some (k,d) →
      d.view.length < c.view.length := by
  intro c k d h
  exact loop_consumes (geometricBody (bernoulliConsuming num den hd))
    (geometricProgress _ (bernoulliConsuming_consumes num den hd))
    (fun i c z d h => bind_left_consumes (bernoulliConsuming num den hd)
      (fun b => pure (if b then Sum.inr (i+1) else Sum.inl i : Sum Nat Nat))
      (bernoulliConsuming_consumes num den hd) c z d h) 0 c k d h

/-- Accept a geometric proposal k with probability 1/k!. The proposal
    mean is less than one, so factorials are usually tiny; all arithmetic
    is exact and unbounded. -/
def poissonTrial (draw : Sampler Nat) : Sampler (Sum Nat Unit) :=
  draw.bind fun k => map (fun b => if b then .inl k else .inr ())
    (bernoulli 1 k.factorial (Nat.factorial_pos _) (Nat.factorial_pos _))

theorem poissonTrial_normalized (draw : Sampler Nat) (hp : draw.Normalized) :
    (poissonTrial draw).Normalized :=
  normalized_bind _ _ hp fun k => map_normalized _ _
    (bernoulli_normalized _ _ _ (Nat.factorial_pos k))

theorem poissonTrial_law (draw : Sampler Nat) (k : Nat) :
    (poissonTrial draw).law (.inl k) = draw.law k * (1/(k.factorial : ℝ≥0∞)) := by
  classical
  unfold poissonTrial
  rw [law_bind,tsum_eq_single k]
  · rw [map,law_bind,tsum_fintype,Fintype.sum_bool]
    simp [law_pure,bernoulli_true]
  · intro i hi
    rw [map,law_bind,tsum_fintype,Fintype.sum_bool]
    simp [law_pure,Ne.symm hi]

theorem poissonTrial_progress (draw : Sampler Nat)
    (hc : ∀ c k d, draw.run c = some (k,d) → d.view.length < c.view.length) :
    Progress (fun _ : Unit => poissonTrial draw) := by
  intro _ c t d h
  exact bind_left_consumes draw
    (fun k => map (fun b : Bool => (if b then Sum.inl k else Sum.inr () : Sum Nat Unit))
      (bernoulli 1 k.factorial (Nat.factorial_pos _) (Nat.factorial_pos _)))
    hc c (Sum.inr t) d h

theorem poissonTrial_reject_lt_one (draw : Sampler Nat) (h0 : 0 < draw.law 0) :
    (poissonTrial draw).law (.inr ()) < 1 := by
  let p := poissonTrial draw
  have hsum := p.subprobability
  rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable] at hsum
  have hs : (∑' k : Nat, p.law (.inl k)) + p.law (.inr ()) ≤ 1 := by
    simpa using hsum
  have ha : 0 < ∑' k : Nat, p.law (.inl k) := by
    apply lt_of_lt_of_le h0
    have h := le_tsum (fun k : Nat => p.law (.inl k)) 0
    rwa [show p.law (.inl 0) = draw.law 0 by simp [p,poissonTrial_law]] at h
  by_contra! hr
  have he : p.law (.inr ()) = 1 := le_antisymm (law_le_one _ _) hr
  rw [he] at hs
  have hf : (∑' k : Nat, p.law (.inl k)) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (le_self_add.trans hs)
  have hh := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hs
  rw [ENNReal.toReal_add hf (by simp),ENNReal.toReal_one] at hh
  have hap := ENNReal.toReal_pos (ne_of_gt ha) hf
  linarith

/-- Exact Poisson sampler for num/den < 1. -/
def poissonSmall (num den : Nat) (hd : 0 < den) : Sampler Nat :=
  retry (poissonTrial (geometricRat num den hd))
    (poissonTrial_progress _ (geometricRat_consumes num den hd))

theorem geometricRat_zero_pos (num den : Nat) (hd : 0 < den) (hn : num < den) :
    0 < (geometricRat num den hd).law 0 := by
  rw [geometricRat_law num den hd hn]
  simp only [pow_zero,mul_one]
  exact ENNReal.div_pos (by exact_mod_cast (Nat.sub_ne_zero_of_lt hn)) (ENNReal.natCast_ne_top _)

theorem poissonSmall_normalized (num den : Nat) (hd : 0 < den) (hn : num < den) :
    (poissonSmall num den hd).Normalized :=
  retry_normalized _ _ (poissonTrial_normalized _ (geometricRat_normalized num den hd hn))
    (poissonTrial_reject_lt_one _ (geometricRat_zero_pos num den hd hn))

/-- The rejection law is the Poisson mass function, with no approximation
    of the exponential needed by execution. -/
theorem poissonSmall_law (num den : Nat) (hd : 0 < den) (hn : num < den) (k : Nat) :
    let l := (num : ℝ)/(den : ℝ)
    ((poissonSmall num den hd).law k).toReal =
      Real.exp (-l)*l^k/(k.factorial : ℝ) := by
  dsimp only
  let p := poissonSmall num den hd
  let l := (num : ℝ)/(den : ℝ)
  let g := geometricRat num den hd
  let Z := 1-((poissonTrial g).law (.inr ())).toReal
  let c := (((den-num : Nat) : ℝ≥0∞)/(den : ℝ≥0∞)).toReal/Z
  have hpoint (n : Nat) : (p.law n).toReal = c*(l^n/(n.factorial : ℝ)) := by
    change ((poissonSmall num den hd).law n).toReal = _
    unfold poissonSmall
    rw [retry_law _ _ (poissonTrial_reject_lt_one _ (geometricRat_zero_pos num den hd hn)),
      poissonTrial_law,geometricRat_law num den hd hn,
      ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow]
    dsimp [c,l,Z,g]
    simp only [ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_one]
    ring
  have hp := poissonSmall_normalized num den hd hn
  change (∑' n,p.law n) = 1 at hp
  have hf (n : Nat) : p.law n ≠ ∞ := ne_top_of_le_ne_top (by simp) (law_le_one p n)
  have hsum := ENNReal.hasSum_toReal (f := p.law) (by rw [hp]; simp)
  rw [← ENNReal.tsum_toReal_eq hf,hp,ENNReal.toReal_one] at hsum
  have hexp : HasSum (fun n : Nat => l^n/(n.factorial : ℝ)) (Real.exp l) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp l
  have hscaled : HasSum (fun n : Nat => (p.law n).toReal) (c*Real.exp l) := by
    simpa only [hpoint] using hexp.mul_left c
  have hc : c*Real.exp l = 1 := hscaled.unique hsum
  have hc' : c = Real.exp (-l) := by
    apply mul_right_cancel₀ (Real.exp_pos l).ne'
    rw [hc,← Real.exp_add,neg_add_cancel,Real.exp_zero]
  rw [hpoint,hc']
  ring

end OpenDP.Compact.Sampler
