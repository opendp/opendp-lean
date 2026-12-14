module

public import OpenDP.Samplers.Geometric
public import OpenDP.Samplers.Repeat
public import Mathlib.Data.Nat.Choose.Sum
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

private noncomputable def poissonMass (l : ℝ) (k : Nat) : ℝ :=
  Real.exp (-l)*l^k/(k.factorial : ℝ)

private theorem poissonMass_add (l m : ℝ) (z : Nat) :
    (∑ a ∈ Finset.range (z+1), poissonMass l a * poissonMass m (z-a)) =
      poissonMass (l+m) z := by
  unfold poissonMass
  rw [add_pow,Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have hle : a ≤ z := by simpa using ha
  have hchoose := Nat.choose_mul_factorial_mul_factorial hle
  have hc : (z.choose a : ℝ)*(a.factorial : ℝ)*((z-a).factorial : ℝ) =
      (z.factorial : ℝ) := by exact_mod_cast hchoose
  rw [neg_add,Real.exp_add]
  have hz : (z.factorial : ℝ) ≠ 0 := by positivity
  have ha' : (a.factorial : ℝ) ≠ 0 := by positivity
  have hb : ((z-a).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hz,ha',hb]
  rw [← hc]
  ring

private theorem shiftedCount_law (p : Sampler Nat) (a z : Nat) :
    (map (a+·) p).law z = if a ≤ z then p.law (z-a) else 0 := by
  classical
  rw [map,law_bind]
  by_cases h : a ≤ z
  · rw [ite_eq_left h,tsum_eq_single (z-a)]
    · rw [law_pure,ite_eq_left (by omega),mul_one]
    · intro k hk
      rw [law_pure,ite_eq_right (by omega),mul_zero]
  · rw [ite_eq_right h]
    simp only [law_pure]
    have hzero (k : Nat) : p.law k * (if z = a+k then 1 else 0) = 0 := by
      rw [ite_eq_right (by omega),mul_zero]
    simp [hzero]

private theorem poissonRepeat_law (p : Sampler Nat) (l : ℝ)
    (hp : ∀ k, (p.law k).toReal = poissonMass l k) (n z : Nat) :
    ((repeatCount (fun a => map (a+·) p) n 0).law z).toReal =
      poissonMass (n*l) z := by
  induction n generalizing z with
  | zero =>
    rw [repeatCount_law_zero,law_pure]
    cases z <;> simp [poissonMass]
  | succ n ih =>
    rw [repeatCount_law_last]
    have hfinite (a : Nat) :
        ( (repeatCount (fun a => map (a+·) p) n 0).law a *
          (map (a+·) p).law z ) ≠ ∞ :=
      ENNReal.mul_ne_top
        (ne_top_of_le_ne_top (by simp) (law_le_one _ _))
        (ne_top_of_le_ne_top (by simp) (law_le_one _ _))
    rw [ENNReal.tsum_toReal_eq hfinite]
    rw [tsum_eq_sum (s := Finset.range (z+1))]
    · rw [show ((n+1 : Nat) : ℝ)*l = n*l+l by push_cast; ring,
        ← poissonMass_add]
      apply Finset.sum_congr rfl
      intro a ha
      have hle : a ≤ z := by simpa using ha
      rw [ENNReal.toReal_mul,ih,shiftedCount_law,ite_eq_left hle,hp]
    · intro a ha
      have hn : ¬ a ≤ z := by simpa using ha
      rw [shiftedCount_law,ite_eq_right hn,mul_zero,ENNReal.toReal_zero]

/-- Split the public mean into pieces of size at most one half. Counts and
    the accumulator are unbounded naturals; no repetition is truncated. -/
def poissonCount (num den : Nat) (hd : 0 < den) : Sampler Nat :=
  let k := 2*num/den+1
  let p := poissonSmall num (den*k) (Nat.mul_pos hd (Nat.succ_pos _))
  repeatCount (fun a => map (a+·) p) k 0

private theorem poissonCount_small (num den : Nat) (hd : 0 < den) :
    num < den*(2*num/den+1) := by
  have h := Nat.mod_add_div (2*num) den
  have hlt := Nat.mod_lt (2*num) hd
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem poissonCount_normalized (num den : Nat) (hd : 0 < den) :
    (poissonCount num den hd).Normalized := by
  unfold poissonCount
  dsimp only
  apply repeatCount_normalized
  intro a
  exact map_normalized _ _ (poissonSmall_normalized _ _ _ (poissonCount_small num den hd))

theorem poissonCount_law (num den : Nat) (hd : 0 < den) (z : Nat) :
    ((poissonCount num den hd).law z).toReal =
      Real.exp (-((num : ℝ)/den))*((num : ℝ)/den)^z/(z.factorial : ℝ) := by
  unfold poissonCount
  dsimp only
  rw [poissonRepeat_law _ ((num : ℝ)/(den*(2*num/den+1) : Nat)) (fun k =>
    poissonSmall_law _ _ _ (poissonCount_small num den hd) k)]
  have hk : (0 : ℝ) < ((2*num/den+1 : Nat) : ℝ) := by positivity
  have hd' : (0 : ℝ) < den := by exact_mod_cast hd
  have h : ((2*num/den+1 : Nat) : ℝ)*((num : ℝ)/(den*(2*num/den+1) : Nat)) = (num : ℝ)/den := by
    push_cast
    field_simp [ne_of_gt hk,ne_of_gt hd']
  rw [h,poissonMass]

theorem poissonCount_pgf (num den : Nat) (hd : 0 < den) (t : ℝ) :
    HasSum (fun n => ((poissonCount num den hd).law n).toReal*t^n)
      (Real.exp (((num : ℝ)/den)*(t-1))) := by
  let l : ℝ := (num : ℝ)/den
  have h : HasSum (fun n : Nat => (l*t)^n/(n.factorial : ℝ)) (Real.exp (l*t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hs := h.mul_left (Real.exp (-l))
  rw [← Real.exp_add,show -l+l*t = l*(t-1) by ring] at hs
  convert hs using 1
  funext n
  rw [poissonCount_law,mul_pow]
  dsimp [l]
  ring

end OpenDP.Compact.Sampler
