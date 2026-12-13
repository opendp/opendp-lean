module

public import OpenDP.Samplers.Laplace
public meta import Mathlib.Tactic.FieldSimp
public meta import Mathlib.Tactic.Ring

@[expose] public section

open scoped ENNReal

namespace OpenDP.Compact.Sampler

set_option warningAsError true

/-- CKS20 proposal scale t = floor(sigma)+1, for sigma = num/den.
    The acceptance exponent is (n - sigma^2/t)^2/(2*sigma^2).
    Keep its numerator and denominator in integer arithmetic. -/
def gaussianCoin (num den t : Nat) (hn : 0 < num) (hd : 0 < den)
    (ht : 0 < t) (n : Nat) : Sampler Bool :=
  let a := (((n*t*den*den : Nat) : Int) - ((num*num : Nat) : Int)).natAbs
  expCoin (a*a) (2*num*num*t*t*den*den) (by positivity)

/-- One sign bit and a geometric magnitude. Reject the duplicate negative
    zero, rather than assigning zero twice the mass of other integers. -/
def signedMagnitude (n : Nat) (negative : Bool) : Sum Int Unit :=
  if negative then
    match n with
    | 0 => .inr ()
    | k+1 => .inl (Int.negSucc k)
  else .inl (Int.ofNat n)

def gaussianProposal (num den t : Nat) (hn : 0 < num) (hd : 0 < den)
    (ht : 0 < t) : Sampler (Sum Int Unit) :=
  (expTrial 1 2 (by decide) 0).bind fun negative =>
    (laplaceMagnitude t 1 ht (by decide)).bind fun n =>
      map (fun accepted => if accepted then signedMagnitude n negative else .inr ())
        (gaussianCoin num den t hn hd ht n)

theorem gaussianProposal_progress (num den t : Nat) (hn : 0 < num) (hd : 0 < den)
    (ht : 0 < t) : Progress (fun _ : Unit => gaussianProposal num den t hn hd ht) := by
  intro _ c s d h
  unfold gaussianProposal at h
  exact bind_left_consumes _ _ (expTrial_consumes 1 2 (by decide) 0) c (Sum.inr s : Sum Int Unit) d h

theorem gaussianProposal_normalized (num den t : Nat) (hn : 0 < num) (hd : 0 < den)
    (ht : 0 < t) : (gaussianProposal num den t hn hd ht).Normalized := by
  have hs : (expTrial 1 2 (by decide) 0).Normalized := by
    unfold expTrial threshold
    exact map_normalized _ _ (uniformBelowRetry_normalized _ _)
  unfold gaussianProposal
  exact normalized_bind _ _ hs fun _ =>
    normalized_bind _ _ (laplaceMagnitude_normalized t 1 ht (by decide)) fun _ => by
      unfold gaussianCoin
      exact map_normalized _ _ (expCoin_normalized _ _ _)

private theorem signedMagnitude_index (n : Nat) (b : Bool) (z : Int)
    (h : signedMagnitude n b = .inl z) : n = z.natAbs := by
  cases b <;> cases n <;> simp [signedMagnitude] at h <;> subst z <;> rfl

/-- Before normalization, the accepted point mass is the product of the
    unique sign/magnitude proposal and the exponential acceptance coin. -/
theorem gaussianProposal_accept (num den t : Nat) (hn : 0 < num) (hd : 0 < den)
    (ht : 0 < t) (z : Int) :
    (gaussianProposal num den t hn hd ht).law (.inl z) =
      (1/2 : ℝ≥0∞) * (laplaceMagnitude t 1 ht (by decide)).law z.natAbs *
        (gaussianCoin num den t hn hd ht z.natAbs).law true := by
  let p := laplaceMagnitude t 1 ht (by decide)
  let q := gaussianCoin num den t hn hd ht
  let f (b : Bool) (n : Nat) := map
    (fun a => if a then signedMagnitude n b else .inr ()) (q n)
  have hf (b : Bool) (n : Nat) : (f b n).law (.inl z) =
      if signedMagnitude n b = .inl z then (q n).law true else 0 := by
    unfold f map
    rw [law_bind,tsum_fintype,Fintype.sum_bool]
    by_cases h : signedMagnitude n b = .inl z
    · simp [law_pure,h]
    · simp [law_pure,h,Ne.symm h]
  have hp (b : Bool) : (p.bind (f b)).law (.inl z) =
      if signedMagnitude z.natAbs b = .inl z then p.law z.natAbs * (q z.natAbs).law true else 0 := by
    rw [law_bind,tsum_eq_single z.natAbs]
    · rw [hf]
      split <;> simp
    · intro n hn'
      have he : signedMagnitude n b ≠ .inl z := fun h =>
        hn' (signedMagnitude_index n b z h)
      simp [hf,he]
  change ((expTrial 1 2 (by decide) 0).bind fun b => p.bind (f b)).law (.inl z) = _
  rw [law_bind,tsum_fintype,Fintype.sum_bool,hp,hp,
    expTrial_true 1 2 (by decide) (by decide) 0,
    expTrial_false 1 2 (by decide) (by decide) 0]
  cases z with
  | ofNat n =>
    cases n <;> simp [signedMagnitude] <;> ac_rfl
  | negSucc n => simp [signedMagnitude]; ac_rfl

private theorem magnitude_zero_pos (t : Nat) (ht : 0 < t) :
    0 < (laplaceMagnitude t 1 ht (by decide)).law 0 := by
  let p := laplaceMagnitude t 1 ht (by decide)
  by_contra! h
  have hz : p.law 0 = 0 := le_antisymm h bot_le
  have hall (n : Nat) : p.law n = 0 := by
    rw [show p.law n = p.law 0 * _ from laplaceMagnitude_law t 1 ht (by decide) n,hz,zero_mul]
  have hs := laplaceMagnitude_normalized t 1 ht (by decide)
  change (∑' n, p.law n) = 1 at hs
  simp [hall] at hs

/-- Positive acceptance at zero suffices for almost-sure termination. -/
theorem gaussianProposal_reject_lt (num den t : Nat) (hn : 0 < num) (hd : 0 < den)
    (ht : 0 < t) : (gaussianProposal num den t hn hd ht).law (.inr ()) < 1 := by
  let p := gaussianProposal num den t hn hd ht
  have ha : 0 < p.law (.inl 0) := by
    rw [gaussianProposal_accept]
    have hm := magnitude_zero_pos t ht
    have hc : 0 < (gaussianCoin num den t hn hd ht 0).law true := by
      unfold gaussianCoin
      rw [expCoin_true]
      exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    exact pos_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hm)) (ne_of_gt hc))
  have hs := gaussianProposal_normalized num den t hn hd ht
  change (∑' a, p.law a) = 1 at hs
  rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable] at hs
  have hb : p.law (.inl 0) + p.law (.inr ()) ≤ 1 := by
    calc
      _ ≤ (∑' z : Int, p.law (.inl z)) + (∑' u : Unit, p.law (.inr u)) :=
        add_le_add (le_tsum _ 0) (le_tsum _ ())
      _ = 1 := hs
  have hf (a : Sum Int Unit) : p.law a ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one _ _)
  have hreal := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hb
  rw [ENNReal.toReal_add (hf _) (hf _),ENNReal.toReal_one] at hreal
  have hap := ENNReal.toReal_pos (ne_of_gt ha) (hf _)
  apply (ENNReal.toReal_lt_toReal (hf _) (by simp)).1
  simp only [ENNReal.toReal_one]
  linarith

def discreteGaussian (num den : Nat) (hn : 0 < num) (hd : 0 < den) : Sampler Int :=
  let t := num/den+1
  let ht : 0 < t := Nat.succ_pos _
  retry (gaussianProposal num den t hn hd ht) (gaussianProposal_progress num den t hn hd ht)

theorem discreteGaussian_normalized (num den : Nat) (hn : 0 < num) (hd : 0 < den) :
    (discreteGaussian num den hn hd).Normalized := by
  unfold discreteGaussian
  exact retry_normalized _ _ (gaussianProposal_normalized _ _ _ _ _ _)
    (gaussianProposal_reject_lt _ _ _ _ _ _)

/-- Completing the square cancels the proposal's exponential tilt. -/
theorem gaussianCoin_tilt (num den t : Nat) (hn : 0 < num) (hd : 0 < den)
    (ht : 0 < t) (n : Nat) :
    ENNReal.ofReal (Real.exp (-(n : ℝ)/t)) *
      (gaussianCoin num den t hn hd ht n).law true =
    ENNReal.ofReal (Real.exp (-(num : ℝ)^2/(2*(den : ℝ)^2*(t : ℝ)^2))) *
      ENNReal.ofReal (Real.exp (-(n : ℝ)^2*(den : ℝ)^2/(2*(num : ℝ)^2))) := by
  unfold gaussianCoin
  rw [expCoin_true,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  have hab (x : Int) : (x.natAbs : ℝ)*(x.natAbs : ℝ) = (x : ℝ)^2 := by
    rw [← pow_two]
    have h := congrArg (fun i : Int => (i : ℝ)) (Int.natAbs_pow_two x)
    simpa only [Int.cast_pow,Int.cast_natCast] using h
  push_cast
  rw [hab]
  push_cast
  congr 2
  have hnr : (num : ℝ) ≠ 0 := by positivity
  have hdr : (den : ℝ) ≠ 0 := by positivity
  have htr : (t : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem gaussianProposal_tilt (num den t : Nat) (hn : 0 < num) (hd : 0 < den)
    (ht : 0 < t) (z : Int) :
    (gaussianProposal num den t hn hd ht).law (.inl z) =
      (gaussianProposal num den t hn hd ht).law (.inl 0) *
        ENNReal.ofReal (Real.exp (-(z : ℝ)^2*(den : ℝ)^2/(2*(num : ℝ)^2))) := by
  rw [gaussianProposal_accept,gaussianProposal_accept num den t hn hd ht 0]
  let p := laplaceMagnitude t 1 ht (by decide)
  change (1/2 : ℝ≥0∞) * p.law z.natAbs * _ =
    (1/2 : ℝ≥0∞) * p.law 0 * (gaussianCoin num den t hn hd ht 0).law true * _
  rw [show p.law z.natAbs = p.law 0 * ENNReal.ofReal
      (Real.exp (-(z.natAbs : ℝ)/t)) from by
    simpa using laplaceMagnitude_law t 1 ht (by decide) z.natAbs]
  have hzero := gaussianCoin_tilt num den t hn hd ht 0
  simp at hzero
  have hab : (z.natAbs : ℝ)^2 = (z : ℝ)^2 := by
    have h := congrArg (fun i : Int => (i : ℝ)) (Int.natAbs_pow_two z)
    simpa only [Int.cast_pow,Int.cast_natCast] using h
  calc
    _ = ((1/2 : ℝ≥0∞) * p.law 0) *
        (ENNReal.ofReal (Real.exp (-(z.natAbs : ℝ)/t)) *
          (gaussianCoin num den t hn hd ht z.natAbs).law true) := by ac_rfl
    _ = _ := by rw [gaussianCoin_tilt,hab,hzero]; ac_rfl

/-- Exact discrete Gaussian PMF, expressed relative to its zero mass.
    Together with normalization this determines the distribution uniquely. -/
theorem discreteGaussian_law (num den : Nat) (hn : 0 < num) (hd : 0 < den) (z : Int) :
    (discreteGaussian num den hn hd).law z =
      (discreteGaussian num den hn hd).law 0 *
        ENNReal.ofReal (Real.exp (-(z : ℝ)^2*(den : ℝ)^2/(2*(num : ℝ)^2))) := by
  let t := num/den+1
  let ht : 0 < t := Nat.succ_pos _
  let p := gaussianProposal num den t hn hd ht
  let q := discreteGaussian num den hn hd
  have hz := retry_law p (gaussianProposal_progress num den t hn hd ht)
    (gaussianProposal_reject_lt num den t hn hd ht) z
  have h0 := retry_law p (gaussianProposal_progress num den t hn hd ht)
    (gaussianProposal_reject_lt num den t hn hd ht) 0
  change (q.law z).toReal = _ at hz
  change (q.law 0).toReal = _ at h0
  rw [show p.law (.inl z) = p.law (.inl 0) * _ from
    gaussianProposal_tilt num den t hn hd ht z,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hz
  have hf (v : Int) : q.law v ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (law_le_one _ _)
  change q.law z = q.law 0 * _
  apply (ENNReal.toReal_eq_toReal_iff' (hf z) (ENNReal.mul_ne_top (hf 0) (by simp))).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _),hz,h0]
  ring

end OpenDP.Compact.Sampler
