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
  have hs := expTrial_normalized 1 2 (by decide) (by decide) 0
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

/-- Positive acceptance at zero suffices for almost-sure termination. -/
theorem gaussianProposal_reject_lt (num den t : Nat) (hn : 0 < num) (hd : 0 < den)
    (ht : 0 < t) : (gaussianProposal num den t hn hd ht).law (.inr ()) < 1 := by
  let p := gaussianProposal num den t hn hd ht
  have ha : 0 < p.law (.inl 0) := by
    rw [gaussianProposal_accept]
    have hm := laplaceMagnitude_zero_pos t 1 ht (by decide)
    have hc : 0 < (gaussianCoin num den t hn hd ht 0).law true := by
      unfold gaussianCoin
      rw [expCoin_true]
      exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    exact pos_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hm)) (ne_of_gt hc))
  exact retry_reject_lt p 0 ha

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
  exact retry_law_relative p (gaussianProposal_progress num den t hn hd ht)
    (gaussianProposal_reject_lt num den t hn hd ht) z 0 _
    (gaussianProposal_tilt num den t hn hd ht z)

end OpenDP.Compact.Sampler
