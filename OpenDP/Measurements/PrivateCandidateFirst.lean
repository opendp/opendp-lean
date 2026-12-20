module

public import OpenDP.Measurements.PrivateCandidateMaximum
public import OpenDP.Samplers.Repeat

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

/-- Specification of the early-exiting search for a fixed public count. -/
def firstPassingAtCount (p : Sampler A) (keep : A → Bool) : Nat → Sampler (Option A)
  | 0 => Sampler.pure none
  | n+1 => p.bind fun a => if keep a then Sampler.pure (some a)
      else firstPassingAtCount p keep n

theorem firstPassingAtCount_normalized (p : Sampler A) (keep : A → Bool)
    (hp : p.Normalized) (n : Nat) : (firstPassingAtCount p keep n).Normalized := by
  induction n with
  | zero => exact Sampler.pure_normalized _
  | succ n ih =>
    apply Sampler.normalized_bind _ _ hp
    intro a
    cases keep a <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact ih
    · exact Sampler.pure_normalized _

noncomputable def firstPassingAtCountLaw (p : Law A) (keep : A → Bool) : Nat → Law (Option A)
  | 0 => Law.dirac none
  | n+1 => p.bind fun a => if keep a then Law.dirac (some a) else firstPassingAtCountLaw p keep n

theorem firstPassingAtCount_eq_law (p : Sampler A) (keep : A → Bool) (n : Nat) :
    (firstPassingAtCount p keep n).law = firstPassingAtCountLaw p.law keep n := by
  classical
  induction n with
  | zero => funext z; simp [firstPassingAtCount,firstPassingAtCountLaw,Sampler.law_pure,Law.dirac]
  | succ n ih =>
    funext z
    rw [firstPassingAtCount,Sampler.law_bind,firstPassingAtCountLaw,Law.bind]
    apply tsum_congr
    intro a
    cases keep a <;> simp [ih,Sampler.law_pure,Law.dirac]

noncomputable def failMass (p : Law A) (keep : A → Bool) : ℝ≥0∞ :=
  Law.mass p (fun a => !keep a)

private theorem firstPassingLaw_step (p : Law A) (keep : A → Bool) (n : Nat) (z : Option A) :
    firstPassingAtCountLaw p keep (n+1) z =
      (∑' a, if keep a then p a * Law.dirac (some a) z else 0) +
      failMass p keep * firstPassingAtCountLaw p keep n z := by
  rw [firstPassingAtCountLaw,Law.bind,failMass,Law.mass,← ENNReal.tsum_mul_right,← tsum_add]
  apply tsum_congr
  intro a
  cases keep a <;> simp

theorem firstPassingLaw_none (p : Law A) (keep : A → Bool) (n : Nat) :
    firstPassingAtCountLaw p keep n none = (failMass p keep)^n := by
  classical
  induction n with
  | zero => simp [firstPassingAtCountLaw,Law.dirac]
  | succ n ih => rw [firstPassingLaw_step,ih]; simp [Law.dirac,pow_succ']

theorem firstPassingLaw_some (p : Law A) (keep : A → Bool) (n : Nat) (z : A) :
    firstPassingAtCountLaw p keep (n+1) (some z) =
      if keep z then p z * maximumWeight (failMass p keep) 1 n else 0 := by
  classical
  have step (k : Nat) :
      firstPassingAtCountLaw p keep (k+1) (some z) =
        (if keep z then p z else 0) + failMass p keep * firstPassingAtCountLaw p keep k (some z) := by
    rw [firstPassingLaw_step,tsum_eq_single z]
    · cases keep z <;> simp [Law.dirac]
    · intro a ha
      cases keep a <;> simp [Law.dirac,Ne.symm ha]
  induction n with
  | zero => rw [step]; simp [firstPassingAtCountLaw,Law.dirac,maximumWeight]
  | succ n ih =>
    rw [step,ih,maximumWeight,one_pow]
    cases keep z <;> simp [mul_add]
    ac_rfl

def filterCandidate (keep : A → Bool) (a : Option A) : Option A :=
  a.filter keep

def passScore (keep : A → Bool) (a : A) : Nat :=
  if keep a then 1 else 0

/-- An earliest passing candidate and a latest passing candidate have the
    same law, without any tie-breaking randomness or assumption of continuity. -/
theorem firstPassingAtCountLaw_eq_push (p : Law A) (keep : A → Bool)
    (hp : p.IsProbability) (n : Nat) :
    firstPassingAtCountLaw p keep n = (maximumAtCountLaw p (passScore keep) n).push (filterCandidate keep) := by
  classical
  cases n with
  | zero => rw [firstPassingAtCountLaw,maximumAtCountLaw,Law.dirac_push]; rfl
  | succ n =>
    funext z
    cases z with
    | some z =>
      rw [firstPassingLaw_some,Law.push,tsum_eq_single (some z)]
      · rw [maximumAtCountLaw_some,positiveMaximumLaw_apply]
        by_cases hz : keep z = true
        · have hl : Law.mass p (fun a => decide (passScore keep a < passScore keep z)) =
              failMass p keep := by
            unfold Law.mass failMass
            apply tsum_congr
            intro a
            cases h : keep a <;> simp [passScore,h,hz]
          have hu : Law.mass p (fun a => decide (passScore keep a ≤ passScore keep z)) = 1 := by
            unfold Law.mass
            change (∑' a, p a) = 1 at hp
            rw [← hp]
            apply tsum_congr
            intro a
            cases h : keep a <;> simp [passScore,h,hz]
          simp [hz,filterCandidate,Option.filter,hl,hu]
        · simp [hz,filterCandidate,Option.filter]
      · intro a ha
        cases a with
        | none => simp [filterCandidate]
        | some a =>
          have hne : a ≠ z := fun h => ha (congrArg some h)
          cases h : keep a <;> simp [filterCandidate,Option.filter,h,hne]
    | none =>
      rw [firstPassingLaw_none,maximumAtCountLaw,Law.push_comp]
      have hm := positiveMaximumLaw_mass p (passScore keep) (fun a => !keep a)
        (fun a b => by
          cases ha : keep a <;> cases hb : keep b <;>
            simp [latestMaximum,passScore,ha,hb]) n
      rw [failMass,← hm]
      unfold Law.push Law.mass
      apply tsum_congr
      intro a
      cases h : keep a <;> simp [filterCandidate,Option.filter,h]

/-- A public count followed by a first-passing search is a postprocessing
    of the binary-score maximum in distribution. -/
def randomFirstPassing (count : Sampler Nat) (p : Sampler A) (keep : A → Bool) :
    Sampler (Option A) :=
  count.bind (firstPassingAtCount p keep)

end OpenDP
