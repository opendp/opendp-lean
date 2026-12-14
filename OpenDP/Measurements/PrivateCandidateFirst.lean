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

noncomputable def failMass (p : Sampler A) (keep : A → Bool) : ℝ≥0∞ :=
  Law.mass p.law (fun a => !keep a)

private theorem firstPassing_step (p : Sampler A) (keep : A → Bool) (n : Nat)
    (z : Option A) :
    (firstPassingAtCount p keep (n+1)).law z =
      (∑' a, if keep a then p.law a*(Sampler.pure (some a)).law z else 0) +
      failMass p keep*(firstPassingAtCount p keep n).law z := by
  rw [firstPassingAtCount,Sampler.law_bind,failMass,Law.mass,← ENNReal.tsum_mul_right,← tsum_add]
  apply tsum_congr
  intro a
  cases keep a <;> simp

theorem firstPassing_none (p : Sampler A) (keep : A → Bool) (n : Nat) :
    (firstPassingAtCount p keep n).law none = (failMass p keep)^n := by
  classical
  induction n with
  | zero => simp [firstPassingAtCount,Sampler.law_pure]
  | succ n ih =>
    rw [firstPassing_step,ih]
    simp [Sampler.law_pure,pow_succ',failMass]

theorem firstPassing_some (p : Sampler A) (keep : A → Bool) (n : Nat) (z : A) :
    (firstPassingAtCount p keep (n+1)).law (some z) =
      if keep z then p.law z * maximumWeight (failMass p keep) 1 n else 0 := by
  classical
  have step (k : Nat) :
      (firstPassingAtCount p keep (k+1)).law (some z) =
        (if keep z then p.law z else 0) +
        failMass p keep*(firstPassingAtCount p keep k).law (some z) := by
    rw [firstPassing_step,tsum_eq_single z]
    · cases keep z <;> simp [Sampler.law_pure]
    · intro a ha
      cases keep a <;> simp [Sampler.law_pure,Ne.symm ha]
  induction n with
  | zero =>
    rw [step]
    simp [firstPassingAtCount,Sampler.law_pure,maximumWeight]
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
theorem firstPassingAtCount_law (p : Sampler A) (keep : A → Bool)
    (hp : p.Normalized) (n : Nat) (z : Option A) :
    (firstPassingAtCount p keep n).law z =
      (Sampler.map (filterCandidate keep) (maximumAtCount p (passScore keep) n)).law z := by
  classical
  cases n with
  | zero =>
    rw [firstPassingAtCount,maximumAtCount,Sampler.map,Sampler.law_bind,tsum_eq_single none]
    · simp [Sampler.law_pure,filterCandidate]
    · intro a ha
      simp [Sampler.law_pure,ha]
  | succ n =>
    cases z with
    | some z =>
      rw [firstPassing_some,Sampler.map,Sampler.law_bind,tsum_eq_single (some z)]
      · rw [maximumAtCount_some,positiveMaximum_law]
        by_cases hz : keep z = true
        · have hl : Law.mass p.law (fun a => decide (passScore keep a < passScore keep z)) =
              failMass p keep := by
            unfold Law.mass failMass
            apply tsum_congr
            intro a
            cases h : keep a <;> simp [passScore,h,hz]
          have hu : Law.mass p.law (fun a => decide (passScore keep a ≤ passScore keep z)) =
              1 := by
            unfold Law.mass
            change (∑' a, p.law a) = 1 at hp
            rw [← hp]
            apply tsum_congr
            intro a
            cases h : keep a <;> simp [passScore,h,hz]
          simp [hz,filterCandidate,Option.filter,Sampler.law_pure,hl,hu]
        · simp [hz,filterCandidate,Option.filter,Sampler.law_pure]
      · intro a ha
        cases a with
        | none => simp [filterCandidate,Option.filter,Sampler.law_pure]
        | some a =>
          have hne : z ≠ a := fun h => ha (congrArg some h.symm)
          cases h : keep a <;> simp_all [filterCandidate,Option.filter,Sampler.law_pure]
    | none =>
      rw [firstPassing_none]
      unfold maximumAtCount
      have hm := positiveMaximum_mass p (passScore keep) (fun a => !keep a)
        (fun a b => by
          cases ha : keep a <;> cases hb : keep b <;>
            simp [latestMaximum,passScore,ha,hb]) n
      have hmap : (Sampler.map (filterCandidate keep)
          (Sampler.map some (positiveMaximum p (passScore keep) n))).law none =
          Law.mass (positiveMaximum p (passScore keep) n).law (fun a => !keep a) := by
        simp only [Sampler.map,Sampler.law_bind]
        unfold Law.mass
        calc
          _ = ∑' b, ∑' a, (positiveMaximum p (passScore keep) n).law a *
              (Sampler.pure (some a : Option A)).law b *
              (Sampler.pure (filterCandidate keep b)).law none := by
            apply tsum_congr
            intro b
            rw [← ENNReal.tsum_mul_right]
          _ = _ := by
            rw [tsum_comm]
            apply tsum_congr
            intro a
            rw [tsum_eq_single (some a)]
            · cases ha : keep a <;> simp [filterCandidate,Option.filter,Sampler.law_pure,ha]
            · intro b hb
              simp [Sampler.law_pure,hb]
      rw [hmap,hm,failMass]

/-- A public count followed by a first-passing search is a postprocessing
    of the binary-score maximum in distribution. -/
def randomFirstPassing (count : Sampler Nat) (p : Sampler A) (keep : A → Bool) :
    Sampler (Option A) :=
  count.bind (firstPassingAtCount p keep)

end OpenDP
