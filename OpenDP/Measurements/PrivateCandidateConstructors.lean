module

public import OpenDP.Measurements.PrivateCandidateFirst
public import OpenDP.Measurements.PrivateCandidatePoissonTightAccounting
public import OpenDP.Measurements.PrivateCandidateGuarantee
public import OpenDP.Measurements.PrivateCandidateRenyi

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

/-- Constant-state maximum with the same law as the algebraic specification. -/
def positiveMaximumFold [LE S] [DecidableLE S] (p : Sampler A)
    (score : A → S) (n : Nat) : Sampler A :=
  p.bind fun a => Sampler.repeatCount (fun b => Sampler.map (latestMaximum score b) p) n a

theorem positiveMaximumFold_law [LE S] [DecidableLE S] (p : Sampler A)
    (score : A → S) (n : Nat) (z : A) :
    (positiveMaximumFold p score n).law z = (positiveMaximum p score n).law z := by
  classical
  induction n generalizing z with
  | zero =>
    rw [positiveMaximumFold,positiveMaximum,Sampler.law_bind,tsum_eq_single z]
    · simp [Sampler.repeatCount_law_zero,Sampler.law_pure]
    · intro a ha
      simp [Sampler.repeatCount_law_zero,Sampler.law_pure,Ne.symm ha]
  | succ n ih =>
    let step := fun b => Sampler.map (latestMaximum score b) p
    change (p.bind fun a => Sampler.repeatCount step (n+1) a).law z = _
    rw [Sampler.law_bind,positiveMaximum,independentMaximum,Sampler.law_bind]
    simp only [Sampler.repeatCount_law_last]
    calc
      _ = ∑' a, ∑' b, p.law a * (Sampler.repeatCount step n a).law b * (step b).law z := by
        apply tsum_congr
        intro a
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro b
        ac_rfl
      _ = _ := by
        rw [tsum_comm]
        apply tsum_congr
        intro b
        rw [ENNReal.tsum_mul_right]
        rw [← Sampler.law_bind]
        change (positiveMaximumFold p score n).law b * (step b).law z = _
        rw [ih]

def randomMaximumFold [LE S] [DecidableLE S] (count : Sampler Nat)
    (p : Sampler A) (score : A → S) : Sampler (Option A) :=
  count.bind fun n => match n with
  | 0 => Sampler.pure none
  | k+1 => Sampler.map some (positiveMaximumFold p score k)

theorem randomMaximumFold_law [LE S] [DecidableLE S] (count : Sampler Nat)
    (p : Sampler A) (score : A → S) :
    (randomMaximumFold count p score).law = (randomMaximum count p score).law := by
  funext z
  rw [randomMaximumFold,randomMaximum,Sampler.law_bind,Sampler.law_bind]
  apply tsum_congr
  intro n
  cases n with
  | zero => rfl
  | succ n =>
    simp only [maximumAtCount,Sampler.map,Sampler.law_bind,positiveMaximumFold_law]

theorem randomFirstPassing_law (count : Sampler Nat) (p : Sampler A)
    (keep : A → Bool) (hp : p.Normalized) :
    (randomFirstPassing count p keep).law =
      (Sampler.map (filterCandidate keep) (randomMaximum count p (passScore keep))).law := by
  funext z
  rw [randomFirstPassing,Sampler.law_bind]
  simp only [firstPassingAtCount_law p keep hp,Sampler.map,Sampler.law_bind,randomMaximum]
  calc
    _ = ∑' n, ∑' a, count.law n * (maximumAtCount p (passScore keep) n).law a *
        (Sampler.pure (filterCandidate keep a)).law z := by
      apply tsum_congr
      intro n
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro a
      ac_rfl
    _ = _ := by
      rw [tsum_comm]
      apply tsum_congr
      intro a
      rw [← ENNReal.tsum_mul_right]

def makeCountedMaximum [Domain D] [Metric M] [MetricSpace D M]
    [LinearOrder S] (m : VerifiedMeasurement D M A) (score : A → S)
    (count : Sampler Nat) (hc : count.Normalized)
    (privacy : PrivacyGuarantee → PrivacyGuarantee)
    (sound : ∀ (g : PrivacyGuarantee) (p q : Sampler A),
      p.Normalized → q.Normalized → g.Holds p.law q.law →
      (privacy g).Holds (randomMaximum count p score).law (randomMaximum count q score).law) :
    VerifiedMeasurement D M (Option A) where
  inputDomain := m.inputDomain
  inputMetric := m.inputMetric
  inputCompatible := m.inputCompatible
  eval x := randomMaximumFold count (m.eval x) score
  map d := privacy (m.map d)
  normalized x hx := by
    change (∑' z, (randomMaximumFold count (m.eval x) score).law z) = 1
    rw [randomMaximumFold_law]
    exact randomMaximum_normalized _ _ _ hc (m.normalized x hx)
  private' x y d hx hy hxy := by
    rw [randomMaximumFold_law,randomMaximumFold_law]
    exact sound _ _ _ (m.normalized x hx) (m.normalized y hy) (m.private' x y d hx hy hxy)

/-- The first-passing sampler stops before any unused child invocation.
    Its privacy guarantee is the binary-score maximum followed by filtering. -/
def makeCountedFirst [Domain D] [Metric M] [MetricSpace D M]
    (m : VerifiedMeasurement D M A) (keep : A → Bool)
    (count : Sampler Nat) (hc : count.Normalized)
    (privacy : PrivacyGuarantee → PrivacyGuarantee)
    (sound : ∀ (g : PrivacyGuarantee) (p q : Sampler A),
      p.Normalized → q.Normalized → g.Holds p.law q.law →
      (privacy g).Holds (randomMaximum count p (passScore keep)).law
        (randomMaximum count q (passScore keep)).law) :
    VerifiedMeasurement D M (Option A) where
  inputDomain := m.inputDomain
  inputMetric := m.inputMetric
  inputCompatible := m.inputCompatible
  eval x := randomFirstPassing count (m.eval x) keep
  map d := privacy (m.map d)
  normalized x hx := Sampler.normalized_bind _ _ hc
    (firstPassingAtCount_normalized _ _ (m.normalized x hx))
  private' x y d hx hy hxy := by
    rw [randomFirstPassing_law _ _ _ (m.normalized x hx),
      randomFirstPassing_law _ _ _ (m.normalized y hy)]
    exact (privacy (m.map d)).postprocess_sound _ _ (filterCandidate keep)
      (sound _ _ _ (m.normalized x hx) (m.normalized y hy) (m.private' x y d hx hy hxy))
      (randomMaximum_normalized _ _ _ hc (m.normalized x hx))
      (randomMaximum_normalized _ _ _ hc (m.normalized y hy))

def makePoissonCandidateBest [Domain D] [Metric M] [MetricSpace D M] [LinearOrder S]
    (m : VerifiedMeasurement D M A) (score : A → S) (num den : Nat) (hd : 0 < den) :
    VerifiedMeasurement D M (Option A) :=
  makeCountedMaximum m score (Sampler.poissonCount num den hd)
    (Sampler.poissonCount_normalized num den hd)
    (fun g => poissonTightSelectionGuarantee g ((num : Rat)/den))
    (fun g p q hp hq hg => poissonTightSelectionGuarantee_sound g num den hd p q score hp hq hg)

def makePoissonCandidateAtLeast [Domain D] [Metric M] [MetricSpace D M]
    (m : VerifiedMeasurement D M A) (keep : A → Bool) (num den : Nat) (hd : 0 < den) :
    VerifiedMeasurement D M (Option A) :=
  makeCountedFirst m keep (Sampler.poissonCount num den hd)
    (Sampler.poissonCount_normalized num den hd)
    (fun g => poissonTightSelectionGuarantee g ((num : Rat)/den))
    (fun g p q hp hq hg => poissonTightSelectionGuarantee_sound g num den hd p q (passScore keep) hp hq hg)

def makeNegativeBinomialCandidateBest [Domain D] [Metric M] [MetricSpace D M] [LinearOrder S]
    (m : VerifiedMeasurement D M A) (score : A → S) (mean eta : Rat) :
    Option (VerifiedMeasurement D M (Option A)) := do
  if mean < 1 || eta ≤ -1 || 1 < eta then return ← none
  if mean = 1 then return m.postprocess some
  if hm : 0 < mean then
    if he : -1 < eta ∧ eta ≤ 1 then
      match h : Sampler.certifyNegativeBinomialRate mean eta with
      | none => none
      | some rate =>
        let hr := (Sampler.certifyNegativeBinomialRate_sound mean eta rate h).1
        let Lg := negativeBinomialLogInv rate
        return makeCountedMaximum m score (Sampler.negativeBinomialAtRate rate eta hr he)
          (Sampler.negativeBinomialAtRate_normalized rate eta hr he)
          (fun g => negativeBinomialGuarantee g mean eta Lg)
          (fun g p q hp hq hg => negativeBinomialGuarantee_sound g mean rate eta hr he h hm p q score hp hq hg)
    else none
  else none

def makeNegativeBinomialCandidateAtLeast [Domain D] [Metric M] [MetricSpace D M]
    (m : VerifiedMeasurement D M A) (keep : A → Bool) (mean eta : Rat) :
    Option (VerifiedMeasurement D M (Option A)) := do
  if mean < 1 || eta ≤ -1 || 1 < eta then return ← none
  if mean = 1 then return m.postprocess (fun a => if keep a then some a else none)
  if eta = 1 then return ← makeGeometricCandidateAtMean m keep mean
  if hm : 0 < mean then
    if he : -1 < eta ∧ eta ≤ 1 then
      match h : Sampler.certifyNegativeBinomialRate mean eta with
      | none => none
      | some rate =>
        let hr := (Sampler.certifyNegativeBinomialRate_sound mean eta rate h).1
        let Lg := negativeBinomialLogInv rate
        return makeCountedFirst m keep (Sampler.negativeBinomialAtRate rate eta hr he)
          (Sampler.negativeBinomialAtRate_normalized rate eta hr he)
          (fun g => negativeBinomialGuarantee g mean eta Lg)
          (fun g p q hp hq hg => negativeBinomialGuarantee_sound g mean rate eta hr he h hm p q
            (passScore keep) hp hq hg)
    else none
  else none

end OpenDP
