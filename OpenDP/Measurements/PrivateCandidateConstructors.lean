module

public import OpenDP.Measurements.PrivateCandidateFirst
public import OpenDP.Measurements.PrivateCandidatePoissonTightAccounting
public import OpenDP.Measurements.PrivateCandidateGuarantee
public import OpenDP.Measurements.PrivateCandidateRenyi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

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

/-- Law of the accumulator loop, with a fresh draw from the same law at each step. -/
noncomputable def maximumFoldKernel [LE S] [DecidableLE S] (p : PMF A)
    (score : A → S) : Nat → A → PMF A
  | 0,b => PMF.pure b
  | n+1,b => p.bind fun a => maximumFoldKernel p score n (latestMaximum score b a)

noncomputable def maximumAtCountKernel [LE S] [DecidableLE S] (p : PMF A)
    (score : A → S) : Nat → PMF (Option A)
  | 0 => PMF.pure none
  | n+1 => p.bind fun a => (maximumFoldKernel p score n a).map some

/-- Law of the early-stopping loop: a passing draw contributes immediately. -/
noncomputable def firstPassingAtCountKernel (p : PMF A) (keep : A → Bool) : Nat → PMF (Option A)
  | 0 => PMF.pure none
  | n+1 => p.bind fun a => if keep a then PMF.pure (some a) else firstPassingAtCountKernel p keep n

noncomputable def countedSelectionKernel [LE S] [DecidableLE S]
    (count : PMF Nat) (p : PMF A) (score : A → S) (keep : Option (A → Bool)) : PMF (Option A) :=
  count.bind (match keep with
    | none => maximumAtCountKernel p score
    | some f => firstPassingAtCountKernel p f)

private theorem candidateMap_eq_push (p : PMF A) (f : A → B) :
    (p.map f : Law B) = Law.push p f := by
  classical
  funext b
  rw [PMF.map_apply,Law.push]
  apply tsum_congr
  intro a
  by_cases h : f a = b
  · simp [h]
  · simp [h,Ne.symm h]

private theorem candidatePure_eq_dirac (a : A) : (PMF.pure a : Law A) = Law.dirac a := by
  classical
  funext z
  simp [PMF.pure_apply,Law.dirac]

private theorem maximumKernel_last [LE S] [DecidableLE S] (p : PMF A)
    (score : A → S) (n : Nat) (b : A) :
    maximumFoldKernel p score (n+1) b =
      (maximumFoldKernel p score n b).bind (fun a => p.map (latestMaximum score a)) := by
  induction n generalizing b with
  | zero =>
    rw [maximumFoldKernel,maximumFoldKernel,PMF.pure_bind,← PMF.bind_pure_comp]
    rfl
  | succ n ih =>
    rw [maximumFoldKernel, maximumFoldKernel, PMF.bind_bind]
    exact congrArg (PMF.bind p) (funext fun a => ih (latestMaximum score b a))

private theorem positiveMaximumKernel_eq_law [LE S] [DecidableLE S] (p : PMF A)
    (score : A → S) (n : Nat) :
    (p.bind (maximumFoldKernel p score n) : Law A) = positiveMaximumLaw p score n := by
  induction n with
  | zero => exact congrArg (fun q : PMF A => (q : Law A)) (PMF.bind_pure p)
  | succ n ih =>
    have he : p.bind (maximumFoldKernel p score (n+1)) =
        (p.bind (maximumFoldKernel p score n)).bind (fun a => p.map (latestMaximum score a)) := by
      rw [PMF.bind_bind]
      exact congrArg (PMF.bind p) (funext (maximumKernel_last p score n))
    rw [he,positiveMaximumLaw,independentMaximumLaw,← ih]
    change Law.bind (p.bind (maximumFoldKernel p score n) : Law A)
      (fun a => (p.map (latestMaximum score a) : Law A)) = _
    simp only [candidateMap_eq_push]

private theorem maximumAtCountKernel_eq_law [LE S] [DecidableLE S] (p : PMF A)
    (score : A → S) (n : Nat) : (maximumAtCountKernel p score n : Law _) = maximumAtCountLaw p score n := by
  cases n with
  | zero => exact candidatePure_eq_dirac none
  | succ n =>
    rw [maximumAtCountKernel,← PMF.map_bind,candidateMap_eq_push,positiveMaximumKernel_eq_law,maximumAtCountLaw]

private theorem firstPassingAtCountKernel_eq_law (p : PMF A) (keep : A → Bool) (n : Nat) :
    (firstPassingAtCountKernel p keep n : Law _) = firstPassingAtCountLaw p keep n := by
  induction n with
  | zero => exact candidatePure_eq_dirac none
  | succ n ih =>
    rw [firstPassingAtCountKernel,firstPassingAtCountLaw]
    change Law.bind (p : Law A) (fun a => ((if keep a then PMF.pure (some a)
      else firstPassingAtCountKernel p keep n : PMF (Option A)) : Law (Option A))) = _
    congr 1
    funext a
    cases keep a
    · exact ih
    · exact candidatePure_eq_dirac (some a)

theorem countedSelectionKernel_maximum [LE S] [DecidableLE S]
    (count : PMF Nat) (p : PMF A) (score : A → S) :
    (countedSelectionKernel count p score none : Law _) = randomMaximumLaw count p score := by
  change Law.bind (count : Law Nat) (fun n => (maximumAtCountKernel p score n : Law _)) = _
  simp only [randomMaximumLaw,maximumAtCountKernel_eq_law]

theorem countedSelectionKernel_first [LE S] [DecidableLE S]
    (count : PMF Nat) (p : PMF A) (score : A → S) (keep : A → Bool) :
    (countedSelectionKernel count p score (some keep) : Law _) =
      (randomMaximumLaw count p (passScore keep)).push (filterCandidate keep) := by
  change Law.bind (count : Law Nat) (fun n => (firstPassingAtCountKernel p keep n : Law _)) = _
  simp only [firstPassingAtCountKernel_eq_law,firstPassingAtCountLaw_eq_push _ _ p.tsum_coe]
  simp only [randomMaximumLaw,← Law.bind_dirac,Law.bind_assoc]

/-- Execute the same maximum update with any cursor-threading draw effect.
    The recursive call is in tail position, and the accumulator owns only
    the current maximum. -/
def maximumFoldRun [Monad m] [LE S] [DecidableLE S]
    (draw : C → m (A × C)) (score : A → S) : Nat → A → C → m (A × C)
  | 0,b,c => pure (b,c)
  | n+1,b,c => do
    let (a,d) ← draw c
    maximumFoldRun draw score n (latestMaximum score b a) d

theorem maximumFoldRun_refines [LE S] [DecidableLE S] (p : Sampler A)
    (score : A → S) (n : Nat) (b : A) (c : Compact.Cursor) :
    maximumFoldRun p.run score n b c =
      (Sampler.repeatCount (fun a => Sampler.map (latestMaximum score a) p) n b).run c := by
  induction n generalizing b c with
  | zero => rw [Sampler.repeatCount_run_zero]; rfl
  | succ n ih =>
    rw [maximumFoldRun,Sampler.repeatCount_run_succ,Sampler.run_bind,Sampler.map,Sampler.run_bind]
    cases he : p.run c with
    | none => rfl
    | some z =>
      obtain ⟨a,d⟩ := z
      change maximumFoldRun p.run score n (latestMaximum score b a) d =
        ((Sampler.pure (latestMaximum score b a)).run d >>= fun (a,e) =>
          (Sampler.repeatCount (fun b => Sampler.map (latestMaximum score b) p) n a).run e)
      rw [Sampler.run_pure]
      exact ih _ _

def maximumAtCountRun [Monad m] [LE S] [DecidableLE S]
    (draw : C → m (A × C)) (score : A → S) : Nat → C → m (Option A × C)
  | 0,c => pure (none,c)
  | n+1,c => do
    let (a,d) ← draw c
    let (b,e) ← maximumFoldRun draw score n a d
    return (some b,e)

theorem maximumAtCountRun_refines [LE S] [DecidableLE S] (p : Sampler A)
    (score : A → S) (n : Nat) (c : Compact.Cursor) :
    maximumAtCountRun p.run score n c =
      (match n with
        | 0 => Sampler.pure none
        | k+1 => Sampler.map some (positiveMaximumFold p score k)).run c := by
  cases n with
  | zero => rfl
  | succ n =>
    change maximumAtCountRun p.run score (n+1) c =
      (Sampler.map some (positiveMaximumFold p score n)).run c
    rw [maximumAtCountRun,Sampler.map,Sampler.run_bind,positiveMaximumFold,Sampler.run_bind]
    cases he : p.run c with
    | none => rfl
    | some z =>
      obtain ⟨a,d⟩ := z
      change (maximumFoldRun p.run score n a d >>= fun (b,e) => some (some b,e)) =
        ((Sampler.repeatCount (fun b => Sampler.map (latestMaximum score b) p) n a).run d >>=
          fun (b,e) => (Sampler.pure (some b)).run e)
      rw [maximumFoldRun_refines]
      rfl

/-- No effect is invoked after the first passing release. -/
def firstPassingAtCountRun [Monad m] (draw : C → m (A × C))
    (keep : A → Bool) : Nat → C → m (Option A × C)
  | 0,c => pure (none,c)
  | n+1,c => do
    let (a,d) ← draw c
    if keep a then return (some a,d)
    else firstPassingAtCountRun draw keep n d

theorem firstPassingAtCountRun_refines (p : Sampler A)
    (keep : A → Bool) (n : Nat) (c : Compact.Cursor) :
    firstPassingAtCountRun p.run keep n c = (firstPassingAtCount p keep n).run c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [firstPassingAtCountRun,firstPassingAtCount,Sampler.run_bind]
    cases he : p.run c with
    | none => rfl
    | some z =>
      obtain ⟨a,d⟩ := z
      change (if keep a then some (some a,d) else firstPassingAtCountRun p.run keep n d) =
        (if keep a then Sampler.pure (some a) else firstPassingAtCount p keep n).run d
      split
      · rfl
      · exact ih d

/-- The count is sampled once, before any private draw. -/
def countedSelectionRun {A C S : Type} {m : Type → Type} [Monad m] [LE S] [DecidableLE S]
    (count : C → m (Nat × C)) (draw : C → m (A × C))
    (score : A → S) (keep : Option (A → Bool)) (c : C) : m (Option A × C) := do
  let (n,d) ← count c
  match keep with
  | none => maximumAtCountRun draw score n d
  | some f => firstPassingAtCountRun draw f n d

section Project

variable {A B C S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]

private theorem maximumFoldRun_project [LE S] [DecidableLE S]
    (draw : C → m (A × C)) (project : A → B) (score : B → S) (n : Nat) (b : A) (c : C) :
    (maximumFoldRun draw (score ∘ project) n b c >>= fun (a,d) => pure (project a,d)) =
    maximumFoldRun (fun c => draw c >>= fun (a,d) => pure (project a,d)) score n (project b) c := by
  induction n generalizing b c with
  | zero => simp [maximumFoldRun]
  | succ n ih =>
    simp only [maximumFoldRun,bind_assoc]
    congr 1
    funext ⟨a,d⟩
    rw [pure_bind,ih]
    congr 2
    unfold latestMaximum Function.comp
    split <;> rfl

private theorem maximumAtCountRun_project [LE S] [DecidableLE S]
    (draw : C → m (A × C)) (project : A → B) (score : B → S) (n : Nat) (c : C) :
    (maximumAtCountRun draw (score ∘ project) n c >>= fun (a,d) => pure (a.map project,d)) =
    maximumAtCountRun (fun c => draw c >>= fun (a,d) => pure (project a,d)) score n c := by
  cases n with
  | zero => simp [maximumAtCountRun]
  | succ n =>
    simp only [maximumAtCountRun,bind_assoc]
    congr 1
    funext ⟨a,d⟩
    rw [pure_bind,← maximumFoldRun_project draw project score]
    simp only [bind_assoc]
    congr 1
    funext ⟨b,e⟩
    simp only [pure_bind]
    rfl

private theorem firstPassingAtCountRun_project
    (draw : C → m (A × C)) (project : A → B) (keep : B → Bool) (n : Nat) (c : C) :
    (firstPassingAtCountRun draw (keep ∘ project) n c >>= fun (a,d) => pure (a.map project,d)) =
    firstPassingAtCountRun (fun c => draw c >>= fun (a,d) => pure (project a,d)) keep n c := by
  induction n generalizing c with
  | zero => simp [firstPassingAtCountRun]
  | succ n ih =>
    simp only [firstPassingAtCountRun,bind_assoc]
    congr 1
    funext ⟨a,d⟩
    simp only [pure_bind,Function.comp_apply]
    split
    · simp only [pure_bind]
      rfl
    · exact ih d

/-- Projecting the selected value is equivalent to projecting every draw,
    provided scoring and admission use only the projection. This is an
    equality of computations, including their draw effects and final cursor. -/
theorem countedSelectionRun_project [LE S] [DecidableLE S]
    (count : C → m (Nat × C)) (draw : C → m (A × C)) (project : A → B)
    (score : B → S) (keep : Option (B → Bool)) (c : C) :
    (countedSelectionRun count draw (score ∘ project) (keep.map (· ∘ project)) c >>=
      fun (a,d) => pure (a.map project,d)) =
    countedSelectionRun count (fun c => draw c >>= fun (a,d) => pure (project a,d)) score keep c := by
  simp only [countedSelectionRun,bind_assoc]
  congr 1
  funext ⟨n,d⟩
  cases keep with
  | none => exact maximumAtCountRun_project draw project score n d
  | some f => exact firstPassingAtCountRun_project draw project f n d

end Project

theorem countedSelectionRun_refines [LE S] [DecidableLE S] (count : Sampler Nat)
    (p : Sampler A) (score : A → S) (keep : Option (A → Bool)) (c : Compact.Cursor) :
    countedSelectionRun count.run p.run score keep c =
      (match keep with
        | none => randomMaximumFold count p score
        | some f => randomFirstPassing count p f).run c := by
  cases keep with
  | none =>
    change countedSelectionRun count.run p.run score none c = (randomMaximumFold count p score).run c
    rw [countedSelectionRun,randomMaximumFold,Sampler.run_bind]
    cases h : count.run c with
    | none => rfl
    | some z =>
      obtain ⟨n,d⟩ := z
      exact maximumAtCountRun_refines p score n d
  | some f =>
    change countedSelectionRun count.run p.run score (some f) c = (randomFirstPassing count p f).run c
    rw [countedSelectionRun,randomFirstPassing,Sampler.run_bind]
    cases h : count.run c with
    | none => rfl
    | some z =>
      obtain ⟨n,d⟩ := z
      exact firstPassingAtCountRun_refines p f n d

/-- One geometric trial with a fresh stop coin and child draw. A successful
    threshold check takes precedence over the stop bit. -/
noncomputable def geometricTrialKernel (draw : PMF A) (coin : PMF Bool)
    (keep : A → Bool) : PMF (Sum (Option A) Unit) :=
  coin.bind fun stop => draw.map (candidateTrial keep stop)

theorem geometricTrialKernel_eq_law (draw : PMF A) (coin : PMF Bool) (keep : A → Bool) :
    (geometricTrialKernel draw coin keep : Law (Sum (Option A) Unit)) = geometricTrialLaw draw coin keep := by
  classical
  funext z
  rw [geometricTrialKernel,PMF.bind_apply,geometricTrialLaw,Law.push,tsum_prod']
  apply tsum_congr
  intro b
  rw [PMF.map_apply,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro a
  by_cases h : candidateTrial keep b a = z
  · simp [Law.product,h]
  · simp [h,Ne.symm h]

theorem geometricTrialKernel_reject_le (draw : PMF A) (coin : PMF Bool) (keep : A → Bool) :
    geometricTrialKernel draw coin keep (.inr ()) ≤ coin false := by
  rw [geometricTrialKernel_eq_law]
  exact geometricTrialLaw_reject draw.tsum_coe coin keep

/-- A single geometric trial threads the cursor through the stop coin
    and then the candidate draw, in that order. -/
def geometricTrialRun {A C : Type} {m : Type → Type} [Monad m] (draw : C → m (A × C))
    (stop : C → m (Bool × C)) (keep : A → Bool) (c : C) :
    m (Sum (Option A) Unit × C) := do
  let (done,d) ← stop c
  let (a,e) ← draw d
  return (candidateTrial keep done a,e)

theorem geometricTrialRun_refines (p : Sampler A) (stop : Sampler Bool)
    (keep : A → Bool) (c : Compact.Cursor) :
    geometricTrialRun p.run stop.run keep c = (geometricCandidateBody p keep stop).run c := by
  rw [geometricTrialRun,geometricCandidateBody,Sampler.run_bind]
  cases he : stop.run c with
  | none => rfl
  | some z =>
    obtain ⟨b,d⟩ := z
    change (p.run d >>= fun (a,e) => some (candidateTrial keep b a,e)) =
      (Sampler.map (candidateTrial keep b) p).run d
    rw [Sampler.map,Sampler.run_bind]
    rfl

/-- Unfold one trial of the verified geometric loop on the logical tape. -/
theorem geometricCandidate_logical_step (p : Sampler A) (keep : A → Bool) (stop : Sampler Bool)
    (hc : ∀ c b d, stop.run c = some (b,d) → d.view.length < c.view.length)
    (xs : List Sampling.Byte) :
    (geometricCandidate p keep stop hc).logical xs =
      match (geometricCandidateBody p keep stop).logical xs with
      | none => none
      | some (.inl a,rest) => some (a,rest)
      | some (.inr (),rest) => (geometricCandidate p keep stop hc).logical rest := by
  let body := geometricCandidateBody p keep stop
  let g := geometricCandidate p keep stop hc
  change Compact.viewResult (Sampler.loopRun (fun _ : Unit => body)
    (geometricCandidateProgress p keep stop hc) () (Compact.cursor xs)) =
      (match Compact.viewResult (body.run (Compact.cursor xs)) with
      | none => none
      | some (.inl a,rest) => some (a,rest)
      | some (.inr (),rest) => g.logical rest)
  rw [Sampler.loopRun_eq]
  cases h : body.run (Compact.cursor xs) with
  | none => rfl
  | some z =>
    obtain ⟨z,d⟩ := z
    cases z with
    | inl a => rfl
    | inr u =>
      cases u
      exact g.refines d

theorem randomFirstPassing_law (count : Sampler Nat) (p : Sampler A)
    (keep : A → Bool) (hp : p.Normalized) :
    (randomFirstPassing count p keep).law =
      (Sampler.map (filterCandidate keep) (randomMaximum count p (passScore keep))).law := by
  rw [Sampler.map_law_push,randomMaximum_eq_law]
  have he : (randomFirstPassing count p keep).law =
      Law.bind count.law (fun n => (firstPassingAtCount p keep n).law) := by
    funext z
    rw [randomFirstPassing,Sampler.law_bind,Law.bind]
  rw [he]
  simp only [firstPassingAtCount_eq_law,firstPassingAtCountLaw_eq_push _ _ hp]
  simp only [randomMaximumLaw,← Law.bind_dirac,Law.bind_assoc]

def makeCountedMaximum [Domain D] [Metric M] [MetricSpace D M]
    [LinearOrder S] (m : Measurement D M A Id Compact.Sampler) (score : A → S)
    (count : Sampler Nat) (hc : count.Normalized)
    (privacy : PrivacyGuarantee → PrivacyGuarantee)
    (sound : ∀ (g : PrivacyGuarantee) (p q : Law A),
      p.IsProbability → q.IsProbability → g.Holds p q →
      (privacy g).Holds (randomMaximumLaw count.law p score) (randomMaximumLaw count.law q score)) :
    Measurement D M (Option A) Id Compact.Sampler where
  inputDomain := m.inputDomain
  inputMetric := m.inputMetric
  inputCompatible := m.inputCompatible
  eval x := randomMaximumFold count (m.eval x) score
  map d := privacy (m.map d)
  checked := fun _ _ => {
    normalized x hx := by
      change (∑' z, (randomMaximumFold count (m.eval x) score).law z) = 1
      rw [randomMaximumFold_law]
      exact randomMaximum_normalized _ _ _ hc (m.normalized x hx)
    private' x y d hx hy hxy := by
      rw [randomMaximumFold_law,randomMaximumFold_law,randomMaximum_eq_law,randomMaximum_eq_law]
      exact sound _ _ _ (m.normalized x hx) (m.normalized y hy) (m.private' x y d hx hy hxy)
  }

/-- The first-passing sampler stops before any unused child invocation.
    Its privacy guarantee is the binary-score maximum followed by filtering. -/
def makeCountedFirst [Domain D] [Metric M] [MetricSpace D M]
    (m : Measurement D M A Id Compact.Sampler) (keep : A → Bool)
    (count : Sampler Nat) (hc : count.Normalized)
    (privacy : PrivacyGuarantee → PrivacyGuarantee)
    (sound : ∀ (g : PrivacyGuarantee) (p q : Law A),
      p.IsProbability → q.IsProbability → g.Holds p q →
      (privacy g).Holds (randomMaximumLaw count.law p (passScore keep))
        (randomMaximumLaw count.law q (passScore keep))) :
    Measurement D M (Option A) Id Compact.Sampler where
  inputDomain := m.inputDomain
  inputMetric := m.inputMetric
  inputCompatible := m.inputCompatible
  eval x := randomFirstPassing count (m.eval x) keep
  map d := privacy (m.map d)
  checked := fun _ _ => {
    normalized x hx := Sampler.normalized_bind _ _ hc
      (firstPassingAtCount_normalized _ _ (m.normalized x hx))
    private' x y d hx hy hxy := by
      rw [randomFirstPassing_law _ _ _ (m.normalized x hx),
        randomFirstPassing_law _ _ _ (m.normalized y hy)]
      exact (privacy (m.map d)).postprocess_sound _ _ (filterCandidate keep)
        (by
          rw [randomMaximum_eq_law,randomMaximum_eq_law]
          exact sound _ _ _ (m.normalized x hx) (m.normalized y hy) (m.private' x y d hx hy hxy))
        (randomMaximum_normalized _ _ _ hc (m.normalized x hx))
        (randomMaximum_normalized _ _ _ hc (m.normalized y hy))
  }

/-- The executable public count and its privacy accountant are selected
    together. Native and typed construction use the same certified plan. -/
structure CandidateCountPlan where
  count : Sampler Nat
  normalized : count.Normalized
  privacy : PrivacyGuarantee → PrivacyGuarantee
  sound {A S : Type} [LinearOrder S] (g : PrivacyGuarantee) (p q : Law A)
    (score : A → S) :
    p.IsProbability → q.IsProbability → g.Holds p q →
    (privacy g).Holds (randomMaximumLaw count.law p score) (randomMaximumLaw count.law q score)

theorem CandidateCountPlan.kernel_sound {A S : Type} (plan : CandidateCountPlan) {c : PMF Nat}
    (hc : (c : Law Nat) = plan.count.law) (g : PrivacyGuarantee) (p q : PMF A)
    [LinearOrder S] (score : A → S) (keep : Option (A → Bool)) (hg : g.Holds p q) :
    (plan.privacy g).Holds (countedSelectionKernel c p score keep) (countedSelectionKernel c q score keep) := by
  have hp : Law.IsProbability p := p.tsum_coe
  have hq : Law.IsProbability q := q.tsum_coe
  cases keep with
  | none =>
    rw [countedSelectionKernel_maximum,countedSelectionKernel_maximum,hc]
    exact plan.sound g p q score hp hq hg
  | some f =>
    rw [countedSelectionKernel_first,countedSelectionKernel_first,hc]
    exact (plan.privacy g).push_sound _ _ (filterCandidate f)
      (plan.sound g p q (passScore f) hp hq hg)
      (randomMaximumLaw_probability _ _ _ plan.normalized hp)
      (randomMaximumLaw_probability _ _ _ plan.normalized hq)

def poissonCandidateCount (num den : Nat) (hd : 0 < den) : CandidateCountPlan where
  count := Sampler.poissonCount num den hd
  normalized := Sampler.poissonCount_normalized num den hd
  privacy g := poissonTightSelectionGuarantee g ((num : Rat)/den)
  sound g p q score hp hq hg :=
    poissonTightSelectionGuarantee_sound g num den hd p q score hp hq hg

def negativeBinomialCandidateCount (mean eta : Rat) : Option CandidateCountPlan := do
  if hm : 0 < mean then
    if he : -1 < eta ∧ eta ≤ 1 then
      match h : Sampler.certifyNegativeBinomialRate mean eta with
      | none => none
      | some rate =>
        let hr := (Sampler.certifyNegativeBinomialRate_sound mean eta rate h).1
        let Lg := negativeBinomialLogInv rate
        return {
          count := Sampler.negativeBinomialAtRate rate eta hr he
          normalized := Sampler.negativeBinomialAtRate_normalized rate eta hr he
          privacy := fun g => negativeBinomialGuarantee g mean eta Lg
          sound := fun g p q score hp hq hg =>
            negativeBinomialGuarantee_sound g mean rate eta hr he h hm p q score hp hq hg }
    else none
  else none

def makePoissonCandidateBest [Domain D] [Metric M] [MetricSpace D M] [LinearOrder S]
    (m : Measurement D M A Id Compact.Sampler) (score : A → S) (num den : Nat) (hd : 0 < den) :
    Measurement D M (Option A) Id Compact.Sampler :=
  let plan := poissonCandidateCount num den hd
  makeCountedMaximum m score plan.count plan.normalized plan.privacy
    (fun g p q hp hq hg => plan.sound g p q score hp hq hg)

def makePoissonCandidateAtLeast [Domain D] [Metric M] [MetricSpace D M]
    (m : Measurement D M A Id Compact.Sampler) (keep : A → Bool) (num den : Nat) (hd : 0 < den) :
    Measurement D M (Option A) Id Compact.Sampler :=
  let plan := poissonCandidateCount num den hd
  makeCountedFirst m keep plan.count plan.normalized plan.privacy
    (fun g p q hp hq hg => plan.sound g p q (passScore keep) hp hq hg)

def makeNegativeBinomialCandidateBest [Domain D] [Metric M] [MetricSpace D M]
    [LinearOrder S] (m : Measurement D M A Id Compact.Sampler) (score : A → S) (mean eta : Rat) :
    Option (Measurement D M (Option A) Id Compact.Sampler) := do
  if mean < 1 || eta ≤ -1 || 1 < eta then return ← none
  if mean = 1 then return m.postprocess some
  let plan ← negativeBinomialCandidateCount mean eta
  return makeCountedMaximum m score plan.count plan.normalized plan.privacy
    (fun g p q hp hq hg => plan.sound g p q score hp hq hg)

def makeNegativeBinomialCandidateAtLeast [Domain D] [Metric M] [MetricSpace D M]
    (m : Measurement D M A Id Compact.Sampler) (keep : A → Bool) (mean eta : Rat) :
    Option (Measurement D M (Option A) Id Compact.Sampler) := do
  if mean < 1 || eta ≤ -1 || 1 < eta then return ← none
  if mean = 1 then return m.postprocess (fun a => if keep a then some a else none)
  if eta = 1 then return ← makeGeometricCandidateAtMean m keep mean
  let plan ← negativeBinomialCandidateCount mean eta
  return makeCountedFirst m keep plan.count plan.normalized plan.privacy
    (fun g p q hp hq hg => plan.sound g p q (passScore keep) hp hq hg)

end OpenDP
