module

public import OpenDP.Reporting
public import OpenDP.Samplers
public import Mathlib.Order.TypeTags

@[expose] public section

open scoped ENNReal

namespace OpenDP

open Compact (Sampler)

set_option warningAsError true

/-- Only the score is ordered. Equal scores retain the later candidate. -/
def latestMaximum [LE S] [DecidableLE S] (score : A → S) (a b : A) : A :=
  if score a ≤ score b then b else a

/-- Order binary64 scores using a natural-number rank. NaNs are bottom,
    signed zeros tie, and both infinities have their usual positions.
    Privacy accounting needs only the linear order on the ranks. -/
def candidateFloatRank (score : Float) : Nat :=
  let bits := score.toBits.toNat
  let midpoint : Nat := 2^63
  if score.isNaN then 0
  else if bits < midpoint then midpoint + bits
  else 2*midpoint - bits

/-- Rejected releases have a rank below every accepted release. -/
def optionalCandidateRank (rank : A → Nat) : Option A → Nat
  | none => 0
  | some a => rank a + 1

theorem latestMaximum_optional_none (rank : A → Nat) (a : Option A) :
    latestMaximum (optionalCandidateRank rank) none a = a := by
  cases a <;> simp [latestMaximum,optionalCandidateRank]

/-- Discard invalid scores, but otherwise use the same latest-maximum
    decision in finite-tape and effectful evaluation. -/
def latestValidMaximum [LE S] [DecidableLE S] (score : A → S)
    (valid : A → Bool) (best : Option A) (next : A) : Option A :=
  if valid next then some (best.elim next (fun a => latestMaximum score a next))
  else best

/-- Invalid scores are a bottom rank, not a conditioning event. -/
def candidateRank (score : A → S) (valid : A → Bool) (a : A) : WithBot S :=
  if valid a then (score a : WithBot S) else ⊥

theorem latestValidMaximum_filter [LinearOrder S] (score : A → S)
    (valid : A → Bool) (a b : A) :
    (some (latestMaximum (candidateRank score valid) a b)).filter valid =
      latestValidMaximum score valid ((some a).filter valid) b := by
  cases ha : valid a <;> cases hb : valid b <;>
    simp [latestValidMaximum,latestMaximum,candidateRank,ha,hb,Option.filter]
  split <;> simp_all


def independentMaximum [LE S] [DecidableLE S] (p q : Sampler A)
    (score : A → S) : Sampler A :=
  p.bind fun a => Sampler.map (latestMaximum score a) q

theorem independentMaximum_normalized [LE S] [DecidableLE S] (p q : Sampler A)
    (score : A → S) (hp : p.Normalized) (hq : q.Normalized) :
    (independentMaximum p q score).Normalized :=
  Sampler.normalized_bind _ _ hp fun a => Sampler.map_normalized (latestMaximum score a) q hq

noncomputable def independentMaximumLaw [LE S] [DecidableLE S] (p q : Law A)
    (score : A → S) : Law A :=
  p.bind fun a => q.push (latestMaximum score a)

theorem independentMaximum_eq_law [LE S] [DecidableLE S] (p q : Sampler A)
    (score : A → S) : (independentMaximum p q score).law = independentMaximumLaw p.law q.law score := by
  funext z
  rw [independentMaximum,Sampler.law_bind]
  apply tsum_congr
  intro a
  congr 1
  classical
  rw [Sampler.map,Sampler.law_bind]
  change (∑' b, q.law b * (Sampler.pure (latestMaximum score a b)).law z) =
    Law.push q.law (latestMaximum score a) z
  unfold Law.push
  apply tsum_congr
  intro b
  by_cases h : latestMaximum score a b = z
  · simp [Sampler.law_pure,h]
  · simp [Sampler.law_pure,h,Ne.symm h]

/-- A point mass splits into two disjoint cases: the later draw wins
    against an inclusive lower-score event, or the earlier draw wins
    against a strict lower-score event. No tie-breaking randomness is
    introduced. -/
theorem independentMaximumLaw_apply [LinearOrder S] (p q : Law A)
    (score : A → S) (z : A) :
    independentMaximumLaw p q score z =
      q z * Law.mass p (fun a => decide (score a ≤ score z)) +
      p z * Law.mass q (fun b => decide (score b < score z)) := by
  classical
  unfold independentMaximumLaw Law.bind Law.push
  calc
    _ = ∑' a, p a *
        (∑' b, ((if b = z ∧ score a ≤ score z then q b else 0) +
          (if a = z ∧ score b < score z then q b else 0))) := by
      apply tsum_congr
      intro a
      congr 1
      apply tsum_congr
      intro b
      by_cases hab : score a ≤ score b
      · rw [latestMaximum,ite_eq_left hab]
        by_cases haz : a = z <;> by_cases hbz : b = z <;>
          simp_all [not_le,eq_comm]
      · rw [latestMaximum,ite_eq_right hab]
        by_cases haz : a = z <;> by_cases hbz : b = z <;>
          simp_all [not_le,eq_comm]
    _ = ∑' a, p a *
        ((if score a ≤ score z then q z else 0) +
          (if a = z then Law.mass q (fun b => decide (score b < score z)) else 0)) := by
      apply tsum_congr
      intro a
      rw [tsum_add]
      congr 2
      · rw [tsum_eq_single z]
        · simp
        · intro b hb
          simp [hb]
      · by_cases ha : a = z
        · simp [ha,Law.mass]
        · simp [ha]
    _ = _ := by
      simp only [mul_add,tsum_add]
      congr 1
      · unfold Law.mass
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro a
        by_cases h : score a ≤ score z <;> simp [h,mul_comm]
      · rw [tsum_eq_single z]
        · simp
        · intro a ha
          simp [ha]

/-- An event closed under taking a maximum has multiplicative mass for
    independent draws. This is used for both strict and inclusive CDFs. -/
theorem independentMaximumLaw_mass [LE S] [DecidableLE S] (p q : Law A)
    (score : A → S) (event : A → Bool)
    (he : ∀ a b, event (latestMaximum score a b) = (event a && event b)) :
    Law.mass (independentMaximumLaw p q score) event = Law.mass p event * Law.mass q event := by
  rw [independentMaximumLaw,Law.bind_mass]
  conv_rhs => rw [Law.mass,← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro a
  rw [Law.push_mass]
  simp only [Law.mass,Function.comp_apply,he]
  cases event a <;> simp

theorem latestMaximum_le [LinearOrder S] (score : A → S) (a b : A) (t : S) :
    decide (score (latestMaximum score a b) ≤ t) =
      (decide (score a ≤ t) && decide (score b ≤ t)) := by
  by_cases h : score a ≤ score b
  · simp only [latestMaximum,ite_eq_left h]
    by_cases hb : score b ≤ t
    · simp [hb,h.trans hb]
    · simp [hb]
  · simp only [latestMaximum,ite_eq_right h]
    by_cases ha : score a ≤ t
    · simp [ha,(le_of_lt (lt_of_not_ge h)).trans ha]
    · simp [ha]

theorem latestMaximum_lt [LinearOrder S] (score : A → S) (a b : A) (t : S) :
    decide (score (latestMaximum score a b) < t) =
      (decide (score a < t) && decide (score b < t)) := by
  by_cases h : score a ≤ score b
  · simp only [latestMaximum,ite_eq_left h]
    by_cases hb : score b < t
    · simp [hb,h.trans_lt hb]
    · simp [hb]
  · simp only [latestMaximum,ite_eq_right h]
    by_cases ha : score a < t
    · simp [ha,(lt_of_not_ge h).trans ha]
    · simp [ha]

/-- Algebraic specification of a positive fixed-count maximum.
    The index n denotes n+1 draws. The runtime fold will use the same
    update rule with only the current best candidate retained. -/
def positiveMaximum [LE S] [DecidableLE S] (p : Sampler A) (score : A → S) :
    Nat → Sampler A
  | 0 => p
  | n+1 => independentMaximum (positiveMaximum p score n) p score

theorem positiveMaximum_normalized [LE S] [DecidableLE S] (p : Sampler A)
    (score : A → S) (hp : p.Normalized) (n : Nat) :
    (positiveMaximum p score n).Normalized := by
  induction n with
  | zero => exact hp
  | succ n ih => exact independentMaximum_normalized _ _ _ ih hp

noncomputable def positiveMaximumLaw [LE S] [DecidableLE S] (p : Law A) (score : A → S) :
    Nat → Law A
  | 0 => p
  | n+1 => independentMaximumLaw (positiveMaximumLaw p score n) p score

theorem positiveMaximum_eq_law [LE S] [DecidableLE S] (p : Sampler A)
    (score : A → S) (n : Nat) : (positiveMaximum p score n).law = positiveMaximumLaw p.law score n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [positiveMaximum,positiveMaximumLaw,independentMaximum_eq_law,ih]

theorem positiveMaximumLaw_probability [LE S] [DecidableLE S] (p : Law A)
    (score : A → S) (hp : p.IsProbability) (n : Nat) : (positiveMaximumLaw p score n).IsProbability := by
  induction n with
  | zero => exact hp
  | succ n ih => exact Law.bind_probability _ _ ih (fun _ => p.push_probability hp _)

theorem positiveMaximumLaw_mass [LE S] [DecidableLE S] (p : Law A)
    (score : A → S) (event : A → Bool)
    (he : ∀ a b, event (latestMaximum score a b) = (event a && event b)) (n : Nat) :
    Law.mass (positiveMaximumLaw p score n) event = (Law.mass p event)^(n+1) := by
  induction n with
  | zero => simp [positiveMaximumLaw]
  | succ n ih => rw [positiveMaximumLaw,independentMaximumLaw_mass _ _ _ _ he,ih,pow_succ _ (n+1)]

/-- Divided differences without division by the probability of a tie.
    The recursion includes the diagonal case exactly. -/
noncomputable def maximumWeight (l u : ℝ≥0∞) : Nat → ℝ≥0∞
  | 0 => 1
  | n+1 => u^(n+1) + l*maximumWeight l u n

theorem positiveMaximumLaw_apply [LinearOrder S] (p : Law A) (score : A → S)
    (n : Nat) (z : A) :
    positiveMaximumLaw p score n z =
      p z * maximumWeight
        (Law.mass p (fun a => decide (score a < score z)))
        (Law.mass p (fun a => decide (score a ≤ score z))) n := by
  induction n with
  | zero => simp [positiveMaximumLaw,maximumWeight]
  | succ n ih =>
    rw [positiveMaximumLaw,independentMaximumLaw_apply,ih,
      positiveMaximumLaw_mass _ _ _ (fun a b => latestMaximum_le score a b (score z)),
      maximumWeight,mul_add]
    ac_rfl

/-- Zero repetitions produce no candidate. Positive repetitions reuse
    the fixed-count law; the count is drawn independently of the data. -/
def maximumAtCount [LE S] [DecidableLE S] (p : Sampler A) (score : A → S) :
    Nat → Sampler (Option A)
  | 0 => Sampler.pure none
  | n+1 => Sampler.map some (positiveMaximum p score n)

def randomMaximum [LE S] [DecidableLE S] (count : Sampler Nat) (p : Sampler A)
    (score : A → S) : Sampler (Option A) :=
  count.bind (maximumAtCount p score)

noncomputable def maximumAtCountLaw [LE S] [DecidableLE S] (p : Law A) (score : A → S) :
    Nat → Law (Option A)
  | 0 => Law.dirac none
  | n+1 => (positiveMaximumLaw p score n).push some

noncomputable def randomMaximumLaw [LE S] [DecidableLE S] (count : Law Nat) (p : Law A)
    (score : A → S) : Law (Option A) :=
  count.bind (maximumAtCountLaw p score)

theorem maximumAtCount_eq_law [LE S] [DecidableLE S] (p : Sampler A) (score : A → S)
    (n : Nat) : (maximumAtCount p score n).law = maximumAtCountLaw p.law score n := by
  classical
  cases n with
  | zero => funext z; simp [maximumAtCount,maximumAtCountLaw,Sampler.law_pure,Law.dirac]
  | succ n =>
    funext z
    rw [maximumAtCount,maximumAtCountLaw,← positiveMaximum_eq_law,Sampler.map,Sampler.law_bind,Law.push]
    apply tsum_congr
    intro a
    by_cases h : some a = z
    · simp [Sampler.law_pure,h]
    · simp [Sampler.law_pure,h,Ne.symm h]

theorem randomMaximum_eq_law [LE S] [DecidableLE S] (count : Sampler Nat) (p : Sampler A)
    (score : A → S) : (randomMaximum count p score).law = randomMaximumLaw count.law p.law score := by
  funext z
  rw [randomMaximum,Sampler.law_bind,randomMaximumLaw,Law.bind]
  simp only [maximumAtCount_eq_law]

theorem maximumAtCountLaw_probability [LE S] [DecidableLE S] (p : Law A) (score : A → S)
    (hp : p.IsProbability) (n : Nat) : (maximumAtCountLaw p score n).IsProbability := by
  cases n with
  | zero => exact Law.dirac_probability _
  | succ n => exact Law.push_probability _ (positiveMaximumLaw_probability p score hp n) _

theorem randomMaximumLaw_probability [LE S] [DecidableLE S] (count : Law Nat) (p : Law A)
    (score : A → S) (hc : count.IsProbability) (hp : p.IsProbability) :
    (randomMaximumLaw count p score).IsProbability :=
  Law.bind_probability _ _ hc (maximumAtCountLaw_probability p score hp)

theorem maximumAtCountLaw_some [LinearOrder S] (p : Law A) (score : A → S) (n : Nat) (z : A) :
    maximumAtCountLaw p score (n+1) (some z) = positiveMaximumLaw p score n z := by
  classical
  rw [maximumAtCountLaw,Law.push,tsum_eq_single z]
  · simp
  · intro a ha
    simp [ha]

theorem maximumAtCountLaw_none [LE S] [DecidableLE S] (p : Law A) (score : A → S) (n : Nat) :
    maximumAtCountLaw p score (n+1) none = 0 := by
  classical
  simp [maximumAtCountLaw,Law.push]

theorem randomMaximumLaw_none [LE S] [DecidableLE S] (count : Law Nat) (p : Law A) (score : A → S) :
    randomMaximumLaw count p score none = count 0 := by
  classical
  rw [randomMaximumLaw,Law.bind,tsum_eq_single 0]
  · simp [maximumAtCountLaw,Law.dirac]
  · intro n hn
    cases n with
    | zero => contradiction
    | succ n => simp [maximumAtCountLaw_none]

theorem randomMaximum_normalized [LE S] [DecidableLE S] (count : Sampler Nat)
    (p : Sampler A) (score : A → S) (hc : count.Normalized) (hp : p.Normalized) :
    (randomMaximum count p score).Normalized := by
  apply Sampler.normalized_bind _ _ hc
  intro n
  cases n with
  | zero => exact Sampler.pure_normalized _
  | succ n => exact Sampler.map_normalized _ _ (positiveMaximum_normalized p score hp n)

/-- The random-count weight is the divided difference of the probability
    generating function, including its diagonal value. -/
noncomputable def randomMaximumWeight (count : Sampler Nat) (l u : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : Nat, count.law (n+1)*maximumWeight l u n

theorem randomMaximumLaw_some [LinearOrder S] (count : Sampler Nat)
    (p : Law A) (score : A → S) (z : A) :
    randomMaximumLaw count.law p score (some z) =
      p z * randomMaximumWeight count
        (Law.mass p (fun a => decide (score a < score z)))
        (Law.mass p (fun a => decide (score a ≤ score z))) := by
  classical
  rw [randomMaximumLaw,Law.bind,tsum_eq_zero_add' CompleteLattice.summable]
  have hz : maximumAtCountLaw p score 0 (some z) = 0 := by simp [maximumAtCountLaw,Law.dirac]
  rw [hz,mul_zero,zero_add]
  unfold randomMaximumWeight
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [maximumAtCountLaw_some,positiveMaximumLaw_apply]
  ac_rfl

open FloatLib.Floats.Formats.BinaryInterchange

/-- Preserve an available zero certificate, independently of the relaxation
    used to bound positive privacy costs. This also permits subsampling. -/
def selectionPreserveZero (g out : PrivacyGuarantee) : PrivacyGuarantee :=
  if g.forward.zeroBound && g.reverse.zeroBound then
    PrivacyGuarantee.pureDP (Model.posZero FloatFormat.binary64)
  else out

theorem selectionPreserveZero_law_sound (g out : PrivacyGuarantee)
    (p q : Law A) (P Q : Law B)
    (hp : p.IsProbability) (hq : q.IsProbability) (hg : g.Holds p q)
    (hcongr : p = q → P = Q) (hout : out.Holds P Q) :
    (selectionPreserveZero g out).Holds P Q := by
  unfold selectionPreserveZero
  split
  next hz =>
    have hz' : g.forward.zeroBound = true ∧ g.reverse.zeroBound = true := by
      simpa only [Bool.and_eq_true] using hz
    have hf := g.forward.zeroBound_sound p q hp hq hg.1 hz'.1
    have hr := g.reverse.zeroBound_sound q p hq hp hg.2 hz'.2
    have hpoint (v w : Law A) (h : ∀ e, v.mass e ≤ w.mass e) (z : A) : v z ≤ w z := by
      have h' : ∀ e, v.mass e ≤ (1 : ℝ≥0∞)*w.mass e := by simpa using h
      simpa using Law.point_le_mul v w 1 h' z
    have he : p = q := by
      funext z
      exact le_antisymm (hpoint _ _ hf z) (hpoint _ _ hr z)
    rw [hcongr he]
    exact PrivacyGuarantee.pureDP_sound _ _ _
      (MaxDivergence.reflexive _) (MaxDivergence.reflexive _)
  next => exact hout

end OpenDP
