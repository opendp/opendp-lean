module

public import OpenDP.Protocols.Definitions

@[expose] public section

open scoped ENNReal

set_option warningAsError true

namespace OpenDP

/-- Realized costs of an adaptive transcript. In contrast to
    PrivacyGuarantee, these fields do not describe a pair of fixed laws. -/
structure RealizedPrivacyLoss where
  approxDP : Option (Rat × Rat)
  approxZCDP : Option (Rat × Rat)
  forward : Option RenyiRepresentation
  reverse : Option RenyiRepresentation

/-- Directional pointwise ex-post privacy. The bound can vary with the
    observed transcript; this is not a uniform privacy guarantee. -/
abbrev Odometer.PointwiseHolds (p q : Law A) (factor : A → ℝ≥0∞) (out : A) : Prop :=
  p out ≤ factor out * q out

/-- A compensated Rényi moment. The order and compensation function are
    fixed before the transcript; the evaluated weight may vary by outcome.
    The theorems establishing this relation impose the relevant order
    and cost hypotheses. -/
abbrev Odometer.WeightedRenyiHolds (p q : Law A) (alpha : ℝ)
    (weight : A → ℝ≥0∞) : Prop :=
  (∑' out, weight out * (p out^alpha * q out^(1-alpha))) ≤ 1

/-- Censor a law to a public cap-fitting event, mapping every other
    outcome to the same observable rejection. This is a pushforward,
    not conditioning on the event. -/
noncomputable abbrev Odometer.censor (p : Law A) (event : A → Bool) : Law (Option A) :=
  p.push (fun out => if event out then some out else none)

/-- The cost of a realized transcript is not a fixed privacy parameter.
    Every one-shot query contributes its public cost. -/
def transcriptCost (cost : Q → Rat) (history : History Q (Option A)) : Rat :=
  (history.map fun qa => cost qa.1).sum

/-- Only child creation incurs a cost. Retain the creation sequence in
    reverse chronological order, as required by the existing budget replay. -/
def concurrentSpawnHistory :
    History (ConcurrentQuery I Q) (ConcurrentAnswer A) → History I (Option Unit)
  | [] => []
  | (.inl i,_)::h => (i,some ())::concurrentSpawnHistory h
  | (.inr _,_)::h => concurrentSpawnHistory h

/-- The declared cost factor is charged once per spawn, not per
    subsequent query. Repeated occurrences of the same identity are
    distinct independent children. -/
noncomputable def concurrentRealizedFactor (cost : I → ℝ≥0∞)
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) : ℝ≥0∞ :=
  ((concurrentSpawnHistory h).map fun e => cost e.1).prod

/-- Scalar reporting is the same sum of creation costs as before,
    with no cost incurred by a routed query. -/
def concurrentTranscriptCost (cost : I → Rat)
    (h : History (ConcurrentQuery I Q) (ConcurrentAnswer A)) : Rat :=
  ((concurrentSpawnHistory h).map fun e => cost e.1).sum

end OpenDP
