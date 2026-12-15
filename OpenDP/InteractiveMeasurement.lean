module

public import OpenDP.Core
public import OpenDP.Protocols

@[expose] public section

namespace OpenDP

set_option warningAsError true

section
variable [Domain D] [Metric K] [MetricSpace D K]

/-- A proof-carrying interactive measurement has a transcript privacy map.
    Its release is an interaction, not a law on stateful closure identities.
    The protocol is a mathematical specification; a native driver must
    separately refine its transitions. -/
structure InteractiveMeasurement (D K : Type) [Domain D] [Metric K] [MetricSpace D K]
    (Q : Type u) (A : Type) where
  inputDomain : D
  inputMetric : K
  inputCompatible : MetricSpace.compatible inputDomain inputMetric
  protocol : Protocol (ValidInput inputDomain) Q A
  map : Metric.Distance K → Option PrivacyGuarantee
  private' : ∀ x y d g, MetricSpace.close inputDomain inputMetric x.val y.val d →
    map d = some g → protocol.TranscriptPrivate x y g

/-- A transcript certificate at one input radius induces a partial privacy
    map on every distance covered by that radius. -/
def InteractiveMeasurement.atRadius (domain : D) (metric : K)
    (hc : MetricSpace.compatible domain metric) (dIn : Metric.Distance K)
    (covers : Metric.Distance K → Bool)
    (hcover : ∀ d x y, covers d = true →
      MetricSpace.close domain metric x y d → MetricSpace.close domain metric x y dIn)
    (protocol : Protocol (ValidInput domain) Q A) (guarantee : PrivacyGuarantee)
    (map : Metric.Distance K → Option PrivacyGuarantee)
    (hmap : ∀ d, map d = if covers d then some guarantee else none)
    (hprivate : ∀ x y : ValidInput domain, MetricSpace.close domain metric x.val y.val dIn →
      protocol.TranscriptPrivate x y guarantee) : InteractiveMeasurement D K Q A where
  inputDomain := domain
  inputMetric := metric
  inputCompatible := hc
  protocol := protocol
  map := map
  private' x y d g hxy hg := by
    rw [hmap d] at hg
    by_cases hd : covers d = true
    · have he : guarantee = g := by simpa [hd] using hg
      subst g
      exact hprivate x y (hcover d x.val y.val hd hxy)
    · simp [hd] at hg

end

end OpenDP
