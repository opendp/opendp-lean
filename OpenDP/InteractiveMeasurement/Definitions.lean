module

public import OpenDP.Core.Definitions
public import OpenDP.Protocols.Definitions

@[expose] public section

set_option warningAsError true

namespace OpenDP

/-- A proof-carrying interactive measurement has a transcript privacy map.
    Its release is an interaction, not a law on stateful closure identities.
    The protocol is a mathematical specification; a native driver must
    separately refine its transitions. -/
structure InteractiveMeasurement (D K : Type) [Domain D] [Metric K] [MetricSpace D K]
    (Q : Type u) (A : Type) where
  inputDomain : D
  inputMetric : K
  inputCompatible : MetricSpace.compatible inputDomain inputMetric
  protocol : Protocol.{u, 0} (ValidInput inputDomain) Q A
  map : Metric.Distance K → Option PrivacyGuarantee
  private' : ∀ x y d g, MetricSpace.close inputDomain inputMetric x.val y.val d →
    map d = some g → protocol.TranscriptPrivate x y g

end OpenDP
