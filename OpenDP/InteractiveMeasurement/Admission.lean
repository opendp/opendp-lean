module

public import OpenDP.InteractiveMeasurement.Definitions
public import OpenDP.Accounting.Budget

@[expose] public section

namespace OpenDP

open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

/-- A finite approximate-DP map can certify nesting only when its
    extracted cost has a mechanism-level witness, not just a private
    view for each analyst separately. -/
def InteractiveMeasurement.StrongApproxDPCost [Domain D] [Metric K] [MetricSpace D K]
    (m : InteractiveMeasurement D K Q A) : Prop :=
  ∀ x y d g c, MetricSpace.close m.inputDomain m.inputMetric x.val y.val d →
    m.map d = some g → g.approxDPCost = some c → c.2 < 1 →
    m.protocol.StrongApproxDP x y c

def InteractiveMeasurement.StrongApproxZCDPCost [Domain D] [Metric K] [MetricSpace D K]
    (m : InteractiveMeasurement D K Q A) : Prop :=
  ∀ x y d g c, MetricSpace.close m.inputDomain m.inputMetric x.val y.val d →
    m.map d = some g → g.approxZCDPCost = some c → c.delta < 1 →
    m.protocol.StrongApproxZCDP x y (c.rho,c.delta)

/-- The strong certificate concerns the accountant-selected table, not
    independent per-order mixtures or an alternative cheaper curve. -/
def InteractiveMeasurement.StrongRenyiCost [Domain D] [Metric K] [MetricSpace D K]
    (m : InteractiveMeasurement D K Q A) (orders : Array Numerics.Binary64) : Prop :=
  ∀ x y d g t (reverse : Bool),
    MetricSpace.close m.inputDomain m.inputMetric x.val y.val d →
    m.map d = some g →
    (if reverse then g.withPureZCDP.reverse else g.withPureZCDP.forward).mixtureTable orders = some t →
    t.delta < 1 → (∀ i : Fin orders.size, Model.isFinite t.values[i.val] = true) →
    m.protocol.StrongRenyiTable (if reverse then y else x) (if reverse then x else y) t

end OpenDP
