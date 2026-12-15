module

public import OpenDP.InteractiveMeasurement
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

section
variable [Domain DI] [Metric MI] [MetricSpace DI MI]
  [Domain DO] [Metric MO] [MetricSpace DO MO]
  (m : InteractiveMeasurement DO MO Q A) (f : VerifiedTransformation DI MI DO MO)
  (hd : f.outputDomain = m.inputDomain) (hm : f.outputMetric = m.inputMetric)

theorem InteractiveMeasurement.preprocess_strongApproxDP (hs : m.StrongApproxDPCost) :
    (m.preprocess f hd hm).StrongApproxDPCost := by
  intro x y d g c hxy hg hc hdelta
  have h := f.stable x.val y.val d x.property y.property hxy
  rw [hd,hm] at h
  have hw := hs ⟨f.eval x.val,hd ▸ f.valid x.val x.property⟩
    ⟨f.eval y.val,hd ▸ f.valid y.val y.property⟩ (f.map d) g c h hg hc hdelta
  exact ⟨Protocol.contramap_strong _ _ x y _ _ hw.1,
    Protocol.contramap_strong _ _ y x _ _ hw.2⟩

theorem InteractiveMeasurement.preprocess_strongApproxZCDP (hs : m.StrongApproxZCDPCost) :
    (m.preprocess f hd hm).StrongApproxZCDPCost := by
  intro x y d g c hxy hg hc hdelta
  have h := f.stable x.val y.val d x.property y.property hxy
  rw [hd,hm] at h
  have hw := hs ⟨f.eval x.val,hd ▸ f.valid x.val x.property⟩
    ⟨f.eval y.val,hd ▸ f.valid y.val y.property⟩ (f.map d) g c h hg hc hdelta
  exact ⟨Protocol.contramap_strong _ _ x y _ _ hw.1,
    Protocol.contramap_strong _ _ y x _ _ hw.2⟩

theorem InteractiveMeasurement.preprocess_strongRenyi (orders : Array Numerics.Binary64)
    (hs : m.StrongRenyiCost orders) :
    (m.preprocess f hd hm).StrongRenyiCost orders := by
  intro x y d g t reverse hxy hg ht hdelta hf
  have h := f.stable x.val y.val d x.property y.property hxy
  rw [hd,hm] at h
  have hw := hs ⟨f.eval x.val,hd ▸ f.valid x.val x.property⟩
    ⟨f.eval y.val,hd ▸ f.valid y.val y.property⟩ (f.map d) g t reverse h hg ht hdelta hf
  cases reverse
  · exact Protocol.contramap_strong _ _ x y _ _ hw
  · exact Protocol.contramap_strong _ _ y x _ _ hw

end

end OpenDP
