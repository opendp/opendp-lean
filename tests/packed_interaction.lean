module

import OpenDP.Dynamic.PackedMixed
import OpenDP.Measurements.Laplace
import all OpenDP.Dynamic.Core
import all OpenDP.Dynamic.Definitions

open OpenDP OpenDP.Dynamic
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

local instance (k : SpaceKey) : Domain k.D := k.domainInst
local instance (k : SpaceKey) : Metric k.M := k.metricInst
local instance (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

private abbrev k : SpaceKey := ⟨.int,.absolute .nat⟩
private abbrev s : PackedSpace := ⟨k,{},.unit,trivial⟩
private def laplace : k.VerifiedMeas Int :=
  makeDiscreteLaplace s.domain s.metric 1 1 (by decide) (by decide)
private def p : PackedMeasurement := packMeasurement k .int laplace
private abbrev o : PackedOdometer := ⟨s,none⟩
private def d : Metric.Distance o.input.kind.M := by exact (1 : Nat)

example : ffiMakeOdometer s = .odometer o := rfl

private def query : SerialRequest o (· d) where
  packed := p
  key := rfl
  typed := laplace.postprocess (Value.mk .int)
  refines := ⟨rfl,rfl,fun _ => rfl,fun x => (samplerRelease_refines (laplace.eval x)).map _⟩
  domain := rfl
  metric := rfl
  checked := by
    change k.checkDescriptors s.domain s.domain s.metric s.metric = .ok ()
    unfold SpaceKey.checkDescriptors
    rfl
  cost := laplace.map d
  prepared := rfl

-- Feed the exact selected cost of the built-in release into the nested
-- theorem. Check all horizons and answer-dependent child analysts.
private theorem checked : k.checkDescriptors s.domain s.domain s.metric s.metric = .ok () := query.checked

example (run : NestedFixedSchedule o d (2,0) [(1,0)] query Nat (fixedDPStart o d [(1,0)] checked))
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val d)
    (analyst : Value → Analyst (SerialRequest o (· d)) (Option Value)) (n : Nat) :
    let cap : PrivacyGuarantee := .symmetric {approxDP := some ⟨Numerics.roundUp 2,0⟩}
    cap.Holds (run.view (1,1) x analyst n) (run.view (1,1) y analyst n) := by
  exact (run.exhausted_approxDP checked ⟨by decide,by decide⟩ (by decide +kernel)
    (by decide +kernel) d (by decide +kernel) x y close analyst n).2

-- The wider distance is rejected, rather than certified at the unit cap.
example (o : PackedOdometer) (d e : Metric.Distance o.input.kind.M)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (outside : o.input.covers e d = false) :
    (fixedDPStart o d [(1,0)] checked).publicMap e = .error .invalidDistance := by
  rw [fixedDPStart_map,outside]
  rfl

-- The mixed proof cannot be read as a full `Holds` result: a reachable
-- zero-slack product also publishes Rényi and zCDP fields.
example :
    let cap := PrivacyGuarantee.symmetric {approxDP := some ⟨Numerics.roundUp 1,0⟩}
    let g := (laplace.map d).product cap
    g.forward.renyi.isSome = true ∧ g.forward.zcdp.isSome = true ∧
      g.reverse.renyi.isSome = true ∧ g.reverse.zcdp.isSome = true := by decide +kernel

/-- info: 'OpenDP.Dynamic.PackedMeasurement.oneShot_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PackedMeasurement.oneShot_view

/-- info: 'OpenDP.Dynamic.NestedFixedSchedule.exhausted_approxDP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NestedFixedSchedule.exhausted_approxDP

/-- info: 'OpenDP.Dynamic.Packed.thenMeasurement_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Packed.thenMeasurement_view

/-- info: 'OpenDP.Dynamic.MixedFixedRuntime.approxDP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MixedFixedRuntime.approxDP

/-- info: 'OpenDP.Dynamic.FilterRosterRuntime.packed_zCDPPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FilterRosterRuntime.packed_zCDPPair
