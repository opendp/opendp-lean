module

import OpenDP.Dynamic.PackedMixed
import OpenDP.ConcurrentProduct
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
    cap.Holds (run.view (1,1) x analyst n) (run.view (1,1) y analyst n) ∧
      ∀ cost : Rat × Rat, 0 < cost.1 → scalarMassCharge 1 (0,1) cost = none := by
  refine ⟨(run.exhausted_approxDP checked ⟨by decide,by decide⟩ (by decide +kernel)
    (by decide +kernel) d (by decide +kernel) x y close analyst n).2,?_⟩
  simpa only [sub_zero] using
    (NestedFixedSchedule.exhausted_additive (2,0) (1,1) (0,1) (1,0) (1,0)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).2

-- Non-unit child allocation with positive slack, and neither coordinate
-- of the parent exhausted by the ordinary Laplace submission.
example (run : NestedFixedSchedule o d (4,1/2) [(2,1/4)] query Nat (fixedDPStart o d [(2,1/4)] checked))
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val d)
    (analyst : Value → Analyst (SerialRequest o (· d)) (Option Value)) (n : Nat) :
    let cap : PrivacyGuarantee := .symmetric {approxDP := some ⟨Numerics.roundUp 4,1/2⟩}
    cap.Holds (run.view (2,3/4) x analyst n) (run.view (2,3/4) y analyst n) := by
  exact (run.approxDP checked (by decide +kernel) (by intro b hb; rw [List.mem_singleton.mp hb]; decide +kernel)
    ⟨by decide,by decide⟩ (by decide +kernel) (2,1/4) (1,0) (2,3/4) (1,3/4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    d (by decide +kernel) x y close analyst n).2

-- The wider distance is rejected, rather than certified at the unit cap.
example (o : PackedOdometer) (d e : Metric.Distance o.input.kind.M)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (outside : o.input.covers e d = false) :
    (fixedDPStart o d [(1,0)] checked).publicMap e = .error .invalidDistance := by
  rw [fixedDPStart_map,outside]
  rfl

private def unitChild := (fixedDPStart o d [(1,0)] checked).packed
private def mixedCap := (laplace.map d).product
  (.symmetric {approxDP := some ⟨Numerics.roundUp 1,0⟩})

-- The native mixed product publishes all three fields in each direction.
example : mixedCap.forward.renyi.isSome = true ∧ mixedCap.forward.zcdp.isSome = true ∧
    mixedCap.forward.approxDP.isSome = true ∧ mixedCap.reverse.renyi.isSome = true ∧
    mixedCap.reverse.zcdp.isSome = true ∧ mixedCap.reverse.approxDP.isSome = true := by decide +kernel

example (run : MixedFixedRuntime query [(1,0)]) (r : PackedMeasurement)
    (made : PackedMeasurement.compose [p,unitChild] = .ok r)
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val d)
    (v w : Value) (analyst : Value → Analyst (SerialRequest o (· d)) (Option Value)) (n : Nat) :
    ∃ space : r.inputSpace = s,
      let key : r.input = s.kind := congrArg PackedSpace.kind space
      r.inputSpace.readMember v = .ok (show Domain.Carrier r.input.D from key.symm ▸ x.val) →
      r.inputSpace.readMember w = .ok (show Domain.Carrier r.input.D from key.symm ▸ y.val) →
      ∀ (dist : Value) (raw : r.input.distance.denote),
        dist.readDistance r.input = .ok raw →
        cast (congrArg (fun s : PackedSpace => Metric.Distance s.kind.M) space)
          (cast r.input.distance_eq.symm raw) = d →
        ffiMeasureMap r dist = .ok (.mk .guarantee mixedCap) ∧
        mixedCap.Holds (run.view r true x v analyst n) (run.view r true y w analyst n) := by
  let child := fixedDPStart o d [(1,0)] checked
  obtain ⟨space,privacy⟩ := run.privacy r checked true made
    (by intro b hb; rw [List.mem_singleton.mp hb]; decide) ⟨by decide,by decide⟩
    d (by decide +kernel) x y close v w analyst n
  refine ⟨space,fun dx dy dist raw decoded he => ?_⟩
  have mapped : ffiMeasureMap r dist = .ok (.mk .guarantee mixedCap) := by
    apply (r.nativeMap_iff s space dist raw decoded mixedCap).mpr
    rw [he]
    obtain ⟨key,_,map⟩ := PackedMeasurement.ordered_execution k ⟨p,rfl⟩ [⟨unitChild,child.key⟩] r made
    change (show k.Meas Value from key ▸ r.value).map d = _
    rw [map]
    change (do let a ← p.value.map d; let b ← child.publicMap d; pure (a.product b)) = _
    rw [fixedDPStart_map,ite_eq_left (show s.covers d d = true by decide +kernel),
      show scalarMixtureTotal [(1,0)] = (1,0) by decide +kernel]
    rfl
  exact ⟨mapped,(privacy dx dy).2 dist raw decoded he mixedCap mapped⟩

private def leftStart := fixedDPStart o d [(1,0)] checked
private def rightStart := scalarDPFilterStart o d (3,1/4) checked

-- The ordinary answer is already in the native three-position result,
-- before any continuation. The filter allocation sees the world and cursor
-- left by that draw, not a restarted session.
example (r : PackedMeasurement)
    (made : PackedMeasurement.compose [leftStart.packed,p,rightStart.packed] = .ok r) :
    ∃ key : r.input = k,
      ∀ (x : ValidInput s.domain) v h w z z₁ z₂ u c a lcell rcell,
        r.inputSpace.readMember v = .ok (show Domain.Carrier r.input.D from key.symm ▸ x.val) →
        Entropy.openSource w = .ok h z →
        Std.Mutex.new leftStart.initial z = .mk lcell z₁ →
        p.value.eval x.val h (Compact.cursor []) z₁ = .ok (a,c) z₂ →
        Std.Mutex.new rightStart.initial z₂ = .mk rcell u →
        ffiMeasureInvoke r v w = .ok (.list #[.queryable (leftStart.bind x lcell),a,
          .queryable (rightStart.bind x rcell)]) u := by
  obtain ⟨key,invoke⟩ := PackedMeasurement.ordered_invoke k ⟨leftStart.packed,leftStart.key⟩
    [⟨p,rfl⟩,⟨rightStart.packed,rightStart.key⟩] r made
  refine ⟨key,fun x v h w z z₁ z₂ u c a lcell rcell decoded opened allocL draw allocR => ?_⟩
  obtain ⟨_,left⟩ := packBudgetComposition_eval_allocated s d [(1,0)] fixedDPCharge
    (fixedApproxDPMap (fun e => s.covers e d) [(1,0)]) x.val x.property h (Compact.cursor []) z
  obtain ⟨_,right⟩ := packOdometerFilter_eval_allocated o d (3,1) (scalarDPFilterCharge (1/4))
    (approxDPBudgetMap (fun e => s.covers e d) (3,1/4)) x.val x.property h c z₂
  change _ = (match Std.Mutex.new leftStart.initial z with
    | .mk cell t => EST.Out.ok (Value.queryable (leftStart.bind x cell),Compact.cursor []) t) at left
  change _ = (match Std.Mutex.new rightStart.initial z₂ with
    | .mk cell t => EST.Out.ok (Value.queryable (rightStart.bind x cell),c) t) at right
  rw [allocL] at left
  rw [allocR] at right
  exact (invoke x.val v h w z u _ decoded opened).mpr ⟨_,c,.cons left (.cons draw (.cons right .nil)),rfl⟩

/-- info: 'OpenDP.Dynamic.PackedMeasurement.oneShot_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PackedMeasurement.oneShot_view

/-- info: 'OpenDP.Dynamic.NestedFixedSchedule.exhausted_approxDP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NestedFixedSchedule.exhausted_approxDP

/-- info: 'OpenDP.Dynamic.Packed.thenMeasurement_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Packed.thenMeasurement_view

/-- info: 'OpenDP.Dynamic.MixedFixedRuntime.privacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MixedFixedRuntime.privacy

/-- info: 'OpenDP.Dynamic.NestedFixedSchedule.approxDP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NestedFixedSchedule.approxDP

/-- info: 'OpenDP.Dynamic.PackedMeasurement.ordered_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PackedMeasurement.ordered_execution

/-- info: 'OpenDP.Dynamic.PackedMeasurement.ordered_invoke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PackedMeasurement.ordered_invoke

/-- info: 'OpenDP.Dynamic.RecursiveBranch.packed_scalarApproxDP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecursiveBranch.packed_scalarApproxDP

/-- info: 'OpenDP.PrivacyGuarantee.bind_product_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrivacyGuarantee.bind_product_sound

/-- info: 'OpenDP.concurrent_composition_approxDP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms concurrent_composition_approxDP

/-- info: 'OpenDP.concurrent_composition_zCDP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms concurrent_composition_zCDP

/-- info: 'OpenDP.Dynamic.FilterRosterRuntime.packed_zCDPPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FilterRosterRuntime.packed_zCDPPair
