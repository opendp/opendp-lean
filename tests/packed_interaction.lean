module

import OpenDP.Dynamic.PackedFilterRoster
import OpenDP.Dynamic.PackedRosterRun
import OpenDP.Dynamic.PackedBudgetLeaves
import OpenDP.Dynamic.PackedPostprocess
import OpenDP.Dynamic.PackedRDPLeaves
import OpenDP.ConcurrentProduct
import OpenDP.InteractiveLeaves
import OpenDP.Measurements.Laplace
import all OpenDP.Dynamic.Core
import all OpenDP.Dynamic.Definitions

open OpenDP OpenDP.Dynamic
open MeasureTheory
open FloatLib.Floats.Formats.BinaryInterchange

set_option warningAsError true

local instance (k : SpaceKey) : Domain k.D := k.domainInst
local instance (k : SpaceKey) : Metric k.M := k.metricInst
local instance (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

private abbrev k : SpaceKey := ⟨.int,.absolute .nat⟩
private abbrev s : PackedSpace := ⟨k,{},.unit,trivial⟩
-- A root submission, admission, another root submission, and a routed
-- reply share one root ledger. Neither a denial nor the routed reply
-- charges it; the two direct releases do not create child positions.
example {P I Q A H R : Type} (cfg : RecursiveBranch o I Q A H R)
    (requests : P → SerialRequest o (· cfg.radius)) (q : P) (i : I) (r : Q) (a : A) (v₁ v₂ : Value) :
    let h : History (RecursiveBranch.MixedQuery I Q P) (RecursiveBranch.MixedAnswer A) :=
      [(.inl (.inr (0,r)),.inl (some (.inr a))),(.inr q,.inr none),
        (.inr q,.inr (some v₂)),(.inl (.inl i),.inl (some (.inl 0))),(.inr q,.inr (some v₁))]
    cfg.mixedRootLedger (fun p => (requests p).toMixed) h = [(requests q).publicMap,(cfg.start i).publicMap,(requests q).publicMap] ∧
      RecursiveBranch.mixedStarts h = 1 := ⟨rfl,rfl⟩

/-- info: 'OpenDP.Dynamic.RecursiveBranch.mixed_view_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecursiveBranch.mixed_view_eq

/-- info: 'OpenDP.Dynamic.RecursiveBranch.mixed_prefix_replayedRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecursiveBranch.mixed_prefix_replayedRoot

private def laplace : k.SamplerMeas Int :=
  makeDiscreteLaplace s.domain s.metric 1 1 (by decide) (by decide)
private def p : PackedMeasurement := packMeasurement k .int laplace

-- A noninjective terminal render uses the actual ABI callback and map.
-- It yields another certified observation, without asserting that an
-- arbitrary effectful callback preserves an entropy session.
example (r : PackedMeasurement)
    (made : ffiMeasurementPostprocess p (fun _ => pure (some (.optional none))) = .ok r) :
    r.NativeReleaseContract ∧ r.NativeReleaseFibers := by
  have cert : p.certified := packMeasurement_certified k .int laplace ⟨by decide,by decide⟩
  obtain ⟨_,_,m,hm⟩ := p.sound cert
  apply ffiMeasurementPostprocess_native p r _ made (p.native_privacy cert)
    (p.nativeReleaseFibers_of_refines hm) (fun _ => .optional none)
  intro _ _ _ u _
  exact ⟨u,rfl⟩

/-- info: 'OpenDP.Dynamic.ffiMeasurementPostprocess_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ffiMeasurementPostprocess_native

private def constantRender (_ : Value) : Value := .optional none
private def constantCallback : ForeignIOCallback := fun a => pure (some (constantRender a))
private theorem laplaceCert : p.certified := packMeasurement_certified k .int laplace ⟨by decide,by decide⟩
private def checkedRender : PackedMeasurement :=
  p.postprocessVerifiedCallback constantCallback constantRender (p.sound laplaceCert).2.2
    (hostPostprocessStep_pure constantRender)

-- The proof-requiring path runs exactly the ABI callback computation,
-- but carries the stronger certificate needed inside a composed release.
example (r : PackedMeasurement) (made : ffiMeasurementPostprocess p constantCallback = .ok r) :
    r.invoke = checkedRender.invoke ∧ r.map = checkedRender.map :=
  p.postprocessVerifiedCallback_execution r constantCallback made constantRender (p.sound laplaceCert).2.2
    (hostPostprocessStep_pure constantRender)

example (r : PackedMeasurement) (made : ffiMeasureCompose #[checkedRender,p,checkedRender] = .ok r) :
    r.NativeReleaseContract := by
  have renderCert : checkedRender.certified :=
    p.postprocessVerifiedCallback_certified _ _ _ _ (p.sound laplaceCert).1
  apply ffiMeasureCompose_nativeReleaseContract _ _ made
  intro child member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact renderCert
  · exact laplaceCert
  · exact renderCert

/-- info: 'OpenDP.Dynamic.PackedMeasurement.postprocessVerifiedCallback_contract' depends on axioms: [propext,
  Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PackedMeasurement.postprocessVerifiedCallback_contract

private abbrev o : PackedOdometer := ⟨s,none⟩
private def d : Metric.Distance o.input.kind.M := by exact (1 : Nat)

-- The proof-requiring packer establishes privacy for the real return,
-- without a separate assumption that this descriptor is built-in.
example : p.NativeReleaseContract := by
  unfold p packMeasurement
  exact PackedMeasurement.ofVerifiedSampler_native_privacy _ _ _

-- Repeated occurrences get the full actual-map contract from the native
-- list constructor, not from a new hypothesis about the resulting handle.
example (r : PackedMeasurement) (made : ffiMeasureCompose #[p,p,p] = .ok r) :
    r.NativeReleaseContract := by
  apply ffiMeasureCompose_nativeReleaseContract _ _ made
  intro child h
  have hc : child = p := by simpa using h
  subst child
  exact packMeasurement_certified k .int laplace ⟨by decide,by decide⟩

-- Zero continuation calls still observe the one initial Laplace sample,
-- regardless of which requests the caller would have chosen afterward.
example (x : ValidInput laplace.inputDomain) (later : Option Int → Analyst Unit Int) :
    (laplace.reveal Unit).protocol.startupView x [()] (fun log => log.head?.map Prod.snd) later 0 =
      Law.push (laplace.eval x.val).law (fun a => (some a,[])) := by
  change (revealProtocol Unit _ laplace.reveal_probability).startupView x _ _ _ _ = _
  rw [Protocol.startupView_zero]
  rw [revealProtocol_view,Law.push_comp]
  rfl

-- After the prefix the analyst chooses a query from the published
-- sample. Its response is correlated with that sample, not a new draw.
private def signQuery (a : Option Int) : Analyst Bool Int :=
  fun h => if h.isEmpty then a.map (fun t => decide (t < 0)) else none

example (x : ValidInput laplace.inputDomain) :
    (laplace.reveal Bool).protocol.startupView x [false] (fun log => log.head?.map Prod.snd) signQuery 2 =
      Law.push (laplace.eval x.val).law (fun a => (some a,[(decide (a < 0),a)])) := by
  change (revealProtocol Bool _ laplace.reveal_probability).startupView x _ _ _ _ = _
  rw [Protocol.startupView_bind]
  unfold Protocol.startupStateLaw
  rw [Law.push_bind,Law.bind_assoc,← Law.bind_dirac]
  apply congrArg (Law.bind (laplace.eval x.val).law)
  funext a
  simp only [Protocol.runStartup,Function.comp_def]
  change Int at a
  have step : (revealProtocol Bool _ laplace.reveal_probability).step x a false = Law.dirac (a,a) := rfl
  erw [step,Law.dirac_bind,Law.dirac_bind,revealProtocol_run,Law.dirac_push]
  rfl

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

-- An internal one-shot position must not shift either public child
-- handle. Logical position zero still routes to underlying position one;
-- a missing logical position routes to the out-of-range underlying index.
example :
    let ctrl := RecursiveBranch.mixedAccountingBlock Unit Unit Unit Unit
    ctrl.first (3,[1]) (.inl (.inr (0,()))) = .inr (1,.inl ()) ∧
    ctrl.first (3,[1]) (.inl (.inr (1,()))) = .inr (3,.inl ()) := ⟨rfl,rfl⟩

-- Repeated direct submissions in any number and order use the actual
-- scale-one Laplace sampler and selected checked map, not a supplied
-- strong contract for the ordinary request.
example {I Q A H : Type} (cfg : RecursiveBranch o I Q A H (Rat × Rat)) (hd : d = cfg.radius)
    (initial : cfg.initial = (4,1)) (charge : cfg.charge = scalarDPFilterCharge (1/2))
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val cfg.radius)
    (leaves : ∀ i c, (cfg.cost i).approxDPCost = some c →
      (∃ r next, cfg.charge r (cfg.cost i) = some next) → (cfg.child i).spec.StrongApproxDP x y c) :
    (cfg.mixedSpec (fun _ : Unit => SerialRequest.toMixed (hd ▸ query))).StrongApproxDP x y (4,1/2) :=
  RecursiveBranch.mixed_strongDP (cfg := cfg) (fun _ : Unit => SerialRequest.toMixed (hd ▸ query)) (4,1/2)
    (by decide +kernel) initial charge x y close leaves

-- One root catalogue can charge both a replay-certified and a live direct
-- request with the same accountant. No replay proof is required of the live one.
example {I Q A H : Type} (cfg : RecursiveBranch o I Q A H (Rat × Rat)) (hd : d = cfg.radius)
    (live : ContextualSerialRequest o.input g (· cfg.radius))
    (initial : cfg.initial = (4,1)) (charge : cfg.charge = scalarDPFilterCharge (1/2))
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val cfg.radius)
    (leaves : ∀ i c, (cfg.cost i).approxDPCost = some c →
      (∃ r next, cfg.charge r (cfg.cost i) = some next) → (cfg.child i).spec.StrongApproxDP x y c) :
    (cfg.mixedSpec (fun useLive : Bool => if useLive then live.toMixed
      else SerialRequest.toMixed (hd ▸ query))).StrongApproxDP x y (4,1/2) :=
  RecursiveBranch.mixed_strongDP _ (4,1/2) (by decide +kernel) initial charge x y close leaves

/--
info: 'OpenDP.Dynamic.RecursiveBranch.Context.Direct.ofContextualFilter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms RecursiveBranch.Context.Direct.ofContextualFilter

-- A mixed scalar parent can use both kinds of bounded DP child at the
-- rounded cost selected by its own admission rule.
example {H : Type} (cfg : RecursiveBranch o Bool Unit (Option Value) H (Rat × Rat))
    (hd : d = cfg.radius) (initial : cfg.initial = (4,1)) (charge : cfg.charge = scalarDPFilterCharge (1/2))
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (fixed : (cfg.child true).spec = (BudgetChildMode.fixed [(1,1/8)] fixedDPCharge).protocol (fun _ : Unit => query))
    (filter : (cfg.child false).spec = (BudgetChildMode.filter o (3/2,1) (scalarDPFilterCharge (1/4))).protocol
      (fun _ : Unit => query))
    (mapFixed : (fixedDPStart o d [(1,1/8)] checked).publicMap cfg.radius = .ok (cfg.cost true))
    (mapFilter : (scalarDPFilterStart o d (3/2,1/4) checked).publicMap cfg.radius = .ok (cfg.cost false))
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val cfg.radius) :
    (cfg.mixedSpec (fun _ : Unit => SerialRequest.toMixed (hd ▸ query))).StrongApproxDP x y (4,1/2) := by
  apply RecursiveBranch.mixed_strongDP _ (4,1/2) (by decide +kernel) initial charge x y close
  intro i c selected _
  cases i
  · rw [filter]
    exact scalarDPFilterStart_asChild (fun _ : Unit => query) (3/2,1/4) (by decide +kernel) checked
      ⟨by decide,by decide⟩ _ mapFilter x y close c selected
  · rw [fixed]
    exact fixedDPStart_asChild (fun _ : Unit => query) [(1,1/8)] (by simp; decide +kernel) checked
      ⟨by decide,by decide⟩ _ mapFixed x y close c selected

private def liveDPRootMap (radius : Metric.Distance o.input.kind.M) :=
  approxDPBudgetMap (fun e => o.input.covers e radius) (4,1/2)

-- Check the packed parent boundary, not just its ideal protocol: direct
-- and routed live requests supply the accounting premises from their maps.
example {H : Type} [DecidableEq H] (cfg : RecursiveBranch o Bool Unit (Option Value) H (Rat × Rat))
    (root : Unit → ContextualSerialRequest o.input rootGuard (· cfg.radius))
    (live : Unit → ContextualSerialRequest o.input childGuard (· d))
    (initial : cfg.initial = (4,1)) (charge : cfg.charge = scalarDPFilterCharge (1/2))
    (spaceChecked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (fixed : (cfg.child true).spec = ((RecursiveNode.contextualFixedLeaf o.input d [(1/3,1/8)]
      fixedDPCharge live : RecursiveNode _ _ _ H).spec))
    (filter : (cfg.child false).spec = ((RecursiveNode.contextualFilterLeaf o d (3/2,1)
      (scalarDPFilterCharge (1/4)) live : RecursiveNode _ _ _ H).spec))
    (mappedFixed : (fixedDPStart o d [(1/3,1/8)] spaceChecked).publicMap cfg.radius = .ok (cfg.cost true))
    (mappedFilter : (scalarDPFilterStart o d (3/2,1/4) spaceChecked).publicMap cfg.radius = .ok (cfg.cost false))
    (key : (packOdometerFilter o cfg.radius cfg.initial cfg.charge (liveDPRootMap cfg.radius)).input = o.input.kind)
    (checked : let m : o.input.kind.Meas Value := key ▸
        (packOdometerFilter o cfg.radius cfg.initial cfg.charge (liveDPRootMap cfg.radius)).value
      o.input.kind.checkDescriptors m.inputDomain o.input.domain m.inputMetric o.input.metric = .ok ())
    (run : RecursiveRegistryRuntime (cfg.mixedNode NativeSession.coins (fun q => (root q).toMixed)))
    (launch : RegistryLaunch (cfg.startRequest (liveDPRootMap cfg.radius) key checked) run.root) :
    (packOdometerFilter o cfg.radius cfg.initial cfg.charge (liveDPRootMap cfg.radius)).ViewRefines
      o.input (cfg.mixedSpec (fun q => (root q).toMixed)) ((run.execution.protocol (.inr none)).view) := by
  refine (RecursiveBranch.mixed_packed_scalarApproxDP _ (4,1/2) (by decide +kernel) initial charge
    key checked run launch ⟨by decide, by decide⟩ ?_).1
  intro i c x y selected _ close
  cases i
  · rw [filter]
    exact scalarDPFilterStart_contextualAsChild live (3/2,1/4) (by decide +kernel) spaceChecked
      ⟨by decide,by decide⟩ mappedFilter x y close selected
  · rw [fixed]
    exact fixedDPStart_contextualAsChild live [(1/3,1/8)] (by simp; decide +kernel) spaceChecked
      ⟨by decide,by decide⟩ mappedFixed x y close selected

/-- info: 'OpenDP.Dynamic.fixedDPStart_contextualAsChild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixedDPStart_contextualAsChild

/-- info: 'OpenDP.Dynamic.scalarDPFilterStart_contextualAsChild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scalarDPFilterStart_contextualAsChild

/-- info: 'OpenDP.Dynamic.fixedDPStart_asChild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixedDPStart_asChild

/-- info: 'OpenDP.Dynamic.RecursiveBranch.mixed_packed_scalarApproxDP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecursiveBranch.mixed_packed_scalarApproxDP

/-- info: 'OpenDP.Dynamic.RecursiveBranch.mixed_strongDP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecursiveBranch.mixed_strongDP

-- The mixed zCDP accountant accepts the checked ordinary Laplace map
-- through the same pure-DP promotion used by native admission.
example : query.cost.approxZCDPScalarCost = some (1/2,0) := by decide +kernel

-- A fixed live allocation and a live filter can share a concentrated
-- parent with direct Laplace requests. The startup maps, not assumed
-- transcript bounds, determine the two routed costs.
example {H : Type} (cfg : RecursiveBranch o Bool Unit (Option Value) H (Rat × Rat))
    (hd : d = cfg.radius) (initial : cfg.initial = (4,1))
    (charge : cfg.charge = zCDPFilterCharge (1/2))
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (live : Unit → ContextualSerialRequest o.input childGuard (· d))
    (filter : (cfg.child true).spec = ((RecursiveNode.contextualFilterLeaf o d (3/2,1)
      (zCDPFilterCharge (1/4)) live : RecursiveNode _ _ _ H).spec))
    (fixed : (cfg.child false).spec = ((RecursiveNode.contextualFixedLeaf o.input d [(1,1/8)]
      fixedZCDPCharge live : RecursiveNode _ _ _ H).spec))
    (mappedFilter : (scalarZCDPFilterStart o d (3/2,1/4) checked).publicMap cfg.radius = .ok (cfg.cost true))
    (mappedFixed : (fixedZCDPStart o d [(1,1/8)] checked).publicMap cfg.radius = .ok (cfg.cost false))
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val cfg.radius) :
    let m := cfg.mixedSpec (fun _ : Unit => SerialRequest.toMixed (hd ▸ query))
    m.StrongMixture x y (1/2) (ZCDP.Holds 4) ∧ m.StrongMixture y x (1/2) (ZCDP.Holds 4) := by
  apply RecursiveBranch.mixed_strongZCDP (cfg := cfg) _ (4,1/2) (by decide +kernel) initial charge x y close
  intro i c selected _
  cases i
  · rw [fixed]
    exact fixedZCDPStart_contextualAsChild live [(1,1/8)] (by simp; decide +kernel) checked
      ⟨by decide,by decide⟩ mappedFixed x y close selected
  · rw [filter]
    exact scalarZCDPFilterStart_contextualAsChild live (3/2,1/4) (by decide +kernel) checked
      ⟨by decide,by decide⟩ mappedFilter x y close selected

/-- info: 'OpenDP.Dynamic.scalarZCDPFilterStart_rosterLeaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scalarZCDPFilterStart_rosterLeaf

/-- info: 'OpenDP.Dynamic.scalarZCDPFilterStart_asChild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scalarZCDPFilterStart_asChild

/-- info: 'OpenDP.Dynamic.RecursiveBranch.mixed_packed_scalarZCDP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecursiveBranch.mixed_packed_scalarZCDP

/-- info: 'OpenDP.Dynamic.RecursiveBranch.mixed_strongZCDP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecursiveBranch.mixed_strongZCDP

-- A fixed single-order child and a fixed concentrated child share
-- the same router and startup prefix, with different slot layouts.
-- The general compositor must use the checked RDP table of one and
-- the zCDP-to-Rényi curve of the other, rather than two scalar caps.
example (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (gR gZ : PrivacyGuarantee)
    (mappedR : (fixedRDPStart o d (Numerics.ofFloat 2) [(1,1/4)] checked).publicMap d = .ok gR)
    (mappedZ : (fixedZCDPStart o d [(1,0),(2,1/8)] checked).publicMap d = .ok gZ)
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val d)
    (later : List (Option (Option Value)) → Analyst (ConcurrentQuery Bool Unit) (ConcurrentAnswer (Option Value))) (n : Nat) :
    let child : Bool → Protocol (ValidInput s.domain) Unit (Option Value) := fun r =>
      (if r then BudgetChildMode.fixed [(1,1/4)] (fixedSlotCharge (fixedApproxRenyiAllows (Numerics.ofFloat 2)))
        else BudgetChildMode.fixed [(1,0),(2,1/8)] fixedZCDPCharge).protocol (fun _ : Unit => query)
    let ids := [true,false,true]
    let p := concurrentProtocol child fixedRosterCharge ids
    let view z := p.startupView z (rosterStartupRequests (fun _ => none) 0 ids)
      (rosterStartupVisible (fun _ => none) ids) later n
    (compositionGuarantee (fun r => if r then gR else gZ) ids).Holds (view x) (view y) := by
  dsimp only
  apply concurrent_composition_occurrences_startup_holds
  intro r _
  cases r
  · exact fixedZCDPStart_rosterLeaf (fun _ : Unit => query) [(1,0),(2,1/8)]
      (by simp; decide +kernel) checked ⟨by decide,by decide⟩ gZ mappedZ x y close
  · exact fixedRDPStart_rosterLeaf (fun _ : Unit => query) (Numerics.ofFloat 2) [(1,1/4)]
      (by simp; decide +kernel) checked ⟨by decide,by decide⟩ gR mappedR x y close

/-- info: 'OpenDP.Dynamic.fixedZCDPStart_rosterLeaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixedZCDPStart_rosterLeaf

/-- info: 'OpenDP.Dynamic.fixedRDPStart_rosterLeaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixedRDPStart_rosterLeaf

private def mixedGrid := #[Numerics.ofFloat 2,Numerics.ofFloat 4]
private def mixedCaps : Vector Rat mixedGrid.size := .ofFn (fun i => if i.val = 0 then 2 else 4)

example {I Q A H : Type} (cfg : RecursiveBranch o I Q A H (RDPFilterState mixedGrid)) (hd : d = cfg.radius)
    (initial : exactRDPInitial mixedGrid mixedCaps (1/4) = some cfg.initial)
    (charge : cfg.charge = fun s g => s.addRDPWithin g mixedCaps (1/4))
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val cfg.radius)
    (leaves : ∀ rev i t, (RecursiveBranch.rdpDirection (cfg.cost i) rev).mixtureTable mixedGrid = some t →
      (∃ s next, cfg.charge s (cfg.cost i) = some next) →
      (cfg.child i).spec.StrongMixture (if rev then y else x) (if rev then x else y) t.delta
        (GridRenyiBound mixedGrid (fun j => Model.toReal t.values[j.val]))) :
    let m := cfg.mixedSpec (fun _ : Unit => SerialRequest.toMixed (hd ▸ query))
    let core := RenyiCoreHolds (A := History (RecursiveBranch.MixedQuery I Q Unit) (RecursiveBranch.MixedAnswer A))
      (tableCurve mixedGrid (renyiCapTable mixedGrid mixedCaps).values)
    m.StrongMixture x y (1/4) core ∧ m.StrongMixture y x (1/4) core :=
  RecursiveBranch.mixed_strongRDP (cfg := cfg) (fun _ : Unit => SerialRequest.toMixed (hd ▸ query)) mixedCaps (1/4)
    initial charge x y close leaves

-- A standalone exact grid filter needs no assumed child transcript
-- witness. Compose two occurrences using only the checked Laplace
-- catalogue, selected cap, and shared positional composition theorem.
example (initial : RDPFilterState mixedGrid)
    (validated : exactRDPInitial mixedGrid mixedCaps (1/4) = some initial)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (g : PrivacyGuarantee)
    (mapped : (exactRDPFilterStart o d mixedCaps (1/4) initial checked).publicMap d = .ok g)
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val d)
    (later : List (Option (Option Value)) → Analyst (ConcurrentQuery Unit Unit) (ConcurrentAnswer (Option Value))) (n : Nat) :
    let child := (BudgetChildMode.filter o initial (fun s g => s.addRDPWithin g mixedCaps (1/4))).protocol
      (fun _ : Unit => query)
    let ids := [(),()]
    let cfg := concurrentProtocol (fun _ : Unit => child) fixedRosterCharge ids
    let view z := cfg.startupView z (rosterStartupRequests (fun _ => none) 0 ids)
      (rosterStartupVisible (fun _ => none) ids) later n
    (compositionGuarantee (fun _ => g) ids).Holds (view x) (view y) := by
  dsimp only
  apply concurrent_composition_occurrences_startup_holds
  intro _ _
  exact exactRDPFilterStart_rosterLeaf (fun _ : Unit => query) mixedCaps (1/4) initial validated checked
    ⟨by decide,by decide⟩ g mapped x y close

/-- info: 'OpenDP.Dynamic.exactRDPFilterStart_rosterLeaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exactRDPFilterStart_rosterLeaf

private def singleGrid := #[Numerics.ofFloat 2]

-- A live filter and a live fixed child can share an exact-grid parent
-- on the same order. Both use the table selected by the actual charge.
example {H : Type}
    (cfg : RecursiveBranch o Bool Unit (Option Value) H (RDPFilterState singleGrid))
    (root : Unit → ContextualSerialRequest o.input rootGuard (· cfg.radius))
    (live : Unit → ContextualSerialRequest o.input childGuard (· d))
    (caps childCaps : Vector Rat singleGrid.size) (childInitial : RDPFilterState singleGrid)
    (initial : exactRDPInitial singleGrid caps (1/2) = some cfg.initial)
    (charge : cfg.charge = fun s g => s.addRDPWithin g caps (1/2))
    (validated : exactRDPInitial singleGrid childCaps (1/4) = some childInitial)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (filter : (cfg.child true).spec = ((RecursiveNode.contextualFilterLeaf o d childInitial
      (fun s g => s.addRDPWithin g childCaps (1/4)) live : RecursiveNode _ _ _ H).spec))
    (fixed : (cfg.child false).spec = ((RecursiveNode.contextualFixedLeaf o.input d [(1,1/8)]
      (fixedSlotCharge (fixedApproxRenyiAllows (Numerics.ofFloat 2))) live : RecursiveNode _ _ _ H).spec))
    (mappedFilter : (exactRDPFilterStart o d childCaps (1/4) childInitial checked).publicMap cfg.radius = .ok (cfg.cost true))
    (mappedFixed : (fixedRDPStart o d (Numerics.ofFloat 2) [(1,1/8)] checked).publicMap cfg.radius = .ok (cfg.cost false))
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val cfg.radius) :
    let m := cfg.mixedSpec (fun q => (root q).toMixed)
    let core := RenyiCoreHolds (tableCurve singleGrid (renyiCapTable singleGrid caps).values)
    m.StrongMixture x y (1/2) core ∧ m.StrongMixture y x (1/2) core := by
  apply RecursiveBranch.mixed_strongRDP _ caps (1/2) initial charge x y close
  intro rev i t selected admitted
  rw [charge] at admitted
  cases i
  · rw [fixed]
    exact fixedRDPStart_contextualAsChild live (Numerics.ofFloat 2) [(1,1/8)] (by simp; decide +kernel)
      checked ⟨by decide,by decide⟩ mappedFixed x y close rev selected caps (1/2) (by decide +kernel) admitted
  · rw [filter]
    exact exactRDPFilterStart_contextualAsChild live childCaps (1/4) childInitial validated checked
      ⟨by decide,by decide⟩ mappedFilter x y close rev selected caps (1/2) (by decide +kernel) admitted

-- A two-order cap table does not certify even the one-order sub-batch.
example (reverse : Bool) (t : RenyiTable singleGrid)
    (selected : (RecursiveBranch.rdpDirection (.symmetric
      {renyi := some (RecursiveBranch.rdpCap mixedGrid mixedCaps (1/4)).representation})
      reverse).mixtureTable singleGrid = some t) : False := by
  have eq := RecursiveBranch.rdpCap_selected_grid mixedCaps (1/4) reverse t selected
  have bad : (2 : Nat) = 1 := congrArg Array.size eq
  contradiction

/-- info: 'OpenDP.Dynamic.fixedRDPStart_contextualAsChild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixedRDPStart_contextualAsChild

-- Different bounded children can participate in the same exact-grid
-- parent when they support its batch. The parent supplies finiteness
-- from its actual checked charge, not a separate child witness.
example {H : Type}
    (cfg : RecursiveBranch o Bool Unit (Option Value) H (RDPFilterState singleGrid)) (hd : d = cfg.radius)
    (caps childCaps : Vector Rat singleGrid.size)
    (initial : exactRDPInitial singleGrid caps (1/2) = some cfg.initial)
    (charge : cfg.charge = fun s g => s.addRDPWithin g caps (1/2))
    (inner : RDPFilterState singleGrid) (validated : exactRDPInitial singleGrid childCaps (1/4) = some inner)
    (checked : o.input.kind.checkDescriptors o.input.domain o.input.domain o.input.metric o.input.metric = .ok ())
    (fixed : (cfg.child true).spec = (BudgetChildMode.fixed [(1,1/8)]
      (fixedSlotCharge (fixedApproxRenyiAllows (Numerics.ofFloat 2)))).protocol (fun _ : Unit => query))
    (filter : (cfg.child false).spec = (BudgetChildMode.filter o inner (fun s g => s.addRDPWithin g childCaps (1/4))).protocol
      (fun _ : Unit => query))
    (mapFixed : (fixedRDPStart o d (Numerics.ofFloat 2) [(1,1/8)] checked).publicMap cfg.radius = .ok (cfg.cost true))
    (mapFilter : (exactRDPFilterStart o d childCaps (1/4) inner checked).publicMap cfg.radius = .ok (cfg.cost false))
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val cfg.radius) :
    let m := cfg.mixedSpec (fun _ : Unit => SerialRequest.toMixed (hd ▸ query))
    m.StrongMixture x y (1/2) (RenyiCoreHolds (tableCurve singleGrid (renyiCapTable singleGrid caps).values)) ∧
      m.StrongMixture y x (1/2) (RenyiCoreHolds (tableCurve singleGrid (renyiCapTable singleGrid caps).values)) := by
  apply RecursiveBranch.mixed_strongRDP _ caps (1/2) initial charge x y close
  intro rev i t selected admitted
  obtain ⟨st,next,step⟩ := admitted
  rw [charge] at step
  obtain ⟨u,eq,fit,_,_,_⟩ := st.addRDPWithin_budget next (cfg.cost i) caps (1/2) rev (by decide +kernel) step
  have same := Option.some.inj (selected.symm.trans eq)
  subst u
  have finite j := (t.fits_mixture_coordinate caps (1/2) fit j).2.1
  cases i
  · rw [filter]
    exact exactRDPFilterStart_asChild (fun _ : Unit => query) childCaps (1/4) inner validated checked
      ⟨by decide,by decide⟩ _ mapFilter x y close rev t selected finite
  · rw [fixed]
    exact fixedRDPStart_asChild (fun _ : Unit => query) (Numerics.ofFloat 2) [(1,1/8)] (by simp; decide +kernel)
      checked ⟨by decide,by decide⟩ _ mapFixed x y close rev t selected finite

/-- info: 'OpenDP.Dynamic.fixedRDPStart_asChild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixedRDPStart_asChild

/-- info: 'OpenDP.Dynamic.exactRDPFilterStart_asChild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exactRDPFilterStart_asChild

-- Two parent positions can admit the same live mixed child. Its single
-- contract discharges both positions, and the parent can also submit
-- ordinary releases directly. No composed transcript premise is assumed.
example {I Q A H : Type}
    (inner : RecursiveBranch o I Q A H (RDPFilterState mixedGrid))
    (outer : RecursiveBranch o (Fin 2) (RecursiveBranch.MixedQuery I Q Unit)
      (RecursiveBranch.MixedAnswer A) H (RDPFilterState mixedGrid))
    (hi : d = inner.radius) (ho : d = outer.radius)
    (parentCaps : Vector Rat mixedGrid.size)
    (initialInner : exactRDPInitial mixedGrid mixedCaps (1/4) = some inner.initial)
    (initialOuter : exactRDPInitial mixedGrid parentCaps (1/2) = some outer.initial)
    (chargeInner : inner.charge = fun s g => s.addRDPWithin g mixedCaps (1/4))
    (chargeOuter : outer.charge = fun s g => s.addRDPWithin g parentCaps (1/2))
    (same : ∀ i, (outer.child i).spec = inner.mixedSpec (fun _ : Unit => SerialRequest.toMixed (hi ▸ query)))
    (mapped : ∀ i, outer.cost i = .symmetric
      {renyi := some (RecursiveBranch.rdpCap mixedGrid mixedCaps (1/4)).representation})
    (x y : ValidInput s.domain)
    (closeInner : MetricSpace.close s.domain s.metric x.val y.val inner.radius)
    (closeOuter : MetricSpace.close s.domain s.metric x.val y.val outer.radius)
    (leaves : ∀ rev i t, (RecursiveBranch.rdpDirection (inner.cost i) rev).mixtureTable mixedGrid = some t →
      (∃ s next, inner.charge s (inner.cost i) = some next) →
      (inner.child i).spec.StrongMixture (if rev then y else x) (if rev then x else y) t.delta
        (GridRenyiBound mixedGrid (fun j => Model.toReal t.values[j.val]))) :
    let m := outer.mixedSpec (fun _ : Unit => SerialRequest.toMixed (ho ▸ query))
    m.StrongMixture x y (1/2) (RenyiCoreHolds (tableCurve mixedGrid (renyiCapTable mixedGrid parentCaps).values)) ∧
    m.StrongMixture y x (1/2) (RenyiCoreHolds (tableCurve mixedGrid (renyiCapTable mixedGrid parentCaps).values)) := by
  apply RecursiveBranch.mixed_strongRDP _ parentCaps (1/2) initialOuter chargeOuter x y closeOuter
  intro rev i t selected admitted
  rw [same i]
  apply RecursiveBranch.mixed_strongRDP_asChild _ mixedCaps (1/4) initialInner chargeInner x y closeInner leaves
    parentCaps (1/2) (by decide +kernel) rev _ (mapped i) t selected
  rw [chargeOuter] at admitted
  exact admitted

/-- info: 'OpenDP.Dynamic.RecursiveBranch.mixed_strongRDP_asChild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecursiveBranch.mixed_strongRDP_asChild

/-- info: 'OpenDP.Dynamic.RecursiveBranch.mixed_packed_exactRDP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecursiveBranch.mixed_packed_exactRDP

/-- info: 'OpenDP.Dynamic.RecursiveBranch.mixed_strongRDP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecursiveBranch.mixed_strongRDP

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

private inductive MixedPosition where
  | fixed | ordinary | filter
  deriving DecidableEq

private def mixedLeaf : MixedPosition → {m : PackedMeasurement // m.input = k}
  | .fixed => ⟨leftStart.packed,leftStart.key⟩
  | .ordinary => ⟨p,rfl⟩
  | .filter => ⟨rightStart.packed,rightStart.key⟩

private noncomputable def mixedProtocol {Q : Type} (catalogue : Q → SerialRequest o (· d)) :
    MixedPosition → Protocol (ValidInput s.domain) Q (Option Value)
  | .fixed => (BudgetChildMode.fixed [(1,0)] fixedDPCharge).protocol catalogue
  | .ordinary => ((laplace.postprocess fun a => some (Value.mk .int a)).reveal Q).protocol
  | .filter => (BudgetChildMode.filter o ((3 : Rat),(1 : Rat)) (scalarDPFilterCharge (1/4))).protocol catalogue

-- Leaf evidence comes from the exact checked maps at the actual distance,
-- including one common-good protocol for the live filter's positive slack.
private theorem mixedLeafPrivacy {Q : Type} (catalogue : Q → SerialRequest o (· d))
    (i : MixedPosition) (dist : Metric.Distance k.M) (g : PrivacyGuarantee)
    (x y : ValidInput s.domain)
    (mapped : (show k.Meas Value from (mixedLeaf i).property ▸ (mixedLeaf i).val.value).map dist = .ok g)
    (near : MetricSpace.close s.domain s.metric x.val y.val dist) :
    RosterLeafPrivacy (mixedProtocol catalogue i) x y g := by
  let builtin : k.Builtin := ⟨by decide,by decide⟩
  cases i with
  | fixed =>
    exact fixedDPStart_rosterLeaf catalogue [(1,0)] (by intro b h; rw [List.mem_singleton.mp h]; decide)
      checked builtin g mapped x y near
  | ordinary =>
    have refines : k.MeasurementRefines (p.value : k.Meas Value) (laplace.postprocess (Value.mk .int)) :=
      ⟨rfl,rfl,fun _ => rfl,fun z => (packMeasurement_eval_refines k .int laplace z).2⟩
    exact refines.encoded_rosterLeafPrivacy (fun a => some (Value.mk .int a)) x y dist g mapped near
  | filter =>
    exact scalarDPFilterStart_rosterLeaf catalogue (3,1/4) (by decide +kernel) checked builtin g mapped x y near

private def mixedStartup (x : ValidInput s.domain) : MixedPosition → Compact.Sampler (Option Value)
  | .ordinary => Compact.Sampler.map rosterVisible (Compact.Sampler.map (Value.mk .int) (laplace.eval x.val))
  | _ => .pure none

-- Both live constructors can extend the same indexed startup frame.
-- The ordinary position is a different slot type and is retained
-- between them; freshness is checked against the full preceding roster.
private def mixedSlots : MixedPosition → Type
  | .fixed => BudgetSlot (List (Rat × Rat))
  | .ordinary => Value
  | .filter => BudgetSlot ((Rat × Rat) × List o.ChildMap)

private def mixedInit : ∀ i, Option Value → mixedSlots i
  | .fixed, _ => leftStart.initial
  | .ordinary, a => a.getD (.mk .int 0)
  | .filter, _ => rightStart.initial

private def mixedRead {Q : Type} (q : Q) : MixedPosition → Option Q
  | .ordinary => some q
  | _ => none

private def mixedProject {Q : Type} (catalogue : Q → SerialRequest o (· d)) :
    (i : MixedPosition) → mixedSlots i → (mixedProtocol catalogue i).State
  | .fixed => fun slot => slot.budget
  | .ordinary => fun a => some a
  | .filter => fun slot => slot.budget.1

private def mixedVisible (a : Value) : Option (Option Value) := (rosterVisible a).map some

private def mixedFrameInit (i : MixedPosition) (a : Option (Option Value)) : mixedSlots i :=
  mixedInit i a.join

private def mixedFrameSampler (x : ValidInput s.domain) : MixedPosition → Compact.Sampler (Option (Option Value))
  | .ordinary => ((laplace.eval x.val).map (Value.mk .int)).map mixedVisible
  | _ => .pure none

private theorem mixedStartup_normalized (x : ValidInput s.domain) (i : MixedPosition) :
    (mixedFrameSampler x i).Normalized := by
  cases i with
  | fixed => exact Compact.Sampler.pure_normalized _
  | filter => exact Compact.Sampler.pure_normalized _
  | ordinary => exact Compact.Sampler.map_normalized _ _ (Compact.Sampler.map_normalized _ _ (laplace.normalized x.val x.property))

set_option maxHeartbeats 1000000 in
private theorem mixedStartup_localLaw {Q : Type} (catalogue : Q → SerialRequest o (· d))
    (x : ValidInput s.domain) (q : Q) (i : MixedPosition) :
    rosterStartupLeaf (mixedProtocol catalogue) x (mixedRead q) i =
      Law.push (mixedFrameSampler x i).law (fun b => (mixedProject catalogue i (mixedFrameInit i b),b)) := by
  cases i with
  | fixed => exact rosterStartupLeaf_constant (mixedProtocol catalogue) x (mixedRead q) .fixed _ rfl rfl
  | filter => exact rosterStartupLeaf_constant (mixedProtocol catalogue) x (mixedRead q) .filter _ rfl rfl
  | ordinary =>
    let slot b := mixedProject catalogue .ordinary (mixedFrameInit .ordinary b)
    exact revealProtocol_rosterStartupLeaf_encoded Q (fun z : ValidInput s.domain => laplace.eval z.val)
      (Value.mk .int) (fun a => some (Value.mk .int a)) mixedVisible (fun _ => rfl)
      ((laplace.postprocess fun a => some (Value.mk .int a)).reveal_probability)
      (mixedProtocol catalogue) .ordinary rfl x (mixedRead q) q rfl (some (.mk .int 0)) slot (fun _ => rfl)

private def mixedGood {H : Type} (x : ValidInput s.domain) : ∀ i, LiveEntry H (mixedSlots i) → Prop
  | .fixed, e => ∃ b, e.binding = some b ∧ b.queryable = leftStart.bind x b.cell ∧ e.slot.busy = false
  | .filter, e => ∃ b, e.binding = some b ∧ b.queryable = rightStart.bind x b.cell ∧ e.slot.busy = false
  | .ordinary, e => e.binding = none

private noncomputable def mixedRaw (x : ValidInput s.domain) (q : SerialRequest o (· d)) :
    (i : MixedPosition) → (t : mixedSlots i) → Law (mixedSlots i × Option Value)
  | .fixed, t => budgetFinalizedLaw (fixedDPCharge t.budget q.cost) (q.sampler x).law t
      (fun n => ⟨t.generation+1,false,n⟩)
  | .filter, t => budgetFinalizedLaw (scalarDPFilterCharge (1/4) t.budget.1 q.cost) (q.sampler x).law t
      (fun n => serialSlot (t.generation+1,n,q.publicMap::t.budget.2))
  | .ordinary, t => Law.dirac (t,none)

private abbrev MixedEntry (H : Type) := LiveRegistry H mixedSlots → Entropy.Stream → Void IO.RealWorld → Prop

private abbrev MixedOwnership (H : Type) := ∀ i : MixedPosition, Option (LiveBinding H (mixedSlots i)) → Prop

private def mixedOwned {H : Type} (x : ValidInput s.domain) (extra : MixedOwnership H)
    (i : MixedPosition) (e : LiveEntry H (mixedSlots i)) : Prop :=
  mixedGood x i e ∧ extra i e.binding

private abbrev MixedLive (H Q : Type) (catalogue : Q → SerialRequest o (· d)) (P : MixedEntry H) (extra : MixedOwnership H) :=
    ∀ (x : ValidInput s.domain) (_h : History (ConcurrentQuery MixedPosition Q) (ConcurrentAnswer (Option Value)))
      xs (cs : LiveRegistry H mixedSlots), cs.RosterReady xs → StartupRoster.LiveRegistrySlots (mixedOwned x extra) cs →
      ∀ (k : Nat) (i : MixedPosition) (t : mixedSlots i) (b : LiveBinding H (mixedSlots i)),
      cs[k]? = some ⟨i,⟨t,some b⟩⟩ → ∀ q : Q,
      {plan : cs.RosterCallPlan k i t b (mixedProtocol catalogue) (mixedProject catalogue) x q //
        (∀ u a, plan.raw (u,a) ≠ 0 → mixedOwned x extra i ⟨u,some b⟩) ∧
        plan.request = (catalogue q).packed ∧ plan.answer = id ∧ plan.raw = mixedRaw x (catalogue q) i t ∧
        Entropy.DiscreteObservation (fun ω z => ∃ u, plan.Returns ω z u) ∧
        (∀ᵐ ω ∂Entropy.iid, P cs ω (plan.before ω))}

private structure MixedCallExperiments (H Q : Type) (catalogue : Q → SerialRequest o (· d))
    (P : MixedEntry H := fun _ _ _ => True) (extra : MixedOwnership H := fun _ _ => True) where
  unused : Entropy.Session
  fixed : ∀ (x : ValidInput s.domain) (_h : History (ConcurrentQuery MixedPosition Q) (ConcurrentAnswer (Option Value)))
    (xs : List Value) (cs : LiveRegistry H mixedSlots), cs.RosterReady xs → StartupRoster.LiveRegistrySlots (mixedOwned x extra) cs →
    ∀ (k : Nat) (t : Nat × List (Rat × Rat)) (b : LiveBinding H (mixedSlots .fixed)),
    cs[k]? = some ⟨.fixed,⟨⟨t.1,false,t.2⟩,some b⟩⟩ → ∀ q : Q,
    (e : FramedCallEntry b.mutex (cs.forget k).atWorld ⟨t.1,false,t.2⟩ (P cs)) ×
      (∀ n, fixedDPCharge t.2 (catalogue q).cost = some n → PrimitiveEntropy b.mutex (cs.forget k).atWorld
        (fun ω => (reserveBudgetQuery b.cell fixedDPCharge (catalogue q).cost (e.before ω)).state) ⟨t.1+1,true,n⟩)
  filter : ∀ (x : ValidInput s.domain) (_h : History (ConcurrentQuery MixedPosition Q) (ConcurrentAnswer (Option Value)))
    (xs : List Value) (cs : LiveRegistry H mixedSlots), cs.RosterReady xs → StartupRoster.LiveRegistrySlots (mixedOwned x extra) cs →
    ∀ (k : Nat) (t : SerialBudgetState o (Rat × Rat)) (b : LiveBinding H (mixedSlots .filter)),
    cs[k]? = some ⟨.filter,⟨serialSlot t,some b⟩⟩ → ∀ q : Q,
    (e : FramedCallEntry b.mutex (cs.forget k).atWorld (serialSlot t) (P cs)) ×
      (∀ n, scalarDPFilterCharge (1/4) t.2.1 (catalogue q).cost = some n → PrimitiveEntropy b.mutex (cs.forget k).atWorld
        (fun ω => resultWorld (o.reserve (· d) (scalarDPFilterCharge (1/4)) b.cell (catalogue q).publicMap (e.before ω)))
        ⟨t.1+1,true,(n,(catalogue q).publicMap::t.2.2)⟩)

private noncomputable def mixedLive {H Q : Type} {P : MixedEntry H} {extra : MixedOwnership H}
    (catalogue : Q → SerialRequest o (· d))
    (experiments : MixedCallExperiments H Q catalogue P extra) : MixedLive H Q catalogue P extra := by
  intro x h xs cs ready owns k i t b entry q
  have own := owns ⟨i,⟨t,some b⟩⟩ (List.mem_of_getElem? entry)
  cases i with
  | ordinary => cases own.1
  | fixed =>
    have ok : b.queryable = leftStart.bind x b.cell ∧ t.busy = false := by
      obtain ⟨bound,hb,binding,idle⟩ := own.1
      cases Option.some.inj hb
      exact ⟨binding,idle⟩
    obtain ⟨binding,idle⟩ := ok
    obtain ⟨epoch,busy,budget⟩ := t
    change busy = false at idle
    subst busy
    let primitive := experiments.fixed x h xs cs ready owns k (epoch,budget) b entry q
    let experiment := primitive.1.fixedExperiment fixedDPCharge x (epoch,budget) (catalogue q) b experiments.unused primitive.2
    have wrap := FramedCallExperiment.fixedWrap (o := o) (d := d) fixedDPCharge x (epoch,budget) (catalogue q) b _ binding experiment.val
    let built := LiveRegistry.RosterCallPlan.ofBudgetFrame (child := mixedProtocol catalogue) (project := mixedProject catalogue)
      experiment.val (catalogue q).packed ((catalogue q).sampler x) ((catalogue q).normalized x) ((catalogue q).refines.eval x.val)
      (fun n => ⟨epoch+1,false,n⟩) xs entry ready.1 wrap id (fun _ => rfl)
      (budgetProtocol_step_finalized (fun z req => ((catalogue req).sampler z).law) (fun z req => (catalogue req).normalized z)
        (fun r req => fixedDPCharge r (catalogue req).cost) [(1,0)] budget x q)
      (fun u => mixedOwned x extra .fixed ⟨u,some b⟩) own (fun _ _ => ⟨⟨b,rfl,binding,rfl⟩,own.2⟩)
    obtain ⟨owns',request,answer,before,raw,obs⟩ := built.property
    refine ⟨built.val,owns',request,answer,raw,obs,?_⟩
    rw [before]
    exact experiment.property
  | filter =>
    have ok : b.queryable = rightStart.bind x b.cell ∧ t.busy = false := by
      obtain ⟨bound,hb,binding,idle⟩ := own.1
      cases Option.some.inj hb
      exact ⟨binding,idle⟩
    obtain ⟨binding,idle⟩ := ok
    obtain ⟨epoch,busy,budget,ledger⟩ := t
    change busy = false at idle
    subst busy
    let primitive := experiments.filter x h xs cs ready owns k (epoch,budget,ledger) b entry q
    let experiment := primitive.1.filterExperiment (scalarDPFilterCharge (1/4)) x (epoch,budget,ledger)
      (catalogue q) b experiments.unused primitive.2
    have wrap := FramedCallExperiment.filterWrap (o := o) (d := d) (scalarDPFilterCharge (1/4)) x (epoch,budget,ledger) (catalogue q) b _ binding experiment.val
    let built := LiveRegistry.RosterCallPlan.ofBudgetFrame (child := mixedProtocol catalogue) (project := mixedProject catalogue)
      experiment.val (catalogue q).packed ((catalogue q).sampler x) ((catalogue q).normalized x) ((catalogue q).refines.eval x.val)
      (fun n => serialSlot (epoch+1,n,(catalogue q).publicMap::ledger)) xs entry ready.1 wrap id (fun _ => rfl)
      (budgetProtocol_step_finalized (fun z req => ((catalogue req).sampler z).law) (fun z req => (catalogue req).normalized z)
        (fun r req => scalarDPFilterCharge (1/4) r (catalogue req).cost) (3,1) budget x q)
      (fun u => mixedOwned x extra .filter ⟨u,some b⟩) own (fun _ _ => ⟨⟨b,rfl,binding,rfl⟩,own.2⟩)
    obtain ⟨owns',request,answer,before,raw,obs⟩ := built.property
    refine ⟨built.val,owns',request,answer,raw,obs,?_⟩
    rw [before]
    exact experiment.property

private def MixedLive.mapAnchor {H Q : Type} {catalogue : Q → SerialRequest o (· d)}
    {P R : MixedEntry H} {extra : MixedOwnership H} (plans : MixedLive H Q catalogue P extra)
    (imp : ∀ cs ω w, P cs ω w → R cs ω w) : MixedLive H Q catalogue R extra := by
  intro x h xs cs ready owned k i t b hit q
  let plan := plans x h xs cs ready owned k i t b hit q
  obtain ⟨owned',request,answer,raw,obs,anchor⟩ := plan.property
  exact ⟨plan.val,owned',request,answer,raw,obs,anchor.mono (fun ω h => imp cs ω _ h)⟩

private noncomputable def mixedRuntimeOfLive {H Q : Type} {extra : MixedOwnership H}
    (catalogue : Q → SerialRequest o (· d)) (plans : MixedLive H Q catalogue (fun _ _ _ => True) extra) :
    FlatRosterRuntime (H := H) (mixedProtocol catalogue) (mixedProject catalogue) where
  good x := mixedOwned x extra
  live x h xs cs ready owns k i t b hit q :=
    let built := plans x h xs cs ready owns k i t b hit q
    ⟨built.val,built.property.1⟩
  replay := by
    intro x xs cs _ owns k i t entry q
    have ok := owns ⟨i,⟨t,none⟩⟩ (List.mem_of_getElem? entry)
    cases i with
    | fixed => obtain ⟨_,impossible,_,_⟩ := ok.1; cases impossible
    | filter => obtain ⟨_,impossible,_,_⟩ := ok.1; cases impossible
    | ordinary => exact ⟨some t,rfl⟩

private noncomputable def mixedRuntime {H Q : Type} {extra : MixedOwnership H} (catalogue : Q → SerialRequest o (· d))
    (experiments : MixedCallExperiments H Q catalogue (extra := extra)) :
    FlatRosterRuntime (H := H) (mixedProtocol catalogue) (mixedProject catalogue) :=
  mixedRuntimeOfLive catalogue (mixedLive catalogue experiments)

/-- Only primitive entry/entropy/frame evidence is supplied at the actual
    prior return. Decoder agreement, raw law and measurable return fibers
    are derived from the fixed and filter constructors. -/
private abbrev MixedFresh {H Q : Type} (catalogue : Q → SerialRequest o (· d))
    (link : FlatRosterRuntime.WorldLink) (extra : MixedOwnership H := fun _ _ => True) :=
  ∀ (w : Void IO.RealWorld), MixedCallExperiments H Q catalogue (fun cs ω v => cs.atWorld w → link w ω v) extra

private noncomputable def mixedWorldCallsOfLive {H Q : Type} {extra : MixedOwnership H}
    (catalogue : Q → SerialRequest o (· d)) (reference : MixedLive H Q catalogue (fun _ _ _ => True) extra)
    (link : FlatRosterRuntime.WorldLink)
    (fresh : ∀ w, MixedLive H Q catalogue (fun cs ω v => cs.atWorld w → link w ω v) extra) :
    (mixedRuntimeOfLive catalogue reference).WorldCalls link := by
  intro x h xs cs ready owns k i t b hit q w carried
  let ref := reference x h xs cs ready owns k i t b hit q
  let actual := fresh w x h xs cs ready owns k i t b hit q
  exact ⟨actual.val, actual.property.2.1.trans ref.property.2.1.symm,
    actual.property.2.2.1.trans ref.property.2.2.1.symm,
    actual.property.2.2.2.1.trans ref.property.2.2.2.1.symm,
    actual.property.2.2.2.2.1,actual.property.2.2.2.2.2.mono (fun _ h => h carried)⟩

private noncomputable def mixedWorldCalls {H Q : Type} {extra : MixedOwnership H} (catalogue : Q → SerialRequest o (· d))
    (reference : MixedCallExperiments H Q catalogue (extra := extra)) (link : FlatRosterRuntime.WorldLink)
    (fresh : MixedFresh (H := H) catalogue link extra) :
    (mixedRuntime catalogue reference).WorldCalls link :=
  mixedWorldCallsOfLive catalogue (mixedLive catalogue reference) link (fun w => mixedLive catalogue (fresh w))

private def backendLink {owns : LiveRegistry H mixedSlots → Prop} (backend : LiveRegistry.PrimitiveBackend H mixedSlots owns) : FlatRosterRuntime.WorldLink :=
  fun w ω v => v = backend.resume w ω

/-- A common resume, mutex, and open/read backend builds both primitive
    call experiments. The reference law can use any realizing world;
    world-indexed execution must use its actual predecessor. -/
private noncomputable def mixedBackendExperiments {H Q : Type} {owns : LiveRegistry H mixedSlots → Prop}
    (catalogue : Q → SerialRequest o (· d))
    (backend : LiveRegistry.PrimitiveBackend H mixedSlots owns) (unused : Entropy.Session) (want : Option (Void IO.RealWorld))
    (extra : MixedOwnership H := fun _ _ => True)
    (extract : ∀ x cs, StartupRoster.LiveRegistrySlots (mixedOwned x extra) cs → owns cs := by intros; trivial) :
    MixedCallExperiments H Q catalogue (fun cs ω v => ∀ w, want = some w → cs.atWorld w → backendLink backend w ω v) extra where
  unused := unused
  fixed := by
    intro x _ xs cs ready owned k t b hit q
    let w := cs.PreferredWorld ready.2.2 want
    refine ⟨backend.entryPreferred ready.2.1 hit w (extract x cs owned),?_⟩
    intro n grant
    exact backend.sourceAfter ready.2.1 hit w.val w.property.1 (fun s => commitBudgetSlot s t.1 n) _ _
      (b.mutex.reserve_path fixedDPCharge (catalogue q).cost _ rfl n grant) (extract x cs owned)
  filter := by
    intro x _ xs cs ready owned k t b hit q
    let w := cs.PreferredWorld ready.2.2 want
    refine ⟨backend.entryPreferred ready.2.1 hit w (extract x cs owned),?_⟩
    intro n grant
    exact backend.sourceAfter ready.2.1 hit w.val w.property.1
      (fun s => commitBudgetSlot s t.1 (n,(catalogue q).publicMap::t.2.2)) _ _
      ((catalogue q).filter_reserve_path (scalarDPFilterCharge (1/4)) t b.mutex n grant) (extract x cs owned)

private def MixedCallExperiments.weaken {H Q : Type} {catalogue : Q → SerialRequest o (· d)}
    {P R : MixedEntry H} {extra : MixedOwnership H} (e : MixedCallExperiments H Q catalogue P extra)
    (imp : ∀ cs ω w, P cs ω w → R cs ω w) : MixedCallExperiments H Q catalogue R extra where
  unused := e.unused
  fixed x h xs cs ready owned k t b hit q :=
    let p := e.fixed x h xs cs ready owned k t b hit q
    ⟨p.1.mapAnchor (imp cs),p.2⟩
  filter x h xs cs ready owned k t b hit q :=
    let p := e.filter x h xs cs ready owned k t b hit q
    ⟨p.1.mapAnchor (imp cs),p.2⟩

private noncomputable def mixedBackendReference {H Q : Type} {owns : LiveRegistry H mixedSlots → Prop}
    (catalogue : Q → SerialRequest o (· d)) (backend : LiveRegistry.PrimitiveBackend H mixedSlots owns) (unused : Entropy.Session)
    (extra : MixedOwnership H := fun _ _ => True)
    (extract : ∀ x cs, StartupRoster.LiveRegistrySlots (mixedOwned x extra) cs → owns cs := by intros; trivial) :
    MixedCallExperiments H Q catalogue (extra := extra) :=
  (mixedBackendExperiments catalogue backend unused none extra extract).weaken (fun _ _ _ _ => trivial)

private noncomputable def mixedBackendFresh {H Q : Type} {owns : LiveRegistry H mixedSlots → Prop}
    (catalogue : Q → SerialRequest o (· d)) (backend : LiveRegistry.PrimitiveBackend H mixedSlots owns) (unused : Entropy.Session)
    (extra : MixedOwnership H := fun _ _ => True)
    (extract : ∀ x cs, StartupRoster.LiveRegistrySlots (mixedOwned x extra) cs → owns cs := by intros; trivial) :
    MixedFresh (H := H) catalogue (backendLink backend) extra :=
  fun w => (mixedBackendExperiments catalogue backend unused (some w) extra extract).weaken (fun _ _ _ h => h w rfl)

-- The reference-based backend runs a real fixed-budget submission with
-- no roster-wide mutex frame. The experiment is anchored to the selected
-- predecessor, and every supported outcome is ready for the same backend.
private noncomputable def fixedCallFromDistinctRefs {H Q : Type}
    (catalogue : Q → SerialRequest o (· d)) (q : Q)
    (effects : LiveRegistry.PrimitiveEffects H mixedSlots) (unused : Entropy.Session)
    (name : (U : Type) → IO.Ref U → H)
    (localFrames : ∀ i j (b : LiveBinding H (mixedSlots i)) (c : LiveBinding H (mixedSlots j)) t,
      ¬ NativeMutexSameRef b.cell c.cell → NativeMutexFrames b.cell (c.mutex.atState t))
    (x : ValidInput s.domain) (xs : List Value) (cs : LiveRegistry H mixedSlots) (ready : cs.RosterReady xs)
    (owned : StartupRoster.LiveRegistrySlots (fun i e => mixedGood x i e ∧ e.RefNamed name) cs)
    (k : Nat) (t : Nat × List (Rat × Rat)) (b : LiveBinding H (mixedSlots .fixed))
    (hit : cs[k]? = some ⟨.fixed,⟨⟨t.1,false,t.2⟩,some b⟩⟩) (w : Void IO.RealWorld) (carried : cs.atWorld w) :
    {plan : cs.RosterCallPlan k .fixed ⟨t.1,false,t.2⟩ b (mixedProtocol catalogue) (mixedProject catalogue) x q //
      (∀ᵐ ω ∂Entropy.iid, plan.before ω = effects.resume w ω) ∧
      (∀ u a, plan.raw (u,a) ≠ 0 →
        LiveRegistry.RosterReady (cs.set k ⟨.fixed,⟨u,some b⟩⟩) xs ∧
        StartupRoster.LiveRegistrySlots (fun _ => LiveEntry.RefNamed name) (cs.set k ⟨.fixed,⟨u,some b⟩⟩))} := by
  let backend := LiveRegistry.PrimitiveBackend.ofDistinctRefs effects name localFrames
  let entry := backend.entry ready.2.1 hit w carried owned.refNamed
  let experiment := entry.fixedExperiment fixedDPCharge x t (catalogue q) b unused (fun n grant =>
    backend.sourceAfter ready.2.1 hit w carried (fun slot => commitBudgetSlot slot t.1 n) _ _
      (b.mutex.reserve_path fixedDPCharge (catalogue q).cost _ rfl n grant) owned.refNamed)
  have binding : b.queryable = leftStart.bind x b.cell := by
    obtain ⟨bound, hb, binding, _⟩ := (owned _ (List.mem_of_getElem? hit)).1
    cases Option.some.inj hb
    exact binding
  have wrap := FramedCallExperiment.fixedWrap (o := o) (d := d) fixedDPCharge x t (catalogue q) b _ binding experiment.val
  let built := LiveRegistry.RosterCallPlan.ofBudgetFrame (child := mixedProtocol catalogue) (project := mixedProject catalogue)
    experiment.val (catalogue q).packed ((catalogue q).sampler x) ((catalogue q).normalized x)
    ((catalogue q).refines.eval x.val) (fun n => ⟨t.1+1,false,n⟩) xs hit ready.1 wrap id (fun _ => rfl)
    (budgetProtocol_step_finalized (fun z req => ((catalogue req).sampler z).law) (fun z req => (catalogue req).normalized z)
      (fun r req => fixedDPCharge r (catalogue req).cost) [(1,0)] t.2 x q)
    (fun u => mixedGood x .fixed ⟨u,some b⟩) ⟨b,rfl,binding,rfl⟩ (fun _ _ => ⟨b,rfl,binding,rfl⟩)
  refine ⟨built.val, ?_, fun u a support => built.val.refNamed_ready hit ready name owned.refNamed u a support⟩
  rw [built.property.2.2.2.1]
  exact experiment.property

-- The finite-prefix plan is built at the exact predecessor and keeps
-- the framed native finalizer. No unrestricted entropy session is supplied.
private noncomputable def fixedCallFromHeapWithin {H Q : Type}
    (catalogue : Q → SerialRequest o (· d)) (q : Q) (unused : Entropy.Session)
    (name : (U : Type) → IO.Ref U → H)
    {heap : NativeHeapView} (steps : NativeHeapSteps heap) (io : NativeEntropyHeap mixedSlots heap)
    (x : ValidInput s.domain) (xs : List Value) (cs : LiveRegistry H mixedSlots) (ready : cs.RosterReady xs)
    (owned : StartupRoster.LiveRegistrySlots (fun i e => mixedGood x i e ∧ e.RefNamed name ∧ e.HeapObserved heap) cs)
    (k : Nat) (t : Nat × List (Rat × Rat)) (b : LiveBinding H (mixedSlots .fixed))
    (hit : cs[k]? = some ⟨.fixed,⟨⟨t.1,false,t.2⟩,some b⟩⟩) (w : Void IO.RealWorld) (carried : cs.atWorld w)
    (resume : Entropy.Stream → Void IO.RealWorld)
    (carry : ∀ i (cell : Std.Mutex (mixedSlots i)) slot, heap.atMutex cell false slot w →
      ∀ᵐ ω ∂Entropy.iid, heap.atMutex cell false slot (resume ω)) {cap : Nat}
    (follows : Entropy.FollowsWithin (((catalogue q).key ▸ (catalogue q).packed.value : o.input.kind.Meas Value).eval x.val)
      ((catalogue q).sampler x).logical cap)
    (source : ∀ n, fixedDPCharge t.2 (catalogue q).cost = some n →
      {session : Entropy.Session // ∀ᵐ ω ∂Entropy.iid,
        session.before ω = (reserveBudgetQuery b.cell fixedDPCharge (catalogue q).cost (resume ω)).state ∧
        session.OpensForAt ((catalogue q).sampler x).logical cap ω}) :
    {plan : cs.RosterCallPlan k .fixed ⟨t.1,false,t.2⟩ b (mixedProtocol catalogue) (mixedProject catalogue) x q //
      (∀ᵐ ω ∂Entropy.iid, plan.before ω = resume ω) ∧
      Entropy.DiscreteObservation (fun ω z => ∃ u, plan.Returns ω z u)} := by
  let entry := cs.heapEntry steps name (fun e mem => (owned e mem).2) ready.2.1 hit w carried resume carry
  let experiment := cs.heapExperimentWithin io (fun e mem => (owned e mem).2.2) hit entry
    (fixedDPCharge t.2 (catalogue q).cost) (fun n => ⟨t.1+1,true,n⟩)
    (fun u => (reserveBudgetQuery b.cell fixedDPCharge (catalogue q).cost u).state)
    (fun n slot => commitBudgetSlot slot t.1 n) follows ((catalogue q).normalized x) unused
    (fun n grant => b.mutex.reserve_path fixedDPCharge (catalogue q).cost _ rfl n grant)
    (fun _ _ => by simp [commitBudgetSlot]; rfl) (fun n hn _ => source n hn)
  have binding : b.queryable = leftStart.bind x b.cell := by
    obtain ⟨bound,hb,binding,_⟩ := (owned _ (List.mem_of_getElem? hit)).1
    cases Option.some.inj hb
    exact binding
  have wrap := FramedCallExperiment.fixedWrap (o := o) (d := d) fixedDPCharge x t (catalogue q) b _ binding experiment.val
  let built := LiveRegistry.RosterCallPlan.ofBudgetFrameWithin (child := mixedProtocol catalogue) (project := mixedProject catalogue)
    ((catalogue q).sampler x) experiment.val (catalogue q).packed ((catalogue q).normalized x) follows
    (fun n => ⟨t.1+1,false,n⟩) xs hit ready.1 wrap id (fun _ => rfl)
    (budgetProtocol_step_finalized (fun z req => ((catalogue req).sampler z).law) (fun z req => (catalogue req).normalized z)
      (fun r req => fixedDPCharge r (catalogue req).cost) [(1,0)] t.2 x q)
    (fun u => mixedGood x .fixed ⟨u,some b⟩) ⟨b,rfl,binding,rfl⟩ (fun _ _ => ⟨b,rfl,binding,rfl⟩)
  refine ⟨built.val,?_,built.property.2.2.2.2.2⟩
  rw [built.property.2.2.2.1]
  exact experiment.property.2

private theorem mixedStartupStep {H Q : Type} [DecidableEq H] (catalogue : Q → SerialRequest o (· d))
    (x : ValidInput s.domain) (h : IO.FS.Handle) (ω : Entropy.Stream)
    (offset : Nat → Void IO.RealWorld → Prop) (ids rest : List MixedPosition)
    (reads : Entropy.Reads h ω offset)
    (extra : MixedOwnership H)
    (allocL : ∀ cs : LiveRegistry H mixedSlots,
      FramedChildAllocation (mixedSlots .fixed) H cs.names leftStart.initial
        (fun w => cs.atWorld w ∧ StartupRoster.LiveRegistrySlots (mixedOwned x extra) cs))
    (allocR : ∀ cs : LiveRegistry H mixedSlots,
      FramedChildAllocation (mixedSlots .filter) H cs.names rightStart.initial
        (fun w => cs.atWorld w ∧ StartupRoster.LiveRegistrySlots (mixedOwned x extra) cs))
    (preserveL : ∀ (cs : LiveRegistry H mixedSlots) n w u cell,
      StartupRoster.LiveRegistrySlots (mixedOwned x extra) cs → cs.atWorld w → offset n w →
      Std.Mutex.new leftStart.initial w = .mk cell u → cs.atWorld u ∧ offset n u)
    (preserveR : ∀ (cs : LiveRegistry H mixedSlots) n w u cell,
      StartupRoster.LiveRegistrySlots (mixedOwned x extra) cs → cs.atWorld w → offset n w →
      Std.Mutex.new rightStart.initial w = .mk cell u → cs.atWorld u ∧ offset n u)
    (preserveRead : ∀ (cs : LiveRegistry H mixedSlots), StartupRoster.LiveRegistrySlots (mixedOwned x extra) cs →
      ∀ req w bytes u, h.read req w = .ok bytes u → cs.atWorld w → cs.atWorld u) (i : MixedPosition)
    (fixedOwned : ∀ cs cell, extra .fixed (some ⟨(allocL cs).name cell,leftStart.bind x cell,cell,(allocL cs).mutex cell⟩) := by intros; trivial)
    (filterOwned : ∀ cs cell, extra .filter (some ⟨(allocR cs).name cell,rightStart.bind x cell,cell,(allocR cs).mutex cell⟩) := by intros; trivial)
    (ordinaryOwned : extra .ordinary none := by trivial) :
    (((mixedLeaf i).property ▸ (mixedLeaf i).val.value : k.Meas Value).eval x.val).StartupStepBetween
      mixedVisible (mixedFrameSampler x i) h ω offset
      (fun past w => StartupRoster.Frame (H := H) mixedVisible (mixedProject catalogue) (fun j b => mixedProject catalogue j (mixedFrameInit j b)) ids (i::rest) past w (mixedOwned x extra))
      (fun past w => StartupRoster.Frame (H := H) mixedVisible (mixedProject catalogue) (fun j b => mixedProject catalogue j (mixedFrameInit j b)) ids rest past w (mixedOwned x extra)) := by
  cases i with
  | fixed =>
    exact leftStart.startupRosterStep_owned (Slot := mixedSlots) (i := .fixed) x h ω offset
      (fun _ => rfl) rfl (mixedOwned x extra) allocL preserveL (fun cs cell => ⟨⟨_,rfl,rfl,rfl⟩,fixedOwned cs cell⟩)
  | ordinary =>
    obtain ⟨_,refines⟩ := packMeasurement_eval_refines k .int laplace x.val
    exact StartupRoster.ordinaryStep_encoded (H := H) (Slot := mixedSlots) (i := .ordinary)
      (Value.mk .int) refines h ω offset reads
      (fun a => mixedFrameInit .ordinary (mixedVisible a)) (fun _ => rfl) (fun _ => rfl)
      (mixedOwned x extra) preserveRead (fun _ => ⟨rfl,ordinaryOwned⟩)
  | filter =>
    exact rightStart.startupRosterStep_owned (Slot := mixedSlots) (i := .filter) x h ω offset
      (fun _ => rfl) rfl (mixedOwned x extra) allocR preserveR (fun cs cell => ⟨⟨_,rfl,rfl,rfl⟩,filterOwned cs cell⟩)

-- Replace the ordinary startup computation by a checked host callback.
-- At the frame boundary, the raw draw is now the callback's constant
-- result; fixed and filter slots can still coexist around it.
example {H Q : Type} [DecidableEq H] (catalogue : Q → SerialRequest o (· d))
    (x : ValidInput s.domain) (h : IO.FS.Handle) (ω : Entropy.Stream)
    (offset : Nat → Void IO.RealWorld → Prop) (ids rest : List MixedPosition)
    (reads : Entropy.Reads h ω offset)
    (preserve : ∀ (cs : LiveRegistry H mixedSlots) req w bytes u,
      h.read req w = .ok bytes u → cs.atWorld w → cs.atWorld u) :
    let slot j b := mixedProject catalogue j (mixedFrameInit j b)
    let sampler := (((laplace.eval x.val).map (Value.mk .int)).map constantRender).map mixedVisible
    (checkedRender.value.eval x.val).StartupStepBetween mixedVisible sampler h ω offset
      (fun past w => StartupRoster.Frame (H := H) mixedVisible (mixedProject catalogue) slot ids (.ordinary::rest) past w (mixedGood x))
      (fun past w => StartupRoster.Frame (H := H) mixedVisible (mixedProject catalogue) slot ids rest past w (mixedGood x)) := by
  have parent : k.MeasurementRefines (p.value : k.Meas Value) (laplace.postprocess (Value.mk .int)) :=
    ⟨rfl,rfl,fun _ => rfl,fun z => (packMeasurement_eval_refines k .int laplace z).2⟩
  have refineCallback := p.hostPostprocessValue_refines constantCallback parent constantRender
    (hostPostprocessStep_pure constantRender)
  exact StartupRoster.ordinaryStep_encoded (H := H) (Slot := mixedSlots) (i := .ordinary)
    constantRender (refineCallback.eval x.val) h ω offset reads
    (fun a => mixedFrameInit .ordinary (mixedVisible a)) (fun _ => rfl) (fun _ => rfl)
    (mixedGood x) (fun cs _ => preserve cs) (fun _ => rfl)

-- Execution needs no distinctness hypothesis. In particular the same
-- instantiation covers a singleton, reversed order, or another allocation
-- of the very same bounded child. Privacy accounting is a separate step.
private theorem mixedViews_eq {H Q : Type} [DecidableEq H]
    (catalogue : Q → SerialRequest o (· d)) (q : Q) (i : MixedPosition) (ids : List MixedPosition)
    (r : PackedMeasurement) (made : PackedMeasurement.compose ((i::ids).map fun k => (mixedLeaf k).val) = .ok r)
    (backend : LiveRegistry.PrimitiveBackend H mixedSlots) (startup : LiveRegistry.PrimitiveStartup H mixedSlots)
    (x : ValidInput s.domain) (v : Value)
    (decoded : ∀ eq : r.input = k, r.inputSpace.readMember v =
      .ok (show Domain.Carrier r.input.D from eq.symm ▸ x.val))
    (later : List (Option (Option Value)) → Analyst (ConcurrentQuery MixedPosition Q) (ConcurrentAnswer (Option Value)))
    (n : Nat) :
    let session := startup.session
    let reference := mixedBackendReference catalogue backend session
    let run := mixedRuntime catalogue reference
    let calls := mixedWorldCalls catalogue reference (backendLink backend) (mixedBackendFresh catalogue backend session)
    let slot k b := mixedProject catalogue k (mixedFrameInit k b)
    run.worldStartupView calls x (i::ids) mixedVisible r v session slot later n =
      run.startupView x (i::ids) mixedVisible
        (FlatRosterRuntime.StartupWitness (project := mixedProject catalogue) r v session mixedVisible (i::ids) slot
          (run.good x)) later n := by
  let slot k b := mixedProject catalogue k (mixedFrameInit k b)
  let reference := mixedBackendReference catalogue backend startup.session
  have source : ∀ᵐ ω ∂Entropy.iid,
      Entropy.Opens ω (startup.session.before ω) (startup.session.handle ω) (startup.session.after ω) (startup.session.atOffset ω) ∧
      ∀ j ∈ i::ids, ∀ rest,
        (((mixedLeaf j).property ▸ (mixedLeaf j).val.value : k.Meas Value).eval x.val).StartupStepBetween mixedVisible
          (mixedFrameSampler x j) (startup.session.handle ω) ω (startup.session.atOffset ω)
          (fun past w => StartupRoster.Frame (H := H) mixedVisible (mixedProject catalogue) slot (i::ids) (j::rest) past w (mixedOwned x (fun _ _ => True)))
          (fun past w => StartupRoster.Frame (H := H) mixedVisible (mixedProject catalogue) slot (i::ids) rest past w (mixedOwned x (fun _ _ => True))) := by
    filter_upwards [startup.source] with ω ⟨opens,readFrame,allocFrame⟩
    refine ⟨opens,fun j _ rest => ?_⟩
    exact mixedStartupStep catalogue x _ ω _ (i::ids) rest opens.2.1 (fun _ _ => True)
      (fun cs => (startup.alloc .fixed leftStart.initial cs).restrict (fun _ h => h.1))
      (fun cs => (startup.alloc .filter rightStart.initial cs).restrict (fun _ h => h.1))
      (fun cs n w u cell _ => allocFrame .fixed leftStart.initial cs n w u cell)
      (fun cs n w u cell _ => allocFrame .filter rightStart.initial cs n w u cell) (fun cs _ => readFrame cs) j
  have eq := PackedMeasurement.flatRoster_views_eq k mixedLeaf i ids r made (mixedProtocol catalogue)
    (mixedProject catalogue) (mixedRuntime catalogue reference) (mixedRead q) mixedVisible slot (mixedFrameSampler x)
    x x.val (fun j _ => mixedStartup_localLaw catalogue x q j) (fun j _ => mixedStartup_normalized x j)
    v startup.session decoded source later n
  exact (eq.2 _ (mixedWorldCalls catalogue reference (backendLink backend) (mixedBackendFresh catalogue backend startup.session))).trans eq.1.symm

-- Instantiate the native theorem with real leaves, maps and startup steps.
-- The remaining hypotheses are backend effects, not transcript equalities
-- or assumptions about the composed privacy curve.
private theorem mixedNativePrivacy {H Q : Type} [DecidableEq H] {owns : LiveRegistry H mixedSlots → Prop}
    (catalogue : Q → SerialRequest o (· d)) (q : Q)
    (i j : MixedPosition) (rest : List MixedPosition)
    (r : PackedMeasurement) (made : PackedMeasurement.compose ((i::j::rest).map fun k => (mixedLeaf k).val) = .ok r)
    (space : r.inputSpace = s)
    (backend : LiveRegistry.PrimitiveBackend H mixedSlots owns) (referenceSession : Entropy.Session)
    (startup : ValidInput s.domain → LiveRegistry.PrimitiveStartup H mixedSlots)
    (input : ValidInput s.domain → Value)
    (decodedInput : ∀ z (eq : r.input = k), r.inputSpace.readMember (input z) =
      .ok (show Domain.Carrier r.input.D from eq.symm ▸ z.val))
    (distance : Nat) (g : PrivacyGuarantee) (mapped : (r.onSpace s space).map distance = .ok g)
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val distance)
    (later : List (Option (Option Value)) → Analyst (ConcurrentQuery MixedPosition Q) (ConcurrentAnswer (Option Value)))
    (n : Nat) (extra : MixedOwnership H := fun _ _ => True)
    (extract : ∀ x cs, StartupRoster.LiveRegistrySlots (mixedOwned x extra) cs → owns cs := by intros; trivial)
    (fixedOwned : ∀ z cs cell, let alloc := (startup z).alloc .fixed leftStart.initial cs
      extra .fixed (some ⟨alloc.name cell,leftStart.bind z cell,cell,alloc.mutex cell⟩) := by intros; trivial)
    (filterOwned : ∀ z cs cell, let alloc := (startup z).alloc .filter rightStart.initial cs
      extra .filter (some ⟨alloc.name cell,rightStart.bind z cell,cell,alloc.mutex cell⟩) := by intros; trivial)
    (ordinaryOwned : extra .ordinary none := by trivial) :
    let session z := (startup z).session
    let reference := mixedBackendReference catalogue backend referenceSession extra extract
    let run := mixedRuntime catalogue reference
    let view z := run.startupView z (i::j::rest) mixedVisible
      (FlatRosterRuntime.StartupWitness (project := mixedProject catalogue) r (input z) (session z) mixedVisible (i::j::rest)
        (fun k b => mixedProject catalogue k (mixedFrameInit k b)) (run.good z)) later n
    let calls := mixedWorldCalls catalogue reference (backendLink backend) (mixedBackendFresh catalogue backend referenceSession extra extract)
    let worldView z := run.worldStartupView calls z (i::j::rest) mixedVisible r (input z) (session z)
      (fun k b => mixedProject catalogue k (mixedFrameInit k b)) later n
    g.Holds (view x) (view y) ∧ g.Holds (worldView x) (worldView y) := by
  let reference := mixedBackendReference catalogue backend referenceSession extra extract
  have bound := PackedMeasurement.flatRoster_checkedPrivacy s mixedLeaf i j rest r made space
    (mixedProtocol catalogue) (fun k _ d g x y => mixedLeafPrivacy catalogue k d g x y)
    (mixedProject catalogue) (mixedRuntime catalogue reference)
    (mixedRead q) mixedVisible (fun k b => mixedProject catalogue k (mixedFrameInit k b)) mixedFrameSampler
    (fun z k _ => mixedStartup_localLaw catalogue z q k) (fun z k _ => mixedStartup_normalized z k)
    input (fun z => (startup z).session) decodedInput (by
      intro z
      filter_upwards [(startup z).source] with ω ⟨opens,readFrame,allocFrame⟩
      refine ⟨opens,fun k _ tail => ?_⟩
      exact mixedStartupStep catalogue z _ ω _ (i::j::rest) tail opens.2.1 extra
        (fun cs => ((startup z).alloc .fixed leftStart.initial cs).restrict (fun _ h => h.1))
        (fun cs => ((startup z).alloc .filter rightStart.initial cs).restrict (fun _ h => h.1))
        (fun cs n w u cell _ => allocFrame .fixed leftStart.initial cs n w u cell)
        (fun cs n w u cell _ => allocFrame .filter rightStart.initial cs n w u cell)
        (fun cs _ => readFrame cs) k (fixedOwned z) (filterOwned z) ordinaryOwned)
    distance g mapped x y close later n
  exact ⟨bound.1,bound.2 (backendLink backend)
    (mixedWorldCalls catalogue reference (backendLink backend) (mixedBackendFresh catalogue backend referenceSession extra extract))⟩

-- Exercise the actual packed pair ABI (not list encoding). The fixed
-- leaf's live closure and the Laplace draw survive the same invocation.
private theorem mixedPairNativePrivacy {H Q : Type} [DecidableEq H]
    (catalogue : Q → SerialRequest o (· d)) (q : Q) (r : PackedMeasurement)
    (made : leftStart.packed.pair p = .ok r) (space : r.inputSpace = s)
    (backend : LiveRegistry.PrimitiveBackend H mixedSlots) (referenceSession : Entropy.Session)
    (startup : ValidInput s.domain → LiveRegistry.PrimitiveStartup H mixedSlots)
    (input : ValidInput s.domain → Value)
    (decodedInput : ∀ z (eq : r.input = k), r.inputSpace.readMember (input z) =
      .ok (show Domain.Carrier r.input.D from eq.symm ▸ z.val))
    (distance : Nat) (g : PrivacyGuarantee)
    (mapped : (show s.kind.Meas Value from (congrArg PackedSpace.kind space) ▸ r.value).map distance = .ok g)
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val distance)
    (later : List (Option (Option Value)) → Analyst (ConcurrentQuery MixedPosition Q) (ConcurrentAnswer (Option Value)))
    (n : Nat) :
    let session z := (startup z).session
    let reference := mixedBackendReference catalogue backend referenceSession
    let run := mixedRuntime catalogue reference
    let slot k b := mixedProject catalogue k (mixedFrameInit k b)
    let eval (z : ValidInput s.domain) j := ((mixedLeaf j).property ▸ (mixedLeaf j).val.value : k.Meas Value).eval z.val
    let owns z := r.BinaryStartupAt (child := mixedProtocol catalogue) (input z) (session z) (eval z .fixed) (eval z .ordinary)
      false .fixed .ordinary mixedVisible (mixedProject catalogue) slot (run.good z)
    let view z := run.startupView z [.fixed,.ordinary] mixedVisible (fun ω xs cs => ∃ u, owns z ω xs cs u) later n
    let calls := mixedWorldCalls catalogue reference (backendLink backend) (mixedBackendFresh catalogue backend referenceSession)
    let worldView z := run.worldStartupViewFrom calls z [.fixed,.ordinary] mixedVisible (owns z) later n
    g.Holds (view x) (view y) ∧ g.Holds (worldView x) (worldView y) := by
  let session z := (startup z).session
  let reference := mixedBackendReference catalogue backend referenceSession
  have bound := PackedMeasurement.binaryRoster_checkedPrivacy s mixedLeaf .fixed .ordinary r false made space
    (mixedProtocol catalogue) (fun j _ d g x y => mixedLeafPrivacy catalogue j d g x y)
    (mixedProject catalogue) (mixedRuntime catalogue reference) (mixedRead q) mixedVisible
    (fun j b => mixedProject catalogue j (mixedFrameInit j b)) mixedFrameSampler
    (fun z j _ => mixedStartup_localLaw catalogue z q j) (fun z j _ => mixedStartup_normalized z j)
    input session decodedInput (by
      intro z
      filter_upwards [(startup z).source] with ω ⟨opens,readFrame,allocFrame⟩
      refine ⟨opens,fun j _ tail => ?_⟩
      exact mixedStartupStep catalogue z _ ω _ [.fixed,.ordinary] tail opens.2.1 (fun _ _ => True)
        (fun cs => ((startup z).alloc .fixed leftStart.initial cs).restrict (fun _ h => h.1))
        (fun cs => ((startup z).alloc .filter rightStart.initial cs).restrict (fun _ h => h.1))
        (fun cs n w u cell _ => allocFrame .fixed leftStart.initial cs n w u cell)
        (fun cs n w u cell _ => allocFrame .filter rightStart.initial cs n w u cell) (fun cs _ => readFrame cs) j)
    distance g mapped x y close later n
  exact ⟨bound.1,bound.2 (backendLink backend)
    (mixedWorldCalls catalogue reference (backendLink backend) (mixedBackendFresh catalogue backend referenceSession))⟩

private def mixedHeapOwnership {H : Type} (name : (U : Type) → IO.Ref U → H)
    (view : NativeHeapView) : MixedOwnership H :=
  fun _ binding => (∀ b, binding = some b → b.name = nativeMutexRefName name b.cell) ∧
    (∀ b, binding = some b → b.mutex.atState = view.atMutex b.cell false)

-- The source contract sees the requested sampler and the actual
-- snapshot/commit path; it supplies no law for the enclosing call.
private structure MixedHeapEntropyWithin {Q : Type} (catalogue : Q → SerialRequest o (· d))
    (heap : NativeHeapView) (cap : Nat)
    (ready : Entropy.Session → Sampling.Tape Value → Entropy.Stream → Prop :=
      fun session p ω => session.OpensForAt p cap ω) where
  unused : Entropy.Session
  resume : Void IO.RealWorld → Entropy.Stream → Void IO.RealWorld
  carry : ∀ i (cell : Std.Mutex (mixedSlots i)) slot w, heap.atMutex cell false slot w →
    ∀ᵐ ω ∂Entropy.iid, heap.atMutex cell false slot (resume w ω)
  source : ∀ (x : ValidInput s.domain) (q : Q)
    (cs : LiveRegistry (Option (NativeRefName mixedSlots)) mixedSlots) (k : Nat) (i : MixedPosition)
    (t : mixedSlots i) (b : LiveBinding _ (mixedSlots i)),
    DistinctLiveHandles cs.names → cs[k]? = some ⟨i,⟨t,some b⟩⟩ →
    ∀ (w : Void IO.RealWorld), cs.atWorld w → ∀ {T : Type} (commit : mixedSlots i → mixedSlots i × T)
      (afterReserve : Entropy.Stream → Void IO.RealWorld),
    (∀ᵐ ω ∂Entropy.iid, ∃ v token, mutexSnapshot b.cell id (resume w ω) = .mk t v ∧
      mutexTransition b.cell commit v = .mk token (afterReserve ω)) →
    {session : Entropy.Session // ∀ᵐ ω ∂Entropy.iid, session.before ω = afterReserve ω ∧
      ready session ((catalogue q).sampler x).logical ω}

private def MixedHeapEntropyWithin.align4096 {Q : Type} {catalogue : Q → SerialRequest o (· d)}
    {heap : NativeHeapView}
    (entropy : MixedHeapEntropyWithin catalogue heap 4096 Entropy.Session.OpensRounded4096At) :
    MixedHeapEntropyWithin catalogue heap 4096 where
  unused := entropy.unused
  resume := entropy.resume
  carry := entropy.carry
  source x q cs k i t b distinct hit w atWorld _ commit afterReserve reserved :=
    let native := entropy.source x q cs k i t b distinct hit w atWorld commit afterReserve reserved
    ⟨native.val.aligned4096, native.property.mono fun _ ⟨entry,reads⟩ => ⟨entry,reads.aligned⟩⟩

private noncomputable def mixedLiveHeapWithin {Q : Type} (catalogue : Q → SerialRequest o (· d))
    {heap : NativeHeapView} (steps : NativeHeapSteps heap) (io : NativeEntropyHeap mixedSlots heap) {cap : Nat}
    (entropy : MixedHeapEntropyWithin catalogue heap cap)
    (follows : ∀ (x : ValidInput s.domain) q,
      Entropy.FollowsWithin (((catalogue q).key ▸ (catalogue q).packed.value : o.input.kind.Meas Value).eval x.val)
        ((catalogue q).sampler x).logical cap)
    (want : Option (Void IO.RealWorld)) :
    MixedLive (Option (NativeRefName mixedSlots)) Q catalogue
      (fun cs ω u => ∀ w, want = some w → cs.atWorld w → u = entropy.resume w ω)
      (mixedHeapOwnership (NativeRefName.name mixedSlots) heap) := by
  intro x _ xs cs ready owned k i t b hit q
  have own := owned ⟨i,⟨t,some b⟩⟩ (List.mem_of_getElem? hit)
  have named := fun e mem => (owned e mem).2
  let w := cs.PreferredWorld ready.2.2 want
  let entry := cs.heapEntry steps (NativeRefName.name mixedSlots) named ready.2.1 hit w.val w.property.1
    (entropy.resume w.val) (fun i cell v => entropy.carry i cell v w.val)
  let entry' := entry.mapAnchor (fun ω u eq v hw hv => eq.trans (congrArg (fun z => entropy.resume z ω) (w.property.2 v hw hv)))
  cases i with
  | ordinary => cases own.1
  | fixed =>
    have ok : b.queryable = leftStart.bind x b.cell ∧ t.busy = false := by
      obtain ⟨bound,hb,binding,idle⟩ := own.1
      cases Option.some.inj hb
      exact ⟨binding,idle⟩
    obtain ⟨binding,idle⟩ := ok
    obtain ⟨epoch,busy,budget⟩ := t
    change busy = false at idle
    subst busy
    let experiment := cs.heapExperimentWithin io (fun e mem => (named e mem).2) hit entry'
      (fixedDPCharge budget (catalogue q).cost) (fun n => ⟨epoch+1,true,n⟩)
      (fun u => (reserveBudgetQuery b.cell fixedDPCharge (catalogue q).cost u).state)
      (fun n slot => commitBudgetSlot slot epoch n) (follows x q) ((catalogue q).normalized x) entropy.unused
      (fun n grant => b.mutex.reserve_path fixedDPCharge (catalogue q).cost _ rfl n grant)
      (fun _ _ => by simp [commitBudgetSlot]; rfl)
      (fun _ _ path => entropy.source x q cs k .fixed _ b ready.2.1 hit w.val w.property.1 _ _ path)
    have wrap := FramedCallExperiment.fixedWrap (o := o) (d := d) fixedDPCharge x (epoch,budget) (catalogue q) b _ binding experiment.val
    let built := LiveRegistry.RosterCallPlan.ofBudgetFrameWithin (child := mixedProtocol catalogue) (project := mixedProject catalogue)
      ((catalogue q).sampler x) experiment.val (catalogue q).packed ((catalogue q).normalized x) (follows x q)
      (fun n => ⟨epoch+1,false,n⟩) xs hit ready.1 wrap id (fun _ => rfl)
      (budgetProtocol_step_finalized (fun z req => ((catalogue req).sampler z).law) (fun z req => (catalogue req).normalized z)
        (fun r req => fixedDPCharge r (catalogue req).cost) [(1,0)] budget x q)
      (fun u => mixedOwned x _ .fixed ⟨u,some b⟩) own (fun _ _ => ⟨⟨b,rfl,binding,rfl⟩,own.2⟩)
    obtain ⟨owns',request,answer,before,raw,obs⟩ := built.property
    refine ⟨built.val,owns',request,answer,raw,obs,?_⟩
    rw [before]
    exact experiment.property.2
  | filter =>
    have ok : b.queryable = rightStart.bind x b.cell ∧ t.busy = false := by
      obtain ⟨bound,hb,binding,idle⟩ := own.1
      cases Option.some.inj hb
      exact ⟨binding,idle⟩
    obtain ⟨binding,idle⟩ := ok
    obtain ⟨epoch,busy,budget,ledger⟩ := t
    change busy = false at idle
    subst busy
    let charge := scalarDPFilterCharge (1/4)
    let experiment := cs.heapExperimentWithin io (fun e mem => (named e mem).2) hit entry'
      (charge budget (catalogue q).cost) (fun n => ⟨epoch+1,true,(n,(catalogue q).publicMap::ledger)⟩)
      (fun u => resultWorld (o.reserve (· d) charge b.cell (catalogue q).publicMap u))
      (fun n slot => commitBudgetSlot slot epoch (n,(catalogue q).publicMap::ledger))
      (follows x q) ((catalogue q).normalized x) entropy.unused
      (fun n grant => (catalogue q).filter_reserve_path charge (epoch,budget,ledger) b.mutex n grant)
      (fun _ _ => by simp [commitBudgetSlot]; rfl)
      (fun _ _ path => entropy.source x q cs k .filter _ b ready.2.1 hit w.val w.property.1 _ _ path)
    have wrap := FramedCallExperiment.filterWrap (o := o) (d := d) charge x (epoch,budget,ledger) (catalogue q) b _ binding experiment.val
    let built := LiveRegistry.RosterCallPlan.ofBudgetFrameWithin (child := mixedProtocol catalogue) (project := mixedProject catalogue)
      ((catalogue q).sampler x) experiment.val (catalogue q).packed ((catalogue q).normalized x) (follows x q)
      (fun n => serialSlot (epoch+1,n,(catalogue q).publicMap::ledger)) xs hit ready.1 wrap id (fun _ => rfl)
      (budgetProtocol_step_finalized (fun z req => ((catalogue req).sampler z).law) (fun z req => (catalogue req).normalized z)
        (fun r req => charge r (catalogue req).cost) (3,1) budget x q)
      (fun u => mixedOwned x _ .filter ⟨u,some b⟩) own (fun _ _ => ⟨⟨b,rfl,binding,rfl⟩,own.2⟩)
    obtain ⟨owns',request,answer,before,raw,obs⟩ := built.property
    refine ⟨built.val,owns',request,answer,raw,obs,?_⟩
    rw [before]
    exact experiment.property.2

-- Full checked-map regression: two occurrences of the same fixed leaf,
-- an ordinary release, and a filter. The two fixed occurrences own
-- distinct references, and each direct call uses the local primitive
-- frame and resumes from the previous native return.
private theorem repeatedRosterPrivacy_primitiveHeap {Q : Type}
    (catalogue : Q → SerialRequest o (· d)) (q : Q)
    (r : PackedMeasurement)
    (made : PackedMeasurement.compose ([.fixed,.ordinary,.fixed,.filter].map fun i => (mixedLeaf i).val) = .ok r)
    (space : r.inputSpace = s)
    (entropy : LiveRegistry.ReservationEntropy (Option (NativeRefName mixedSlots)) mixedSlots)
    (referenceSession : Entropy.Session)
    {heap : NativeHeapView} (steps : NativeHeapSteps heap) (io : NativeEntropyHeap mixedSlots heap)
    (resumeMutex : ∀ i (cell : Std.Mutex (mixedSlots i)) s w, heap.atMutex cell false s w →
      ∀ᵐ ω ∂Entropy.iid, heap.atMutex cell false s (entropy.resume w ω))
    (startup : ValidInput s.domain → LiveRegistry.HeapStartup mixedSlots)
    (input : ValidInput s.domain → Value)
    (decoded : ∀ z (eq : r.input = k), r.inputSpace.readMember (input z) =
      .ok (show Domain.Carrier r.input.D from eq.symm ▸ z.val))
    (distance : Nat) (g : PrivacyGuarantee) (mapped : (r.onSpace s space).map distance = .ok g)
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val distance)
    (later : List (Option (Option Value)) → Analyst (ConcurrentQuery MixedPosition Q) (ConcurrentAnswer (Option Value)))
    (n : Nat) :
    let name := NativeRefName.name mixedSlots
    let backend := LiveRegistry.PrimitiveBackend.ofHeap entropy name steps io resumeMutex
    let extract := fun _ _ (owned : StartupRoster.LiveRegistrySlots (mixedOwned _ (mixedHeapOwnership name heap)) _) e mem => (owned e mem).2
    let reference := mixedBackendReference catalogue backend referenceSession (mixedHeapOwnership name heap) extract
    let calls := mixedWorldCalls catalogue reference (backendLink backend)
      (mixedBackendFresh catalogue backend referenceSession (mixedHeapOwnership name heap) extract)
    let view z := (mixedRuntime catalogue reference).worldStartupView calls z [.fixed,.ordinary,.fixed,.filter]
      mixedVisible r (input z) (startup z).session (fun i b => mixedProject catalogue i (mixedFrameInit i b)) later n
    g.Holds (view x) (view y) := by
  let name := NativeRefName.name mixedSlots
  let backend := LiveRegistry.PrimitiveBackend.ofHeap entropy name steps io resumeMutex
  let extra := mixedHeapOwnership name heap
  let extract (z : ValidInput s.domain) (cs : LiveRegistry (Option (NativeRefName mixedSlots)) mixedSlots)
      (owned : StartupRoster.LiveRegistrySlots (mixedOwned z extra) cs) :=
    fun e mem => (owned e mem).2
  let reference := mixedBackendReference catalogue backend referenceSession extra extract
  have bound := PackedMeasurement.flatRoster_checkedPrivacy s mixedLeaf .fixed .ordinary [.fixed,.filter] r made space
    (mixedProtocol catalogue) (fun i _ d g x y => mixedLeafPrivacy catalogue i d g x y)
    (mixedProject catalogue) (mixedRuntime catalogue reference) (mixedRead q) mixedVisible
    (fun i b => mixedProject catalogue i (mixedFrameInit i b)) mixedFrameSampler
    (fun z i _ => mixedStartup_localLaw catalogue z q i) (fun z i _ => mixedStartup_normalized z i)
    input (fun z => (startup z).session) decoded (by
      intro z
      filter_upwards [(startup z).source] with ω ⟨opens,refOffset,lockOffset⟩
      let offset := (startup z).session.atOffset ω
      have allocFrame (i : MixedPosition) (initial : mixedSlots i)
          (cs : LiveRegistry (Option (NativeRefName mixedSlots)) mixedSlots) n w u cell
          (owned : StartupRoster.LiveRegistrySlots (mixedOwned z extra) cs) (prior : cs.atWorld w)
          (atN : offset n w) (call : Std.Mutex.new initial w = .mk cell u) : cs.atWorld u ∧ offset n u :=
        ⟨cs.heapAllocation_frame steps (fun e mem => (owned e mem).2.2) call prior,
         nativeMutexNew_frame initial (offset n) (fun h => refOffset i initial n _ _ _ h)
           (fun h => lockOffset n _ _ _ h) call atN⟩
      refine ⟨opens,fun i _ tail => ?_⟩
      refine mixedStartupStep catalogue z _ ω offset [.fixed,.ordinary,.fixed,.filter] tail opens.2.1 extra
        (fun cs => cs.heapAlloc steps .fixed leftStart.initial (mixedOwned z extra) (fun _ _ h => h.2))
        (fun cs => cs.heapAlloc steps .filter rightStart.initial (mixedOwned z extra) (fun _ _ h => h.2))
        (allocFrame .fixed leftStart.initial) (allocFrame .filter rightStart.initial)
        (fun cs owned req w bytes u call prior => cs.atWorld_ofHeapPreserved (fun e mem => (owned e mem).2.2)
          prior (fun j b t => io.readMutex j b.cell t _ req w bytes u call)) i ?_ ?_ ?_
      · intro cs cell
        exact ⟨fun _ eq => by cases Option.some.inj eq; rfl,
          fun _ eq => by cases Option.some.inj eq; rfl⟩
      · intro cs cell
        exact ⟨fun _ eq => by cases Option.some.inj eq; rfl,
          fun _ eq => by cases Option.some.inj eq; rfl⟩
      · constructor <;> intro b eq <;> cases eq)
    distance g mapped x y close later n
  exact bound.2 (backendLink backend)
    (mixedWorldCalls catalogue reference (backendLink backend) (mixedBackendFresh catalogue backend referenceSession extra extract))

-- All startup occurrences use a single finite-prefix session. As in the
-- generic theorem, direct calls are supplied by the serialized contract.
private theorem repeatedRosterPrivacy_startupWithin {Q : Type}
    (catalogue : Q → SerialRequest o (· d)) (q : Q)
    (r : PackedMeasurement)
    (made : PackedMeasurement.compose ([.fixed,.ordinary,.fixed,.filter].map fun i => (mixedLeaf i).val) = .ok r)
    (space : r.inputSpace = s) {heap : NativeHeapView}
    (steps : NativeHeapSteps heap) (io : NativeEntropyHeap mixedSlots heap) (cap : Nat)
    (ordinary : ∀ x : ValidInput s.domain, Entropy.FollowsWithin (p.value.eval x.val)
      ((laplace.eval x.val).map (Value.mk .int)).logical cap)
    (startup : ∀ z : ValidInput s.domain, LiveRegistry.HeapStartupWithin mixedSlots
      (Compact.Sampler.traverse (mixedFrameSampler z) [.fixed,.ordinary,.fixed,.filter]).logical cap)
    (input : ValidInput s.domain → Value)
    (decodedInput : ∀ z (eq : r.input = k), r.inputSpace.readMember (input z) =
      .ok (show Domain.Carrier r.input.D from eq.symm ▸ z.val))
    (run : FlatRosterRuntime (H := Option (NativeRefName mixedSlots)) (mixedProtocol catalogue) (mixedProject catalogue))
    (good : run.good = fun z => mixedOwned z (mixedHeapOwnership (NativeRefName.name mixedSlots) heap))
    (dVal : Value) (raw : r.input.distance.denote) (decoded : dVal.readDistance r.input = .ok raw)
    (g : PrivacyGuarantee) (mapped : ffiMeasureMap r dVal = .ok (.mk .guarantee g))
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val
      (cast (congrArg (fun s : PackedSpace => Metric.Distance s.kind.M) space) (cast r.input.distance_eq.symm raw)))
    (later : List (Option (Option Value)) → Analyst (ConcurrentQuery MixedPosition Q) (ConcurrentAnswer (Option Value)))
    (n : Nat) (link) (calls : run.WorldCalls link) :
    let slot i b := mixedProject catalogue i (mixedFrameInit i b)
    let view z := run.worldStartupView calls z [.fixed,.ordinary,.fixed,.filter] mixedVisible r (input z) (startup z).session slot later n
    g.Holds (view x) (view y) := by
  apply r.flatRoster_nativePrivacyWithin s mixedLeaf .fixed .ordinary [.fixed,.filter] made space
    (mixedProtocol catalogue) (fun i _ d g x y => mixedLeafPrivacy catalogue i d g x y)
    (mixedProject catalogue) run (mixedRead q) mixedVisible
    (fun i b => mixedProject catalogue i (mixedFrameInit i b)) mixedFrameSampler
    (fun z i _ => mixedStartup_localLaw catalogue z q i) (fun z i _ => mixedStartup_normalized z i)
    input (fun z => (startup z).session) decodedInput cap ?_ dVal raw decoded g mapped x y close later n link calls
  intro z
  filter_upwards [(startup z).source] with ω ⟨⟨opened,zero,reads⟩,refOffset,lockOffset⟩
  refine ⟨opened,zero,fun bs t ht i _ rest => ?_⟩
  rw [good]
  let session := (startup z).session
  have cert := fun j e (h : mixedOwned z (mixedHeapOwnership (NativeRefName.name mixedSlots) heap) j e) => h.2
  cases i with
  | fixed =>
    apply leftStart.startupHeapStepWithin (i := .fixed) z _ ω (session.atOffset ω) cap _
      (fun _ => rfl) rfl steps _ cert ?_ (refOffset .fixed leftStart.initial) lockOffset
    intro cell
    exact ⟨⟨_,rfl,rfl,rfl⟩,fun _ eq => by cases Option.some.inj eq; rfl,
      fun _ eq => by cases Option.some.inj eq; rfl⟩
  | ordinary =>
    apply StartupRoster.ordinaryStepWithin_heap (i := .ordinary) (ordinary z) _ ω (session.atOffset ω) (reads bs t ht)
      (fun a => mixedFrameInit .ordinary (mixedVisible a)) (fun _ => rfl) ?_ io _ (fun j e h => (cert j e h).2) ?_
    · intro c w a u v call
      obtain ⟨b,rfl⟩ := (packMeasurement_eval_refines k .int laplace z.val).2.map_return _ c w a u v call
      rfl
    · intro a
      exact ⟨rfl, by constructor <;> intro b eq <;> cases eq⟩
  | filter =>
    apply rightStart.startupHeapStepWithin (i := .filter) z _ ω (session.atOffset ω) cap _
      (fun _ => rfl) rfl steps _ cert ?_ (refOffset .filter rightStart.initial) lockOffset
    intro cell
    exact ⟨⟨_,rfl,rfl,rfl⟩,fun _ eq => by cases Option.some.inj eq; rfl,
      fun _ eq => by cases Option.some.inj eq; rfl⟩

private theorem laplaceReleaseWithin (x : ValidInput s.domain) : Entropy.FollowsWithin (p.value.eval x.val)
    ((laplace.eval x.val).map (Value.mk .int)).logical 4096 := by
  have bound : (laplace.eval x.val).RefillBound 4096 :=
    makeDiscreteLaplace_eval_refillBound s.domain s.metric 1 1 (by decide) (by decide) x.val
  exact (packMeasurement_eval_followsWithin k .int laplace x.val bound).choose_spec

private theorem queryFollowsWithin (x : ValidInput s.domain) :
    Entropy.FollowsWithin ((query.key ▸ query.packed.value : o.input.kind.Meas Value).eval x.val)
      (query.sampler x).logical 4096 := laplaceReleaseWithin x

-- Entire mixed roster: native startup and both direct-call modes use
-- only reads inside the finite physical prefix of a terminating trace.
private theorem repeatedRosterPrivacy_primitiveHeapWithin {Q : Type}
    (catalogue : Q → SerialRequest o (· d)) (q : Q)
    (r : PackedMeasurement)
    (made : PackedMeasurement.compose ([.fixed,.ordinary,.fixed,.filter].map fun i => (mixedLeaf i).val) = .ok r)
    (space : r.inputSpace = s) {heap : NativeHeapView}
    (steps : NativeHeapSteps heap) (io : NativeEntropyHeap mixedSlots heap) (cap : Nat)
    (entropy : MixedHeapEntropyWithin catalogue heap cap)
    (follows : ∀ (x : ValidInput s.domain) q,
      Entropy.FollowsWithin (((catalogue q).key ▸ (catalogue q).packed.value : o.input.kind.Meas Value).eval x.val)
        ((catalogue q).sampler x).logical cap)
    (startup : ∀ z : ValidInput s.domain, LiveRegistry.HeapStartupWithin mixedSlots
      (Compact.Sampler.traverse (mixedFrameSampler z) [.fixed,.ordinary,.fixed,.filter]).logical 4096)
    (input : ValidInput s.domain → Value)
    (decodedInput : ∀ z (eq : r.input = k), r.inputSpace.readMember (input z) =
      .ok (show Domain.Carrier r.input.D from eq.symm ▸ z.val))
    (dVal : Value) (raw : r.input.distance.denote) (decoded : dVal.readDistance r.input = .ok raw)
    (g : PrivacyGuarantee) (mapped : ffiMeasureMap r dVal = .ok (.mk .guarantee g))
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val
      (cast (congrArg (fun s : PackedSpace => Metric.Distance s.kind.M) space) (cast r.input.distance_eq.symm raw)))
    (later : List (Option (Option Value)) → Analyst (ConcurrentQuery MixedPosition Q) (ConcurrentAnswer (Option Value)))
    (n : Nat) :
    let plans := mixedLiveHeapWithin catalogue steps io entropy follows
    let reference := (plans none).mapAnchor (fun _ _ _ _ => True.intro)
    let run := mixedRuntimeOfLive catalogue reference
    let link : FlatRosterRuntime.WorldLink := fun w ω v => v = entropy.resume w ω
    let calls := mixedWorldCallsOfLive catalogue reference link
      (fun w => (plans (some w)).mapAnchor (fun _ _ _ h => h w rfl))
    let slot i b := mixedProject catalogue i (mixedFrameInit i b)
    let view z := run.worldStartupView calls z [.fixed,.ordinary,.fixed,.filter] mixedVisible r (input z) (startup z).session slot later n
    g.Holds (view x) (view y) := by
  dsimp only
  exact repeatedRosterPrivacy_startupWithin catalogue q r made space steps io 4096 laplaceReleaseWithin startup input decodedInput
    _ rfl dVal raw decoded g mapped x y close later n _ _

-- Instantiate the entire direct-call catalogue with the same native
-- Laplace constructor. No bounded execution claim remains a premise.
private theorem repeatedLaplaceRosterPrivacy_primitiveHeapWithin
    (r : PackedMeasurement)
    (made : PackedMeasurement.compose ([.fixed,.ordinary,.fixed,.filter].map fun i => (mixedLeaf i).val) = .ok r)
    (space : r.inputSpace = s) {heap : NativeHeapView}
    (steps : NativeHeapSteps heap) (io : NativeEntropyHeap mixedSlots heap)
    (entropy : MixedHeapEntropyWithin (fun _ : Unit => query) heap 4096 Entropy.Session.OpensRounded4096At)
    (startup : ∀ z : ValidInput s.domain, LiveRegistry.HeapStartupRounded4096 mixedSlots
      (Compact.Sampler.traverse (mixedFrameSampler z) [.fixed,.ordinary,.fixed,.filter]).logical)
    (input : ValidInput s.domain → Value)
    (decodedInput : ∀ z (eq : r.input = k), r.inputSpace.readMember (input z) =
      .ok (show Domain.Carrier r.input.D from eq.symm ▸ z.val))
    (dVal : Value) (raw : r.input.distance.denote) (decoded : dVal.readDistance r.input = .ok raw)
    (g : PrivacyGuarantee) (mapped : ffiMeasureMap r dVal = .ok (.mk .guarantee g))
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val
      (cast (congrArg (fun s : PackedSpace => Metric.Distance s.kind.M) space) (cast r.input.distance_eq.symm raw)))
    (later : List (Option (Option Value)) → Analyst (ConcurrentQuery MixedPosition Unit) (ConcurrentAnswer (Option Value)))
    (n : Nat) :
    let catalogue := fun _ : Unit => query
    let aligned := entropy.align4096
    let plans := mixedLiveHeapWithin catalogue steps io aligned (fun x _ => queryFollowsWithin x)
    let reference := (plans none).mapAnchor (fun _ _ _ _ => True.intro)
    let run := mixedRuntimeOfLive catalogue reference
    let link : FlatRosterRuntime.WorldLink := fun w ω v => v = aligned.resume w ω
    let calls := mixedWorldCallsOfLive catalogue reference link
      (fun w => (plans (some w)).mapAnchor (fun _ _ _ h => h w rfl))
    let slot i b := mixedProject catalogue i (mixedFrameInit i b)
    let view z := run.worldStartupView calls z [.fixed,.ordinary,.fixed,.filter] mixedVisible r (input z)
      (startup z).session.aligned4096 slot later n
    g.Holds (view x) (view y) :=
  repeatedRosterPrivacy_primitiveHeapWithin (fun _ : Unit => query) () r made space steps io 4096 entropy.align4096
    (fun x _ => queryFollowsWithin x) (fun z => .ofRounded4096 (startup z)) input decodedInput
    dVal raw decoded g mapped x y close later n

private def zeroTransform : k.PureTrans k :=
  .ofPure s.domain s.metric s.domain s.metric (fun _ => (0 : Int)) (fun _ => (0 : Nat))
    s.compatible s.compatible (by intros; trivial) (by
      intros
      apply (integralRadiusClose_nat 0 (integerAbsoluteClose (0 : Int) 0)).2
      unfold integerAbsoluteClose
      decide)

private def packedZero := packTransformation k k zeroTransform
private abbrev repeatedRoster : List MixedPosition := [.fixed,.ordinary,.fixed,.filter]
private abbrev repeatedList : PackedMeasurement :=
  (PackedMeasurement.compose (repeatedRoster.map fun j => (mixedLeaf j).val)).toOption.getD p

example : packedZero.map (.mk .nat 7) = .ok (.mk .nat 0) := rfl

-- This preprocessor changes the stability distance to zero, unlike the
-- identity regression. Both fixed occurrences remain part of the actual list.
example {H Q : Type} [DecidableEq H] (catalogue : Q → SerialRequest o (· d)) (q : Q)
    (backend : LiveRegistry.PrimitiveBackend H mixedSlots) (referenceSession : Entropy.Session)
    (startup : ValidInput s.domain → LiveRegistry.PrimitiveStartup H mixedSlots)
    (input : ValidInput s.domain → Value) (read : ∀ z, s.readMember (input z) = .ok z.val)
    (r : PackedMeasurement) (made : ffiThenMeasurement packedZero repeatedList = .ok r)
    (later : List (Option (Option Value)) → Analyst (ConcurrentQuery MixedPosition Q) (ConcurrentAnswer (Option Value)))
    (n : Nat) :
    let reference := mixedBackendReference catalogue backend referenceSession
    let run := mixedRuntime catalogue reference
    let calls := mixedWorldCalls catalogue reference (backendLink backend) (mixedBackendFresh catalogue backend referenceSession)
    let observe z v := run.worldStartupView calls z repeatedRoster mixedVisible r v (startup z).session
      (fun j b => mixedProject catalogue j (mixedFrameInit j b)) later n
    ∃ (f : ValidInput s.domain → ValidInput s.domain) (space : r.inputSpace = s),
      ∀ (dist : Value) (raw : r.input.distance.denote) (g : PrivacyGuarantee) (x y : ValidInput s.domain) (v w : Value),
        dist.readDistance r.input = .ok raw → ffiMeasureMap r dist = .ok (.mk .guarantee g) →
        MetricSpace.close s.domain s.metric x.val y.val
          (cast (congrArg (fun s : PackedSpace => Metric.Distance s.kind.M) space) (cast r.input.distance_eq.symm raw)) →
        s.readMember v = .ok x.val → s.readMember w = .ok y.val → g.Holds (observe (f x) v) (observe (f y) w) := by
  dsimp only
  let reference := mixedBackendReference catalogue backend referenceSession
  let calls := mixedWorldCalls catalogue reference (backendLink backend) (mixedBackendFresh catalogue backend referenceSession)
  have builtin : k.Builtin := ⟨by decide,by decide⟩
  refine Packed.thenMeasurement_worldRoster packedZero repeatedList r
    (packTransformation_certified k k zeroTransform builtin builtin) made builtin (mixedRuntime catalogue reference) calls
    repeatedRoster mixedVisible (fun j b => mixedProject catalogue j (mixedFrameInit j b)) input (fun z => (startup z).session)
    read later n ?_
  intro distance g x y mapped close
  exact (mixedNativePrivacy catalogue q .fixed .ordinary [.fixed,.filter] repeatedList rfl rfl
    backend referenceSession startup input (fun z eq => by cases (Subsingleton.elim eq rfl); exact read z)
    distance g mapped x y close later n).2

-- The verified identity can precede the actual mixed ABI pair.
-- The equality includes errors and the original return world, not
-- merely the distribution after dropping handles or conditioning on success.
example : ∃ q r, leftStart.packed.pair p = .ok q ∧ ffiThenMeasurement (ffiSpaceIdentity s) q = .ok r ∧
    (∀ z : Int, ffiMeasureInvoke r (.mk .int z) = ffiMeasureInvoke q (.mk .int z)) ∧
    (∀ d, ffiMeasureMap r d = ffiMeasureMap q d) :=
  ⟨_,_,rfl,rfl,fun _ => rfl,fun _ => rfl⟩

private abbrev mixedPair : PackedMeasurement := (leftStart.packed.pair p).toOption.getD p

-- Compose the checked mixed-pair theorem, not just its pathwise startup
-- equation, with the identity constructor's native observation proof.
example {H Q : Type} [DecidableEq H] (catalogue : Q → SerialRequest o (· d)) (q : Q)
    (backend : LiveRegistry.PrimitiveBackend H mixedSlots) (referenceSession : Entropy.Session)
    (startup : ValidInput s.domain → LiveRegistry.PrimitiveStartup H mixedSlots)
    (input : ValidInput s.domain → Value) (read : ∀ z, s.readMember (input z) = .ok z.val)
    (r : PackedMeasurement) (made : ffiThenMeasurement (ffiSpaceIdentity s) mixedPair = .ok r)
    (later : List (Option (Option Value)) → Analyst (ConcurrentQuery MixedPosition Q) (ConcurrentAnswer (Option Value)))
    (n : Nat) :
    let reference := mixedBackendReference catalogue backend referenceSession
    let run := mixedRuntime catalogue reference
    let calls := mixedWorldCalls catalogue reference (backendLink backend) (mixedBackendFresh catalogue backend referenceSession)
    let eval (z : ValidInput s.domain) j := ((mixedLeaf j).property ▸ (mixedLeaf j).val.value : k.Meas Value).eval z.val
    let observe z v := run.worldStartupViewFrom calls z [.fixed,.ordinary] mixedVisible
      (binaryStartupAtInvoke (ffiMeasureInvoke r v) (startup z).session (eval z .fixed) (eval z .ordinary)
        false .fixed .ordinary mixedVisible (mixedProject catalogue)
        (fun j b => mixedProject catalogue j (mixedFrameInit j b)) (run.good z)) later n
    ∃ (f : ValidInput s.domain → ValidInput s.domain) (space : r.inputSpace = s),
      ∀ (dist : Value) (raw : r.input.distance.denote) (g : PrivacyGuarantee) (x y : ValidInput s.domain) (v w : Value),
        dist.readDistance r.input = .ok raw → ffiMeasureMap r dist = .ok (.mk .guarantee g) →
        MetricSpace.close s.domain s.metric x.val y.val
          (cast (congrArg (fun s : PackedSpace => Metric.Distance s.kind.M) space) (cast r.input.distance_eq.symm raw)) →
        s.readMember v = .ok x.val → s.readMember w = .ok y.val → g.Holds (observe (f x) v) (observe (f y) w) := by
  dsimp only
  let reference := mixedBackendReference catalogue backend referenceSession
  let calls := mixedWorldCalls catalogue reference (backendLink backend) (mixedBackendFresh catalogue backend referenceSession)
  have builtin : k.Builtin := ⟨by decide,by decide⟩
  refine Packed.thenMeasurement_worldBinaryRoster (ffiSpaceIdentity s) mixedPair r
    (ffiSpaceIdentity_certified s builtin) made builtin (mixedRuntime catalogue reference) calls
    .fixed .ordinary false (fun z j => ((mixedLeaf j).property ▸ (mixedLeaf j).val.value : k.Meas Value).eval z.val)
    mixedVisible (fun j b => mixedProject catalogue j (mixedFrameInit j b)) input (fun z => (startup z).session)
    read later n ?_
  intro distance g x y mapped close
  exact (mixedPairNativePrivacy catalogue q mixedPair rfl rfl backend referenceSession startup input
    (fun z eq => by cases (Subsingleton.elim eq rfl); exact read z) distance g mapped x y close later n).2

-- The same runtime and startup adapters work for the ordinary occurrence
-- alone, but the singleton retains the Laplace leaf's original map.
private theorem mixedSingletonNativePrivacy {H Q : Type} [DecidableEq H]
    (catalogue : Q → SerialRequest o (· d)) (q : Q) (j : MixedPosition)
    (r : PackedMeasurement) (made : PackedMeasurement.compose [(mixedLeaf j).val] = .ok r) (space : r.inputSpace = s)
    (backend : LiveRegistry.PrimitiveBackend H mixedSlots)
    (startup : ValidInput s.domain → LiveRegistry.PrimitiveStartup H mixedSlots)
    (input : ValidInput s.domain → Value)
    (decodedInput : ∀ z (eq : r.input = k), r.inputSpace.readMember (input z) =
      .ok (show Domain.Carrier r.input.D from eq.symm ▸ z.val))
    (dist : Value) (raw : r.input.distance.denote) (decoded : dist.readDistance r.input = .ok raw)
    (g : PrivacyGuarantee) (mapped : ffiMeasureMap r dist = .ok (.mk .guarantee g))
    (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val
      (cast (congrArg (fun s : PackedSpace => Metric.Distance s.kind.M) space) (cast r.input.distance_eq.symm raw)))
    (later : List (Option (Option Value)) → Analyst (ConcurrentQuery MixedPosition Q) (ConcurrentAnswer (Option Value)))
    (n : Nat) :
    let session z := (startup z).session
    let reference := mixedBackendReference catalogue backend (session x)
    let run := mixedRuntime catalogue reference
    let slot k b := mixedProject catalogue k (mixedFrameInit k b)
    let view z := run.startupView z [j] mixedVisible
      (FlatRosterRuntime.StartupWitness (project := mixedProject catalogue) r (input z) (session z) mixedVisible [j]
        slot (run.good z)) later n
    let calls := mixedWorldCalls catalogue reference (backendLink backend) (mixedBackendFresh catalogue backend (session x))
    let worldView z := run.worldStartupView calls z [j] mixedVisible r (input z) (session z) slot later n
    g.Holds (view x) (view y) ∧ g.Holds (worldView x) (worldView y) := by
  let session z := (startup z).session
  let reference := mixedBackendReference catalogue backend (session x)
  have bound := PackedMeasurement.singletonList_nativeStartupPrivacy s mixedLeaf j r made space
    (mixedProtocol catalogue) (mixedProject catalogue) (mixedRuntime catalogue reference) (mixedRead q) mixedVisible
    (fun k b => mixedProject catalogue k (mixedFrameInit k b)) mixedFrameSampler
    (fun z => mixedStartup_localLaw catalogue z q j) (fun z => mixedStartup_normalized z j)
    input session decodedInput (by
      intro z
      filter_upwards [(startup z).source] with ω ⟨opens,readFrame,allocFrame⟩
      refine ⟨opens,fun tail => ?_⟩
      exact mixedStartupStep catalogue z _ ω _ [j] tail opens.2.1 (fun _ _ => True)
        (fun cs => ((startup z).alloc .fixed leftStart.initial cs).restrict (fun _ h => h.1))
        (fun cs => ((startup z).alloc .filter rightStart.initial cs).restrict (fun _ h => h.1))
        (fun cs n w u cell _ => allocFrame .fixed leftStart.initial cs n w u cell)
        (fun cs n w u cell _ => allocFrame .filter rightStart.initial cs n w u cell) (fun cs _ => readFrame cs) j)
    dist raw decoded g mapped x y (fun d' map near => (mixedLeafPrivacy catalogue j d' g x y map near).views)
    close later n
  exact ⟨bound.1,bound.2 (backendLink backend)
    (mixedWorldCalls catalogue reference (backendLink backend) (mixedBackendFresh catalogue backend (session x)))⟩

private def mixedFollowup : Analyst (ConcurrentQuery MixedPosition Unit) (ConcurrentAnswer (Option Value))
  | [] => some (.inr (1,()))
  | [(_,some (.inr (some (.mk .int z))))] => some (.inr (if z < 0 then 0 else 2,()))
  | _ => none

/-- A live answer selects the next live slot: a denial repeats the fixed
    call; a release routes to the filter. There is no ordinary replay
    between the two native calls. -/
private def mixedLiveFollowup : Analyst (ConcurrentQuery MixedPosition Unit) (ConcurrentAnswer (Option Value))
  | [] => some (.inr (0,()))
  | [(_,some (.inr (some _)))] => some (.inr (2,()))
  | [_] => some (.inr (0,()))
  | _ => none

example {H : Type} (request : SerialRequest o (· d))
    (backend : LiveRegistry.PrimitiveBackend H mixedSlots)
    (x : ValidInput s.domain) (r : PackedMeasurement) (v : Value) (session : Entropy.Session)
    (obs : Entropy.DiscreteObservation (fun ω (z : List (Option (Option Value)) ×
        List ((i : MixedPosition) × (mixedProtocol (fun _ : Unit => request) i).State)) =>
      ∃ xs cs, FlatRosterRuntime.StartupWitness (H := H) (project := mixedProject (fun _ : Unit => request))
        r v session mixedVisible [.fixed,.ordinary,.filter]
        (fun k b => mixedProject (fun _ : Unit => request) k (mixedFrameInit k b)) (mixedOwned x (fun _ _ => True)) ω xs cs ∧
        xs.map mixedVisible = z.1 ∧ cs.project (mixedProject (fun _ : Unit => request)) = z.2)) :
    let catalogue : Unit → SerialRequest o (· d) := fun _ => request
    let reference := mixedBackendReference catalogue backend session
    let run := mixedRuntime catalogue reference
    let ids := [MixedPosition.fixed,.ordinary,.filter]
    let slot k b := mixedProject catalogue k (mixedFrameInit k b)
    let calls := mixedWorldCalls catalogue reference (backendLink backend) (mixedBackendFresh catalogue backend session)
    run.worldStartupView calls x ids mixedVisible r v session slot
        (fun _ => mixedLiveFollowup) 2 =
      run.startupView x ids mixedVisible
        (FlatRosterRuntime.StartupWitness (project := mixedProject catalogue) r v session mixedVisible ids slot (run.good x))
        (fun _ => mixedLiveFollowup) 2 :=
  (mixedRuntime (fun _ => request) (mixedBackendReference (fun _ => request) backend session)).worldStartupView_eq
    _ x _ mixedVisible r v session _ _ 2 obs

-- The same native startup witness supplies the world at which the
-- answer-selected continuation starts. The primitive entropy anchor
-- remains explicit, separately from the two constructor call laws.
example {H : Type} (request : SerialRequest o (· d))
    (experiments : MixedCallExperiments H Unit (fun _ => request))
    (x : ValidInput s.domain) (r : PackedMeasurement) (v : Value) (session : Entropy.Session)
    (link : FlatRosterRuntime.WorldLink) (anchors : (mixedRuntime (fun _ => request) experiments).Anchors link)
    (out : List (Option (Option Value)) × History (ConcurrentQuery MixedPosition Unit) (ConcurrentAnswer (Option Value))) :
    let catalogue : Unit → SerialRequest o (· d) := fun _ => request
    let run := mixedRuntime catalogue experiments
    let ids := [MixedPosition.fixed,.ordinary,.filter]
    run.startupView x ids mixedVisible
      (FlatRosterRuntime.StartupWitness (project := mixedProject catalogue) r v session mixedVisible ids
        (fun k b => mixedProject catalogue k (mixedFrameInit k b)) (run.good x)) (fun _ => mixedFollowup) 2 out ≠ 0 →
    ∃ (ω : Entropy.Stream) (xs : List Value) (cs : LiveRegistry H mixedSlots) (w : Void IO.RealWorld)
      (ds : LiveRegistry H mixedSlots) (u : Void IO.RealWorld),
      ffiMeasureInvoke r v (session.before ω) = .ok (.list xs.toArray) w ∧
      cs.atWorld w ∧ xs.map mixedVisible = out.1 ∧
      FlatRosterRuntime.NativeTrace (mixedProtocol catalogue) (mixedProject catalogue) x link xs mixedFollowup
        2 cs w [] ds u out.2 ∧ ds.atWorld u := by
  intro catalogue run ids support
  obtain ⟨ω,xs,cs,w,ds,u,invoke,_,world,startup,trace,ret⟩ := run.startupView_nativeTrace x ids mixedVisible _
    r v session (fun _ => mixedFollowup) link anchors 2 out support
  exact ⟨ω,xs,cs,w,ds,u,invoke,world,startup,trace,ret⟩

-- The actual heterogeneous invocation has the traversal's startup law,
-- not just an execution equation conditional on an already chosen draw.
example (r : PackedMeasurement) (made : PackedMeasurement.compose [leftStart.packed,p,rightStart.packed] = .ok r)
    (x : ValidInput s.domain) (v : Value) (session : Entropy.Session)
    (frame : Entropy.Stream → List Value → Void IO.RealWorld → Prop)
    (decoded : ∀ eq : r.input = k,
      r.inputSpace.readMember v = .ok (show Domain.Carrier r.input.D from eq.symm ▸ x.val))
    (framed : ∀ᵐ ω ∂Entropy.iid,
      Entropy.Opens ω (session.before ω) (session.handle ω) (session.after ω) (session.atOffset ω) ∧
      frame ω [] (session.after ω) ∧
      StartupAllocationFrame leftStart.initial (leftStart.bind x) (session.atOffset ω) (frame ω) ∧
      StartupAllocationFrame rightStart.initial (rightStart.bind x) (session.atOffset ω) (frame ω) ∧
      ∀ past c w a d u, frame ω past w → p.value.eval x.val (session.handle ω) c w = .ok (a,d) u →
        frame ω (a::past) u) :
    (∀ᵐ ω ∂Entropy.iid, ∃ xs : List Value, ∃ u,
      ffiMeasureInvoke r v (session.before ω) = .ok (.list xs.toArray) u ∧ frame ω xs.reverse u) ∧
    ∀ bs, Entropy.iid {ω | r.ListStartupObservation v session rosterVisible ω bs} =
      (Compact.Sampler.traverse (mixedStartup x) [.fixed,.ordinary,.filter]).law bs := by
  refine PackedMeasurement.listStartup_law k MixedPosition.fixed [.ordinary,.filter] mixedLeaf r
    made x.val v rosterVisible (mixedStartup x) ?_ session frame decoded ?_
  · intro i _
    cases i
    · exact Compact.Sampler.pure_normalized _
    · exact Compact.Sampler.map_normalized _ _ (Compact.Sampler.map_normalized _ _ (laplace.normalized x.val x.property))
    · exact Compact.Sampler.pure_normalized _
  · filter_upwards [framed] with ω h
    refine ⟨h.1,h.2.1,?_⟩
    intro i _
    cases i
    · exact leftStart.startupStep x _ _ _ _ h.2.2.1
    · obtain ⟨_,refines⟩ := packMeasurement_eval_refines k .int laplace x.val
      exact refines.startupStep rosterVisible _ _ _ _ h.1.2.1 h.2.2.2.2
    · exact rightStart.startupStep x _ _ _ _ h.2.2.2.1

-- The binary proof does not infer leaf identities from the encoded
-- pair. It uses the very same ordered execution for either output layout.
example (r : PackedMeasurement) (list : Bool)
    (made : (if list then PackedMeasurement.compose [p,leftStart.packed] else p.pair leftStart.packed) = .ok r)
    (x : ValidInput s.domain) (v : Value) (session : Entropy.Session)
    (frame : Entropy.Stream → List Value → Void IO.RealWorld → Prop)
    (decoded : ∀ eq : r.input = k,
      r.inputSpace.readMember v = .ok (show Domain.Carrier r.input.D from eq.symm ▸ x.val))
    (source : ∀ᵐ ω ∂Entropy.iid,
      Entropy.Opens ω (session.before ω) (session.handle ω) (session.after ω) (session.atOffset ω) ∧
      frame ω [] (session.after ω) ∧
      StartupAllocationFrame leftStart.initial (leftStart.bind x) (session.atOffset ω) (frame ω) ∧
      ∀ past c w a d u, frame ω past w → p.value.eval x.val (session.handle ω) c w = .ok (a,d) u →
        frame ω (a::past) u) :
    ∀ bs, Entropy.iid {ω | ∃ xs u, r.BinaryStartupReturned v session (p.value.eval x.val)
      ((leftStart.key ▸ leftStart.packed.value : o.input.kind.Meas Value).eval x.val) list ω xs u ∧
      xs.map rosterVisible = bs} =
      (Compact.Sampler.traverse (fun b => mixedStartup x (if b then .fixed else .ordinary)) [false,true]).law bs := by
  apply (PackedMeasurement.binaryStartup_law k p leftStart.packed r rfl leftStart.key list made x.val v
    rosterVisible (fun b => mixedStartup x (if b then .fixed else .ordinary)) ?_ session frame decoded ?_).2
  · intro b
    cases b
    · exact Compact.Sampler.map_normalized _ _ (Compact.Sampler.map_normalized _ _ (laplace.normalized x.val x.property))
    · exact Compact.Sampler.pure_normalized _
  · filter_upwards [source] with ω h
    obtain ⟨_,refines⟩ := packMeasurement_eval_refines k .int laplace x.val
    exact ⟨h.1,h.2.1,refines.startupStep rosterVisible _ _ _ _ h.1.2.1 h.2.2.2,
      leftStart.startupStep x _ _ _ _ h.2.2.1⟩

-- Updating the first allocation of a repeated constructor does not
-- shift either the ordinary output or the second live position.
example (a : Int) (left right : LiveBinding Unit Nat) (next : Nat) :
    LiveRegistry.AlignedRoster (Slot := fun _ : Bool => Nat)
      ([⟨true,⟨0,some left⟩⟩,⟨false,⟨0,none⟩⟩,⟨true,⟨0,some right⟩⟩].set 0 ⟨true,⟨next,some left⟩⟩)
      [.queryable left.queryable,.mk .int a,.queryable right.queryable] := by
  let Slot : Bool → Type := fun _ => Nat
  have l := LiveRegistry.AlignedRoster.singleton (Slot := Slot) true 0 (some left) (.queryable left.queryable) rfl
  have mid := LiveRegistry.AlignedRoster.singleton (Slot := Slot) (H := Unit) false 0 none (.mk .int a) rfl
  have r := LiveRegistry.AlignedRoster.singleton (Slot := Slot) true 0 (some right) (.queryable right.queryable) rfl
  exact (l.append (mid.append r)).setSlot (k := 0) rfl next

-- The capped filter reached at position two uses its actual ABI call,
-- with the fixed child and ordinary output still in the same frame.
example (x : ValidInput s.domain) (left : LiveBinding Unit (mixedSlots .fixed)) (a : Int)
    (right : LiveBinding Unit (mixedSlots .filter)) (req : SerialRequest o (· d))
    (bound : right.queryable = rightStart.bind x right.cell)
    (cs : LiveRegistry Unit mixedSlots)
    (entries : cs = [⟨.fixed,⟨leftStart.initial,some left⟩⟩,⟨.ordinary,⟨.mk .int a,none⟩⟩,
      ⟨.filter,⟨rightStart.initial,some right⟩⟩])
    (e : FramedCallExperiment right.mutex (fun w => (cs.forget 2).atWorld w ∧ True)
      rightStart.initial (scalarDPFilterCharge (1/4) (3,1) req.cost)
      (fun n => ⟨1,true,(n,[req.publicMap])⟩)
      (fun w => resultWorld (o.reserve (· d) (scalarDPFilterCharge (1/4)) right.cell req.publicMap w))
      ((req.key ▸ req.packed.value : o.input.kind.Meas Value).eval x.val)) :
    let xs := [.queryable left.queryable,.mk .int a,.queryable right.queryable]
    ∃ native : EIO UInt64 Value, rosterCall xs 2 req.packed = some native ∧
      (fun ((t,v) : mixedSlots .filter × Option Value) => Entropy.iid {ω | ∃ u,
        LiveRegistry.atWorld (cs.set 2 ⟨.filter,⟨t,some right⟩⟩) u ∧ native (e.before ω) = nativeSubmissionResponse v u}) =
      match scalarDPFilterCharge (1/4) (3,1) req.cost with
      | none => Law.dirac (rightStart.initial,none)
      | some next => Law.push (req.sampler x).law (fun v => (⟨1,false,(next,[req.publicMap])⟩,some v)) := by
  dsimp only
  have aligned : cs.AlignedRoster [.queryable left.queryable,.mk .int a,.queryable right.queryable] := by
    rw [entries]
    exact (LiveRegistry.AlignedRoster.singleton (Slot := mixedSlots) .fixed _ (some left) _ rfl).append
      ((LiveRegistry.AlignedRoster.singleton (Slot := mixedSlots) .ordinary (.mk .int a) none _ rfl).append
        (LiveRegistry.AlignedRoster.singleton (Slot := mixedSlots) .filter _ (some right) _ rfl))
  have entry : cs[2]? = some ⟨.filter,⟨rightStart.initial,some right⟩⟩ := by rw [entries]; rfl
  obtain ⟨native,route,law⟩ := cs.rosterCall_framedLaw _ 2 .filter _ right entry aligned req.packed e.before
    (fun _ => True) e.read e.write
  refine ⟨native,route,?_⟩
  simp only [true_and] at law
  have kernel := FramedCallExperiment.filterLaw (o := o) (d := d) (scalarDPFilterCharge (1/4))
    (show ValidInput o.input.domain from x) (0,(3,1),[]) req
    (show LiveBinding Unit (BudgetSlot ((Rat × Rat) × List o.ChildMap)) from right)
    (fun w => (cs.forget 2).atWorld w ∧ True) (by exact bound) e
  refine law.trans (kernel.trans ?_)
  cases scalarDPFilterCharge (1/4) (3,1) req.cost <;> rfl

-- The ordinary answer is already in the native three-position result,
-- before any continuation. The filter allocation sees the world and cursor
-- left by that draw, not a restarted session.
example (r : PackedMeasurement)
    (made : PackedMeasurement.compose [leftStart.packed,p,rightStart.packed] = .ok r) :
    ∃ key : r.input = k,
      ∀ (x : ValidInput s.domain) v h w z z₁ z₂ u c (a : Int) lcell rcell,
        r.inputSpace.readMember v = .ok (show Domain.Carrier r.input.D from key.symm ▸ x.val) →
        Entropy.openSource w = .ok h z →
        Std.Mutex.new leftStart.initial z = .mk lcell z₁ →
        p.value.eval x.val h (Compact.cursor []) z₁ = .ok (.mk .int a,c) z₂ →
        Std.Mutex.new rightStart.initial z₂ = .mk rcell u →
        let left := leftStart.bind x lcell
        let right := rightStart.bind x rcell
        let results : List Value := [.queryable left,.mk .int a,.queryable right]
        ffiMeasureInvoke r v w = .ok (.list results.toArray) u ∧
        rosterInitial results = [(1,.mk .int a)] ∧
        ∀ request, rosterCall results (if a < 0 then 0 else 2) request =
          some (EIO.adapt Error.code ((if a < 0 then left else right).submit request)) := by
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
  refine ⟨(invoke x.val v h w z u _ decoded opened).mpr
    ⟨_,c,.cons left (.cons draw (.cons right .nil)),rfl⟩,rfl,?_⟩
  intro request
  split <;> exact rosterCall_at (by simp) rfl request

-- A checked suffix may select an intersection rather than its emitted
-- native curve. The one common-good witness at zero slack is recovered
-- from full directional transcript privacy, not supplied by the caller.
example (proto : Protocol X Q A) (x y : X)
    (privateView : ∀ analyst n,
      mixedCap.withPureZCDP.forward.Holds (proto.view x analyst n) (proto.view y analyst n)) :
    ∃ c, mixedCap.withPureZCDP.forward.exactRenyi = some c ∧
      proto.StrongMixture x y 0 (RenyiCoreHolds c) := by
  let g := mixedCap.withPureZCDP.forward
  have present : g.exactRenyi.isSome = true := by decide +kernel
  cases chosen : g.exactRenyi with
  | none => simp [chosen] at present
  | some c =>
    refine ⟨c,rfl,?_⟩
    have selected : g.compositionRenyi = some ⟨c,0,none⟩ := by
      simp [DirectionalGuarantee.compositionRenyi,chosen]
    exact proto.strongCompositionRenyi x y g _ selected (by change (0 : Rat) < 1; decide) privateView
      (fun r hr pos _ => (by
        have zero : g.renyi.map RenyiRepresentation.delta = some 0 := by decide +kernel
        simp [hr] at zero
        exact (ne_of_gt pos zero).elim))
      (fun r hr pos _ => (by
        have zero : g.zcdp.map ZCDPRepresentation.delta = some 0 := by decide +kernel
        simp [hr] at zero
        exact (ne_of_gt pos zero).elim))

-- The product of zCDP-only operands has no native Rényi field. Selecting
-- its fallback must reuse the good zCDP protocol at the aggregate slack.
example (proto : Protocol X Q A) (x y : X)
    (good : proto.StrongMixture x y (7/16) (ZCDP.Holds 3)) :
    let a : PrivacyGuarantee := .symmetric {zcdp := some ⟨1,1/4⟩}
    let b : PrivacyGuarantee := .symmetric {zcdp := some ⟨2,1/4⟩}
    let g := (a.product b).forward
    g.renyi = none ∧ g.compositionRenyi = some ⟨linearRenyi 0 3,7/16,none⟩ ∧
      proto.StrongMixture x y (7/16) (RenyiCoreHolds (linearRenyi 0 3)) := by
  dsimp only
  let a : PrivacyGuarantee := .symmetric {zcdp := some ⟨1,1/4⟩}
  let b : PrivacyGuarantee := .symmetric {zcdp := some ⟨2,1/4⟩}
  let g : DirectionalGuarantee := {zcdp := some ⟨3,7/16⟩}
  have eq : (a.product b).forward = g := by
    change ({zcdp := some ⟨1+2,productSlack (1/4) (1/4)⟩} : DirectionalGuarantee) = _
    rw [show (1+2 : Rat) = 3 by decide +kernel,
      show productSlack (1/4) (1/4) = 7/16 by decide +kernel]
  change (a.product b).forward.renyi = none ∧ (a.product b).forward.compositionRenyi = _ ∧ _
  rw [eq]
  have nonzero : (7/16 : Rat) ≠ 0 := by decide +kernel
  have selected : g.compositionRenyi = some ⟨linearRenyi 0 3,7/16,none⟩ := by
    simp [g,DirectionalGuarantee.compositionRenyi,DirectionalGuarantee.exactRenyi,
      DirectionalGuarantee.pureBound,DirectionalGuarantee.zCDPBound,intersectOptionalRenyi,nonzero]
  refine ⟨rfl,selected,proto.strongCompositionRenyi x y g _ selected (by decide +kernel) ?_ ?_ ?_⟩
  · intro analyst n
    have h := Protocol.StrongMixture.view _ _ _ _ _ good analyst n
    simpa [g,DirectionalGuarantee.Holds,OptionalHolds,ZCDPRepresentation.Holds] using h
  · intro r absent
    simp [g] at absent
  · intro r hr _ _
    have eq : (⟨3,7/16⟩ : ZCDPRepresentation) = r := Option.some.inj hr
    exact eq ▸ good

private def testedRho (i : Fin 3) : Rat := ([2,1,4] : List Rat)[i.val]'(by
  simpa only [List.length_cons,List.length_nil] using i.isLt)

-- Unequal three-position positive-slack filters use the full actual
-- native map and the same route proof at every logical position.
example (run : FilterRosterRuntime (Fin 3) o d (zCDPFilterCharge (1/4)))
    (launch : ZCDPFilterRosterLaunch testedRho run) (r : PackedMeasurement)
    (made : PackedMeasurement.compose ((List.finRange 3).map
      fun i => zCDPRosterLeaf o d (testedRho i) (1/4)) = .ok r) :
    r.ViewRefines s (filterRosterProtocol (I := Fin 3) (d := d) (zCDPFilterCharge (1/4))
      (fun i => (testedRho i,1))) ((run.protocol (fun i => (testedRho i,1))).view) :=
  (run.packed_zCDPRoster (1/4) (by decide +kernel) testedRho (fun i => by
    have bound := i.isLt
    have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases hi with h | h | h <;> simp [testedRho,h]) launch
    ⟨by decide,by decide⟩ r made).1

-- Unlike a collection of per-view mixtures, the positive-slack suffix
-- supplies one reusable good protocol. Its weight is the native product.
example (run : FilterRosterRuntime (Fin 3) o d (zCDPFilterCharge (1/4)))
    (x y : ValidInput o.input.domain)
    (close : MetricSpace.close o.input.domain o.input.metric x.val y.val d) :
    (run.protocol (fun i => (testedRho i,1))).StrongMixture x y (37/64) (ZCDP.Holds 7) := by
  have h := (run.strongZCDP (1/4) (by decide +kernel) testedRho (fun i => by
      have bound := i.isLt
      have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases hi with h | h | h <;> simp [testedRho,h]) x y close).1
  rw [show 1-(∏ _ : Fin 3, (1-(1/4 : Rat))) = 37/64 by decide +kernel,
    show (∑ i, testedRho i) = 7 by decide +kernel] at h
  exact h

private def rosterRenyiLeaf (i : Fin 3) : RenyiRepresentation :=
  ⟨linearRenyi 0 (i.val + 1 : Nat),1/4,none⟩

private def rosterRenyiMap (i : Fin 3) : PrivacyGuarantee :=
  .symmetric {renyi := some (rosterRenyiLeaf i)}

private def fallbackRho (i : Fin 3) : Rat := if i = 1 then 1 else 2

private def fallbackMap (i : Fin 3) : PrivacyGuarantee :=
  if i = 0 then rosterRenyiMap i else .symmetric {zcdp := some ⟨fallbackRho i,1/4⟩}

-- The outer native fold emits Rényi again after a zCDP-only suffix.
-- The checked curve rounds the *sum* rho of the suffix just once, and
-- the common-good witness is for the complete interleaved roster.
example (child : Fin 3 → Protocol X Q A) (x y : X) (rev : Bool)
    (head : (child 0).StrongMixture x y (1/4) (RenyiCoreHolds (rosterRenyiLeaf 0).curve))
    (tail : ∀ k, k ≠ 0 → (child k).StrongMixture x y (1/4) (ZCDP.Holds (fallbackRho k))) :
    let out := compositionGuarantee fallbackMap [0,1,2]
    let cfg := concurrentProtocol child fixedRosterCharge [0,1,2]
    let b : RenyiRepresentation := ⟨productRenyi (rosterRenyiLeaf 0).curve (linearRenyi 0 3),37/64,none⟩
    (if rev then out.reverse else out.forward).renyi = some b ∧
      cfg.StrongMixture x y b.delta (RenyiCoreHolds b.curve) := by
  have result := concurrent_composition_renyi_zCDP_suffix child x y 0 1 [2] (by decide)
    fallbackMap rev (rosterRenyiLeaf 0) fallbackRho (fun _ => 1/4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ => ⟨head,tail⟩)
  · dsimp only at result ⊢
    rw [show ((([1,2] : List (Fin 3)).map fallbackRho).sum) = 3 by decide +kernel,
      show productSlack (rosterRenyiLeaf 0).delta (rosterSlack (fun _ : Fin 3 => 1/4) [1,2]) = 37/64
        by decide +kernel] at result
    exact ⟨result.1,result.2.2 (by decide +kernel)⟩
  · let e := if rev then (fallbackMap 0).withPureZCDP.reverse else (fallbackMap 0).withPureZCDP.forward
    have absent : e.exactRenyi = none := Option.isNone_iff_eq_none.mp (by cases rev <;> decide +kernel)
    change e.compositionRenyi = _
    rw [DirectionalGuarantee.compositionRenyi,absent]
    cases rev <;> rfl
  · cases rev <;> decide +kernel
  · cases rev <;> constructor <;> exact Option.isNone_iff_eq_none.mp (by decide +kernel)
  · intro i hi
    have h : i = 1 ∨ i = 2 := by simpa using hi
    rcases h with rfl | rfl <;> cases rev <;> rfl
  · intro i
    unfold fallbackRho
    split <;> decide +kernel
  · intro i
    decide +kernel
  · decide +kernel

private def longFallbackMap (k : Fin 4) : PrivacyGuarantee :=
  if k ∈ ([0,1] : List (Fin 4)) then rosterRenyiMap 0 else .symmetric {zcdp := some ⟨2,1/4⟩}

-- Two independently addressable occurrences reuse the same native Rényi
-- constructor before the fallback suffix. No new privacy witness is
-- assumed for either of the intermediate products.
example (child : Fin 4 → Protocol X Q A) (x y : X)
    (head : ∀ k ∈ ([0,1] : List (Fin 4)), (child k).StrongMixture x y (1/4) (RenyiCoreHolds (rosterRenyiLeaf 0).curve))
    (tail : ∀ k ∉ ([0,1] : List (Fin 4)), (child k).StrongMixture x y (1/4) (ZCDP.Holds 2)) :
    let f := (rosterRenyiLeaf 0).curve
    let b : RenyiRepresentation := ⟨productRenyi f (productRenyi f (linearRenyi 0 4)),175/256,none⟩
    (compositionGuarantee longFallbackMap [0,1,2,3]).forward.renyi = some b ∧
      (concurrentProtocol child fixedRosterCharge [0,1,2,3]).StrongMixture x y b.delta (RenyiCoreHolds b.curve) := by
  have result := concurrent_composition_prefixRenyi_zCDP child x y 0 [1] 2 [3]
    ?_ longFallbackMap false (fun _ => rosterRenyiLeaf 0) (fun _ => 2) (fun _ => 1/4)
    ?_ ?_ ?_ ?_ (fun _ => by decide +kernel) (by decide +kernel) head tail
  · dsimp only at result ⊢
    rw [show ((([2,3] : List (Fin 4)).map (fun _ => (2 : Rat))).sum) = 4 by decide +kernel,
      show ([0,1] : List (Fin 4)).foldr (fun _ d => productSlack (rosterRenyiLeaf 0).delta d)
        (rosterSlack (fun _ : Fin 4 => 1/4) [2,3]) = 175/256 by decide +kernel] at result
    exact result
  · intro k hk
    have h : k = 2 ∨ k = 3 := by simpa using hk
    rcases h with rfl | rfl <;> decide +kernel
  · let f := renyiOperand (compositionGuarantee longFallbackMap [2,3]) false
    change f.compositionRenyi = _
    have no : f.exactRenyi = none := Option.isNone_iff_eq_none.mp (by decide +kernel)
    rw [DirectionalGuarantee.compositionRenyi,no,
      show rosterSlack (fun _ : Fin 4 => 1/4) [2,3] = productSlack (1/4) (1/4) by decide +kernel,
      show ((([2,3] : List (Fin 4)).map (fun _ => (2 : Rat))).sum) = 2+2 by decide +kernel]
    rfl
  · intro k hk
    have h : k = 0 ∨ k = 1 := by simpa using hk
    rcases h with rfl | rfl <;>
      rw [DirectionalGuarantee.compositionRenyi,show (renyiOperand (longFallbackMap _) false).exactRenyi = none from
        Option.isNone_iff_eq_none.mp (by decide +kernel)] <;> rfl
  · intro k rest h
    have mem := h.subset (List.mem_cons_self (a := k))
    have native : (renyiOperand (longFallbackMap k) false).renyi.isNone = false := by
      have hm : k = 0 ∨ k = 1 := by simpa using mem
      rcases hm with rfl | rfl <;> rfl
    dsimp only
    simp only [native,Bool.and_false,Bool.false_and]
  · intro k rest suf different
    have short := (List.suffix_cons_iff.mp suf).resolve_left different
    have same := short.eq_of_length_le (by simp)
    rw [same]
    exact Option.isNone_iff_eq_none.mp (by decide +kernel)

private def exactSuffixMap (k : Fin 3) : PrivacyGuarantee :=
  if k = 0 then rosterRenyiMap k else
    .symmetric {approxDP := some ⟨Numerics.roundUp 1,0⟩, zcdp := some ⟨1,0⟩}

-- The exact suffix switches among a native rounded curve, a pure-DP
-- curve and a zCDP curve without switching protocols, even though the
-- outer head needs a positive-slack witness. The general fold theorem
-- derives that suffix plan; the test only supplies leaf contracts.
set_option maxHeartbeats 700000 in
example (child : Fin 3 → Protocol X Q A) (x y : X) (rev : Bool)
    (head : (child 0).StrongMixture (if rev then y else x) (if rev then x else y) (1/4)
      (RenyiCoreHolds (rosterRenyiLeaf 0).curve))
    (leaf : ∀ k, ∀ h n, (exactSuffixMap k).withPureZCDP.Holds ((child k).view x h n) ((child k).view y h n)) :
    ∃ b, (let out := compositionGuarantee exactSuffixMap [0,1,2]; if rev then out.reverse else out.forward).renyi = some b ∧
      b.delta = 1/4 ∧ (concurrentProtocol child fixedRosterCharge [0,1,2]).StrongMixture
        (if rev then y else x) (if rev then x else y) b.delta (RenyiCoreHolds b.curve) := by
  let c := intersectRenyi (linearRenyi 1 0) (linearRenyi 0 1)
  let base := intersectRenyi (productRenyi c c) (intersectRenyi (linearRenyi 2 0) (linearRenyi 0 2))
  have slot (k : Fin 3) (hk : k ∈ ([1,2] : List (Fin 3))) :
      (renyiOperand (exactSuffixMap k) rev).pureBound = some 1 ∧
      (renyiOperand (exactSuffixMap k) rev).zCDPBound = some 1 ∧
      (renyiOperand (exactSuffixMap k) rev).exactRenyi = some c := by
    have eq : k = 1 ∨ k = 2 := by simpa using hk
    have no : (renyiOperand (exactSuffixMap k) rev).renyi = none := by
      rcases eq with rfl | rfl <;> cases rev <;> rfl
    have pure : (renyiOperand (exactSuffixMap k) rev).pureBound = some 1 := by
      rcases eq with rfl | rfl <;> cases rev <;> decide +kernel
    have z : (renyiOperand (exactSuffixMap k) rev).zCDPBound = some 1 := by
      rcases eq with rfl | rfl <;> cases rev <;> decide +kernel
    exact ⟨pure,z,by rw [DirectionalGuarantee.exactRenyi,no,pure,z]; rfl⟩
  let out := compositionGuarantee exactSuffixMap [1,2]
  let d := renyiOperand out rev
  have native : d.renyi = some ⟨productRenyi c c,0,none⟩ := by
    change (if rev then out.withPureZCDP.reverse else out.withPureZCDP.forward).renyi = _
    rw [PrivacyGuarantee.withPureZCDP_renyi]
    have eq : (if rev then out.reverse else out.forward).renyi =
        ((renyiOperand (exactSuffixMap 1) rev).product (renyiOperand (exactSuffixMap 2) rev)).renyi := by
      cases rev <;> rfl
    have chosen (k : Fin 3) (hk : k ∈ ([1,2] : List (Fin 3))) :
        (renyiOperand (exactSuffixMap k) rev).compositionRenyi = some ⟨c,0,none⟩ := by
      rw [DirectionalGuarantee.compositionRenyi,(slot k hk).2.2]
    have emit : ((renyiOperand (exactSuffixMap 1) rev).approxDP.isNone &&
      (renyiOperand (exactSuffixMap 2) rev).approxDP.isNone && (renyiOperand (exactSuffixMap 1) rev).renyi.isNone &&
      (renyiOperand (exactSuffixMap 2) rev).renyi.isNone) = false := by cases rev <;> rfl
    rw [eq]
    simp only [DirectionalGuarantee.product,emit,Bool.false_eq_true,ite_false,chosen 1 (by simp),chosen 2 (by simp)]
    change some (⟨productRenyi c c,productSlack 0 0,none⟩ : RenyiRepresentation) = _
    rw [show productSlack 0 0 = 0 by decide +kernel]
  have pureOut : d.pureBound = some 2 := by cases rev <;> decide +kernel
  have zOut : d.zCDPBound = some 2 := by cases rev <;> decide +kernel
  have baseEq : d.exactRenyi = some base := by
    rw [DirectionalGuarantee.exactRenyi,native,pureOut,zOut]
    rfl
  let a := renyiOperand (exactSuffixMap 0) rev
  let b : RenyiRepresentation := ⟨productRenyi (rosterRenyiLeaf 0).curve base,1/4,none⟩
  have root : (let g := compositionGuarantee exactSuffixMap [0,1,2]; if rev then g.reverse else g.forward).renyi = some b := by
    have eq : (let g := compositionGuarantee exactSuffixMap [0,1,2]; if rev then g.reverse else g.forward).renyi =
        (a.product d).renyi := by cases rev <;> rfl
    rw [eq]
    have ha : a.compositionRenyi = some (rosterRenyiLeaf 0) := by
      rw [DirectionalGuarantee.compositionRenyi,show a.exactRenyi = none from
        Option.isNone_iff_eq_none.mp (by cases rev <;> decide +kernel)]
      cases rev <;> rfl
    have hd : d.compositionRenyi = some ⟨base,0,none⟩ := by rw [DirectionalGuarantee.compositionRenyi,baseEq]
    have emit : (a.approxDP.isNone && d.approxDP.isNone && a.renyi.isNone && d.renyi.isNone) = false := by
      have h : a.renyi.isNone = false := by cases rev <;> rfl
      simp only [h,Bool.and_false,Bool.false_and]
    simp only [DirectionalGuarantee.product,emit,Bool.false_eq_true,ite_false,ha,hd]
    change some (⟨b.curve,productSlack (1/4) 0,none⟩ : RenyiRepresentation) = some b
    rw [show productSlack (1/4) 0 = 1/4 by decide +kernel]
  refine ⟨b,root,rfl,(concurrent_composition_renyi_plan child x y exactSuffixMap rev 0 [1,2]
    (by decide +kernel) (fun k _ => leaf k) ?_ ?_ b root).strong (by decide +kernel)⟩
  · intro k hk f hf _ _
    have mem : k = 0 ∨ k = 1 ∨ k = 2 := by simpa using hk
    rcases mem with rfl | rfl | rfl
    · have eq : (renyiOperand (exactSuffixMap 0) rev).renyi = some (rosterRenyiLeaf 0) := by cases rev <;> rfl
      rw [← Option.some.inj (eq.symm.trans hf)]
      exact head
    · cases rev <;> contradiction
    · cases rev <;> contradiction
  · intro k hk f hf pos _
    have mem : k = 0 ∨ k = 1 ∨ k = 2 := by simpa using hk
    rcases mem with rfl | rfl | rfl
    · cases rev <;> contradiction
    · have eq : (renyiOperand (exactSuffixMap 1) rev).zcdp = some ⟨1,0⟩ := by cases rev <;> rfl
      rw [← Option.some.inj (eq.symm.trans hf)] at pos
      exact (lt_irrefl 0 pos).elim
    · have eq : (renyiOperand (exactSuffixMap 2) rev).zcdp = some ⟨1,0⟩ := by cases rev <;> rfl
      rw [← Option.some.inj (eq.symm.trans hf)] at pos
      exact (lt_irrefl 0 pos).elim

private def fullSlackMap (_ : Fin 2) : PrivacyGuarantee :=
  .symmetric {renyi := some ⟨linearRenyi 1 0,1,none⟩}

-- Total slack one still emits a native curve. Neither leaf can be asked
-- for a witness at slack one, and the theorem must not drop the field.
example (child : Fin 2 → Protocol X Q A) (x y : X)
    (analyst : Analyst (ConcurrentQuery (Fin 2) Q) (ConcurrentAnswer A)) (n : Nat) :
    ∃ b, (compositionGuarantee fullSlackMap [0,1]).forward.renyi = some b ∧ b.delta = 1 ∧
      b.Holds ((concurrentProtocol child fixedRosterCharge [0,1]).view x analyst n)
        ((concurrentProtocol child fixedRosterCharge [0,1]).view y analyst n) := by
  let b : RenyiRepresentation := ⟨productRenyi (linearRenyi 1 0) (linearRenyi 1 0),1,none⟩
  have out : (compositionGuarantee fullSlackMap [0,1]).forward.renyi = some b := by
    have chosen (k : Fin 2) : (renyiOperand (fullSlackMap k) false).compositionRenyi = some ⟨linearRenyi 1 0,1,none⟩ := by
      have eq : (renyiOperand (fullSlackMap k) false).exactRenyi = (renyiOperand (fullSlackMap 0) false).exactRenyi := rfl
      rw [DirectionalGuarantee.compositionRenyi,eq,show (renyiOperand (fullSlackMap 0) false).exactRenyi = none from
        Option.isNone_iff_eq_none.mp (by decide +kernel)]
      rfl
    change ((renyiOperand (fullSlackMap 0) false).product (renyiOperand (fullSlackMap 1) false)).renyi = _
    have emit : ((renyiOperand (fullSlackMap 0) false).approxDP.isNone &&
      (renyiOperand (fullSlackMap 1) false).approxDP.isNone && (renyiOperand (fullSlackMap 0) false).renyi.isNone &&
      (renyiOperand (fullSlackMap 1) false).renyi.isNone) = false := rfl
    simp only [DirectionalGuarantee.product,emit,Bool.false_eq_true,ite_false,chosen]
    change some (⟨b.curve,productSlack 1 1,none⟩ : RenyiRepresentation) = some b
    rw [show productSlack 1 1 = 1 by decide +kernel]
  refine ⟨b,out,rfl,(concurrent_composition_renyi_plan child x y fullSlackMap false 0 [1]
    (by decide +kernel) ?_ ?_ ?_ b out).holds analyst n⟩
  · intro k _ h m
    have both (p q : Law (History Q A)) : (renyiOperand (fullSlackMap k) false).Holds p q := by
      refine ⟨?_,?_,?_,?_,?_⟩
      · intro _ he; contradiction
      · intro _ he; contradiction
      · intro f he
        have eq : (⟨linearRenyi 1 0,1,none⟩ : RenyiRepresentation) = f := Option.some.inj he
        subst f
        simp [RenyiRepresentation.Holds,WithMixture]
      · intro _ he; contradiction
      · intro _ he; contradiction
    exact ⟨both _ _,both _ _⟩
  · intro k _ f hf _ lt
    have eq : (⟨linearRenyi 1 0,1,none⟩ : RenyiRepresentation) = f := Option.some.inj hf
    subst f
    exact (lt_irrefl 1 lt).elim
  · intro k _ f hf
    contradiction

-- A rejected leaf in the middle is not dropped by successful-map
-- accounting, even with repeated successes on either side.
example (f : Fin 3 → Except Error PrivacyGuarantee) (g : PrivacyGuarantee)
    (reject : f 1 = .error .invalidDistance) : compositionGuaranteeM f [0,1,2] ≠ .ok g := by
  intro ok
  have all := ((compositionGuaranteeM_ok_iff f [0,1,2] g).mp ok).1
  have impossible := all 1 (by simp)
  rw [reject] at impossible
  contradiction

-- The startup prefix reserves all positions, but exposes only the
-- selected release at horizon zero. Later calls may use that same sample.
example (x y : ValidInput laplace.inputDomain)
    (close : MetricSpace.close laplace.inputDomain laplace.inputMetric x.val y.val d)
    (later : List (Option Int) → Analyst (ConcurrentQuery (Fin 3) Unit) (ConcurrentAnswer Int)) (n : Nat) :
    let child := fun _ : Fin 3 => (laplace.reveal Unit).protocol
    let cfg := concurrentProtocol child fixedRosterCharge [2,0,1]
    let view z := (rosterStartupLaw child z (fun i => if i = 0 then some () else none) [2,0,1]).bind
      fun (bs,ss) => (cfg.run z (later bs) n ([],ss) []).push (bs, ·)
    ((laplace.map d).product ((laplace.map d).product (laplace.map d))).Holds (view x) (view y) := by
  exact concurrent_composition_startup_holds (fun _ => (laplace.reveal Unit).protocol) x y
    (fun _ => laplace.map d) 2 0 [1] (by decide +kernel)
    (fun _ _ => laplace.reveal_rosterLeafPrivacy Unit x y d close) _ later n

-- Three independently addressed occurrences of one verified Laplace
-- constructor. The unused index is not an admissible leaf and needs
-- no premise. The theorem covers ApproxDP, Rényi, and zCDP together.
example (x y : ValidInput laplace.inputDomain) (d : Metric.Distance k.M)
    (close : MetricSpace.close laplace.inputDomain laplace.inputMetric x.val y.val d)
    (h : Analyst (ConcurrentQuery (Fin 4) Unit) (ConcurrentAnswer Int)) (n : Nat) :
    let cfg := concurrentProtocol (fun _ : Fin 4 => (laplace.reveal Unit).protocol) fixedRosterCharge [2,0,1]
    ((laplace.map d).product ((laplace.map d).product (laplace.map d))).Holds
      (cfg.view x h n) (cfg.view y h n) := by
  exact concurrent_composition_holds (fun _ => (laplace.reveal Unit).protocol) x y (fun _ => laplace.map d)
    2 0 [1] (by decide +kernel) (fun _ _ => laplace.reveal_rosterLeafPrivacy Unit x y d close) h n

-- Positive slack keeps the emitted intermediate native curve as the
-- selected operand. The test asks for the actual emitted representation,
-- not a vacuous OptionalHolds statement about a missing field.
example (child : Fin 3 → Protocol X Q A) (x y : X)
    (h : ∀ i, (child i).StrongMixture x y (rosterRenyiLeaf i).delta
      (RenyiCoreHolds (rosterRenyiLeaf i).curve))
    (analyst : Analyst (ConcurrentQuery (Fin 3) Q) (ConcurrentAnswer A)) (n : Nat) :
    let out := compositionGuarantee rosterRenyiMap [2,0,1]
    let cfg := concurrentProtocol child fixedRosterCharge [2,0,1]
    ∃ r, out.forward.renyi = some r ∧ r.delta = 37/64 ∧
      r.Holds (cfg.view x analyst n) (cfg.view y analyst n) := by
  dsimp only
  have bound := concurrent_composition_renyi child x y 2 0 [1] rosterRenyiMap false rosterRenyiLeaf
    (by
      intro i
      simp [rosterRenyiMap,rosterRenyiLeaf,PrivacyGuarantee.symmetric,PrivacyGuarantee.withPureZCDP,
        DirectionalGuarantee.compositionRenyi,DirectionalGuarantee.exactRenyi,DirectionalGuarantee.pureBound,
        DirectionalGuarantee.zCDPBound,intersectOptionalRenyi])
    (by intro i; rfl)
    (by
      intro k l rest suffix
      have eq := suffix.eq_of_length_le (by simp)
      rw [eq]
      apply Option.eq_none_of_isNone
      decide +kernel)
    (by intro i; change 0 ≤ (1/4 : Rat) ∧ (1/4 : Rat) ≤ 1; decide +kernel) (fun _ => h) analyst n
  cases eq : (compositionGuarantee rosterRenyiMap [2,0,1]).forward.renyi with
  | none =>
    have existsField : ((compositionGuarantee rosterRenyiMap [2,0,1]).forward.renyi).isSome = true := by
      decide +kernel
    simp [eq] at existsField
  | some r =>
    refine ⟨r,rfl,?_,bound r eq⟩
    have slackValue : ((compositionGuarantee rosterRenyiMap [2,0,1]).forward.renyi.map (·.delta)) = some (37/64) := by
      decide +kernel
    simpa [eq] using slackValue

-- Repeating a verified ordinary constructor at two positions needs no
-- new mathematical roster theorem. Here the leaf uses exact selection.
example (x y : ValidInput s.domain) (close : MetricSpace.close s.domain s.metric x.val y.val d)
    (b : RenyiRepresentation) (hb : (laplace.map d).withPureZCDP.forward.compositionRenyi = some b)
    (zero : b.delta = 0) (analyst : Analyst (ConcurrentQuery (Fin 2) Unit) (ConcurrentAnswer Int)) (n : Nat) :
    let cfg := concurrentProtocol (fun _ : Fin 2 => (laplace.reveal Unit).protocol) fixedRosterCharge [0,1]
    let out := (laplace.map d).product (laplace.map d)
    OptionalHolds out.forward.renyi (fun r => r.Holds (cfg.view x analyst n) (cfg.view y analyst n)) := by
  apply concurrent_composition_renyi _ x y 0 1 [] (fun _ => laplace.map d) false (fun _ => b)
    (fun _ => hb) (by intro _; decide +kernel)
  · intro i j rest suffix
    have lengths := suffix.length_le
    simp at lengths
  · intro _
    rw [zero]
    decide
  · intro _ _
    apply laplace.reveal_strongCompositionRenyi Unit x y d close false b hb
    rw [zero]
    decide

/-- info: 'OpenDP.Dynamic.PackedMeasurement.listStartup_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PackedMeasurement.listStartup_law

/-- info: 'OpenDP.Dynamic.PackedMeasurement.binaryStartup_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PackedMeasurement.binaryStartup_law

/-- info: 'OpenDP.Protocol.startupView_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Protocol.startupView_refinement

/-- info: '_private.tests.packed_interaction.0.mixedNativePrivacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mixedNativePrivacy

/-- info: '_private.tests.packed_interaction.0.mixedPairNativePrivacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mixedPairNativePrivacy

/-- info: 'OpenDP.Dynamic.PackedMeasurement.binaryRoster_nativePrivacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PackedMeasurement.binaryRoster_nativePrivacy

/-- info: 'OpenDP.concurrent_composition_occurrences_startup_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms concurrent_composition_occurrences_startup_holds

/--
info: '_private.tests.packed_interaction.0.mixedSingletonNativePrivacy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mixedSingletonNativePrivacy

/-- info: 'OpenDP.Dynamic.scalarDPFilterStart_rosterLeaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scalarDPFilterStart_rosterLeaf

/-- info: 'OpenDP.Dynamic.fixedDPStart_rosterLeaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixedDPStart_rosterLeaf

/-- info: 'OpenDP.Dynamic.LiveRegistry.RosterCallPlan.supportedCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LiveRegistry.RosterCallPlan.supportedCall

/--
info: 'OpenDP.Dynamic.LiveRegistry.RosterCallPlan.answerUnique_atFixedWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LiveRegistry.RosterCallPlan.answerUnique_atFixedWorld

/-- info: 'OpenDP.Dynamic.FlatRosterRuntime.startupView_nativeTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FlatRosterRuntime.startupView_nativeTrace

/-- info: 'OpenDP.Entropy.DiscreteObservation.lintegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Entropy.DiscreteObservation.lintegral

/-- info: 'OpenDP.Dynamic.FlatRosterRuntime.integrateStartup_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FlatRosterRuntime.integrateStartup_eq

/-- info: 'OpenDP.Dynamic.LiveRegistry.RosterCallPlan.lintegral_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LiveRegistry.RosterCallPlan.lintegral_return

-- A singleton ordinary continuation neither admits another startup nor
-- mistakes a missing position for the original sample. The analyst can
-- use the replay when choosing its next public action.
example : singletonRevealTrace (3 : Int)
    (I := Unit) (Q := Unit) (fun log =>
      match log with
      | [] => some (.inr (0,()))
      | [(_,some (.inr a))] => if 0 < a then some (.inr (1,())) else some (.inl ())
      | [_,_] => some (.inl ())
      | _ => none) 3 [] =
    [(.inl (),none),(.inr (1,()),none),(.inr (0,()),some (.inr 3))] := by decide

/-- info: 'OpenDP.Measurement.reveal_singleton_startup_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Measurement.reveal_singleton_startup_holds

/-- info: 'OpenDP.concurrent_singleton_startup_zero_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms concurrent_singleton_startup_zero_holds

/--
info: 'OpenDP.Dynamic.PackedMeasurement.singletonList_nativeStartupPrivacy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms PackedMeasurement.singletonList_nativeStartupPrivacy

/-- info: 'OpenDP.concurrent_singleton_startup_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms concurrent_singleton_startup_holds

/-- info: 'OpenDP.Dynamic.PackedMeasurement.flatRoster_views_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PackedMeasurement.flatRoster_views_eq

/-- info: '_private.tests.packed_interaction.0.mixedViews_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mixedViews_eq

/-- info: 'OpenDP.Dynamic.SerialChildRequest.startupRosterStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SerialChildRequest.startupRosterStep

/-- info: 'OpenDP.Dynamic.SerialRequest.filter_reserve_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SerialRequest.filter_reserve_path

/-- info: 'OpenDP.Dynamic.StartupRoster.ordinaryStep_readFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StartupRoster.ordinaryStep_readFrame

/-- info: 'OpenDP.Dynamic.FramedCallEntry.fixedExperiment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FramedCallEntry.fixedExperiment

/-- info: 'OpenDP.Dynamic.FramedCallEntry.filterExperiment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FramedCallEntry.filterExperiment

/-- info: 'OpenDP.Dynamic.LiveRegistry.RosterCallPlan.ofBudgetFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LiveRegistry.RosterCallPlan.ofBudgetFrame

-- An unframed freshness contract over a saturated list is impossible,
-- even if that hypothetical list does not exist in the allocation world.
example (alloc : ChildAllocation Unit Unit [some ()] ()) (w : Void IO.RealWorld) : False := by
  cases call : Std.Mutex.new () w with
  | mk cell u =>
    have same : alloc.name cell = () := Subsingleton.elim _ _
    exact alloc.fresh w u cell call 0 (by rw [same]; rfl)

/-- info: 'OpenDP.Dynamic.NativeMutexPrimitives.serial' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms NativeMutexPrimitives.serial

/-- info: 'OpenDP.Dynamic.NativeMutexFrames.transition' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms NativeMutexFrames.transition

/-- info: 'OpenDP.Dynamic.LiveRegistry.PrimitiveStartup.ofCellFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LiveRegistry.PrimitiveStartup.ofCellFrames

/-- info: 'OpenDP.Dynamic.nativeMutexNew_path' depends on axioms: [Classical.choice] -/
#guard_msgs in
#print axioms nativeMutexNew_path

/--
info: 'OpenDP.Dynamic.LiveRegistry.PrimitiveStartup.ofPrimitiveAllocation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LiveRegistry.PrimitiveStartup.ofPrimitiveAllocation

/-- info: 'OpenDP.Dynamic.LiveRegistry.directCall_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LiveRegistry.directCall_frame

-- Merely relabeling an existing handle cannot produce a second
-- canonically named budget reference.
example (name : (S : Type) → IO.Ref S → Bool) (b : LiveBinding Bool Unit) :
    let left : LiveEntry Bool Unit := ⟨(),some { b with name := false }⟩
    let right : LiveEntry Bool Unit := ⟨(),some { b with name := true }⟩
    ¬ (left.RefNamed name ∧ right.RefNamed name) := by
  dsimp only
  rintro ⟨h₁,h₂⟩
  have left : false = nativeMutexRefName name b.cell := h₁ _ rfl
  have right : true = nativeMutexRefName name b.cell := h₂ _ rfl
  exact Bool.noConfusion (left.trans right.symm)

-- A proof-side name represents the reference, not the list position or
-- the index used to present its slot type.
example (r : IO.Ref Unit) :
    NativeRefName.name (fun _ : Bool => Unit) Unit r =
      some (Quotient.mk _ ⟨true,r⟩) ∧
    NativeRefName.name (fun _ : Bool => Unit) Unit r =
      some (Quotient.mk _ ⟨false,r⟩) :=
  ⟨NativeRefName.name_slot (fun _ : Bool => Unit) true r,
    NativeRefName.name_slot (fun _ : Bool => Unit) false r⟩

/-- info: 'OpenDP.Dynamic.LiveRegistry.heapAlloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LiveRegistry.heapAlloc

-- The admitted-call coupling cannot be replaced by the identity on full
-- world tokens, even for a sampler that does not use the source's bytes.
example {I H S : Type} {Slot : I → Type} {owns : LiveRegistry H Slot → Prop}
    (backend : LiveRegistry.PrimitiveBackend H Slot owns) (w : Void IO.RealWorld)
    {cell : Std.Mutex S} {rt : SerialMutex cell} {ambient pending}
    (reserve : Void IO.RealWorld → Void IO.RealWorld)
    (source : PrimitiveEntropy rt ambient (fun ω => reserve (backend.resume w ω)) pending) :
    ∀ᵐ ω ∂Entropy.iid, backend.resume w ω ≠ w :=
  (backend.ae_resume_not_mem w (Set.countable_singleton w) reserve source).mono
    (fun _ outside same => outside (Set.mem_singleton_iff.mpr same))

/-- info: 'OpenDP.Dynamic.LiveRegistry.PrimitiveBackend.ae_resume_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LiveRegistry.PrimitiveBackend.ae_resume_not_mem

/-- info: 'OpenDP.Dynamic.LiveRegistry.PrimitiveBackend.ofHeap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LiveRegistry.PrimitiveBackend.ofHeap

/-- info: 'OpenDP.Dynamic.LiveRegistry.ReferenceStartup.ofPrimitives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LiveRegistry.ReferenceStartup.ofPrimitives

/-- info: '_private.tests.packed_interaction.0.repeatedRosterPrivacy_primitiveHeap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms repeatedRosterPrivacy_primitiveHeap

/-- info: 'OpenDP.Dynamic.LiveRegistry.PrimitiveBackend.ofDistinctRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LiveRegistry.PrimitiveBackend.ofDistinctRefs

/--
info: '_private.tests.packed_interaction.0.fixedCallFromDistinctRefs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fixedCallFromDistinctRefs

/-- info: 'OpenDP.Dynamic.LiveRegistry.PrimitiveBackend.sourceAfter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LiveRegistry.PrimitiveBackend.sourceAfter

/-- info: '_private.tests.packed_interaction.0.mixedBackendFresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mixedBackendFresh

/-- info: '_private.tests.packed_interaction.0.mixedWorldCalls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mixedWorldCalls

/-- info: 'OpenDP.Dynamic.FlatRosterRuntime.worldRun_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FlatRosterRuntime.worldRun_eq

/-- info: 'OpenDP.Dynamic.FlatRosterRuntime.worldStartupView_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FlatRosterRuntime.worldStartupView_eq

/-- info: 'OpenDP.Dynamic.FlatRosterRuntime.run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FlatRosterRuntime.run_eq

/-- info: 'OpenDP.Dynamic.PackedMeasurement.flatRoster_nativePrivacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PackedMeasurement.flatRoster_nativePrivacy

/-- info: 'OpenDP.Dynamic.PackedMeasurement.flatRoster_checkedPrivacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PackedMeasurement.flatRoster_checkedPrivacy

/-- info: 'OpenDP.Dynamic.LiveRegistry.rosterCall_framedStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LiveRegistry.rosterCall_framedStep

/-- info: 'OpenDP.Dynamic.PackedMeasurement.listStartup_rosterLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PackedMeasurement.listStartup_rosterLaw

/-- info: 'OpenDP.Dynamic.PackedMeasurement.listStartup_jointLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PackedMeasurement.listStartup_jointLaw

/-- info: 'OpenDP.Dynamic.LiveRegistry.rosterCall_protocol_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LiveRegistry.rosterCall_protocol_step

/-- info: 'OpenDP.concurrent_composition_renyi_zCDP_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms concurrent_composition_renyi_zCDP_suffix

/-- info: 'OpenDP.concurrent_composition_prefixRenyi_zCDP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms concurrent_composition_prefixRenyi_zCDP

/-- info: 'OpenDP.concurrent_composition_prefixRenyi_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms concurrent_composition_prefixRenyi_exact

/-- info: 'OpenDP.Dynamic.PackedMeasurement.listRoster_viewRefines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PackedMeasurement.listRoster_viewRefines

/-- info: 'OpenDP.Dynamic.PackedMeasurement.listRoster_nativeStartupPrivacy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms PackedMeasurement.listRoster_nativeStartupPrivacy

/-- info: 'OpenDP.concurrent_composition_startup_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms concurrent_composition_startup_holds

/-- info: 'OpenDP.concurrent_composition_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms concurrent_composition_holds

/-- info: 'OpenDP.Measurement.reveal_rosterLeafPrivacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Measurement.reveal_rosterLeafPrivacy

/-- info: 'OpenDP.concurrent_composition_renyi_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms concurrent_composition_renyi_plan

/-- info: 'OpenDP.RosterRenyiPlan.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RosterRenyiPlan.holds

/-- info: 'OpenDP.Protocol.strongCompositionRenyi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Protocol.strongCompositionRenyi

/-- info: 'OpenDP.Dynamic.FilterRosterRuntime.strongZCDP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FilterRosterRuntime.strongZCDP

/-- info: 'OpenDP.Dynamic.FilterRosterRuntime.packed_zCDPRoster' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FilterRosterRuntime.packed_zCDPRoster

/-- info: 'OpenDP.concurrent_composition_renyi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms concurrent_composition_renyi

/-- info: 'OpenDP.Measurement.reveal_strongCompositionRenyi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Measurement.reveal_strongCompositionRenyi

/-- info: 'OpenDP.Dynamic.PackedMeasurement.ofVerifiedSampler_native_privacy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms PackedMeasurement.ofVerifiedSampler_native_privacy

/-- info: 'OpenDP.Dynamic.ffiMeasureCompose_nativeReleaseContract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ffiMeasureCompose_nativeReleaseContract

/-- info: 'OpenDP.Dynamic.PackedMeasurement.oneShot_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PackedMeasurement.oneShot_view

-- A proved renderer can be observed through an adaptive reveal protocol,
-- using the actual callback-backed return and the parent's live premise.
example (p r : PackedMeasurement) (finish : Value → Value)
    (made : ffiMeasurementPostprocess p (fun a => pure (some (finish a))) = .ok r)
    {g : NativeSession.Guard} (hp : p.assumptions g) (builtin : r.input.Builtin)
    (value : ValidInput r.inputSpace.domain → Value)
    (env : ValidInput r.inputSpace.domain → Entropy.Stream → Entropy.Session)
    (decoded : ∀ x, r.inputSpace.readMember (value x) = .ok x.val)
    (source : ∀ x, NativeSession.Opened g (env x)) :
    (¬ r.certified) ∧ ∃ spec : Protocol (ValidInput r.inputSpace.domain) Bool Value,
      r.ViewRefines r.inputSpace spec
        (fun x analyst n => (contextualInvokeLaw r (value x) (env x)).push
          fun a => revealTrace a analyst n []) := by
  have hr := (ffiMeasurementPostprocess_assumptions p r _ made g).2
    ⟨hp,HostPostprocessContract.pure g finish⟩
  exact ⟨ffiMeasurementPostprocess_not_certified p r _ made,
    r.oneShot_contextual_view Bool hr builtin value env decoded source⟩

/-- info: 'OpenDP.Dynamic.PackedMeasurement.oneShot_contextual_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PackedMeasurement.oneShot_contextual_view

/-- info: 'OpenDP.Dynamic.NestedFixedSchedule.exhausted_approxDP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NestedFixedSchedule.exhausted_approxDP

/-- info: 'OpenDP.Dynamic.Packed.thenMeasurement_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Packed.thenMeasurement_view

/-- info: 'OpenDP.Dynamic.Packed.thenMeasurement_nativeObservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Packed.thenMeasurement_nativeObservation

/-- info: 'OpenDP.Dynamic.Packed.thenMeasurement_worldRoster' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Packed.thenMeasurement_worldRoster

/--
info: 'OpenDP.Dynamic.PackedMeasurement.binaryRoster_checkedPrivacy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms PackedMeasurement.binaryRoster_checkedPrivacy

/-- info: 'OpenDP.Dynamic.Packed.thenMeasurement_worldBinaryRoster' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Packed.thenMeasurement_worldBinaryRoster

/-- info: 'OpenDP.Dynamic.StartupRoster.ordinaryStep_encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StartupRoster.ordinaryStep_encoded

/-- info: 'OpenDP.Dynamic.MeasurementRefines.encoded_rosterLeafPrivacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasurementRefines.encoded_rosterLeafPrivacy

/-- info: 'OpenDP.Dynamic.MixedFixedRuntime.privacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MixedFixedRuntime.privacy

/-- info: 'OpenDP.Dynamic.NestedFixedSchedule.approxDP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NestedFixedSchedule.approxDP

/-- info: 'OpenDP.Dynamic.PackedMeasurement.ordered_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PackedMeasurement.ordered_execution

/-- info: 'OpenDP.Dynamic.PackedMeasurement.ViewRefines.native_startup_privacy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms PackedMeasurement.ViewRefines.native_startup_privacy

/-- info: 'OpenDP.Dynamic.PackedMeasurement.ordered_invoke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PackedMeasurement.ordered_invoke

/-- info: 'OpenDP.Dynamic.PackedMeasurement.listStartup_indexedObservationWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PackedMeasurement.listStartup_indexedObservationWithin

/-- info: 'OpenDP.Dynamic.SubmissionFrame.lawWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SubmissionFrame.lawWithin

/-- info: 'OpenDP.Dynamic.PackedMeasurement.flatRoster_nativePrivacyWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PackedMeasurement.flatRoster_nativePrivacyWithin

/-- info: '_private.tests.packed_interaction.0.fixedCallFromHeapWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedCallFromHeapWithin

/-- info: '_private.tests.packed_interaction.0.repeatedRosterPrivacy_startupWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms repeatedRosterPrivacy_startupWithin

/-- info: '_private.tests.packed_interaction.0.repeatedRosterPrivacy_primitiveHeapWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms repeatedRosterPrivacy_primitiveHeapWithin

/-- info: '_private.tests.packed_interaction.0.repeatedLaplaceRosterPrivacy_primitiveHeapWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms repeatedLaplaceRosterPrivacy_primitiveHeapWithin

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
