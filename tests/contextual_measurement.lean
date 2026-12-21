module

import all OpenDP.Dynamic.Core
import OpenDP.Dynamic.ContextualFilter
import OpenDP.Dynamic.ContextualMeasure
import OpenDP.Dynamic.ContextualTranscript
import OpenDP.Dynamic.ContextualRegistry
import OpenDP.Dynamic.PackedPostprocess
import OpenDP.Dynamic.TerminalOutcome
meta import OpenDP.Dynamic.Core
meta import OpenDP.Dynamic.TerminalOutcome

open OpenDP OpenDP.Dynamic
open OpenDP.Dynamic.NativeSession (Guard)
open FloatLib.Floats.Formats.BinaryInterchange
open scoped ENNReal

set_option warningAsError true

local instance (s : SpaceKey) : Domain s.D := s.domainInst
local instance (s : SpaceKey) : Metric s.M := s.metricInst
local instance (s : SpaceKey) : @MetricSpace s.D s.M s.domainInst s.metricInst := s.spaceInst

private def g : Guard := fun _ _ => True
private def k : SpaceKey := ⟨.natList, .symmetric⟩
private def kBool : SpaceKey := ⟨.bool, .discrete⟩

private def hostSpace : PackedSpace := ⟨⟨.host, .host⟩,
  ⟨(0, fun _ => 0), fun _ => true, fun x y => x.1 = y.1⟩,
  ⟨(0, fun _ => 0), fun _ _ => some true, fun _ _ radius => radius.2 () = 0⟩,
  trivial⟩

-- Successful runtime comparison alone cannot weaken the selected relation.
example : ¬ hostSpace.CoverageSound := by
  intro sound
  let zero : HostObject := (0, fun _ => 0)
  let one : HostObject := (0, fun _ => 1)
  have invalid := sound zero one rfl zero zero ⟨rfl,rfl⟩
  exact (by decide : ¬ (1 : UInt64) = 0) invalid.2

private def d (n : Nat) : VectorDomain (IntDomain Nat) := ⟨{}, some n⟩
private def variableDomain : VectorDomain (IntDomain Nat) := ⟨{}, none⟩
private def space (n : Nat) : PackedSpace := ⟨k, d n, .unit, trivial⟩
private def spaceBool : PackedSpace := ⟨kBool, .all, .unit, trivial⟩
private def zeroCost := PrivacyGuarantee.pureDP (Model.posZero FloatFormat.binary64)

private def constantOn (domain : VectorDomain (IntDomain Nat)) :
    Measurement (VectorDomain (IntDomain Nat)) SymmetricDistance Nat Id Compact.Sampler where
  inputDomain := domain
  inputMetric := .unit
  inputCompatible := trivial
  eval _ := Compact.Sampler.pure 7
  map _ := zeroCost
  checked := fun _ _ => {
    normalized _ _ := Compact.Sampler.pure_normalized _
    private' _ _ _ _ _ _ := PrivacyGuarantee.pureDP_sound _ _ _
      (MaxDivergence.reflexive _) (MaxDivergence.reflexive _)
  }

private abbrev constant := constantOn (d 1)
private def native : PackedMeasurement := packMeasurement k .nat constant
private def identityAt (n : Nat) : Packed := ffiSpaceIdentity (space n)

private def evalHost : ForeignIOCallback := fun x => do
  let some [n] := x.as .natList | return none
  return some (.mk .nat (n + 1))

private def mapHost : ForeignCallback := fun x => do
  let _ ← x.as .nat
  return .mk .guarantee zeroCost

private def host (s : PackedSpace) : PackedMeasurement := ffiMakeExtrinsicMeasurement s evalHost mapHost

private def hostTransform : Packed := ffiMakeExtrinsicTransformation (space 1) (space 1)
  (fun v => (v.as .natList).map fun xs => .mk .natList (xs.map (· + 1))) some

private theorem hk : k.Builtin := by simp [SpaceKey.Builtin, k]

example (r : Packed) (h : (identityAt 1).chain hostTransform = .ok r) :
    r.assumptions ↔ hostTransform.value.IsSound := by
  rw [(identityAt 1).chain_assumptions _ r h (show hostTransform.input.Builtin from hk)]
  exact ⟨And.right, fun hp => ⟨trivial, hp⟩⟩

example (r : Packed) (h : (identityAt 1).chain (identityAt 1) = .ok r) : r.value.IsSound :=
  r.valid (((identityAt 1).chain_assumptions _ r h hk).2 ⟨trivial, trivial⟩)

-- Neither packing nor a passing compatibility check discharges the host's
-- local-law and privacy-map claims.
example (r : PackedMeasurement) (h : native.pair (host (space 1)) = .ok r) :
    r.assumptions g ↔ Contextual.CallbackContract g (host (space 1)).value := by
  rw [native.pair_assumptions _ r h (show (host (space 1)).input.Builtin from hk)]
  unfold host
  rw [extrinsicMeasurement_assumptions]
  exact ⟨And.right, fun hp => ⟨packMeasurement_assumptions k .nat constant g, hp⟩⟩

example (r : PackedMeasurement) (h : (identityAt 1).thenMeasurement (host (space 1)) = .ok r) :
    r.assumptions g ↔ (host (space 1)).assumptions g := by
  rw [(identityAt 1).thenMeasurement_assumptions _ r h (show (host (space 1)).input.Builtin from hk)]
  exact ⟨And.right, fun hq => ⟨trivial, hq⟩⟩

example (r : PackedMeasurement) (h : native.pair native = .ok r) : Contextual.Sound g r.value := by
  have hn := packMeasurement_assumptions k .nat constant g
  exact (r.valid g
    ((native.pair_assumptions native r h (show native.input.Builtin from hk) g).2 ⟨hn, hn⟩)).2

example (h : (host (space 1)).assumptions g) :
    Contextual.Sound g (host (space 1)).value := ((host (space 1)).valid g h).2

example (r : PackedMeasurement) (h : PackedMeasurement.compose [native, host (space 1), native] = .ok r)
    (hr : r.input.Builtin) : r.assumptions g ↔ Contextual.CallbackContract g (host (space 1)).value := by
  have hn := packMeasurement_assumptions k .nat constant g
  have hh := extrinsicMeasurement_assumptions (space 1) evalHost mapHost g
  rw [PackedMeasurement.compose_assumptions _ r h hr]
  exact ⟨fun hp => hh.mp (hp (host (space 1)) (by simp)), fun hp p hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact hn
    · exact hh.mpr hp
    · exact hn⟩

example (p r : PackedMeasurement) (mean eta : UInt64) (distribution : UInt8)
    (hr : ffiSelectPrivateCandidateBest p mean eta distribution = .ok r) :
    r.assumptions g ↔ p.assumptions g :=
  ffiSelectPrivateCandidateBest_assumptions p r mean eta distribution hr g

example (p r : PackedMeasurement) (bits : UInt64)
    (hr : ffiMakePoisson p bits = .ok r) : r.assumptions g ↔ p.assumptions g :=
  ffiMakePoisson_assumptions p r bits hr g

example (p r : PackedMeasurement) (e d : UInt64) (hr : ffiMeasureRecordApproxDP p e d = some r) :
    r.assumptions g ↔ p.assumptions g := ffiMeasureRecordApproxDP_assumptions p r e d hr g

-- The same proof applies at the actual exported invocation entry point.
example (r : PackedMeasurement) (h : r.assumptions g) := ffiMeasureInvoke_contextual r h

example (p r : PackedMeasurement) (mean threshold eta : UInt64) (distribution : UInt8)
    (hr : ffiSelectPrivateCandidateAtLeast p mean threshold eta distribution = .ok r)
    (hp : p.assumptions g) :=
  ffiMeasureInvoke_contextual r ((ffiSelectPrivateCandidateAtLeast_assumptions p r
    mean threshold eta distribution hr g).2 hp)

example (p r : PackedMeasurement) (f : ForeignIOCallback)
    (hr : ffiMeasurementPostprocess p f = .ok r) :
    r.assumptions g ↔ p.assumptions g ∧ HostPostprocessContract g f :=
  ffiMeasurementPostprocess_assumptions p r f hr g

example (p r : PackedMeasurement) (finish : Value → Value)
    (hr : ffiMeasurementPostprocess p (fun a => pure (some (finish a))) = .ok r)
    (hp : p.assumptions g) :=
  ffiMeasureInvoke_contextual r ((ffiMeasurementPostprocess_assumptions p r _ hr g).2
    ⟨hp, HostPostprocessContract.pure g finish⟩)

-- A proved renderer composes the live premises all the way to the
-- guarantee returned by the exported map on the actual invocation laws.
example (p r : PackedMeasurement) (finish : Value → Value)
    (hr : ffiMeasurementPostprocess p (fun a => pure (some (finish a))) = .ok r)
    (hp : p.assumptions g) (v w d : Value) (x y : Domain.Carrier r.input.D)
    (raw : r.input.distance.denote) (hx : r.inputSpace.readMember v = .ok x)
    (hy : r.inputSpace.readMember w = .ok y) (hd : d.readDistance r.input = .ok raw)
    (hc : MetricSpace.close r.value.inputDomain r.value.inputMetric x y
      (cast r.input.distance_eq.symm raw))
    (b : PrivacyGuarantee) (hm : ffiMeasureMap r d = .ok (.mk .guarantee b))
    (sx sy : Entropy.Stream → Entropy.Session)
    (hsx : NativeSession.Opened g sx) (hsy : NativeSession.Opened g sy) :
    b.Holds (contextualInvokeLaw r v sx) (contextualInvokeLaw r w sy) ∧
      (contextualInvokeLaw r v sx).IsProbability ∧ (contextualInvokeLaw r w sy).IsProbability := by
  have h := (ffiMeasurementPostprocess_assumptions p r _ hr g).2
    ⟨hp, HostPostprocessContract.pure g finish⟩
  exact ffiMeasureInvoke_contextual_privacy r h v w d x y raw hx hy hd hc b hm sx sy hsx hsy

-- The whole mass remains observable when a release always declares an error.
example {env : Entropy.Stream → Entropy.Session} (hs : NativeSession.Opened g env) :
    NativeSession.coins (NativeSession.outcomeEvent env (pure (.error Error.callback) : Release (Except Error Nat))
      (fun | .error _ => true | .ok _ => false)) = 1 := by
  rw [NativeSession.actual_outcome_law hs (NativeSession.ret (.error Error.callback : Except Error Nat))]
  rw [PMF.pure_map]
  exact PMF.pure_apply_self true

-- A foreign leaf can participate in the same slot protocol with its live
-- premise and no finite-tape certificate.
private def oneStep : Metric.Distance (space 1).kind.M := (1 : Nat)

example (live : (host (space 1)).assumptions g) :
    ∃ q : ContextualSerialRequest (space 1) g (· oneStep), q.packed = host (space 1) ∧ ¬ q.packed.certified := by
  let q : ContextualSerialRequest (space 1) g (· oneStep) :=
    ContextualSerialRequest.ofBuiltin (host (space 1)) live rfl hk rfl zeroCost rfl
  exact ⟨q,rfl,False.elim⟩

/-- info: 'OpenDP.Dynamic.ContextualFixedRuntime.approxDP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ContextualFixedRuntime.approxDP

/--
info: 'OpenDP.Dynamic.ContextualOdometerRuntime.report_after_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ContextualOdometerRuntime.report_after_prefix

/-- info: 'OpenDP.Dynamic.ffiMeasureInvoke_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ffiMeasureInvoke_outcome

/-- info: 'OpenDP.Dynamic.ffiMeasureInvoke_contextual_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ffiMeasureInvoke_contextual_kernel

/-- info: 'OpenDP.Dynamic.ContextualQuery.filter_view_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ContextualQuery.filter_view_bound

/-- info: 'OpenDP.Dynamic.RecursiveNode.contextualFixedLeaf_strongApproxZCDP' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms RecursiveNode.contextualFixedLeaf_strongApproxZCDP

/-- info: 'OpenDP.Dynamic.RecursiveNode.contextualFilterLeaf_strongApproxZCDP' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms RecursiveNode.contextualFilterLeaf_strongApproxZCDP

/-- info: 'OpenDP.Dynamic.RecursiveNode.contextualFilterLeaf_strongRenyiTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms RecursiveNode.contextualFilterLeaf_strongRenyiTable

private def fromExcept : Except UInt64 A → IO A
  | .ok a => pure a
  | .error e => throw (IO.userError s!"unexpected OpenDP error {e}")

private def checkContextual : IO Unit := do
  let declared := (pure (.error Error.callback) : Release (Except Error Nat))
  match ← (runReleaseOutcome declared).toBaseIO with
  | .error .callback => pure ()
  | _ => throw (IO.userError "a declared terminal error was not returned")
  let pre ← fromExcept (ffiThenMeasurement (identityAt 1) (host (space 1)))
  let mixed ← fromExcept (ffiMeasurePair native pre)
  let x := Value.mk .natList [42]
  let tx ← fromExcept (ffiChain (identityAt 1) hostTransform)
  let transformed ← fromExcept (ffiInvoke tx x)
  unless transformed.as .natList == some [43] do
    throw (IO.userError "mixed transformation chain returned the wrong value")
  let distance ← fromExcept (ffiMap tx (.mk .nat 1))
  unless distance.as .nat == some 1 do
    throw (IO.userError "mixed transformation chain returned the wrong distance")
  let result ← fromExcept (← (ffiMeasureInvoke mixed x).toBaseIO)
  unless (result.first.bind (·.as .nat)) == some 7 && (result.second.bind (·.as .nat)) == some 43 do
    throw (IO.userError "wrong mixed result")
  match ← (ffiMeasureInvoke mixed (.mk .natList [])).toBaseIO with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "out-of-domain input admitted")
  let _ ← fromExcept (ffiMeasureMap mixed (.mk .nat 1))
  let renderCalls ← IO.mkRef 0
  let rendered ← fromExcept (ffiMeasurementPostprocess mixed (fun a => do
    renderCalls.modify (· + 1)
    return a.second))
  let renderedPair ← fromExcept (ffiMeasurePair rendered native)
  let out ← fromExcept (← (ffiMeasureInvoke renderedPair x).toBaseIO)
  unless out.first.bind (·.as .nat) == some 43 && out.second.bind (·.as .nat) == some 7 &&
      (← renderCalls.get) == 1 do
    throw (IO.userError "mixed postprocessing did not forward the rendered value exactly once")
  let _ ← fromExcept (ffiMeasureMap renderedPair (.mk .nat 1))
  let rejected ← fromExcept (ffiMeasurementPostprocess mixed (fun _ => pure none))
  match ← (ffiMeasureInvoke rejected x).toBaseIO with
  | .error e => unless e == Error.callback.code do throw (IO.userError "wrong renderer error")
  | .ok _ => throw (IO.userError "a renderer rejection was not propagated")
  let flat ← fromExcept (ffiMeasureCompose #[native, pre, native])
  let .list outputs ← fromExcept (← (ffiMeasureInvoke flat x).toBaseIO)
    | throw (IO.userError "flat composition did not return a list")
  unless outputs.map (·.as .nat) == #[some 7, some 43, some 7] do
    throw (IO.userError "flat composition returned the wrong results")
  let singleton ← fromExcept (ffiMeasureCompose #[pre])
  let .list singleOutput ← fromExcept (← (ffiMeasureInvoke singleton x).toBaseIO)
    | throw (IO.userError "singleton composition did not return a list")
  unless singleOutput.map (·.as .nat) == #[some 43] do
    throw (IO.userError "singleton composition returned the wrong result")
  let _ ← fromExcept (ffiMeasureMap singleton (.mk .nat 1))
  match ffiMeasureCompose #[native, host (space 2)] with
  | .error e => unless e == Error.domainMismatch.code do throw (IO.userError "wrong composition error")
  | .ok _ => throw (IO.userError "flat composition admitted mismatched domains")
  let z := (0.0 : Float).toBits
  let some reported := ffiMeasureRecordApproxDP flat z z
    | throw (IO.userError "approximate-DP reporting rejected flat composition")
  let _ ← fromExcept (ffiMeasureMap reported (.mk .nat 1))
  let one := (1.0 : Float).toBits
  let selected ← fromExcept (ffiSelectPrivateCandidateBest mixed one z 0)
  let .optional (some candidate) ← fromExcept (← (ffiMeasureInvoke selected x).toBaseIO)
    | throw (IO.userError "single-candidate selection did not return its mixed child")
  unless candidate.second.bind (·.as .nat) == some 43 do
    throw (IO.userError "single-candidate selection returned the wrong candidate")
  let _ ← fromExcept (ffiMeasureMap selected (.mk .nat 1))
  let geometric ← fromExcept (ffiSelectPrivateCandidateAtLeast mixed (2.0 : Float).toBits
    (7.0 : Float).toBits one 0)
  let .optional (some hit) ← fromExcept (← (ffiMeasureInvoke geometric x).toBaseIO)
    | throw (IO.userError "a passing geometric candidate must take precedence over the stopping coin")
  unless hit.second.bind (·.as .nat) == some 43 do
    throw (IO.userError "geometric selection returned the wrong mixed candidate")
  let _ ← fromExcept (ffiMeasureMap geometric (.mk .nat 1))
  let calls ← IO.mkRef (#[] : Array (List Nat))
  let counting := ffiMakeExtrinsicMeasurement ⟨k, variableDomain, .unit, trivial⟩
    (fun v => do
      let some xs := v.as .natList | return none
      calls.modify (·.push xs)
      return some (.mk .nat xs.length)) (fun d => do
        let n ← d.as .nat
        return .mk .guarantee (if n == 0 then zeroCost else .symmetric {}))
  let keepAll ← fromExcept (ffiMakePoisson counting one)
  let keepNone ← fromExcept (ffiMakePoisson counting z)
  let full ← fromExcept (← (ffiMeasureInvoke keepAll x).toBaseIO)
  let empty ← fromExcept (← (ffiMeasureInvoke keepNone x).toBaseIO)
  unless full.as .nat == some 1 && empty.as .nat == some 0 && (← calls.get) == #[[42], []] do
    throw (IO.userError "Poisson endpoints did not call the host once on the expected population")
  let _ ← fromExcept (ffiMeasureMap keepAll (.mk .nat 1))
  let _ ← fromExcept (ffiMeasureMap keepNone (.mk .nat 1))
  let mixedPopulation ← fromExcept (ffiMeasurePair (packMeasurement k .nat (constantOn variableDomain)) counting)
  let half ← fromExcept (ffiMakePoisson mixedPopulation (0.5 : Float).toBits)
  calls.set #[]
  let sampled ← fromExcept (← (ffiMeasureInvoke half x).toBaseIO)
  let #[population] ← calls.get
    | throw (IO.userError "interior Poisson sampling did not invoke the host exactly once")
  unless (population == [] || population == [42]) && (sampled.first.bind (·.as .nat)) == some 7 &&
      (sampled.second.bind (·.as .nat)) == some population.length do
    throw (IO.userError "interior Poisson sampling did not pass the actual population to the mixed child")
  let _ ← fromExcept (ffiMeasureMap half (.mk .nat 2))
  let badMap := ffiMakeExtrinsicMeasurement (space 1) evalHost (fun _ => none)
  let failed ← fromExcept (ffiMeasurePair native badMap)
  match ffiMeasureMap failed (.mk .nat 1) with
  | .error e => unless e == Error.callback.code do throw (IO.userError "wrong map error")
  | .ok _ => throw (IO.userError "callback map rejection was not propagated")
  match ffiMeasurePair native (host (space 2)) with
  | .error e => unless e == Error.domainMismatch.code do throw (IO.userError "wrong pair error")
  | .ok _ => throw (IO.userError "unequal sizes with the same key were not rejected")
  match ffiThenMeasurement (identityAt 2) (host (space 1)) with
  | .error e => unless e == Error.domainMismatch.code do throw (IO.userError "wrong chain error")
  | .ok _ => throw (IO.userError "unequal chain descriptors were not rejected")
  match ffiThenMeasurement (identityAt 1) (host spaceBool) with
  | .error e => unless e == Error.domainMismatch.code do throw (IO.userError "wrong key error")
  | .ok _ => throw (IO.userError "unequal space keys were not rejected")

#eval checkContextual

/-- info: 'OpenDP.Dynamic.ffiMeasurementPostprocess_consume_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ffiMeasurementPostprocess_consume_sound

/-- info: 'OpenDP.Dynamic.ffiMeasurePair_self_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ffiMeasurePair_self_diagonal

private def mockToken (i : UInt64) : Value := ffiHostObject 1 (fun () => i)

private def readMockPayload (v : Value) : Value :=
  if ffiHostToken v 1 == some 1 || ffiHostToken v 1 == some 2 then .mk .nat 17 else .mk .nat 0

private def sameRawToken (v : Value) : Bool :=
  decide ((v.first.bind (ffiHostToken · 1)) = (v.second.bind (ffiHostToken · 1)))

-- In the raw observation model, a zero collision mass is incompatible
-- with contract-valid repeated independent use of the same measurement.
example (p r : PackedMeasurement) (made : ffiMeasurePair p p = .ok r)
    (env : Entropy.Stream → Entropy.Session) (opened : NativeSession.Opened g env)
    (v : Value) (x : Domain.Carrier p.input.D) (decoded : p.inputSpace.readMember v = .ok x)
    (fresh : NativeSession.coins {z | ∃ a u,
      ffiMeasureInvoke r v ((env z.2).before z.1) = .ok a u ∧ sameRawToken a = true} = 0) :
    ¬ p.assumptions g := by
  intro sound
  apply ffiMeasurePair_self_diagonal p r made sound env opened v x decoded sameRawToken _ fresh
  intro a
  cases a <;> simp [sameRawToken,Value.pair,Value.first,Value.second]

example : sameRawToken ((mockToken 1).pair (mockToken 2)) = false ∧
    readMockPayload (mockToken 1) = readMockPayload (mockToken 2) := ⟨rfl,rfl⟩

-- Either representation has the same checked consumer contract even though
-- the raw renderers are observably different.
example (i : UInt64) (known : i = 1 ∨ i = 2) :
    HostConsumerContract g (fun _ => pure (some (mockToken i)))
      (fun v => pure (readMockPayload v)) (fun _ => .mk .nat 17) := by
  intro a
  rw [hostPostprocessStep_eq_pure]
  change NativeSession.Local NativeSession.coins g (pure (readMockPayload (mockToken i))) _
  have payload : readMockPayload (mockToken i) = .mk .nat 17 := by
    rcases known with rfl | rfl <;> rfl
  rw [payload]
  exact NativeSession.local_pure _

private def observeMockPair (v : Value) : Value × Value :=
  (readMockPayload (v.first.getD v), readMockPayload (v.second.getD v))

/-- info: 'OpenDP.Dynamic.ffiMeasurePair_projected_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ffiMeasurePair_projected_sound

-- The named pure consumer contract for a renderer is sufficient for both
-- children, even though no raw-token contract is assumed for the renderer.
example (p rendered paired : PackedMeasurement) (f : ForeignIOCallback)
    (made : ffiMeasurementPostprocess p f = .ok rendered)
    (pair : ffiMeasurePair rendered rendered = .ok paired) (builtin : rendered.input.Builtin)
    (parent : p.assumptions g) (finish : Value → Value)
    (callback : HostConsumerContract g f (pure ∘ readMockPayload) finish) :
    Contextual.Sound g (paired.value.postprocess observeMockPair) := by
  have projected : Contextual.Sound g (rendered.value.postprocess readMockPayload) :=
    ffiMeasurementPostprocess_consume_sound p rendered f made g parent _ finish callback
  refine ffiMeasurePair_projected_sound rendered rendered paired pair builtin
    readMockPayload readMockPayload observeMockPair ?_ projected projected
  intro a b
  cases a <;> cases b <;> rfl

private def observeMockList : Value → List Value
  | .list vs => vs.toList.map readMockPayload
  | _ => []

/-- info: 'OpenDP.Dynamic.ffiMeasureCompose_projected_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ffiMeasureCompose_projected_sound

-- Execute the actual packed pair. Its two renderers emit different tokens;
-- the pure observation after both draws reads only the represented payload.
-- This fixture does not establish Local for a real host token registry.
#eval show IO Unit from do
  let issued ← IO.mkRef ([] : List UInt64)
  let render : ForeignIOCallback := fun _ => do
    let i := (← issued.get).length.toUInt64 + 1
    issued.modify (i :: ·)
    return some (mockToken i)
  let rendered ← fromExcept (ffiMeasurementPostprocess native render)
  let paired ← fromExcept (ffiMeasurePair rendered rendered)
  let raw ← fromExcept (← (ffiMeasureInvoke paired (.mk .natList [42])).toBaseIO)
  let (first,second) := observeMockPair raw
  unless (← issued.get) == [2,1] && !sameRawToken raw &&
      first.as .nat == some 17 && second.as .nat == some 17 do
    throw (IO.userError "paired fresh host tokens did not reach the same payload observation")

  issued.set []
  let composed ← fromExcept (ffiMeasureCompose #[rendered, native, rendered])
  let raw ← fromExcept (← (ffiMeasureInvoke composed (.mk .natList [42])).toBaseIO)
  unless (← issued.get) == [2,1] && (observeMockList raw).map (·.as .nat) == [some 17, some 0, some 17] do
    throw (IO.userError "flat composition did not preserve the repeated payload observations")

private def checkContextualSlot : IO Unit := do
  let calls ← IO.mkRef 0
  let callback := ffiMakeExtrinsicMeasurement (space 1) (fun v => do
    calls.modify (· + 1)
    evalHost v) mapHost
  let mixed ← fromExcept (ffiMeasurePair native callback)
  let failing ← fromExcept (ffiMeasurementPostprocess native (fun _ => pure none))
  let slots := Value.mk .f64Array ⟨#[0.0,0.0]⟩
  let composition ← fromExcept (ffiMakeAdaptiveComposition (space 1) (.mk .nat 1) slots slots 0)
  let handle ← fromExcept (← (ffiMeasureInvoke composition (.mk .natList [42])).toBaseIO)
  match ← (ffiQueryableEval handle failing).toBaseIO with
  | .error e => unless e == Error.callback.code do throw (IO.userError "wrong admitted callback error")
  | .ok _ => throw (IO.userError "callback failure did not reach the caller")
  let answer ← fromExcept (← (ffiQueryableEval handle mixed).toBaseIO)
  unless answer.first.bind (·.as .nat) == some 7 && answer.second.bind (·.as .nat) == some 43 do
    throw (IO.userError "the second reservation did not run the mixed request")
  match ← (ffiQueryableEval handle mixed).toBaseIO with
  | .error e => unless e == Error.failedFunction.code do throw (IO.userError "wrong slot denial")
  | .ok _ => throw (IO.userError "fixed composition reused a consumed slot")
  unless (← calls.get) == 1 do
    throw (IO.userError "denied submission ran the host callback")

#eval checkContextualSlot

private def constantOutcome (outcome : Except Error Value) : k.LiveMeasurement (Except Error Value) where
  toProgram := {
    inputDomain := d 1
    inputMetric := .unit
    inputCompatible := trivial
    eval := fun _ => pure outcome
    map := fun _ => .ok zeroCost }
  obligation := fun _ => True
  checked := fun _ _ => ⟨fun _ _ => PMF.pure outcome, fun _ _ => NativeSession.ret outcome, by
    intro x y dx bound hx hy close hm
    cases hm
    exact PrivacyGuarantee.pureDP_sound _ _ _ (MaxDivergence.reflexive _) (MaxDivergence.reflexive _)⟩

#eval show IO Unit from do
  let input := Value.mk .natList [42]
  let good := packOutcomeMeasurement k (constantOutcome (.ok (.mk .nat 7)))
  let bad := packOutcomeMeasurement k (constantOutcome (.error Error.callback))
  let _ ← fromExcept (ffiMeasureMap bad (.mk .nat 1))
  let accepted ← fromExcept (← (ffiMeasureInvoke good input).toBaseIO)
  let declined ← fromExcept (← (ffiMeasureInvoke bad input).toBaseIO)
  unless accepted.first.bind (·.as .bool) == some true &&
      accepted.second.bind (·.as .nat) == some 7 &&
      declined.first.bind (·.as .bool) == some false &&
      declined.second.bind (·.as .nat) == some Error.callback.codeNat do
    throw (IO.userError "the ABI did not preserve the declared outcome and payload")
  let slots := Value.mk .f64Array ⟨#[0.0]⟩
  let composition ← fromExcept (ffiMakeAdaptiveComposition (space 1) (.mk .nat 1) slots slots 0)
  let handle ← fromExcept (← (ffiMeasureInvoke composition input).toBaseIO)
  let observed ← fromExcept (← (ffiQueryableEval handle bad).toBaseIO)
  unless observed.first.bind (·.as .bool) == some false &&
      observed.second.bind (·.as .nat) == some Error.callback.codeNat do
    throw (IO.userError "the queryable did not return the declared outcome")
  match ← (ffiQueryableEval handle good).toBaseIO with
  | .error e => unless e == Error.failedFunction.code do throw (IO.userError "wrong slot denial")
  | .ok _ => throw (IO.userError "declared outcome did not consume the slot")

#eval show IO Unit from do
  let host := ffiMakeExtrinsicMeasurement (space 1) (fun _ => pure (some (.mk .nat 9)))
    (fun _ => some (.mk .guarantee (PrivacyGuarantee.pureDP (Numerics.ofFloat 0.25))))
  let mixed ← fromExcept (ffiMeasurePair native host)
  let meter := ffiMakeOdometer (space 1)
  let handle ← fromExcept (← (ffiOdometerInvoke meter (.mk .natList [42])).toBaseIO)
  for cost in ([1/4, 1/2] : List Rat) do
    let answer ← fromExcept (← (ffiQueryableEval handle mixed).toBaseIO)
    unless answer.first.bind (·.as .nat) == some 7 && answer.second.bind (·.as .nat) == some 9 do
      throw (IO.userError "the odometer did not run the mixed request")
    let .realizedLoss realized ← fromExcept (← (ffiOdometerPrivacyLoss handle (.mk .nat 1)).toBaseIO)
      | throw (IO.userError "the odometer did not return a realized loss")
    unless realized.pureDP == some cost do
      throw (IO.userError "the odometer report did not include exactly the admitted maps")

#eval show IO Unit from do
  let calls ← IO.mkRef 0
  let cost := PrivacyGuarantee.pureDP (Numerics.ofFloat 0.25)
  let callback := ffiMakeExtrinsicMeasurement (space 1) (fun v => do
    calls.modify (· + 1)
    evalHost v) (fun _ => some (.mk .guarantee cost))
  let mixed ← fromExcept (ffiMeasurePair native callback)
  let distance := Value.mk .nat 1
  let root ← fromExcept (ffiMakeScalarPrivacyFilter (ffiMakeOdometer (space 1)) distance
    (0.75 : Float).toBits (0.0 : Float).toBits 0)
  let slots := Value.mk .f64Array ⟨#[0.25]⟩
  let deltas := Value.mk .f64Array ⟨#[0.0]⟩
  let child ← fromExcept (ffiMakeAdaptiveComposition (space 1) distance slots deltas 0)
  let filterChild ← fromExcept (ffiMakeScalarPrivacyFilter (ffiMakeOdometer (space 1)) distance
    (0.25 : Float).toBits (0.0 : Float).toBits 0)
  let parent ← fromExcept (← (ffiMeasureInvoke root (.mk .natList [42])).toBaseIO)
  let first ← fromExcept (← (ffiQueryableEval parent child).toBaseIO)
  let direct ← fromExcept (← (ffiQueryableEval parent mixed).toBaseIO)
  unless direct.first.bind (·.as .nat) == some 7 && direct.second.bind (·.as .nat) == some 43 do
    throw (IO.userError "the root did not run its direct live submission")
  let second ← fromExcept (← (ffiQueryableEval parent filterChild).toBaseIO)
  let expectDenial (handle : Value) (request : PackedMeasurement) : IO Unit := do
    match ← (ffiQueryableEval handle request).toBaseIO with
    | .error e => unless e == Error.failedFunction.code do throw (IO.userError "wrong routed denial")
    | .ok _ => throw (IO.userError "routed budget allowed an extra submission")
  expectDenial parent child
  expectDenial parent mixed
  for handle in [second,first] do
    let answer ← fromExcept (← (ffiQueryableEval handle mixed).toBaseIO)
    unless answer.first.bind (·.as .nat) == some 7 && answer.second.bind (·.as .nat) == some 43 do
      throw (IO.userError "the routed child did not use the live callback and its stored input")
    expectDenial handle mixed
  unless (← calls.get) == 3 do
    throw (IO.userError "a root or routed denial ran the callback")
  let .realizedLoss realized ← fromExcept (← (ffiOdometerPrivacyLoss parent distance).toBaseIO)
    | throw (IO.userError "the parent did not return a realized loss")
  unless realized.pureDP == some (3/4) do
    throw (IO.userError "the parent did not account for its direct release and two child starts")

#eval show IO Unit from do
  let calls ← IO.mkRef 0
  let grid := #[Numerics.ofFloat 2]
  let bounds : Vector Rat grid.size := ⟨#[1/4], rfl⟩
  let cost := PrivacyGuarantee.symmetric {renyi := some (renyiCapTable grid bounds).representation}
  let request := ffiMakeExtrinsicMeasurement (space 1) (fun v => do
    calls.modify (· + 1)
    evalHost v) (fun _ => some (.mk .guarantee cost))
  let distance := Value.mk .nat 1
  let floats (a : Array Float) := Value.mk .f64Array ⟨a⟩
  let exact (orders caps : Array Float) := ffiMakeExactRDPFilter (ffiMakeOdometer (space 1)) distance
    (floats orders) (floats caps) (0.0 : Float).toBits
  let root ← fromExcept (exact #[2.0] #[0.75])
  let unsupported ← fromExcept (ffiMakeAdaptiveRenyi (space 1) distance (floats #[0.25]) (floats #[0.0])
    (4.0 : Float).toBits)
  let fixed ← fromExcept (ffiMakeAdaptiveRenyi (space 1) distance (floats #[0.25]) (floats #[0.0])
    (2.0 : Float).toBits)
  let wider ← fromExcept (exact #[2.0, 4.0] #[0.25, 0.25])
  let filter ← fromExcept (exact #[2.0] #[0.25])
  let parent ← fromExcept (← (ffiMeasureInvoke root (.mk .natList [42])).toBaseIO)
  let deny (h : Value) (p : PackedMeasurement) : IO Unit := do
    match ← (ffiQueryableEval h p).toBaseIO with
    | .error e => unless e == Error.failedFunction.code do throw (IO.userError "wrong Rényi denial")
    | .ok _ => throw (IO.userError "Rényi filter admitted an unsupported or over-budget request")
  let release (h : Value) : IO Unit := do
    let v ← fromExcept (← (ffiQueryableEval h request).toBaseIO)
    unless v.as .nat == some 43 do throw (IO.userError "routed Rényi request used the wrong input")
  deny parent unsupported
  deny parent wider
  let fixedHandle ← fromExcept (← (ffiQueryableEval parent fixed).toBaseIO)
  release parent
  let filterHandle ← fromExcept (← (ffiQueryableEval parent filter).toBaseIO)
  deny parent request
  for h in [filterHandle, fixedHandle] do
    release h
    deny h request
  unless (← calls.get) == 3 do throw (IO.userError "a Rényi denial invoked the host callback")

private def checkCountedFFI : IO Unit := do
  let calls ← IO.mkRef 0
  let callback := ffiMakeExtrinsicMeasurement (space 1) (fun x => do
    calls.modify (· + 1)
    evalHost x) mapHost
  let mixed ← fromExcept (ffiMeasurePair native callback)
  let mean := (2.0 : Float).toBits
  let eta := (0.0 : Float).toBits
  let threshold := (7.0 : Float).toBits
  let input := Value.mk .natList [42]
  for distribution in [0, 1] do
    let best ← fromExcept (ffiSelectPrivateCandidateBest mixed mean eta distribution)
    let first ← fromExcept (ffiSelectPrivateCandidateAtLeast mixed mean threshold eta distribution)
    for (m, early) in [(best, false), (first, true)] do
      let _ ← fromExcept (ffiMeasureMap m (.mk .nat 1))
      calls.set 0
      let .optional result ← fromExcept (← (ffiMeasureInvoke m input).toBaseIO)
        | throw (IO.userError "counted selection did not return an optional candidate")
      let n ← calls.get
      match result with
      | none =>
        unless distribution == 1 && n == 0 do
          throw (IO.userError "empty counted selection did not correspond to a zero Poisson count")
      | some hit =>
        unless hit.second.bind (·.as .nat) == some 43 && n > 0 && (!early || n == 1) do
          throw (IO.userError "counted selection did not return the expected mixed candidate")

#eval checkCountedFFI

/-- Use a fixed count so this exercises the production loop without depending
    on a randomly chosen number of trials. The callback log is a test probe, not
    an assumption that these scripted draws satisfy the host contract. -/
private def checkCountedDriver : IO Unit := do
  let calls ← IO.mkRef 0
  let child := ffiMakeExtrinsicMeasurement (space 1) (fun _ => do
    let i ← calls.get
    calls.set (i+1)
    return some (Value.pair (.mk .nat (if i == 0 then 1 else 2)) (mockToken i.toUInt64))) mapHost
  let input ← fromExcept ((child.inputSpace.readMember (.mk .natList [42])).mapError Error.code)
  let run (count : Nat) (threshold : Option Float) : IO (Option Value) := do
    let out ← (runRelease (countedCandidateRelease (child.value.eval input)
      (Compact.Sampler.pure count) threshold)).toBaseIO
    fromExcept (out.mapError Error.code)
  let empty ← run 0 none
  unless empty.isNone && (← calls.get) == 0 do
    throw (IO.userError "counted selection drew a candidate at count zero")
  let first ← run 3 (some 2.0)
  unless (first.bind (·.second) |>.bind (ffiHostToken · 1)) == some 1 && (← calls.get) == 2 do
    throw (IO.userError "counted selection did not stop at the first passing candidate")
  calls.set 0
  let best ← run 3 none
  unless (best.bind (·.second) |>.bind (ffiHostToken · 1)) == some 2 && (← calls.get) == 3 do
    throw (IO.userError "counted maximum did not keep the latest tied candidate")
  let payload (v : Value) := v.second.map readMockPayload
  unless (projectCandidateOutput payload (.optional first) |>.join.bind (·.as .nat)) == some 17 &&
      (projectCandidateOutput payload (.optional best) |>.join.bind (·.as .nat)) == some 17 do
    throw (IO.userError "counted selection exposed a token distinction in the payload observation")

#eval checkCountedDriver

/-- info: 'OpenDP.Dynamic.ffiSelectPrivateCandidateBest_poisson_projected_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ffiSelectPrivateCandidateBest_poisson_projected_sound

/-- info: 'OpenDP.Dynamic.ffiSelectPrivateCandidateAtLeast_poisson_projected_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ffiSelectPrivateCandidateAtLeast_poisson_projected_sound

/-- info: 'OpenDP.Dynamic.PackedMeasurement.selectNegativeBinomialCandidate_projected_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PackedMeasurement.selectNegativeBinomialCandidate_projected_sound

/-- info: 'OpenDP.Dynamic.PackedMeasurement.selectSingleCandidate_projected_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PackedMeasurement.selectSingleCandidate_projected_sound

-- Compose the renderer contract with a successful single-draw ABI build.
-- The renderer need not satisfy the stronger raw-token contract.
example (p r s : PackedMeasurement) (render : ForeignIOCallback)
    (rendered : ffiMeasurementPostprocess p render = .ok r) (parent : p.assumptions g)
    (finish : Value → Option (Float × Value))
    (callback : HostConsumerContract g render (fun a => pure (projectScoredCandidate readMockPayload a)) finish)
    (mean eta : UInt64) (decoded : Model.toRat? (Numerics.ofFloat (Float.ofBits mean)) = some 1)
    (e : Rat) (decodedEta : Model.toRat? (Numerics.ofFloat (Float.ofBits eta)) = some e)
    (etaRange : -1 < e ∧ e ≤ 1) (made : ffiSelectPrivateCandidateBest r mean eta 0 = .ok s) :
    s.ProjectedCandidateSound g readMockPayload :=
  r.selectSingleCandidate_projected_sound s _ _ none e decoded decodedEta etaRange rfl
    (ffiSelectPrivateCandidateBest_ok r s mean eta 0 made) g readMockPayload
    (ffiMeasurementPostprocess_projectedScored p r render rendered g parent readMockPayload finish callback)

-- A successful negative-binomial ABI build supplies its actual count plan;
-- the caller does not choose a different plan to justify the map.
example (p r : PackedMeasurement) (mean threshold eta : UInt64) (m e t : Rat)
    (decoded : Model.toRat? (Numerics.ofFloat (Float.ofBits mean)) = some m) (valid : 1 < m)
    (decodedEta : Model.toRat? (Numerics.ofFloat (Float.ofBits eta)) = some e)
    (etaRange : -1 < e ∧ e ≤ 1) (counted : e ≠ 1)
    (finite : Model.toRat? (Numerics.ofFloat (Float.ofBits threshold)) = some t)
    (made : ffiSelectPrivateCandidateAtLeast p mean threshold eta 0 = .ok r)
    (child : p.ProjectedScoredSound g readMockPayload) : r.ProjectedCandidateSound g readMockPayload :=
  p.selectNegativeBinomialCandidate_projected_sound r _ _ _ m e decoded valid decodedEta etaRange
    (by simp [finite]) (Or.inl counted) (ffiSelectPrivateCandidateAtLeast_ok p r mean threshold eta 0 made)
    g readMockPayload child

/-- info: 'OpenDP.Dynamic.ffiSelectPrivateCandidateAtLeast_geometric_projected_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ffiSelectPrivateCandidateAtLeast_geometric_projected_sound

-- No private law on the renderer's raw tokens is needed across retries.
example (p r s : PackedMeasurement) (render : ForeignIOCallback)
    (rendered : ffiMeasurementPostprocess p render = .ok r) (parent : p.assumptions g)
    (finish : Value → Option (Float × Value))
    (callback : HostConsumerContract g render (fun a => pure (projectScoredCandidate readMockPayload a)) finish)
    (mean threshold eta : UInt64) (m t : Rat)
    (decoded : Model.toRat? (Numerics.ofFloat (Float.ofBits mean)) = some m) (valid : 1 < m)
    (decodedEta : Model.toRat? (Numerics.ofFloat (Float.ofBits eta)) = some 1)
    (finite : Model.toRat? (Numerics.ofFloat (Float.ofBits threshold)) = some t)
    (made : ffiSelectPrivateCandidateAtLeast r mean threshold eta 0 = .ok s) :
    s.ProjectedCandidateSound g readMockPayload :=
  ffiSelectPrivateCandidateAtLeast_geometric_projected_sound r s mean threshold eta m t decoded valid decodedEta
    finite made g readMockPayload
    (ffiMeasurementPostprocess_projectedScored p r render rendered g parent readMockPayload finish callback)

private def checkRetryDriver : IO Unit := do
  let calls ← IO.mkRef 0
  let trial : Release (Sum Nat Unit) := fun h c => do
    let (_,d) ← samplerRelease Compact.Sampler.byte h c
    let n ← calls.get
    calls.set (n+1)
    return (if n == 0 then .inr () else .inl n,d)
  let out ← (runRelease (retryRelease trial)).toBaseIO
  let answer ← fromExcept (out.mapError Error.code)
  unless answer == 1 && (← calls.get) == 2 do
    throw (IO.userError "retry did not run one more trial after a rejected release")

#eval checkRetryDriver

private def checkProjectedGeometricDriver : IO Unit := do
  let h ← Entropy.openSource
  let stop := Compact.Sampler.byte.map (· == 1)
  let draw := samplerRelease (Compact.Sampler.byte.map fun n =>
    Value.pair (.mk .nat n.val) (mockToken n.val.toUInt64))
  let project (a : Value) := (a.second.bind fun token => (readMockPayload token).as .nat).getD 0
  let release := Option.map project <$> geometricCandidateRelease draw stop (2.0 : Float)
  -- First trial rejects and continues. The second passes even with a true
  -- stop bit. The sentinel proves there was no extra logical draw.
  let (hit,rest) ← fromExcept ((← (release h (Compact.cursor [0,1,1,2,7])).toBaseIO).mapError Error.code)
  unless hit == some 17 && rest.view == [7] do
    throw (IO.userError "projected geometric retry changed acceptance or cursor")
  let (miss,rest) ← fromExcept ((← (release h (Compact.cursor [1,1,7])).toBaseIO).mapError Error.code)
  unless miss.isNone && rest.view == [7] do
    throw (IO.userError "stopped geometric rejection did not return none")

#eval checkProjectedGeometricDriver
