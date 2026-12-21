module

public import OpenDP.Dynamic.PackedStartupLaw
import all OpenDP.Dynamic.Core

@[expose] public section

open MeasureTheory

namespace OpenDP.Dynamic

set_option warningAsError true

local instance postDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance postMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance postSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

private theorem projected_rekey {k l : SpaceKey} (key : k = l) {m : k.Meas Value}
    {g : NativeSession.Guard} {observe : Value → A} (h : Contextual.Sound g (m.postprocess observe)) :
    Contextual.Sound g ((show l.Meas Value from key ▸ m).postprocess observe) := by
  cases key
  exact h

/-- Two uses of a raw one-shot contract at the same input must assign
    positive mass to a diagonal hit. An ABI pair that always returns
    observably distinct representations cannot satisfy that contract,
    even if those representations decode to the same public payload. -/
theorem ffiMeasurePair_self_diagonal (p r : PackedMeasurement)
    (made : ffiMeasurePair p p = .ok r) {g : NativeSession.Guard} (sound : p.assumptions g)
    (env : Entropy.Stream → Entropy.Session) (opened : NativeSession.Opened g env)
    (v : Value) (x : Domain.Carrier p.input.D) (decoded : p.inputSpace.readMember v = .ok x)
    (test : Value → Bool) (diagonal : ∀ a : Value, test (a.pair a) = true) :
    NativeSession.coins {z | ∃ a u, ffiMeasureInvoke r v ((env z.2).before z.1) = .ok a u ∧
      test a = true} ≠ 0 := by
  have built : p.pair p = .ok r := mapError_ok made
  obtain ⟨key,out,eval,_⟩ := p.pair_execution p r built
  have space := p.pair_inputSpace p r built
  have read := readMember_rekey r p.inputSpace space out v x decoded
  have member := (PackedSpace.readMember_sound p.inputSpace v x decoded).2
  obtain ⟨law,realizes,_⟩ := (p.valid g sound).2
  let q := law x member
  let joint := q.bind fun a => q.bind fun b => PMF.pure (a.pair b)
  have run : NativeSession.Realizes (NativeSession.observe NativeSession.coins g)
      (do let a ← p.value.eval x; let b ← p.value.eval x; pure (a.pair b)) joint :=
    NativeSession.seq (realizes x member) fun a =>
      NativeSession.seq (realizes x member) fun b => NativeSession.ret (a.pair b)
  have actual := eval x
  rw [eval_rekey] at actual
  have effect : r.value.eval (out.symm ▸ x) =
      (do let a ← p.value.eval x; let b ← p.value.eval x; pure (a.pair b)) := by
    have := NativeSession.releaseLawfulMonad
    simpa only [Internal.MeasurementProgram.postprocess, Internal.MeasurementProgram.pairUnchecked,
      map_eq_pure_bind, NativeSession.release_bind_assoc, pure_bind] using actual
  have event : {z : NativeSession.Sources | ∃ a u,
      ffiMeasureInvoke r v ((env z.2).before z.1) = .ok a u ∧ test a = true} =
      NativeSession.event env (r.value.eval (out.symm ▸ x)) test := by
    ext z
    exact exists_congr (fun a => exists_congr (fun u =>
      and_congr_left' (ffiMeasureInvoke_ok r v _ read _ u a)))
  rw [event,effect,NativeSession.actual_law opened run]
  obtain ⟨a,ha⟩ := q.support_nonempty
  exact (PMF.mem_support_map_iff _ _ _).mpr
    ⟨a.pair a,(PMF.mem_support_bind_iff _ _ _).mpr ⟨a,ha,
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨a,ha,(PMF.mem_support_pure_iff _ _).mpr rfl⟩⟩,diagonal a⟩

/-- Pure payload observations can be deferred until after the actual ABI
    pair. Each child must realize its own projected law contextually; a
    terminal-only payload agreement does not justify running the next child.
    The combined observation sees neither token identity nor the return world. -/
theorem ffiMeasurePair_projected_sound {A B : Type} (p q r : PackedMeasurement)
    (made : ffiMeasurePair p q = .ok r) (builtin : q.input.Builtin) {g : NativeSession.Guard}
    (left : Value → A) (right : Value → B) (observePair : Value → A × B)
    (observes : ∀ a b : Value, observePair (a.pair b) = (left a,right b))
    (hp : Contextual.Sound g (p.value.postprocess left))
    (hq : Contextual.Sound g (q.value.postprocess right)) :
    Contextual.Sound g (r.value.postprocess observePair) := by
  have built : p.pair q = .ok r := mapError_ok made
  unfold PackedMeasurement.pair at built
  split at built <;> try contradiction
  rename_i key
  dsimp only at built
  split at built <;> cases built
  rename_i checked
  obtain ⟨hd,hm⟩ := q.input.checkDescriptors_sound builtin.1 builtin.2 _ _ _ _ checked
  refine Contextual.transferSound (Contextual.pairSound (projected_rekey key hp) hq hd hm) rfl rfl ?_ ?_
  · funext x
    have := NativeSession.releaseLawfulMonad
    simp only [Contextual.postprocess,Contextual.pair,Internal.MeasurementProgram.postprocess,
      Internal.MeasurementProgram.pairUnchecked,NativeSession.release_bind_assoc,
      pure_bind,observes]
  · intro d b h
    exact ⟨b,h,fun _ _ => id⟩

private theorem projectTraversal (run : X → Release Value) (observe : Value → A) (xs : List X) :
    (xs.mapM run >>= fun values => pure (values.map observe)) =
      xs.mapM (fun x => run x >>= fun a => pure (observe a)) := by
  have := NativeSession.releaseLawfulMonad
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mapM_cons, NativeSession.release_bind_assoc, pure_bind, List.map_cons, ← ih]

/-- A positional payload observation of the actual flat ABI result has the
    composed law when every operand contextually realizes its payload.
    Repeated operands are observed at every occurrence in execution order. -/
theorem ffiMeasureCompose_projected_sound {A : Type} (ps : Array PackedMeasurement) (r : PackedMeasurement)
    (made : ffiMeasureCompose ps = .ok r) (builtin : r.input.Builtin) {g : NativeSession.Guard}
    (observe : Value → A) (observeList : Value → List A)
    (observes : ∀ values, observeList (.list values) = values.toList.map observe)
    (sound : ∀ p ∈ ps.toList, Contextual.Sound g (p.value.postprocess observe)) :
    Contextual.Sound g (r.value.postprocess observeList) := by
  have built : PackedMeasurement.compose ps.toList = .ok r := mapError_ok made
  generalize ps.toList = operands at built sound
  cases operands with
  | nil => contradiction
  | cons first rest =>
    unfold PackedMeasurement.compose at built
    dsimp only at built
    split at built <;> try contradiction
    rename_i ms collected
    split at built <;> try contradiction
    rename_i sameDomain
    split at built <;> cases built
    rename_i sameMetric
    let project (m : first.input.Meas Value) := m.postprocess observe
    have projected : Contextual.Sound g (Internal.MeasurementProgram.composeUnchecked first.value.inputDomain
        first.value.inputMetric first.value.inputCompatible (ms.map project) id) := by
      apply Contextual.composeSound
      intro m hm
      obtain ⟨child,hchild,rfl⟩ := List.mem_map.mp hm
      obtain ⟨operand,hoperand,rekeyed⟩ := mapM_ok_mem collected hchild
      obtain ⟨key,heq⟩ := PackedMeasurement.rekey_ok rekeyed
      refine ⟨first.input.sameDomain_sound builtin.1 _ _ (List.all_eq_true.mp sameDomain _ hchild),
        first.input.sameMetric_sound builtin.2 _ _ (List.all_eq_true.mp sameMetric _ hchild),?_⟩
      rw [heq]
      exact projected_rekey key (sound operand hoperand)
    refine Contextual.transferSound projected rfl rfl ?_ ?_
    · funext x
      have := NativeSession.releaseLawfulMonad
      simp only [Internal.MeasurementProgram.composeUnchecked, Internal.MeasurementProgram.postprocess,
        NativeSession.release_bind_assoc, pure_bind, observes, List.mapM_map, id_eq]
      exact projectTraversal (fun m => (m : first.input.Meas Value).eval x) observe ms
    · intro d bound h
      refine ⟨bound,?_,fun _ _ => id⟩
      change compositionGuaranteeM (fun m : first.input.Meas A => m.map d) (ms.map project) = .ok bound
      rw [compositionGuaranteeM_map]
      exact h

/-- The actual one-shot return admits discrete integration. A privacy
    bound on point masses alone is not an observation certificate. -/
def PackedMeasurement.NativeReleaseFibers (m : PackedMeasurement) : Prop :=
  ∀ (v : Value) (x : Domain.Carrier m.input.D), m.inputSpace.readMember v = .ok x →
    ∀ s : Entropy.Session,
      (∀ᵐ ω ∂Entropy.iid, Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω)) →
      Entropy.DiscreteObservation (fun ω a => ∃ u, ffiMeasureInvoke m v (s.before ω) = .ok a u)

theorem PackedMeasurement.nativeReleaseFibers_of_refines (m : PackedMeasurement)
    {p : m.input.SamplerMeas Value} (hp : m.input.MeasurementRefines m.value p) :
    m.NativeReleaseFibers := by
  intro v x hx s source
  have member := (PackedSpace.readMember_sound m.inputSpace v x hx).2
  change Domain.member m.value.inputDomain x at member
  rw [hp.domain] at member
  simpa only [ffiMeasureInvoke_ok m v x hx] using
    Entropy.runRelease_discrete (hp.eval x) (p.normalized x member) s source

/-- The only terminal callback premise concerns the callback's own
    result on a successful return of its parent. It must agree with one
    function of the observed value, not depend on the input or world.
    No equality of world tokens, sampler framing, or new privacy map is
    claimed by this premise. -/
def PackedMeasurement.TerminalCallback (p : PackedMeasurement) (f : ForeignIOCallback)
    (finish : Value → Value) : Prop :=
  ∀ v w a u, ffiMeasureInvoke p v w = .ok a u → ∃ t, f a u = .ok (some (finish a)) t

/-- The actual exported postprocessor preserves the whole successful
    decoded privacy map and pushes the actual observable law forward.
    This statement applies even when postprocessing is noninjective, and
    does not condition away failed callback invocations. -/
theorem ffiMeasurementPostprocess_native (p r : PackedMeasurement) (f : ForeignIOCallback)
    (made : ffiMeasurementPostprocess p f = .ok r)
    (privacy : p.NativeReleaseContract) (fibers : p.NativeReleaseFibers)
    (finish : Value → Value) (callback : p.TerminalCallback f finish) :
    r.NativeReleaseContract ∧ r.NativeReleaseFibers := by
  unfold ffiMeasurementPostprocess at made
  cases hi : p.interactive <;> simp [hi,Bind.bind,Except.bind,throw,Pure.pure,Except.pure,Except.mapError] at made
  subst r
  let r := p.withHostPostprocess f
  change r.NativeReleaseContract ∧ r.NativeReleaseFibers
  have render (v : Value) (x : Domain.Carrier p.input.D) (hx : p.inputSpace.readMember v = .ok x)
      (s : Entropy.Session)
      (source : ∀ᵐ ω ∂Entropy.iid, Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω)) :
      Entropy.DiscreteObservation (fun ω b => ∃ u, ffiMeasureInvoke r v (s.before ω) = .ok b u) ∧
        nativeReleaseLaw r v s = (nativeReleaseLaw p v s).push finish := by
    have rx : r.inputSpace.readMember v = .ok x := hx
    let obs m (ω : Entropy.Stream) (a : Value) := ∃ u, ffiMeasureInvoke m v (s.before ω) = .ok a u
    change Entropy.DiscreteObservation (obs r) ∧ (fun b => Entropy.iid {ω | obs r ω b}) =
      Law.push (fun a => Entropy.iid {ω | obs p ω a}) finish
    apply Entropy.DiscreteObservation.render (obs p) (fibers v x hx s source) finish (obs r)
    · rintro ω a b ⟨u,first⟩ ⟨t,second⟩
      rw [first] at second
      cases second
      rfl
    · apply Filter.Eventually.of_forall
      intro ω b
      simp only [obs,ffiMeasureInvoke_ok r v x rx,ffiMeasureInvoke_ok p v x hx]
      change (∃ t, runRelease (p.value.eval x >>= hostPostprocessStep f) (s.before ω) = .ok b t) ↔ _
      rw [runRelease_hostPostprocess]
      cases he : runRelease (p.value.eval x) (s.before ω) with
      | error e u => simp
      | ok a u =>
        obtain ⟨t,ht⟩ := callback v (s.before ω) a u ((ffiMeasureInvoke_ok p v x hx _ _ _).mpr he)
        simp [ht,eq_comm]
  refine ⟨?_,fun v x hx s source => (render v x hx s source).1⟩
  intro v w d x y raw hx hy hd close sx sy sourceX sourceY
  obtain ⟨g,mapped,holds,probX,probY⟩ := privacy v w d x y raw hx hy hd close sx sy sourceX sourceY
  rw [(render v x hx sx sourceX).2,(render w y hy sy sourceY).2]
  exact ⟨g,mapped,g.push_sound _ _ finish holds probX probY,
    Law.push_probability _ probX finish,Law.push_probability _ probY finish⟩

/-- A renderer and a particular consumer, taken together, must act like
    one deterministic function of the parent's result and restore the session
    invariant. The intermediate host token need not itself have a fixed law.
    This premise does not license a different consumer or observing the token. -/
def HostConsumerContract {B : Type} (g : NativeSession.Guard) (f : ForeignIOCallback)
    (consume : Value → Release B) (finish : Value → B) : Prop :=
  ∀ a, NativeSession.Local NativeSession.coins g
    (hostPostprocessStep f a >>= consume) (PMF.pure (finish a))

/-- Keep the advertised map for the actual packed renderer followed by this
    consumer. The contextual guarantee starts again at the consumer's output;
    it does not imply `r.assumptions` for the raw intermediate result. -/
theorem ffiMeasurementPostprocess_consume_sound {B : Type} (p r : PackedMeasurement)
    (f : ForeignIOCallback) (made : ffiMeasurementPostprocess p f = .ok r)
    (g : NativeSession.Guard) (parent : p.assumptions g)
    (consume : Value → Release B) (finish : Value → B)
    (callback : HostConsumerContract g f consume finish) :
    Contextual.Sound g ({r.value with eval := fun x => r.value.eval x >>= consume} :
      Contextual.EvalMeasurement r.input.D r.input.M B) := by
  unfold ffiMeasurementPostprocess at made
  cases hi : p.interactive <;> simp [hi,Bind.bind,Except.bind,throw,Pure.pure,Except.pure,Except.mapError] at made
  subst r
  have sound := Contextual.postprocessWithSound (p.valid g parent).2 finish
    (fun a => hostPostprocessStep f a >>= consume) (fun a => NativeSession.of_local (callback a))
  change Contextual.Sound g ({p.value with eval := fun x => (p.value.eval x >>= hostPostprocessStep f) >>= consume} :
    Contextual.EvalMeasurement p.input.D p.input.M B)
  simpa only [NativeSession.release_bind_assoc] using sound

/-- A renderer checked together with a pure scored-payload observer supplies
    exactly the child contract used by projected candidate selection. -/
theorem ffiMeasurementPostprocess_projectedScored {B : Type} (p r : PackedMeasurement)
    (f : ForeignIOCallback) (made : ffiMeasurementPostprocess p f = .ok r)
    (g : NativeSession.Guard) (parent : p.assumptions g) (project : Value → B)
    (finish : Value → Option (Float × B))
    (callback : HostConsumerContract g f (fun a => pure (projectScoredCandidate project a)) finish) :
    r.ProjectedScoredSound g project :=
  ffiMeasurementPostprocess_consume_sound p r f made g parent _ finish callback

/-- The checked constructor provides the native contract and discrete
    fibers even for descriptors outside the legacy `Builtin` fast path. -/
theorem PackedMeasurement.postprocessVerifiedCallback_contract (p : PackedMeasurement)
    (f : ForeignIOCallback) (finish : Value → Value)
    (parent : ∃ m, p.input.MeasurementRefines p.value m)
    (callback : ∀ a, Release.Refines (hostPostprocessStep f a) (Compact.Sampler.pure (finish a))) :
    let r := p.postprocessVerifiedCallback f finish parent callback
    r.NativeReleaseContract ∧ r.NativeReleaseFibers := by
  obtain ⟨m,hm⟩ := parent
  let refines := p.hostPostprocessValue_refines f hm finish callback
  exact ⟨PackedMeasurement.native_privacy_of_refines _ refines,
    PackedMeasurement.nativeReleaseFibers_of_refines _ refines⟩

end OpenDP.Dynamic
