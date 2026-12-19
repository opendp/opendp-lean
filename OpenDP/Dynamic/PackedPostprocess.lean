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

/-- The actual one-shot return admits discrete integration. A privacy
    bound on point masses alone is not an observation certificate. -/
def PackedMeasurement.NativeReleaseFibers (m : PackedMeasurement) : Prop :=
  ∀ (v : Value) (x : Domain.Carrier m.input.D), m.inputSpace.readMember v = .ok x →
    ∀ s : Entropy.Session,
      (∀ᵐ ω ∂Entropy.iid, Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω)) →
      Entropy.DiscreteObservation (fun ω a => ∃ u, ffiMeasureInvoke m v (s.before ω) = .ok a u)

theorem PackedMeasurement.nativeReleaseFibers_of_refines (m : PackedMeasurement)
    {p : m.input.VerifiedMeas Value} (hp : m.input.MeasurementRefines m.value p) :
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
  let r := PackedMeasurement.withoutSamplerCertificate p.input (p.hostPostprocessValue f) false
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
