module

public import OpenDP.Dynamic.ObservationDefinitions
public import OpenDP.Dynamic.Reporting
public import OpenDP.Samplers.EntropyLaw
import all OpenDP.Dynamic.Core

@[expose] public section

open scoped ENNReal
open MeasureTheory

set_option warningAsError true

namespace OpenDP.Dynamic

local instance entropyLawDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance entropyLawMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance entropyLawSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

private theorem runRelease_transfer (r : Release A) (p : Compact.Sampler A) (s : Entropy.Session)
    (source : ∀ᵐ ω ∂Entropy.iid, Entropy.openSource (s.before ω) = .ok (s.handle ω) (s.after ω))
    (fresh : (∀ᵐ ω ∂Entropy.iid, ∃ a d u, r (s.handle ω) (Compact.cursor []) (s.after ω) = .ok (a,d) u) ∧
      ∀ a, Entropy.iid {ω | ∃ d u, r (s.handle ω) (Compact.cursor []) (s.after ω) = .ok (a,d) u} = p.law a) :
    (∀ᵐ ω ∂Entropy.iid, ∃ a u, runRelease r (s.before ω) = .ok a u) ∧
    ∀ a, Entropy.iid {ω | ∃ u, runRelease r (s.before ω) = .ok a u} = p.law a := by
  have eq (ω : Entropy.Stream) (h : Entropy.openSource (s.before ω) = .ok (s.handle ω) (s.after ω))
      (a : A) : (∃ u, runRelease r (s.before ω) = .ok a u) ↔
        (∃ d u, r (s.handle ω) (Compact.cursor []) (s.after ω) = .ok (a,d) u) := by
    rw [runRelease_open r _ _ _ h]
    cases e : r (s.handle ω) (Compact.cursor []) (s.after ω) with
    | error err u => simp
    | ok z u =>
      obtain ⟨b,d⟩ := z
      simp
  constructor
  · filter_upwards [source, fresh.1] with ω hω ⟨a,d,u,he⟩
    exact ⟨a,(eq ω hω a).mpr ⟨d,u,he⟩⟩
  · intro a
    have heq : {ω | ∃ u, runRelease r (s.before ω) = .ok a u} =ᵐ[Entropy.iid]
        {ω | ∃ d u, r (s.handle ω) (Compact.cursor []) (s.after ω) = .ok (a,d) u} :=
      source.mono (fun ω h => eq ω h a)
    rw [measure_congr heq]
    exact fresh.2 a

/-- The distributional interpretation of a native release uses a fresh
    ideal entropy session. This is not a law conditioned on IO success. -/
theorem runRelease_law {r : Release A} {p : Compact.Sampler A}
    (hr : Release.Refines r p) (hn : p.Normalized) (s : Entropy.Session)
    (source : ∀ᵐ ω ∂Entropy.iid, Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω)) :
    (∀ᵐ ω ∂Entropy.iid, ∃ a u, runRelease r (s.before ω) = .ok a u) ∧
    ∀ a, Entropy.iid {ω | ∃ u, runRelease r (s.before ω) = .ok a u} = p.law a :=
  runRelease_transfer r p s (source.mono fun _ h => h.1)
    (Entropy.Follows.law r p.logical hr.follows p.logical_causal hn
      s.handle s.after s.atOffset (source.mono fun _ h => h.2))

/-- Transfer a representation invariant at the entropy read offsets to the
    actual release return world. The sampler reaches a completed trace
    almost surely under the same source premise as `runRelease_law`. -/
theorem runRelease_frame_of_offsets {r : Release A} {p : Compact.Sampler A}
    (hr : r.Refines p) (hn : p.Normalized) (s : Entropy.Session)
    (source : ∀ᵐ ω ∂Entropy.iid, Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω))
    (P : Entropy.Stream → Void IO.RealWorld → Prop)
    (offsets : ∀ᵐ ω ∂Entropy.iid, ∀ k u, s.atOffset ω k u → P ω u) :
    ∀ᵐ ω ∂Entropy.iid, P ω (resultWorld (runRelease r (s.before ω))) := by
  filter_upwards [source,offsets,Entropy.ae_trace p.logical p.logical_causal hn] with
    ω ⟨opened,reads,zero⟩ keep ⟨a,t,ht⟩
  obtain ⟨d,u,k,call,_,_,atK⟩ := hr.follows _ _ _ reads 0 0 (Compact.cursor [])
    (s.after ω) ⟨le_rfl,by simp⟩ zero a t ht
  rw [runRelease_open _ _ _ _ opened,call]
  exact keep k u atK

/-- A finite-prefix source for a release, including prefetch. -/
def _root_.OpenDP.Entropy.Session.OpensForAt (s : Entropy.Session) (p : Sampling.Tape A) (cap : Nat)
    (ω : Entropy.Stream) : Prop :=
    Entropy.openSource (s.before ω) = .ok (s.handle ω) (s.after ω) ∧ s.atOffset ω 0 (s.after ω) ∧
    ∀ a (t : Sampling.Trace p a), ω ∈ Entropy.cylinder t.val →
      Entropy.RefillsWithin (s.handle ω) ω (s.atOffset ω) cap (Entropy.readHorizon cap t.val.length 0)

def _root_.OpenDP.Entropy.Session.OpensFor (s : Entropy.Session) (p : Sampling.Tape A) (cap : Nat) : Prop :=
  ∀ᵐ ω ∂Entropy.iid, s.OpensForAt p cap ω

/-- Record the physical refill grid without changing the native open,
    the handle, or any complete world. This is a proof-side invariant. -/
def _root_.OpenDP.Entropy.Session.aligned4096 (s : Entropy.Session) : Entropy.Session :=
  {s with atOffset := fun ω k w => s.atOffset ω k w ∧ k % 4096 = 0}

/-- Readiness for a driver whose refills all request 4096 bytes. Short
    primitive reads inside each refill are still allowed. -/
def _root_.OpenDP.Entropy.Session.OpensRounded4096At (s : Entropy.Session)
    (p : Sampling.Tape A) (ω : Entropy.Stream) : Prop :=
  Entropy.openSource (s.before ω) = .ok (s.handle ω) (s.after ω) ∧ s.atOffset ω 0 (s.after ω) ∧
  ∀ a (t : Sampling.Trace p a), ω ∈ Entropy.cylinder t.val →
    Entropy.RefillsWithin (s.handle ω) ω (s.atOffset ω) 4096 (Entropy.roundedRefill4096 t.val.length)

theorem _root_.OpenDP.Entropy.Session.opensForAt_ofRounded4096 (s : Entropy.Session)
    (p : Sampling.Tape A) (ω : Entropy.Stream)
    (opened : Entropy.openSource (s.before ω) = .ok (s.handle ω) (s.after ω))
    (zero : s.atOffset ω 0 (s.after ω))
    (reads : ∀ a (t : Sampling.Trace p a), ω ∈ Entropy.cylinder t.val →
      Entropy.RefillsWithin (s.handle ω) ω (s.atOffset ω) 4096 (Entropy.roundedRefill4096 t.val.length)) :
    s.aligned4096.OpensForAt p 4096 ω :=
  ⟨opened,⟨zero,rfl⟩,fun a t ht => (reads a t ht).ofRounded4096⟩

theorem _root_.OpenDP.Entropy.Session.OpensRounded4096At.aligned {s : Entropy.Session}
    {p : Sampling.Tape A} {ω : Entropy.Stream} (h : s.OpensRounded4096At p ω) :
    s.aligned4096.OpensForAt p 4096 ω :=
  s.opensForAt_ofRounded4096 p ω h.1 h.2.1 h.2.2

theorem _root_.OpenDP.Entropy.Session.opensFor_of_readsWithin (s : Entropy.Session)
    (p : Sampling.Tape A) (cap : Nat)
    (source : ∀ᵐ ω ∂Entropy.iid,
      Entropy.openSource (s.before ω) = .ok (s.handle ω) (s.after ω) ∧ s.atOffset ω 0 (s.after ω) ∧
      ∀ a (t : Sampling.Trace p a), ω ∈ Entropy.cylinder t.val →
        Entropy.ReadsWithin (s.handle ω) ω (s.atOffset ω) (Entropy.readHorizon cap t.val.length 0)) :
    s.OpensFor p cap :=
  source.mono fun _ ⟨opened,zero,reads⟩ => ⟨opened,zero,fun a t trace => (reads a t trace).refillsWithin cap⟩

/-- A positive trace has enough budget for the first whole refill, even
    if all subsequent reads are left unspecified. -/
theorem _root_.OpenDP.Entropy.Session.OpensForAt.firstRefill {s : Entropy.Session}
    {p : Sampling.Tape A} {cap : Nat} {ω : Entropy.Stream} (opened : s.OpensForAt p cap ω)
    (minCap : 4096 ≤ cap) {a : A} (t : Sampling.Trace p a) (onTrace : ω ∈ Entropy.cylinder t.val)
    (positive : 0 < t.val.length) : s.RefillAt 4096 ω := by
  have fits : 4096 ≤ Entropy.readHorizon cap t.val.length 0 := by
    unfold Entropy.readHorizon
    split <;> omega
  obtain ⟨u,path,_⟩ := opened.2.2 a t onTrace 4096 0 _ opened.2.1 le_rfl minCap (by simpa using fits)
  exact ⟨opened.1,u,path⟩

/-- If the rounded contract holds almost surely for an entropy-consuming
    normalized tape, a finite set of possible full entry worlds must
    support at least the mass of all first-refill prefixes. -/
theorem _root_.OpenDP.Entropy.Session.rounded4096_worlds_bound (s : Entropy.Session)
    (p : Sampling.Tape A) (causal : Sampling.Causal p) (normalized : ∑' a, Sampling.denote p a = 1)
    (consumes : ∀ a (t : Sampling.Trace p a), 0 < t.val.length)
    (worlds : Finset (Void IO.RealWorld))
    (source : ∀ᵐ ω ∂Entropy.iid, s.before ω ∈ worlds ∧ s.OpensRounded4096At p ω) :
    1 ≤ (worlds.card : ℝ≥0∞) * (1 / 256) ^ (4096 : Nat) := by
  have all : {ω | s.before ω ∈ worlds ∧ s.RefillAt 4096 ω} =ᵐ[Entropy.iid] Set.univ := by
    filter_upwards [source,Entropy.ae_trace p causal normalized] with ω ⟨mem,opened⟩ ⟨a,t,onTrace⟩
    have refill := opened.aligned.firstRefill le_rfl t onTrace (consumes a t)
    have actual : s.RefillAt 4096 ω := refill
    simp [mem,actual]
  simpa only [measure_congr all,measure_univ] using s.iid_refillAt_worlds_le 4096 worlds

/-- Finite-prefix sessions for a normalized tape that consumes entropy
    still cannot reuse a fixed full entry world. The first native-size
    refill is enough for this obstruction; no one-byte probes are needed. -/
theorem _root_.OpenDP.Entropy.Session.not_opensFor_fixedWorld (s : Entropy.Session)
    (p : Sampling.Tape A) (cap : Nat) (causal : Sampling.Causal p)
    (normalized : ∑' a, Sampling.denote p a = 1)
    (minCap : 4096 ≤ cap) (consumes : ∀ a (t : Sampling.Trace p a), 0 < t.val.length)
    (w : Void IO.RealWorld) (same : ∀ᵐ ω ∂Entropy.iid, s.before ω = w) :
    ¬ s.OpensFor p cap := by
  intro source
  apply s.not_ae_refillAt_fixedWorld 4096 (by decide) w
  filter_upwards [same,source,Entropy.ae_trace p causal normalized] with ω atWorld opened ⟨a,t,onTrace⟩
  exact ⟨atWorld,opened.firstRefill minCap t onTrace (consumes a t)⟩

/-- The same obstruction applies after a deterministic reservation. A
    proof-side resume that is almost surely identity at the predecessor
    cannot provide a fresh positive prefix for an admitted call. -/
theorem _root_.OpenDP.Entropy.Session.not_opensFor_identityResume (s : Entropy.Session)
    (p : Sampling.Tape A) (cap : Nat) (causal : Sampling.Causal p)
    (normalized : ∑' a, Sampling.denote p a = 1)
    (minCap : 4096 ≤ cap) (consumes : ∀ a (t : Sampling.Trace p a), 0 < t.val.length)
    (w : Void IO.RealWorld) (resume : Void IO.RealWorld → Entropy.Stream → Void IO.RealWorld)
    (reserve : Void IO.RealWorld → Void IO.RealWorld)
    (entry : ∀ᵐ ω ∂Entropy.iid, s.before ω = reserve (resume w ω))
    (identity : ∀ᵐ ω ∂Entropy.iid, resume w ω = w) :
    ¬ s.OpensFor p cap := by
  apply s.not_opensFor_fixedWorld p cap causal normalized minCap consumes (reserve w)
  filter_upwards [entry,identity] with ω atReserve h
  exact atReserve.trans (congrArg reserve h)

theorem release_realizesWithin_at {r : Release A} {p : Sampling.Tape A} {cap : Nat}
    (follows : Entropy.FollowsWithin r p cap) (s : Entropy.Session) {ω : Entropy.Stream}
    (opened : s.OpensForAt p cap ω) {a : A} (t : Sampling.Trace p a) (ht : ω ∈ Entropy.cylinder t.val) :
    ∃ d u, r (s.handle ω) (Compact.cursor []) (s.after ω) = .ok (a,d) u := by
  have start : Entropy.CursorAt ω 0 0 (Compact.cursor []) := ⟨le_rfl, by simp⟩
  obtain ⟨d,u,_,ok,_,_,_,_⟩ := follows _ _ _ _ (opened.2.2 a t ht) 0 0 _ _ start opened.2.1 a t ht (by simp)
  exact ⟨d,u,ok⟩

/-- Complete the release on this trace at the session's own return world. -/
theorem runRelease_realizesWithin_at {r : Release A} {p : Sampling.Tape A} {cap : Nat}
    (follows : Entropy.FollowsWithin r p cap) (s : Entropy.Session) {ω : Entropy.Stream}
    (opened : s.OpensForAt p cap ω) {a : A} (t : Sampling.Trace p a) (ht : ω ∈ Entropy.cylinder t.val) :
    ∃ u, runRelease r (s.before ω) = .ok a u := by
  obtain ⟨d,u,ok⟩ := release_realizesWithin_at follows s opened t ht
  exact ⟨u,by rw [runRelease_open _ _ _ _ opened.1,ok]⟩

theorem release_realizesWithin {r : Release A} {p : Sampling.Tape A} {cap : Nat}
    (follows : Entropy.FollowsWithin r p cap) (s : Entropy.Session) (source : s.OpensFor p cap) :
    ∀ᵐ ω ∂Entropy.iid, ∀ a (t : Sampling.Trace p a), ω ∈ Entropy.cylinder t.val →
      ∃ d u, r (s.handle ω) (Compact.cursor []) (s.after ω) = .ok (a,d) u :=
  source.mono fun _ hω _ t ht => release_realizesWithin_at follows s hω t ht

/-- A release using the shared native cursor can use a trace-dependent
    source prefix. This retains the actual open and native return world. -/
theorem runRelease_lawWithin {r : Release A} {p : Compact.Sampler A} {cap : Nat}
    (follows : Entropy.FollowsWithin r p.logical cap) (hn : p.Normalized) (s : Entropy.Session)
    (source : s.OpensFor p.logical cap) :
    (∀ᵐ ω ∂Entropy.iid, ∃ a u, runRelease r (s.before ω) = .ok a u) ∧
    ∀ a, Entropy.iid {ω | ∃ u, runRelease r (s.before ω) = .ok a u} = p.law a := by
  apply runRelease_transfer r p s (source.mono fun _ h => h.1)
  exact Entropy.Follows.law_of_trace r p.logical p.logical_causal hn s.handle s.after
    (release_realizesWithin follows s source)

/-- Value transport and membership checking at the exported invocation
    boundary add no entropy effects. A composite uses the same statement
    with the execution certificate provided by its constructor. -/
theorem ffiMeasureInvoke_law (m : PackedMeasurement) (v : Value) (x : Domain.Carrier m.input.D)
    (hx : m.inputSpace.readMember v = .ok x) (p : Compact.Sampler Value)
    (hr : Release.Refines (m.value.eval x) p) (hn : p.Normalized) (s : Entropy.Session)
    (source : ∀ᵐ ω ∂Entropy.iid, Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω)) :
    (∀ᵐ ω ∂Entropy.iid, ∃ a u, ffiMeasureInvoke m v (s.before ω) = .ok a u) ∧
    ∀ a, Entropy.iid {ω | ∃ u, ffiMeasureInvoke m v (s.before ω) = .ok a u} = p.law a := by
  simpa only [ffiMeasureInvoke_ok m v x hx] using runRelease_law hr hn s source

/-- A verified built-in lowered by `packMeasurement` needs no execution
    hypothesis other than the shared ideal source and valid input. -/
theorem packMeasurement_invoke_law (k : SpaceKey) (out : Code)
    (m : k.SamplerMeas out.denote) (x : Domain.Carrier k.D) (hx : Domain.member m.inputDomain x)
    (s : Entropy.Session)
    (source : ∀ᵐ ω ∂Entropy.iid, Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω)) :
    let v := Value.mk k.code (cast k.carrier_eq x)
    let p := packMeasurement k out m
    (∀ᵐ ω ∂Entropy.iid, ∃ a u, p.invoke v (s.before ω) = .ok a u) ∧
    ∀ a, Entropy.iid {ω | ∃ u, p.invoke v (s.before ω) = .ok a u} =
      (Compact.Sampler.map (Value.mk out) (m.eval x)).law a := by
  dsimp only
  obtain ⟨he,hn⟩ := packMeasurement_invoke k out m x hx
  rw [he]
  exact runRelease_law ((samplerRelease_refines (m.eval x)).map (Value.mk out))
    (Compact.Sampler.map_normalized _ _ hn) s source

/-- In the zero-continuation case, the actual exported release is the
    entire observation. Sessions obey the existing ideal-source contract
    and need not be coupled. This definition does not take an observation
    function from the constructor. -/
def PackedMeasurement.NativeReleaseContract (m : PackedMeasurement) : Prop :=
  ∀ (v w d : Value) (x y : Domain.Carrier m.input.D) (raw : m.input.distance.denote),
    m.inputSpace.readMember v = .ok x → m.inputSpace.readMember w = .ok y →
    d.readDistance m.input = .ok raw →
    MetricSpace.close m.value.inputDomain m.value.inputMetric x y (cast m.input.distance_eq.symm raw) →
    ∀ (sx sy : Entropy.Session),
    (∀ᵐ ω ∂Entropy.iid, Entropy.Opens ω (sx.before ω) (sx.handle ω) (sx.after ω) (sx.atOffset ω)) →
    (∀ᵐ ω ∂Entropy.iid, Entropy.Opens ω (sy.before ω) (sy.handle ω) (sy.after ω) (sy.atOffset ω)) →
    ∃ g : PrivacyGuarantee, ffiMeasureMap m d = .ok (.mk .guarantee g) ∧
      g.Holds (nativeReleaseLaw m v sx) (nativeReleaseLaw m w sy) ∧
      (nativeReleaseLaw m v sx).IsProbability ∧ (nativeReleaseLaw m w sy).IsProbability

theorem PackedMeasurement.native_privacy_of_refines (m : PackedMeasurement)
    {p : m.input.SamplerMeas Value} (hp : m.input.MeasurementRefines m.value p) :
    m.NativeReleaseContract := by
  intro v w d x y raw hx hy hd close sx sy sourceX sourceY
  let dist := cast m.input.distance_eq.symm raw
  have mx := (PackedSpace.readMember_sound m.inputSpace v x hx).2
  have my := (PackedSpace.readMember_sound m.inputSpace w y hy).2
  change Domain.member m.value.inputDomain x at mx
  change Domain.member m.value.inputDomain y at my
  rw [hp.domain] at mx my
  rw [hp.domain,hp.metric] at close
  obtain ⟨_,ex⟩ := ffiMeasureInvoke_law m v x hx _ (hp.eval x) (p.normalized x mx) sx sourceX
  obtain ⟨_,ey⟩ := ffiMeasureInvoke_law m w y hy _ (hp.eval y) (p.normalized y my) sy sourceY
  refine ⟨p.map dist,?_,?_,?_,?_⟩
  · unfold ffiMeasureMap PackedMeasurement.map
    rw [hd]
    change Except.mapError Error.code (do
      let g ← m.value.map dist
      pure (Value.mk .guarantee g)) = _
    rw [hp.map dist]; rfl
  · rw [show nativeReleaseLaw m v sx = (p.eval x).law from funext ex,
      show nativeReleaseLaw m w sy = (p.eval y).law from funext ey]
    exact p.private' x y dist mx my close
  · rw [show nativeReleaseLaw m v sx = (p.eval x).law from funext ex]
    exact p.normalized x mx
  · rw [show nativeReleaseLaw m w sy = (p.eval y).law from funext ey]
    exact p.normalized y my

/-- A legacy sampler certificate discharges the native one-shot contract.
    The built-in descriptor predicate is not needed in the actual-law proof. -/
theorem PackedMeasurement.native_privacy (m : PackedMeasurement) (cert : m.certified) :
    m.NativeReleaseContract := by
  obtain ⟨_,_,_,hp⟩ := m.sound cert
  exact m.native_privacy_of_refines hp

theorem PackedMeasurement.ofVerifiedSampler_native_privacy (k : SpaceKey) (r : k.Meas Value)
    (refines : ∃ m : k.SamplerMeas Value, k.MeasurementRefines r m) :
    (ofVerifiedSampler k r refines).NativeReleaseContract := by
  obtain ⟨m, hm⟩ := refines
  exact (ofVerifiedSampler k r ⟨m,hm⟩).native_privacy_of_refines hm

/-- The ordinary list proof covers the actual map of the entire successful
    native construction, with any roster length and repeated occurrences. -/
theorem ffiMeasureCompose_nativeReleaseContract (ps : Array PackedMeasurement) (r : PackedMeasurement)
    (made : ffiMeasureCompose ps = .ok r) (children : ∀ p ∈ ps.toList, p.certified) :
    r.NativeReleaseContract :=
  r.native_privacy ((ffiMeasureCompose_certified ps r made).mpr children)

theorem ffiMeasurePair_nativeReleaseContract (p q r : PackedMeasurement)
    (made : ffiMeasurePair p q = .ok r) (hp : p.certified) (hq : q.certified) :
    r.NativeReleaseContract :=
  r.native_privacy ((ffiMeasurePair_certified p q r made).mpr ⟨hp,hq⟩)

/-- For example, the ABI's approximate-DP acceptance test applies to the
    actual laws by using the returned guarantee as its input. Other public
    reporting bounds consume the same `Holds` and normalization facts. -/
theorem native_acceptedApproxDP (m : PackedMeasurement) (v w : Value) (sx sy : Entropy.Session)
    (g : PrivacyGuarantee) (eps num den : UInt64)
    (h : g.Holds (nativeReleaseLaw m v sx) (nativeReleaseLaw m w sy))
    (hp : (nativeReleaseLaw m v sx).IsProbability) (hq : (nativeReleaseLaw m w sy).IsProbability)
    (accepted : ffiGuaranteeAllows (.mk .guarantee g) eps num den = some 1) :
    let b : ApproxDP := ⟨Numerics.ofFloat (Float.ofBits eps), (num.toNat : Rat)/(den.toNat : Rat)⟩
    b.Holds (nativeReleaseLaw m v sx) (nativeReleaseLaw m w sy) ∧
    b.Holds (nativeReleaseLaw m w sy) (nativeReleaseLaw m v sx) :=
  ffiGuaranteeAllows_sound _ eps num den g (by simp [Value.as]) _ _ h hp hq accepted

end OpenDP.Dynamic
