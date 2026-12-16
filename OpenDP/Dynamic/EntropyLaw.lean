module

public import OpenDP.Dynamic.Core
public import OpenDP.Dynamic.Reporting
public import OpenDP.Samplers.EntropyLaw

@[expose] public section

open scoped ENNReal
open MeasureTheory

set_option warningAsError true

namespace OpenDP.Dynamic

local instance entropyLawDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance entropyLawMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance entropyLawSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

/-- The distributional interpretation of a native release uses a fresh
    ideal entropy session. This is not a law conditioned on IO success. -/
theorem runRelease_law {r : Release A} {p : Compact.Sampler A}
    (hr : Release.Refines r p) (hn : p.Normalized) (s : Entropy.Session)
    (source : ∀ᵐ ω ∂Entropy.iid, Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω)) :
    (∀ᵐ ω ∂Entropy.iid, ∃ a u, runRelease r (s.before ω) = .ok a u) ∧
    ∀ a, Entropy.iid {ω | ∃ u, runRelease r (s.before ω) = .ok a u} = p.law a := by
  have fresh := Entropy.Follows.law r p.logical hr.follows p.logical_causal hn
    s.handle s.after s.atOffset (source.mono fun _ h => h.2)
  have eq (ω : Entropy.Stream) (h : Entropy.Opens ω (s.before ω) (s.handle ω) (s.after ω) (s.atOffset ω))
      (a : A) : (∃ u, runRelease r (s.before ω) = .ok a u) ↔
        (∃ d u, r (s.handle ω) (Compact.cursor []) (s.after ω) = .ok (a,d) u) := by
    rw [runRelease_open r _ _ _ h.1]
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
    (m : k.VerifiedMeas out.denote) (x : Domain.Carrier k.D) (hx : Domain.member m.inputDomain x)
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

/-- Mass of each actual tagged result, with no conditioning on success. -/
noncomputable def nativeReleaseLaw (m : PackedMeasurement) (v : Value) (s : Entropy.Session) : Law Value :=
  fun a => Entropy.iid {ω | ∃ u, ffiMeasureInvoke m v (s.before ω) = .ok a u}

/-- The guarantee returned by the exported map holds for the actual
    invocation distributions on valid neighboring inputs. Each invocation
    uses the shared ideal-source contract; the two sessions need not be coupled. -/
theorem PackedMeasurement.native_privacy (m : PackedMeasurement) (cert : m.certified)
    (v w d : Value) (x y : Domain.Carrier m.input.D) (raw : m.input.distance.denote)
    (hx : m.inputSpace.readMember v = .ok x) (hy : m.inputSpace.readMember w = .ok y)
    (hd : d.readDistance m.input = .ok raw)
    (close : MetricSpace.close m.value.inputDomain m.value.inputMetric x y (cast m.input.distance_eq.symm raw))
    (sx sy : Entropy.Session)
    (sourceX : ∀ᵐ ω ∂Entropy.iid, Entropy.Opens ω (sx.before ω) (sx.handle ω) (sx.after ω) (sx.atOffset ω))
    (sourceY : ∀ᵐ ω ∂Entropy.iid, Entropy.Opens ω (sy.before ω) (sy.handle ω) (sy.after ω) (sy.atOffset ω)) :
    ∃ g : PrivacyGuarantee, ffiMeasureMap m d = .ok (.mk .guarantee g) ∧
      g.Holds (nativeReleaseLaw m v sx) (nativeReleaseLaw m w sy) ∧
      (nativeReleaseLaw m v sx).IsProbability ∧ (nativeReleaseLaw m w sy).IsProbability := by
  obtain ⟨_,_,p,hp⟩ := m.sound cert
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
