module

public import OpenDP.Dynamic.Core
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

end OpenDP.Dynamic
