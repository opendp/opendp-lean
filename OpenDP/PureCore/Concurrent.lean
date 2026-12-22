module

public import OpenDP.PureCore.Machine

@[expose] public section

namespace OpenDP.PureCore

open Compact (Sampler)

set_option warningAsError true

/-- The logical registry stores a small catalogue index and that child's
    state. No universe of state codes is needed. -/
abbrev Registry (child : I → Machine X Q A) (R : Type) :=
  R × List ((i : I) × (child i).State)

/-- Executable interpretation of the shared dispatcher. Every admission
    initializes the selected child anew, even for repeated indices. -/
def concurrentSampler (child : I → Machine X Q A) (admit : R → I → Option R)
    (x : X) (state : Registry child R) (q : ConcurrentQuery I Q) :
    Sampler (Registry child R × ConcurrentAnswer A) :=
  concurrentStep (F := Sampler) (S := fun i => (child i).State) Sampler.pure
    (fun p f => Sampler.map f p) (fun i => (child i).init) (fun i => (child i).step) admit x state q

private theorem concurrentSampler_law (child : I → Machine X Q A)
    (admit : R → I → Option R) (initial : R) (x : X) (s : Registry child R) (q : ConcurrentQuery I Q) :
    (concurrentSampler child admit x s q).law =
      (concurrentProtocol (fun i => (child i).protocol) admit initial).step x s q := by
  cases q with
  | inl i =>
    cases h : admit s.1 i <;>
      simp [concurrentSampler, concurrentProtocol, concurrentStep, h, Machine.protocol,
        Protocol.ofSampler, Sampler.pure_law_dirac, Sampler.map_law_push]
  | inr kq =>
    obtain ⟨k,q⟩ := kq
    cases h : s.2[k]? with
    | none =>
      simp [concurrentSampler, concurrentProtocol, concurrentStep, h, Machine.protocol,
        Protocol.ofSampler, Sampler.pure_law_dirac]
    | some entry =>
      obtain ⟨i,t⟩ := entry
      simp [concurrentSampler, concurrentProtocol, concurrentStep, h, Machine.protocol,
        Protocol.ofSampler, Sampler.map_law_push]

def concurrentMachine (child : I → Machine X Q A) (admit : R → I → Option R)
    (initial : R) : Machine X (ConcurrentQuery I Q) (ConcurrentAnswer A) where
  State := Registry child R
  init _ := Sampler.pure (initial,[])
  step := concurrentSampler child admit
  init_normalized _ := Sampler.pure_normalized _
  step_normalized x s q := by
    change Law.IsProbability (concurrentSampler child admit x s q).law
    rw [concurrentSampler_law child admit initial]
    exact (concurrentProtocol (fun i => (child i).protocol) admit initial).step_probability x s q

theorem concurrentMachine_view (child : I → Machine X Q A) (admit : R → I → Option R)
    (initial : R) (x : X) (analyst : Analyst (ConcurrentQuery I Q) (ConcurrentAnswer A)) (n : Nat) :
    (concurrentMachine child admit initial).protocol.view x analyst n =
      (concurrentProtocol (fun i => (child i).protocol) admit initial).view x analyst n := by
  rw [← Machine.view_law]
  exact viewSamplerProtocol_law (concurrentProtocol (fun i => (child i).protocol) admit initial) x
    (Sampler.pure (initial,[])) (concurrentSampler child admit x)
    (Sampler.pure_law_dirac _) (concurrentSampler_law child admit initial x) analyst n

end OpenDP.PureCore
