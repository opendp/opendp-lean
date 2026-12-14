module

public import OpenDP.Measures

@[expose] public section

open scoped ENNReal

set_option warningAsError true

namespace OpenDP

open Compact (Sampler)

/-- A mathematical distribution, not necessarily the law of an executable sampler. -/
noncomputable def Law.dirac (a : A) : Law A := by
  classical
  exact fun b => if b = a then 1 else 0

noncomputable def Law.bind (p : Law A) (f : A → Law B) : Law B :=
  fun b => ∑' a, p a * f a b

theorem Law.dirac_probability (a : A) : (Law.dirac a).IsProbability := by
  classical
  unfold Law.IsProbability Law.dirac
  rw [tsum_eq_single a]
  · simp
  · intro b hb
    simp [hb]

theorem Law.bind_probability (p : Law A) (f : A → Law B)
    (hp : p.IsProbability) (hf : ∀ a, (f a).IsProbability) :
    (p.bind f).IsProbability := by
  change (∑' b, ∑' a, p a * f a b) = 1
  rw [tsum_comm]
  simp only [ENNReal.tsum_mul_left,
    show ∀ a, (∑' b, f a b) = 1 from hf, mul_one]
  exact hp

abbrev History (Q A : Type) := List (Q × A)

/-- The latest query and answer are at the head of the history.
    Returning none terminates the interaction. -/
abbrev Analyst (Q A : Type) := History Q A → Option Q

/-- A hidden-state interactive mechanism. The private input is fixed across
    initialization and all transitions. Only queries and replies are visible.
    Mathematical witnesses need not be executable. -/
structure Protocol (X Q A : Type) where
  State : Type
  init : X → Law State
  step : X → State → Q → Law (State × A)
  init_probability : ∀ x, (init x).IsProbability
  step_probability : ∀ x s q, (step x s q).IsProbability

noncomputable def Protocol.run (p : Protocol X Q A) (x : X)
    (analyst : Analyst Q A) : Nat → p.State → History Q A → Law (History Q A)
  | 0, _, history => Law.dirac history
  | n+1, s, history =>
    match analyst history with
    | none => Law.dirac history
    | some q => (p.step x s q).bind fun (next,a) =>
      p.run x analyst n next ((q,a)::history)

theorem Protocol.run_probability (p : Protocol X Q A) (x : X)
    (analyst : Analyst Q A) (n : Nat) (s : p.State) (history : History Q A) :
    (p.run x analyst n s history).IsProbability := by
  induction n generalizing s history with
  | zero => exact Law.dirac_probability _
  | succ n ih =>
    rw [Protocol.run]
    split
    · exact Law.dirac_probability _
    next q _ =>
      apply Law.bind_probability _ _ (p.step_probability x s q)
      rintro ⟨next,a⟩
      exact ih next ((q,a)::history)

noncomputable def Protocol.view (p : Protocol X Q A) (x : X)
    (analyst : Analyst Q A) (n : Nat) : Law (History Q A) :=
  (p.init x).bind fun s => p.run x analyst n s []

theorem Protocol.view_probability (p : Protocol X Q A) (x : X)
    (analyst : Analyst Q A) (n : Nat) :
    (p.view x analyst n).IsProbability :=
  Law.bind_probability _ _ (p.init_probability x) fun s =>
    p.run_probability x analyst n s []

/-- Ordinary finite-transcript privacy for every deterministic adaptive
    analyst. This does not assert common mechanism-level mixture witnesses. -/
def Protocol.TranscriptPrivate (p : Protocol X Q A) (x y : X)
    (g : PrivacyGuarantee) : Prop :=
  ∀ analyst n, g.Holds (p.view x analyst n) (p.view y analyst n)

/-- Embed executable, normalized transitions in the mathematical semantics. -/
noncomputable def Protocol.ofSampler (init : X → Sampler S)
    (step : X → S → Q → Sampler (S × A))
    (hi : ∀ x, (init x).Normalized)
    (hs : ∀ x s q, (step x s q).Normalized) : Protocol X Q A where
  State := S
  init x := (init x).law
  step x s q := (step x s q).law
  init_probability := hi
  step_probability := hs

/-- Executable finite interaction, using the same public stopping rule. -/
def runSamplerProtocol (step : S → Q → Sampler (S × A))
    (analyst : Analyst Q A) : Nat → S → History Q A → Sampler (History Q A)
  | 0, _, history => Sampler.pure history
  | n+1, s, history =>
    match analyst history with
    | none => Sampler.pure history
    | some q => (step s q).bind fun (next,a) =>
      runSamplerProtocol step analyst n next ((q,a)::history)

private theorem law_pure_dirac (a : A) : (Sampler.pure a).law = Law.dirac a := by
  classical
  funext b
  exact Sampler.law_pure a b

theorem runSamplerProtocol_law (p : Protocol X Q A) (x : X)
    (step : p.State → Q → Sampler (p.State × A))
    (hs : ∀ s q, (step s q).law = p.step x s q)
    (analyst : Analyst Q A) (n : Nat) (s : p.State) (history : History Q A) :
    (runSamplerProtocol step analyst n s history).law = p.run x analyst n s history := by
  induction n generalizing s history with
  | zero => exact law_pure_dirac _
  | succ n ih =>
    rw [runSamplerProtocol,Protocol.run]
    cases analyst history with
    | none => exact law_pure_dirac _
    | some q =>
      funext out
      rw [Sampler.law_bind]
      change (∑' v : p.State × A, (step s q).law v *
        (runSamplerProtocol step analyst n v.1 ((q,v.2)::history)).law out) =
        ∑' v : p.State × A, p.step x s q v *
          p.run x analyst n v.1 ((q,v.2)::history) out
      apply tsum_congr
      rintro ⟨next,a⟩
      rw [hs s q, ih next ((q,a)::history)]

def viewSamplerProtocol (init : Sampler S) (step : S → Q → Sampler (S × A))
    (analyst : Analyst Q A) (n : Nat) : Sampler (History Q A) :=
  init.bind fun s => runSamplerProtocol step analyst n s []

theorem viewSamplerProtocol_law (p : Protocol X Q A) (x : X)
    (init : Sampler p.State) (step : p.State → Q → Sampler (p.State × A))
    (hi : init.law = p.init x) (hs : ∀ s q, (step s q).law = p.step x s q)
    (analyst : Analyst Q A) (n : Nat) :
    (viewSamplerProtocol init step analyst n).law = p.view x analyst n := by
  funext out
  rw [viewSamplerProtocol,Sampler.law_bind,Protocol.view]
  change (∑' s, init.law s * (runSamplerProtocol step analyst n s []).law out) =
    ∑' s, p.init x s * p.run x analyst n s [] out
  apply tsum_congr
  intro s
  rw [hi,runSamplerProtocol_law p x step hs]

end OpenDP
