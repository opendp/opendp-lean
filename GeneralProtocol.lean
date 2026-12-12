import OpenDP
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

set_option warningAsError true
open scoped ENNReal

namespace OpenDP.Dynamic.Protocols
open Sampling (Sampler)

theorem pure_normalized (a : A) : (Sampler.pure a).Normalized := by
  classical
  unfold Sampler.Normalized Sampler.law
  change (∑' b, Sampling.denote (pure a : Sampling.Tape A) b) = 1
  simp only [Sampling.denote_pure]
  rw [tsum_eq_single a]
  · simp
  · intro b hb
    simp [hb]

/-- A closed mechanism, at one fixed private input. State need not be
    private in isolation; only answers and the public transcript are released.
    All states admit normalized steps in this restricted prototype. -/
structure Protocol (Q A : Type) where
  State : Type
  init : Sampler State
  step : State → Q → Sampler (State × A)
  init_normalized : init.Normalized
  step_normalized : ∀ s q, (step s q).Normalized

abbrev History (Q A : Type) := List (Q × A)
abbrev Analyst (Q A : Type) := History Q A → Option Q

def Protocol.run (p : Protocol Q A) (analyst : Analyst Q A) :
    Nat → p.State → History Q A → Sampler (History Q A)
  | 0, _, history => Sampler.pure history
  | n+1, s, history =>
    match analyst history with
    | none => Sampler.pure history
    | some q => (p.step s q).bind fun (next,a) =>
      p.run analyst n next ((q,a)::history)

theorem Protocol.run_normalized (p : Protocol Q A) (analyst : Analyst Q A)
    (n : Nat) (s : p.State) (history : History Q A) :
    (p.run analyst n s history).Normalized := by
  induction n generalizing s history with
  | zero => exact pure_normalized history
  | succ n ih =>
    rw [Protocol.run]
    split
    · exact pure_normalized history
    next q h =>
      apply Sampler.normalized_bind _ _ (p.step_normalized s q)
      rintro ⟨next,a⟩
      exact ih next ((q,a)::history)

def Protocol.view (p : Protocol Q A) (analyst : Analyst Q A) (n : Nat) :
    Sampler (History Q A) :=
  p.init.bind fun s => p.run analyst n s []

theorem Protocol.view_normalized (p : Protocol Q A) (analyst : Analyst Q A)
    (n : Nat) : (p.view analyst n).Normalized :=
  Sampler.normalized_bind _ _ p.init_normalized fun s =>
    p.run_normalized analyst n s []

/-- Independent initialization and serial arbitrary interleaving. Only
    the selected private state is updated. This is an execution combinator,
    NOT yet a theorem of concurrent privacy composition. -/
def parallel (p : Protocol Q A) (q : Protocol R B) :
    Protocol (Sum Q R) (Sum A B) where
  State := p.State × q.State
  init := p.init.bind fun s => q.init.bind fun t => Sampler.pure (s,t)
  step st request := match request with
    | .inl x => (p.step st.1 x).bind fun (s,a) =>
        Sampler.pure ((s,st.2), Sum.inl a)
    | .inr y => (q.step st.2 y).bind fun (t,b) =>
        Sampler.pure ((st.1,t), Sum.inr b)
  init_normalized := Sampler.normalized_bind _ _ p.init_normalized fun _ =>
    Sampler.normalized_bind _ _ q.init_normalized fun _ => pure_normalized _
  step_normalized st request := by
    cases request with
    | inl x =>
      exact Sampler.normalized_bind _ _ (p.step_normalized st.1 x)
        fun _ => pure_normalized _
    | inr y =>
      exact Sampler.normalized_bind _ _ (q.step_normalized st.2 y)
        fun _ => pure_normalized _

/-- Choose an entire mechanism once, retaining the choice privately.
    In contrast, choosing a mixture independently at each response would
    not implement a mixture of interactive mechanisms. -/
def mixture (coin : Sampler Bool) (hc : coin.Normalized)
    (p q : Protocol Q A) : Protocol Q A where
  State := Sum p.State q.State
  init := coin.bind fun b => if b then
    p.init.bind fun s => Sampler.pure (.inl s)
    else q.init.bind fun t => Sampler.pure (.inr t)
  step st request := match st with
    | .inl s => (p.step s request).bind fun (next,a) =>
        Sampler.pure (Sum.inl next,a)
    | .inr t => (q.step t request).bind fun (next,a) =>
        Sampler.pure (Sum.inr next,a)
  init_normalized := by
    apply Sampler.normalized_bind _ _ hc
    intro b
    cases b
    · exact Sampler.normalized_bind _ _ q.init_normalized fun _ => pure_normalized _
    · exact Sampler.normalized_bind _ _ p.init_normalized fun _ => pure_normalized _
  step_normalized st request := by
    cases st with
    | inl s =>
      exact Sampler.normalized_bind _ _ (p.step_normalized s request) fun _ => pure_normalized _
    | inr t =>
      exact Sampler.normalized_bind _ _ (q.step_normalized t request) fun _ => pure_normalized _

private theorem bind_run (p : Sampler A) (f : A → Sampler B) (xs : List Sampling.Byte) :
    (p.bind f).run xs = (p.run xs >>= fun (a,rest) => (f a).run rest) := rfl

private theorem pure_run (a : A) (xs : List Sampling.Byte) :
    (Sampler.pure a).run xs = some (a,xs) := rfl

/-- The hidden choice is made once, and every subsequent query follows the
    chosen mechanism, including its own randomized state updates. -/
theorem mixture_run (coin : Sampler Bool) (hc : coin.Normalized)
    (p q : Protocol Q A) (analyst : Analyst Q A) (n : Nat)
    (st : Sum p.State q.State) (history : History Q A) (xs : List Sampling.Byte) :
    ((mixture coin hc p q).run analyst n st history).run xs =
      match st with
      | .inl s => (p.run analyst n s history).run xs
      | .inr t => (q.run analyst n t history).run xs := by
  induction n generalizing st history xs with
  | zero => cases st <;> rfl
  | succ n ih =>
    cases st with
    | inl s =>
      simp only [Protocol.run]
      cases analyst history with
      | none => rfl
      | some request =>
        simp only [mixture, bind_run, pure_run]
        cases h : (p.step s request).run xs with
        | none => rfl
        | some r =>
          obtain ⟨⟨next,a⟩,rest⟩ := r
          exact ih (.inl next) ((request,a)::history) rest
    | inr t =>
      simp only [Protocol.run]
      cases ha : analyst history with
      | none => rfl
      | some request =>
        simp only [mixture, bind_run, pure_run]
        cases h : (q.step t request).run xs with
        | none => rfl
        | some r =>
          obtain ⟨⟨next,a⟩,rest⟩ := r
          exact ih (.inr next) ((request,a)::history) rest

theorem mixture_view_run (coin : Sampler Bool) (hc : coin.Normalized)
    (p q : Protocol Q A) (analyst : Analyst Q A) (n : Nat) :
    ((mixture coin hc p q).view analyst n).run =
      (coin.bind fun b => if b then p.view analyst n else q.view analyst n).run := by
  funext xs
  simp only [Protocol.view, mixture, bind_run]
  cases h : coin.run xs with
  | none => rfl
  | some r =>
    obtain ⟨b,rest⟩ := r
    cases b
    · change ((q.init.bind fun t => Sampler.pure (Sum.inr t : Sum p.State q.State)).run rest >>=
          fun (st,tail) => ((mixture coin hc p q).run analyst n st []).run tail) =
          (q.init.bind fun t => q.run analyst n t []).run rest
      rw [bind_run, bind_run]
      cases hq : q.init.run rest with
      | none => rfl
      | some r =>
        obtain ⟨t,tail⟩ := r
        exact mixture_run coin hc p q analyst n (.inr t) [] tail
    · change ((p.init.bind fun s => Sampler.pure (Sum.inl s : Sum p.State q.State)).run rest >>=
          fun (st,tail) => ((mixture coin hc p q).run analyst n st []).run tail) =
          (p.init.bind fun s => p.run analyst n s []).run rest
      rw [bind_run, bind_run]
      cases hp : p.init.run rest with
      | none => rfl
      | some r =>
        obtain ⟨s,tail⟩ := r
        exact mixture_run coin hc p q analyst n (.inl s) [] tail

/-- The same decomposition holds for every analyst and finite horizon.
    This is the operational mixture identity, not a privacy composition theorem. -/
theorem mixture_view_law (coin : Sampler Bool) (hc : coin.Normalized)
    (p q : Protocol Q A) (analyst : Analyst Q A) (n : Nat) (out : History Q A) :
    ((mixture coin hc p q).view analyst n).law out =
      ∑' b : Bool, coin.law b * (if b then p.view analyst n else q.view analyst n).law out := by
  unfold Sampler.law
  rw [mixture_view_run coin hc p q analyst n]
  exact Sampling.denote_bind _ _ coin.causal _

/-- Hidden random state update: expose a randomized answer, then sample
    a separate new hidden bit. The hidden state contains the input itself,
    so requiring state privacy would reject this protocol incorrectly. -/
def exampleProtocol (x : Bool) : Protocol Bool Bool where
  State := Bool × Bool
  init := (rrSampler x).bind fun b => Sampler.pure (x,b)
  step s query := (rrSampler (if query then s.1 else s.2)).bind fun answer =>
    (rrSampler s.2).bind fun hidden => Sampler.pure ((s.1,hidden),answer)
  init_normalized := Sampler.normalized_bind _ _ (rr_normalized x) fun _ =>
    pure_normalized _
  step_normalized _s _query := Sampler.normalized_bind _ _ (rr_normalized _) fun _ =>
    Sampler.normalized_bind _ _ (rr_normalized _) fun _ => pure_normalized _

-- The exact same generic parallel interpreter runs both mechanisms.
example (x y : Bool) (a : Analyst (Sum Bool Bool) (Sum Bool Bool)) (n : Nat) :
    ((parallel (exampleProtocol x) (exampleProtocol y)).view a n).Normalized :=
  Protocol.view_normalized _ _ _

#print axioms Protocol.view_normalized
#print axioms parallel
#print axioms mixture_view_law
#print axioms exampleProtocol
end OpenDP.Dynamic.Protocols
