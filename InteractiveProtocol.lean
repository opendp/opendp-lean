import OpenDP
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.NormNum

open scoped ENNReal
set_option warningAsError true

namespace OpenDP.Dynamic.Interactive
open Sampling (Sampler)

/-- Pointwise bounds compose for a shared adaptive continuation. The
    second bound is required for every possible first output. -/
theorem bind_bound (p q : Sampler A) (f g : A → Sampler B)
    (m n : ℝ≥0∞) (hp : ∀ a, p.law a ≤ m * q.law a)
    (hf : ∀ a b, (f a).law b ≤ n * (g a).law b) (b : B) :
    (p.bind f).law b ≤ (m*n) * (q.bind g).law b := by
  change Sampling.denote (p.run >>= fun a => (f a).run) b ≤
    (m*n) * Sampling.denote (q.run >>= fun a => (g a).run) b
  rw [Sampling.denote_bind _ _ p.causal, Sampling.denote_bind _ _ q.causal,
      ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro a
  calc
    Sampling.denote p.run a * Sampling.denote (f a).run b ≤
        (m * q.law a) * (n * (g a).law b) := mul_le_mul' (hp a) (hf a b)
    _ = _ := by
      change (m * q.law a) * (n * (g a).law b) =
        (m*n) * (q.law a * (g a).law b)
      ac_rfl

theorem pure_normalized (a : A) : (Sampler.pure a).Normalized := by
  classical
  unfold Sampler.Normalized Sampler.law
  change (∑' b, Sampling.denote (pure a : Sampling.Tape A) b) = 1
  simp only [Sampling.denote_pure]
  rw [tsum_eq_single a]
  · simp
  · intro b hb
    simp [hb]

theorem rr_point_bound (x y a : Bool) :
    (rrSampler x).law a ≤ ((if x = y then 1 else 3 : Nat) : ℝ≥0∞) *
      (rrSampler y).law a := by
  unfold Sampler.law
  rw [rr_point, rr_point, ← mul_assoc]
  apply mul_le_mul' ?_ le_rfl
  have h : (if x = a then 192 else 64 : Nat) ≤
      (if x = y then 1 else 3 : Nat) * (if y = a then 192 else 64 : Nat) := by
    cases x <;> cases y <;> cases a <;> decide
  exact_mod_cast h

/-- Two independent cached private bits. State is hidden; each query may
    alter the state, but the only private dependence is initialization. -/
def initState (x : Bool × Bool) : Sampler (Bool × Bool) :=
  (rrSampler x.1).bind fun a =>
    (rrSampler x.2).bind fun b => Sampler.pure (a,b)

theorem initialize_normalized (x : Bool × Bool) : (initState x).Normalized :=
  Sampler.normalized_bind _ _ (rr_normalized x.1) fun _ =>
    Sampler.normalized_bind _ _ (rr_normalized x.2) fun _ => pure_normalized _

noncomputable def budget (x y : Bool × Bool) : ℝ≥0∞ :=
  ((if x.1 = y.1 then 1 else 3 : Nat) : ℝ≥0∞) *
  ((if x.2 = y.2 then 1 else 3 : Nat) : ℝ≥0∞)

theorem initialize_bound (x y : Bool × Bool) (s : Bool × Bool) :
    (initState x).law s ≤ budget x y * (initState y).law s := by
  unfold initState budget
  apply bind_bound _ _ _ _ _ _ (rr_point_bound x.1 y.1)
  intro a b
  have h := bind_bound (rrSampler x.2) (rrSampler y.2)
    (fun z => Sampler.pure (a,z)) (fun z => Sampler.pure (a,z))
    ((if x.2 = y.2 then 1 else 3 : Nat) : ℝ≥0∞) 1
    (rr_point_bound x.2 y.2) (fun _ _ => by rw [one_mul]) b
  simpa only [mul_one] using h

/-- A query selects one of two active mechanisms. Return its cached bit
    and toggle that mechanism's state. Repeated replies are correlated. -/
def step (s : Bool × Bool) (q : Bool) : (Bool × Bool) × Bool :=
  if q then ((s.1, !s.2), s.2) else ((!s.1, s.2), s.1)

abbrev Analyst := List (Bool × Bool) → Bool

/-- A finite adaptive analyst may choose either mechanism from the entire
    public transcript. All queries and answers are retained in that transcript. -/
def transcript (analyst : Analyst) : Nat → (Bool × Bool) →
    List (Bool × Bool) → List (Bool × Bool)
  | 0, _, history => history
  | n+1, s, history =>
    let q := analyst history
    let (next, a) := step s q
    transcript analyst n next ((q,a)::history)

def release (x : Bool × Bool) (analyst : Analyst) (n : Nat) :
    Sampler (List (Bool × Bool)) :=
  (initState x).bind fun s => Sampler.pure (transcript analyst n s [])

theorem release_normalized (x : Bool × Bool) (analyst : Analyst) (n : Nat) :
    (release x analyst n).Normalized :=
  Sampler.normalized_bind _ _ (initialize_normalized x) fun _ => pure_normalized _

/-- Arbitrary finite interleaving, including adaptive routing. No budget
    is spent after the two independent private initializations. -/
theorem release_bound (x y : Bool × Bool) (analyst : Analyst) (n : Nat)
    (event : List (Bool × Bool) → Bool) :
    Law.mass (release x analyst n).law event ≤
      budget x y * Law.mass (release y analyst n).law event := by
  apply Law.mass_le_mul _ _ _ _ event
  intro a
  have h := bind_bound (initState x) (initState y)
    (fun s => Sampler.pure (transcript analyst n s []))
    (fun s => Sampler.pure (transcript analyst n s []))
    (budget x y) 1 (initialize_bound x y) (fun _ _ => by rw [one_mul]) a
  simpa only [release, mul_one] using h

theorem one_changed (x y : Bool × Bool) (h : x.1 = y.1 ∨ x.2 = y.2) :
    budget x y ≤ 3 := by
  unfold budget
  rcases h with h | h
  · simp [h]
    split <;> norm_num
  · simp [h]
    split <;> norm_num

/-- A deliberately restricted fresh-randomness protocol. Given its initial
    private state and public transcript, the current state is deterministic.
    This is not the general hidden-random-state concurrent composition case. -/
structure Protocol (S Q A : Type) where
  reply : S → Q → Sampler A
  update : S → Q → A → S

def Protocol.run (p : Protocol S Q A) (analyst : List (Q × A) → Q) :
    Nat → S → List (Q × A) → Sampler (List (Q × A))
  | 0, _, history => Sampler.pure history
  | n+1, state, history =>
    let q := analyst history
    (p.reply state q).bind fun a =>
      p.run analyst n (p.update state q a) ((q,a)::history)

theorem Protocol.run_normalized (p : Protocol S Q A)
    (analyst : List (Q × A) → Q)
    (h : ∀ s q, (p.reply s q).Normalized)
    (n : Nat) (s : S) (history : List (Q × A)) :
    (p.run analyst n s history).Normalized := by
  induction n generalizing s history with
  | zero => exact pure_normalized history
  | succ n ih =>
    exact Sampler.normalized_bind _ _ (h s (analyst history)) fun a =>
      ih (p.update s (analyst history) a) ((analyst history,a)::history)

/-- Same public answer yields related private successor states. The local
    answer bound then composes for arbitrary finite adaptive analysts. -/
theorem Protocol.run_bound (p : Protocol S Q A)
    (analyst : List (Q × A) → Q) (R : S → S → Prop) (m : ℝ≥0∞)
    (hr : ∀ s t q a, R s t → (p.reply s q).law a ≤ m * (p.reply t q).law a)
    (hu : ∀ s t q a, R s t → R (p.update s q a) (p.update t q a))
    (n : Nat) (s t : S) (h : R s t) (history output : List (Q × A)) :
    (p.run analyst n s history).law output ≤
      m^n * (p.run analyst n t history).law output := by
  induction n generalizing s t history output with
  | zero => simp [Protocol.run]
  | succ n ih =>
    rw [pow_succ, mul_comm (m^n) m]
    unfold Protocol.run
    apply bind_bound _ _ _ _ m (m^n)
    · intro a
      exact hr s t (analyst history) a h
    · intro a b
      exact ih _ _ (hu s t (analyst history) a h) _ b

/-- Fresh private responses, rather than merely postprocessing an initial
    private release. The selected input bit is updated using the answer,
    so future responses depend on the previous public transcript. -/
def fresh : Protocol (Bool × Bool) Bool Bool where
  reply s q := rrSampler (if q then s.2 else s.1)
  update s q a :=
    if q then (s.1, s.2 != a) else (s.1 != a, s.2)

theorem fresh_bound (analyst : Analyst) (n : Nat) (s t : Bool × Bool)
    (event : List (Bool × Bool) → Bool) :
    Law.mass (fresh.run analyst n s []).law event ≤
      (3 : ℝ≥0∞)^n * Law.mass (fresh.run analyst n t []).law event := by
  apply Law.mass_le_mul _ _ _ _ event
  intro a
  apply Protocol.run_bound fresh analyst (fun _ _ => True) 3
  · intro s t q a _
    unfold fresh
    have h := rr_point_bound (if q then s.2 else s.1) (if q then t.2 else t.1) a
    refine h.trans (mul_le_mul' ?_ le_rfl)
    split <;> split <;> norm_num
  · intros
    trivial
  · trivial

theorem fresh_normalized (analyst : Analyst) (n : Nat) (s : Bool × Bool) :
    (fresh.run analyst n s []).Normalized := by
  apply Protocol.run_normalized
  intro s q
  exact rr_normalized (if q then s.2 else s.1)

#print axioms Protocol.run_bound
#print axioms fresh_bound
#print axioms fresh_normalized
#print axioms release_bound
#print axioms release_normalized
#print axioms one_changed
end OpenDP.Dynamic.Interactive
