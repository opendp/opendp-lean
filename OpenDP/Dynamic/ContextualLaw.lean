module

public import OpenDP.Dynamic.NativeSession
public import OpenDP.Core.Composition

@[expose] public section

/-! The law of the executable payload, independent of dynamic packing. -/

set_option warningAsError true

namespace OpenDP.Dynamic.Contextual

open NativeSession
open scoped ENNReal

variable {D M E N A B : Type}
variable [Domain D] [Metric M] [MetricSpace D M]
variable [Domain E] [Metric N] [MetricSpace E N]
variable {g : Guard}

abbrev EvalMeasurement (D M A : Type) [Domain D] [Metric M] [MetricSpace D M] :=
  OpenDP.Internal.MeasurementProgram D M A (Except Error) Release

abbrev EvalTransformation (D M E N : Type) [Domain D] [Metric M] [MetricSpace D M]
    [Domain E] [Metric N] [MetricSpace E N] :=
  OpenDP.Transformation D M E N (Except Error)

abbrev InputLaw (m : EvalMeasurement D M A) :=
  (x : Domain.Carrier D) → Domain.member m.inputDomain x → PMF A

/-- Every successful public map gives its full directional guarantee on the
    very PMFs used in the execution proof. A rejected map claims no bound. -/
def Private (m : EvalMeasurement D M A) (p : InputLaw m) : Prop :=
  ∀ x y d bound (hx : Domain.member m.inputDomain x) (hy : Domain.member m.inputDomain y),
    MetricSpace.close m.inputDomain m.inputMetric x y d → m.map d = .ok bound →
    bound.Holds (p x hx) (p y hy)

/-- One normalized law per valid input, shared by execution and accounting. -/
def Sound (g : Guard) (m : EvalMeasurement D M A) : Prop :=
  ∃ p : InputLaw m,
    (∀ x hx, Realizes (observe coins g) (m.eval x) (p x hx)) ∧ Private m p

/-- The callback's external obligation is local to its evaluator and claimed
    map. Installing the callback does not supply evidence of this obligation. -/
def CallbackContract (g : Guard) (m : EvalMeasurement D M A) : Prop :=
  ∃ p : InputLaw m, (∀ x hx, Local coins g (m.eval x) (p x hx)) ∧ Private m p

private theorem pmfProbability (p : PMF A) : Law.IsProbability (p : Law A) := p.tsum_coe

private noncomputable def pairLaw (p : PMF A) (q : PMF B) : PMF (A × B) :=
  p.bind fun a => q.bind fun b => PMF.pure (a, b)

private theorem pairLaw_eq (p : PMF A) (q : PMF B) :
    (pairLaw p q : Law (A × B)) = Law.product p q := by
  classical
  funext ab
  obtain ⟨a, b⟩ := ab
  simp only [pairLaw, PMF.bind_apply, PMF.pure_apply, Prod.mk.injEq, Law.product]
  rw [tsum_eq_single a]
  · rw [tsum_eq_single b]
    · simp
    · intro j hj
      simp [Ne.symm hj]
  · intro i hi
    simp [Ne.symm hi]

theorem pairSound {m : EvalMeasurement D M A} {n : EvalMeasurement D M B}
    (hm : Sound g m) (hn : Sound g n) (hd : m.inputDomain = n.inputDomain)
    (hk : m.inputMetric = n.inputMetric) : Sound g (m.pairUnchecked n) := by
  obtain ⟨p, hp, hpriv⟩ := hm
  obtain ⟨q, hq, hpriv'⟩ := hn
  refine ⟨fun x hx => pairLaw (p x hx) (q x (hd ▸ hx)), fun x hx =>
    seq (hp x hx) fun a => seq (hq x (hd ▸ hx)) fun b => ret (a,b), ?_⟩
  intro x y d bound hx hy hclose hmap
  change (do let a ← m.map d; let b ← n.map d; pure (a.product b)) = .ok bound at hmap
  cases ml : m.map d with
  | error e => simp [ml, Bind.bind, Except.bind] at hmap
  | ok a =>
    cases nr : n.map d with
    | error e => simp [ml, nr, Bind.bind, Except.bind] at hmap
    | ok b =>
      have hb : a.product b = bound := by simpa [ml, nr, Bind.bind, Except.bind, Pure.pure, Except.pure] using hmap
      subst bound
      change MetricSpace.close m.inputDomain m.inputMetric x y d at hclose
      have hc := hclose
      rw [hd, hk] at hc
      change (a.product b).Holds (pairLaw (p x hx) (q x (hd ▸ hx)))
        (pairLaw (p y hy) (q y (hd ▸ hy)))
      rw [pairLaw_eq, pairLaw_eq]
      exact PrivacyGuarantee.product_sound _ _ _ _ _ _ (hpriv _ _ _ _ hx hy hclose ml)
        (hpriv' _ _ _ _ (hd ▸ hx) (hd ▸ hy) hc nr)
        (pmfProbability _) (pmfProbability _) (pmfProbability _) (pmfProbability _)

def liftEval (r : Except Error X) (k : X → Release A) : Release A :=
  match r with
  | .ok x => k x
  | .error e => throw e

theorem preSound {t : EvalTransformation D M E N} {m : EvalMeasurement E N A}
    (ht : t.IsSound) (hm : Sound g m) (hd : t.outputDomain = m.inputDomain)
    (hk : t.outputMetric = m.inputMetric) : Sound g (t.thenMeasurementUnchecked m liftEval) := by
  classical
  obtain ⟨p, hp, hpriv⟩ := hm
  choose out run mem using ht.1
  refine ⟨fun x hx => p (out x hx) (hd ▸ mem x hx), ?_, ?_⟩
  · intro x hx
    change Realizes (observe coins g) (liftEval (t.eval x) m.eval) _
    rw [run x hx]
    exact hp _ _
  · intro x y d bound hx hy hclose hmap
    change t.map d >>= m.map = .ok bound at hmap
    cases he : t.map d with
    | error e => simp [he, Bind.bind, Except.bind] at hmap
    | ok s =>
      have hc := ht.2 x y d _ _ s hx hy hclose (run x hx) (run y hy) he
      rw [hd, hk] at hc
      exact hpriv _ _ _ _ (hd ▸ mem x hx) (hd ▸ mem y hy) hc
        (by simpa [he, Bind.bind, Except.bind] using hmap)

theorem push_eq (p : PMF A) (f : A → B) : (p.map f : Law B) = Law.push p f := by
  classical
  funext b
  rw [PMF.map_apply]
  unfold Law.push
  exact tsum_congr fun a => by rw [eq_comm (a := b)]

theorem callbackSound {m : EvalMeasurement D M A} (h : CallbackContract g m) : Sound g m :=
  let ⟨p, hp, hpriv⟩ := h
  ⟨p, fun x hx => of_local (hp x hx), hpriv⟩

theorem samplerSound (m : Measurement D M A Id Compact.Sampler) (r : EvalMeasurement D M A)
    (hd : r.inputDomain = m.inputDomain) (hm : r.inputMetric = m.inputMetric)
    (hmap : ∀ d, r.map d = .ok (m.map d)) (heval : ∀ x, Release.Refines (r.eval x) (m.eval x)) :
    Sound g r := by
  have norm : ∀ x, Domain.member r.inputDomain x → (m.eval x).Normalized :=
    fun x hx => m.normalized x (hd ▸ hx)
  refine ⟨fun x hx => normalized (m.eval x) (norm x hx),
    fun x hx => of_refines (heval x) (norm x hx), ?_⟩
  intro x y d bound hx hy hclose h
  rw [hmap d] at h
  cases h
  rw [hd, hm] at hclose
  exact m.private' x y d (hd ▸ hx) (hd ▸ hy) hclose

/-- The execution of a deterministic postprocessor may have effects, but it
    must realize the point mass of one input-independent function of the release. -/
theorem postprocessWithSound {m : EvalMeasurement D M A} (h : Sound g m)
    (f : A → B) (run : A → Release B)
    (hr : ∀ a, Realizes (observe coins g) (run a) (PMF.pure (f a))) :
    Sound g ({m with eval := fun x => m.eval x >>= run} : EvalMeasurement D M B) := by
  obtain ⟨p, hp, hpriv⟩ := h
  refine ⟨fun x hx => (p x hx).map f, ?_, ?_⟩
  · intro x hx
    exact seq (hp x hx) hr
  · intro x y d b hx hy hc hb
    change b.Holds ((p x hx).map f) ((p y hy).map f)
    rw [push_eq, push_eq]
    exact b.push_sound _ _ f (hpriv _ _ _ _ hx hy hc hb) (pmfProbability _) (pmfProbability _)

theorem postprocessSound {m : EvalMeasurement D M A} (h : Sound g m) (f : A → B) :
    Sound g (m.postprocess f) :=
  postprocessWithSound h f (fun a => pure (f a)) (fun a => ret (f a))

theorem transferSound {m n : EvalMeasurement D M A} (h : Sound g m)
    (hd : n.inputDomain = m.inputDomain) (hk : n.inputMetric = m.inputMetric)
    (he : n.eval = m.eval)
    (hm : ∀ d b, n.map d = .ok b → ∃ a, m.map d = .ok a ∧
      ∀ p q : PMF A, a.Holds p q → b.Holds p q) : Sound g n := by
  obtain ⟨p, hp, hpriv⟩ := h
  refine ⟨fun x hx => p x (hd ▸ hx), fun x hx => he.symm ▸ hp x (hd ▸ hx), ?_⟩
  intro x y d b hx hy hc hb
  obtain ⟨a, ha, impl⟩ := hm d b hb
  rw [hd, hk] at hc
  exact impl _ _ (hpriv _ _ _ _ (hd ▸ hx) (hd ▸ hy) hc ha)

attribute [local instance] releaseLawfulMonad

theorem composeSound (domain : D) (metric : M) (hc : MetricSpace.compatible domain metric)
    (ms : List (EvalMeasurement D M A))
    (h : ∀ m ∈ ms, domain = m.inputDomain ∧ metric = m.inputMetric ∧ Sound g m) :
    Sound g (OpenDP.Internal.MeasurementProgram.composeUnchecked domain metric hc ms id) := by
  induction ms with
  | nil =>
    refine ⟨fun _ _ => PMF.pure [], fun _ _ => ret [], ?_⟩
    intro x y d b hx hy hclose hb
    cases hb
    exact PrivacyGuarantee.pureDP_sound _ _ _
      (MaxDivergence.reflexive _) (MaxDivergence.reflexive _)
  | cons m ms ih =>
    obtain ⟨hd, hk, hm⟩ := h m List.mem_cons_self
    cases ms with
    | nil =>
      refine transferSound (postprocessSound hm (fun a => [a])) hd hk ?_ ?_
      · rfl
      · intro d b hb
        exact ⟨b, hb, fun _ _ z => z⟩
    | cons n ns =>
      let tail := OpenDP.Internal.MeasurementProgram.composeUnchecked domain metric hc (n :: ns) id
      have ht : Sound g tail := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
      refine transferSound (postprocessSound (pairSound hm ht hd.symm hk.symm)
        (fun (a, as) => a :: as)) hd hk ?_ ?_
      · funext x
        simp only [OpenDP.Internal.MeasurementProgram.composeUnchecked, id_eq]
        rw [List.mapM_cons]
        change (m.eval x >>= fun a => tail.eval x >>= fun as => pure (a :: as)) =
          (m.eval x >>= fun a => tail.eval x >>= fun as => pure (a, as)) >>=
            fun (a, as) => pure (a :: as)
        rw [release_bind_assoc]
        congr 1
        funext a
        rw [release_bind_assoc]
        simp only [pure_bind]
      · intro d b hb
        exact ⟨b, hb, fun _ _ z => z⟩

/-- The same law accounts for every successful public map and describes the
    actual result under the explicit source-coupling premise. -/
theorem observed {m : EvalMeasurement D M A} (h : Sound g m) :
    ∃ p : InputLaw m, Private m p ∧ ∀ env, Opened g env → ∀ x hx test,
      coins (event env (m.eval x) test) = ((p x hx).map test) true := by
  obtain ⟨p, hp, hpriv⟩ := h
  exact ⟨p, hpriv, fun _ he x hx test => actual_law he (hp x hx) test⟩

end OpenDP.Dynamic.Contextual

namespace OpenDP.Dynamic

instance : MeasurementEffect (Except Error) Release where
  Context := NativeSession.Guard
  Premise p := p
  Sound := Contextual.Sound

end OpenDP.Dynamic

namespace OpenDP.Dynamic.Contextual

open NativeSession

variable {D M E N A B : Type}
variable [Domain D] [Metric M] [MetricSpace D M]
variable [Domain E] [Metric N] [MetricSpace E N]

/-- A typed measurement whose evaluator runs in a live release session. -/
abbrev LiveMeasurement (D M A : Type) [Domain D] [Metric M] [MetricSpace D M] :=
  Measurement D M A (Except Error) Release

/-- Record the local contract on the actual evaluator and map. -/
def ofCallback (m : EvalMeasurement D M A) : LiveMeasurement D M A where
  toProgram := m
  obligation := fun g => CallbackContract g m
  checked := fun _ h => callbackSound h

/-- Preprocessing requires a stable transformation and compatible descriptors. -/
def preprocess (t : EvalTransformation D M E N) (m : LiveMeasurement E N A)
    (compatible : Prop)
    (agree : compatible → t.outputDomain = m.inputDomain ∧ t.outputMetric = m.inputMetric) :
    LiveMeasurement D M A where
  toProgram := t.thenMeasurementUnchecked m.toProgram liftEval
  obligation := fun g => t.assumptions ∧ m.assumptions g ∧ compatible
  checked := fun g ⟨ht, hm, hc⟩ =>
    let ⟨hd, hk⟩ := agree hc
    preSound (t.checked ht) (m.checked g hm) hd hk

/-- Pair two releases on the same input using the common product accountant. -/
def pair (m : LiveMeasurement D M A) (n : LiveMeasurement D M B) (compatible : Prop)
    (agree : compatible → m.inputDomain = n.inputDomain ∧ m.inputMetric = n.inputMetric) :
    LiveMeasurement D M (A × B) where
  toProgram := m.toProgram.pairUnchecked n.toProgram
  obligation := fun g => m.assumptions g ∧ n.assumptions g ∧ compatible
  checked := fun g ⟨hm, hn, hc⟩ =>
    let ⟨hd, hk⟩ := agree hc
    pairSound (m.checked g hm) (n.checked g hn) hd hk

/-- A total function of a release keeps the same map and assumptions. -/
def postprocess (m : LiveMeasurement D M A) (f : A → B) : LiveMeasurement D M B where
  toProgram := m.toProgram.postprocess f
  obligation := m.assumptions
  checked := fun g h => postprocessSound (m.checked g h) f

/-- An effectful renderer owes a local law for one fixed function of its input. -/
def PostprocessContract (g : Guard) (run : A → Release B) : Prop :=
  ∃ finish : A → B, ∀ a, Local coins g (run a) (PMF.pure (finish a))

/-- Install a renderer while retaining its contract as an explicit premise. -/
def postprocessWith (m : LiveMeasurement D M A) (run : A → Release B) : LiveMeasurement D M B where
  toProgram := {m.toProgram with eval := fun x => m.eval x >>= run}
  obligation := fun g => m.assumptions g ∧ PostprocessContract g run
  checked := fun g ⟨hm, finish, hf⟩ =>
    postprocessWithSound (m.checked g hm) finish run (fun a => of_local (hf a))

end OpenDP.Dynamic.Contextual
