import OpenDP.Dynamic.NativeSession
import OpenDP.Dynamic.Core

open OpenDP OpenDP.Dynamic OpenDP.Dynamic.NativeSession MeasureTheory

set_option warningAsError true

private def first := Compact.Sampler.byte

-- Use the actual host callback adapter and let both earlier answers affect the
-- final native sample. The callback's only declared observation is its Nat result.
private def hostStep (f : ForeignIOCallback) (a : Sampling.Byte) : Release Nat := do
  let b ← hostPostprocessStep f (.mk .nat a.val)
  let some n := b.as .nat | throw .type
  return n

private def last (a : Sampling.Byte) (b : Nat) : Compact.Sampler Nat :=
  Compact.Sampler.map (fun x : Sampling.Byte => a.val + 256 * b + 65536 * x.val) first

private theorem last_normalized (a : Sampling.Byte) (b : Nat) : (last a b).Normalized :=
  Compact.Sampler.map_normalized _ _ byte_norm

-- This is the very evaluator used by the live test. A declaration of a PMF is
-- not enough: the host must satisfy Local, and the environment must satisfy Opened.
private def mixed (f : ForeignIOCallback) : Release (Sampling.Byte × Nat × Nat) :=
  sandwich first (hostStep f) last

example {g : Guard} {env : Entropy.Stream → Entropy.Session} (h : Opened g env)
    (f : ForeignIOCallback) (law : Sampling.Byte → PMF Nat)
    (hf : ∀ a, Local coins g (hostStep f a) (law a)) (test : Sampling.Byte × Nat × Nat → Bool) :
    coins (event env (mixed f) test) =
      ((joint uniform law (fun a b => normalized (last a b) (last_normalized a b))).map test) true :=
  sandwich_law h first byte_norm (hostStep f) law hf last last_normalized test

example {g : Guard} {env : Entropy.Stream → Entropy.Session} (h : Opened g env)
    (f : ForeignIOCallback) (law : Sampling.Byte → PMF Nat)
    (hf : ∀ a, Local coins g (hostStep f a) (law a)) :
    ∀ᵐ z ∂coins, ∃ a u, runRelease (mixed f) ((env z.2).before z.1) = .ok a u :=
  successful h (sandwich_realizes first byte_norm (hostStep f) law hf last last_normalized)

-- A host error is part of the normalized observation, not missing mass.
-- The terminal encoding is proved equal to the actual postprocess release.
private theorem postprocess_error_law {g : Guard} {env : Entropy.Stream → Entropy.Session}
    (opened : Opened g env) (f : ForeignIOCallback) (law : Sampling.Byte → PMF (Except Error Value))
    (localLaw : ∀ a, Local coins g (hostPostprocessOutcome f (.mk .nat a.val)) (law a)) :
    coins {z | match runRelease
        (samplerRelease first >>= fun a => hostPostprocessStep f (.mk .nat a.val))
        ((env z.2).before z.1) with
      | .ok _ _ => False
      | .error _ _ => True} =
      ((uniform.bind law).map fun a => match a with | .ok _ => false | .error _ => true) true := by
  rw [show (samplerRelease first >>= fun a => hostPostprocessStep f (.mk .nat a.val)) =
      (samplerRelease first >>= fun a => hostPostprocessOutcome f (.mk .nat a.val)).raiseOutcome by
    rw [Release.raiseOutcome_bind]; rfl, runRelease_raiseOutcome]
  have h := actual_outcome_law opened
    (seq (sampler_realizes first byte_norm) (fun a => of_local (localLaw a)))
    (fun a => match a with | .ok _ => false | .error _ => true)
  refine (measure_congr ?_).trans h
  filter_upwards [] with z
  simp only [Set.mem_ofPred_eq, outcomeEvent]
  cases runReleaseOutcome
      (samplerRelease first >>= fun a => hostPostprocessOutcome f (.mk .nat a.val))
      ((env z.2).before z.1) <;> simp

#print axioms postprocess_error_law

private def drawOutcome : Compact.Sampler (Except Error Nat) :=
  Compact.Sampler.map (fun b : Sampling.Byte =>
    if b.val = 0 then .error .failedFunction else .ok b.val) first

private theorem drawOutcome_norm : drawOutcome.Normalized :=
  Compact.Sampler.map_normalized _ _ byte_norm

private def isFailure {A : Type} : Except Error A → Bool
  | .error _ => true
  | .ok _ => false

-- The mass is restricted to the entry history, not renormalized on
-- success. A genuine error is read from the same executable as the sampler.
private theorem drawOutcome_history {D : Set Sources} {s : Sources → Frame} {g : Guard}
    (good : Good coins g D s) (before : Sources → World)
    (opened : ∀ᵐ z ∂coins, z ∈ D →
      Entropy.openSource (before z) = .ok (s z).handle (s z).world ∧ (s z).cursor = Compact.cursor []) :
    coins (D ∩ {z | match runReleaseOutcome (samplerRelease drawOutcome) (before z) with
        | .error _ _ => True
        | .ok _ _ => False}) =
      coins D * ∑' a, if isFailure a then drawOutcome.law a else 0 := by
  apply trace_event drawOutcome_norm good _ (fun a => isFailure a = true)
  intro a tr
  obtain ⟨_,_,run⟩ := outcome_trace (samplerRelease_refines drawOutcome).2 good before opened a tr
  filter_upwards [run] with z hr hz
  simp only [hr hz]
  cases a <;> simp [isFailure]

#print axioms drawOutcome_history

-- Even correct point probabilities don't make a callback compositional.
example {g : Guard} {env : Entropy.Stream → Entropy.Session} (h : Opened g env)
    (r : Release Sampling.Byte)
    (peek : ∀ᵐ z ∂coins, let s := initial env z
      r s.handle s.cursor s.world = .ok (s.src s.used, s.cursor) s.world) :
    (∀ b, coins {z | let s := initial env z
      ∃ d u, r s.handle s.cursor s.world = .ok (b, d) u} = uniform b) ∧
    ¬ Realizes (observe coins g) r uniform :=
  ⟨peek_marginal r peek, peek_fails h r peek⟩

private def checkLive : IO Unit := do
  let other ← Entropy.openSource
  for _ in [:32] do
    let seen ← IO.mkRef (none : Option (Nat × Nat))
    let callback : ForeignIOCallback := fun v => do
      let some a := v.as .nat | throw (IO.userError "wrong host input type")
      if (← seen.get).isSome then throw (IO.userError "duplicate callback")
      let bytes ← other.read 1
      let some b := bytes[0]? | throw (IO.userError "host read failed")
      seen.set (some (a, b.toNat))
      return some (.mk .nat b.toNat)
    -- Instrument the entry to `last` separately; the host callback does not
    -- inspect the native cursor. This checks prefetch reuse, not independence.
    let expect ← IO.mkRef (none : Option Sampling.Byte)
    let instrumented (a : Sampling.Byte) : Release Nat := do
      let b ← hostStep callback a
      let cursor ← get
      expect.set cursor.view.head?
      return b
    let r := sandwich first instrumented last
    let toIOError := fun _ : Error => IO.userError "mixed release failed"
    let (a, b, c) ← (runRelease r).toIO toIOError
    let some (i, j) ← seen.get | throw (IO.userError "missing callback")
    let some k ← expect.get | throw (IO.userError "missing native prefetch")
    unless a.val == i && b == j && c == i + 256 * j + 65536 * k.val do
      throw (IO.userError "wrong joint value")
    -- Also invoke the uninstrumented evaluator covered by the two examples.
    seen.set none
    let (a', b', c') ← (runRelease (mixed callback)).toIO toIOError
    unless (← seen.get) == some (a'.val, b') && c' % 65536 == a'.val + 256 * b' do
      throw (IO.userError "wrong mixed release")

#eval checkLive
