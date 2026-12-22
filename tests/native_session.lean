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
