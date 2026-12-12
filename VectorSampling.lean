module

public import OpenDP
public meta import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

open scoped ENNReal
@[expose] public section

set_option warningAsError true

namespace OpenDP.Dynamic.VectorSampling
open Compact (Cursor)
open CompactPrimary (Sampler)
open Sampling (Byte)

/-- A continuing iteration which starts with a byte read has strict
    entropy progress regardless of what its continuation does. -/
theorem byte_progress (f : S → Byte → Sampler (Sum A S)) :
    Sampler.Progress (fun s => Sampler.byte.bind (f s)) := by
  intro s c t d h
  change (do
    let (b,e) ← c.read
    (f s b).run e) = some (.inr t,d) at h
  cases he : c.read with
  | none => simp [he] at h
  | some r =>
    obtain ⟨b,e⟩ := r
    have hf : (f s b).run e = some (.inr t,d) := by simpa [he] using h
    have hs := (f s b).preserves e (.inr t) d hf
    unfold Cursor.read at he
    split at he
    next hc =>
      cases he
      obtain ⟨hb, hp⟩ := hs
      simp only [Cursor.view_length]
      rw [hb]
      omega
    next => contradiction

def byteLoop (f : S → Byte → Sampler (Sum A S)) (s : S) : Sampler A :=
  Sampler.loop (fun t => Sampler.byte.bind (f t)) (byte_progress f) s

/-- A geometric with tail 2^-n. Distributional proof is outstanding. -/
def geom (n : Nat) : Sampler Nat :=
  byteLoop (fun k b => Sampler.pure (if b.val < 128 then .inl k else .inr (k+1))) n

def allHeads : Nat → Sampler Bool
  | 0 => Sampler.pure true
  | n+1 => Sampler.byte.bind fun b =>
      if b.val < 128 then allHeads n else Sampler.pure false

/-- A restricted base-2 discrete Gaussian candidate.
    Difference of two geometric draws proposes mass proportional to
    2^-|z|; accept with probability 2^-(z²-|z|).
    Its full distribution and normalization proofs are NOT supplied. -/
def gaussian : Sampler Int :=
  byteLoop (fun (_ : Unit) b => do
    let a ← if b.val < 128 then Sampler.pure 0 else geom 1
    let c ← geom 0
    let z := (a : Int) - (c : Int)
    let m := z.natAbs
    let ok ← allHeads (m*m-m)
    return if ok then .inl z else .inr ()) ()

theorem pure_normalized (a : A) : (Sampler.pure a).Normalized := by
  classical
  change (∑' b, (Sampler.pure a).law b) = 1
  simp only [Sampler.law_pure]
  rw [tsum_eq_single a]
  · simp
  · intro b hb
    simp [hb]

theorem byte_normalized : Sampler.byte.Normalized := by
  change (∑' b : Byte, Sampler.byte.law b) = 1
  simp only [Sampler.law_byte, tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  simpa [one_div] using (ENNReal.mul_inv_cancel (a := (256 : ℝ≥0∞)) (by simp) (by simp))

theorem allHeads_normalized (n : Nat) : (allHeads n).Normalized := by
  induction n with
  | zero => exact pure_normalized true
  | succ n ih =>
    apply Sampler.normalized_bind _ _ byte_normalized
    intro b
    split
    · exact ih
    · exact pure_normalized false

/-- Exact probability of the acceptance coin used by the base-2 Gaussian.
    The factor 128/256 is left in the form directly obtained by counting. -/
set_option maxRecDepth 4096 in
theorem allHeads_true (n : Nat) :
    (allHeads n).law true = ((128 : ℝ≥0∞) * (1/256))^n := by
  induction n with
  | zero => simp [allHeads, Sampler.law_pure]
  | succ n ih =>
    rw [allHeads, Sampler.law_bind]
    have h (b : Byte) :
        (if b.val < 128 then allHeads n else Sampler.pure false).law true =
          if b.val < 128 then ((128 : ℝ≥0∞) * (1/256))^n else 0 := by
      split
      · exact ih
      · simp [Sampler.law_pure]
    simp only [Sampler.law_byte, h, tsum_fintype, mul_ite, mul_zero]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter fun b : Byte => b.val < 128).card = 128 := by decide
    rw [hc, pow_succ]
    ac_rfl

/-- Independent product, including its exact law; useful irrespective of
    the scalar distribution and its implementation. -/
def pair (p : Sampler A) (q : Sampler B) : Sampler (A × B) :=
  p.bind fun a => q.bind fun b => Sampler.pure (a,b)

theorem pair_normalized (p : Sampler A) (q : Sampler B)
    (hp : p.Normalized) (hq : q.Normalized) : (pair p q).Normalized :=
  Sampler.normalized_bind _ _ hp fun _ =>
    Sampler.normalized_bind _ _ hq fun _ => pure_normalized _

theorem pair_law (p : Sampler A) (q : Sampler B) (a : A) (b : B) :
    (pair p q).law (a,b) = p.law a * q.law b := by
  classical
  unfold pair
  rw [Sampler.law_bind]
  rw [tsum_eq_single a]
  · rw [Sampler.law_bind, tsum_eq_single b]
    · simp [Sampler.law_pure]
    · intro b' hb
      simp [Sampler.law_pure, Ne.symm hb]
  · intro a' ha
    rw [Sampler.law_bind]
    simp [Sampler.law_pure, Ne.symm ha]

/-- Generic finite batch. The proof does not depend on the scalar law. -/
def batch (p : Sampler A) : Nat → Array A → Sampler (Array A)
  | 0, acc => Sampler.pure acc
  | n+1, acc => p.bind fun a => batch p n (acc.push a)

theorem batch_normalized (p : Sampler A) (hp : p.Normalized)
    (n : Nat) (acc : Array A) : (batch p n acc).Normalized := by
  induction n generalizing acc with
  | zero => exact pure_normalized acc
  | succ n ih =>
    exact Sampler.normalized_bind _ _ hp fun a => ih (acc.push a)

/-- Commit each completed scalar draw while preserving unused entropy. -/
def checkpoint (p : Sampler A) (n : Nat) (h : IO.FS.Handle) :
    IO (Array A × Cursor) := do
  let mut c : Cursor := ⟨ByteArray.empty,0,Nat.zero_le _⟩
  let mut out := #[]
  for _ in [:n] do
    let (a,next) ← p.runBuffered h c
    c := next
    out := out.push a
  return (out,c)

/-- Scripted tape comparison checks the entire vector, not a checksum.
    The scripted source is not used for any private invocation. -/
def main : IO Unit := do
  let n := 10000
  let mut state : UInt64 := 123
  let mut bytes := ByteArray.emptyWithCapacity 1048576
  for _ in [:1048576] do
    state := state * 6364136223846793005 + 1
    bytes := bytes.push (state >>> 56).toUInt8
  let p := gaussian
  let start ← IO.monoNanosNow
  let some (expected,rest) := (batch p n #[]).run ⟨bytes,0,Nat.zero_le _⟩
    | throw (IO.userError "full scripted tape exhausted")
  IO.println s!"Gaussian full buffer n={n}: {((← IO.monoNanosNow)-start)/1000} us, bytes={rest.pos}"
  IO.FS.withTempFile fun file path => do
    file.write bytes
    file.flush
    for _ in [:3] do
      let h ← IO.FS.Handle.mk path .read
      let start ← IO.monoNanosNow
      let (out,c) ← checkpoint p n h
      unless out == expected && c.pos < c.bytes.size &&
          c.bytes[c.pos]! == bytes[rest.pos]! do
        throw (IO.userError "checkpoint output or suffix mismatch")
      IO.println s!"Gaussian checkpoint n={n}: {((← IO.monoNanosNow)-start)/1000} us"
  let h ← IO.FS.Handle.mk "/dev/urandom" .read
  let start ← IO.monoNanosNow
  let (out,_) ← checkpoint p n h
  unless out.size == n do throw (IO.userError "wrong vector length")
  IO.println s!"Gaussian OS entropy n={n}: {((← IO.monoNanosNow)-start)/1000} us, checksum={out.foldl (·+·) 0}"

#print axioms byte_progress
#print axioms allHeads_normalized
#print axioms allHeads_true
#print axioms pair_law
#print axioms batch_normalized
end OpenDP.Dynamic.VectorSampling

def main : IO Unit := OpenDP.Dynamic.VectorSampling.main
