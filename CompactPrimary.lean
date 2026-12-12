import CompactTape
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

set_option warningAsError true
open scoped ENNReal
namespace OpenDP.Dynamic.CompactPrimary
open Sampling (Byte)
open Compact (Cursor viewResult)

def cursor (xs : List Byte) : Cursor :=
  ⟨⟨(xs.map fun b => UInt8.ofNatLT b.val b.isLt).toArray⟩, 0, Nat.zero_le _⟩

@[simp] theorem view_cursor (xs : List Byte) : (cursor xs).view = xs := by
  simp [cursor, Cursor.view, List.map_map, Function.comp_def]

/-- The executable cursor function is the only computational field.
    The list interpretation is an erased existence proof. -/
structure Sampler (A : Type) where
  run : Cursor → Option (A × Cursor)
  sound : ∃ p : Sampling.Sampler A, ∀ c, viewResult (run c) = p.run c.view
  preserves : ∀ c a d, run c = some (a,d) → d.bytes = c.bytes ∧ c.pos ≤ d.pos

namespace Sampler

/-- Derive the logical interpretation from the actual executable function
    by running on a canonical cursor. No separate logical implementation. -/
def logical (p : Sampler A) : Sampling.Tape A :=
  fun xs => viewResult (p.run (cursor xs))

theorem logical_eq (p : Sampler A) (q : Sampling.Sampler A)
    (h : ∀ c, viewResult (p.run c) = q.run c.view) : p.logical = q.run := by
  funext xs
  simp [logical, h]

theorem refines (p : Sampler A) (c : Cursor) :
    viewResult (p.run c) = p.logical c.view := by
  obtain ⟨q,hq⟩ := p.sound
  rw [p.logical_eq q hq]
  exact hq c

def asLogical (p : Sampler A) : Sampling.Sampler A :=
  ⟨p.logical, by
    obtain ⟨q,hq⟩ := p.sound
    rw [p.logical_eq q hq]
    exact q.causal⟩

/-- The existing compact refinement constructors become proof lemmas.
    Their logical sampler indices occur only in erased fields. -/
def ofImpl {p : Sampling.Sampler A} (i : Compact.Impl p) : Sampler A :=
  ⟨i.run, ⟨p,i.refines⟩, i.preserves⟩

def toImpl (p : Sampler A) : Compact.Impl p.asLogical :=
  ⟨p.run, p.refines, p.preserves⟩

def pure (a : A) : Sampler A := ofImpl (Compact.Impl.pure a)
def byte : Sampler Byte := ofImpl Compact.Impl.byte

def bind (p : Sampler A) (f : A → Sampler B) : Sampler B :=
  ofImpl (p.toImpl.bind fun a => (f a).toImpl)

instance : Monad Sampler where
  pure := pure
  bind := bind

theorem logical_bind (p : Sampler A) (f : A → Sampler B) :
    (p.bind f).logical = p.logical >>= fun a => (f a).logical := by
  exact logical_eq (p.bind f) (p.asLogical.bind fun a => (f a).asLogical)
    (p.toImpl.bind fun a => (f a).toImpl).refines

noncomputable def law (p : Sampler A) : A → ℝ≥0∞ :=
  Sampling.denote p.logical

theorem law_bind (p : Sampler A) (f : A → Sampler B) (b : B) :
    (p.bind f).law b = ∑' a, p.law a * (f a).law b := by
  unfold law
  rw [logical_bind]
  exact Sampling.denote_bind p.logical (fun a => (f a).logical) p.asLogical.causal b

/-- Progress can be stated directly on the executable cursor. -/
def Progress (body : S → Sampler (Sum A S)) : Prop :=
  ∀ s c t d, (body s).run c = some (.inr t,d) →
    d.view.length < c.view.length

theorem logical_progress (body : S → Sampler (Sum A S)) (h : Progress body) :
    Sampling.Sampler.Progress (fun s => (body s).asLogical) := by
  intro s xs t rest he
  change viewResult ((body s).run (cursor xs)) = some (.inr t,rest) at he
  cases hr : (body s).run (cursor xs) with
  | none => simp [hr, viewResult] at he
  | some r =>
    obtain ⟨a,d⟩ := r
    simp only [hr, viewResult, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    simpa using h s (cursor xs) t d hr

def loop (body : S → Sampler (Sum A S)) (h : Progress body) (s : S) : Sampler A :=
  ofImpl (Compact.Impl.loop (logical_progress body h) (fun t => (body t).toImpl) s)

/-- Both combinator layers now share one executable cursor program. -/
def rr (x : Bool) : Sampler Bool :=
  byte.bind fun b => pure (rrEval x b)

theorem rr_law (x : Bool) : (rr x).law = (rrSampler x).law := by
  funext a
  unfold law Sampling.Sampler.law
  rw [logical_eq (rr x) (rrSampler x)]
  exact (Compact.rr x).refines

#print axioms logical_bind
#print axioms law_bind
#print axioms loop
#print axioms rr_law
end Sampler
end OpenDP.Dynamic.CompactPrimary
