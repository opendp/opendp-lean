module

public import Std
public import OpenDP.Probability.Definitions

@[expose] public section

open scoped ENNReal

set_option warningAsError true

namespace OpenDP

namespace Sampling

abbrev Byte := Fin 256
abbrev Tape := StateT (List Byte) Option

def readByte : Tape Byte
  | [] => none
  | b :: rest => some (b, rest)

/-- Every successful tape evaluation has a consumed prefix, and its result
    depends only on that prefix. In particular no unconsumed byte is read. -/
def Causal (p : Tape α) : Prop :=
  ∀ xs a rest, p xs = some (a, rest) →
    ∃ used, xs = used ++ rest ∧ ∀ tail, p (used ++ tail) = some (a, tail)

/-- A minimal successful trace consumes exactly all of its input. -/
def Trace (p : Tape α) (a : α) := { u : List Byte // p u = some (a, []) }

noncomputable def weight (u : List Byte) : ℝ≥0∞ := (1 / 256) ^ u.length

/-- The SLang-compatible mass function. No normalization assumption. -/
noncomputable def denote (p : Tape α) (a : α) : ℝ≥0∞ :=
  ∑' u : Trace p a, weight u.val

end Sampling

namespace Compact

open Sampling (Byte)

structure Cursor where
  bytes : ByteArray
  pos : Nat
  valid : pos ≤ bytes.size

def Cursor.view (c : Cursor) : List Byte :=
  (c.bytes.data.toList.drop c.pos).map fun b => ⟨b.toNat, b.toNat_lt⟩

def Cursor.read (c : Cursor) : Option (Byte × Cursor) :=
  if h : c.pos < c.bytes.size then
    let b := c.bytes[c.pos]
    some (⟨b.toNat,b.toNat_lt⟩, ⟨c.bytes,c.pos+1,h⟩)
  else none

def viewResult (r : Option (A × Cursor)) : Option (A × List Byte) :=
  r.map fun (a,c) => (a,c.view)

/-- A canonical representation of a finite tape, used only to define its law. -/
def cursor (xs : List Byte) : Cursor :=
  ⟨⟨(xs.map fun b => UInt8.ofNatLT b.val b.isLt).toArray⟩, 0, Nat.zero_le _⟩

/-- A successful compact execution consumes a prefix. The same prefix
    yields the same result on any cursor with any remaining suffix.
    This also makes execution independent of the buffer representation. -/
def Causal (run : Cursor → Option (A × Cursor)) : Prop :=
  ∀ c a d, run c = some (a,d) →
    ∃ used, c.view = used ++ d.view ∧
      ∀ e tail, e.view = used ++ tail →
        ∃ f, run e = some (a,f) ∧ f.view = tail

structure FiniteSampler (A : Type) where
  run : Cursor → Option (A × Cursor)
  causal : Causal run

namespace FiniteSampler

/-- The logical tape is an observation of execution, not a second program. -/
def logical (p : FiniteSampler A) : Sampling.Tape A :=
  fun xs => viewResult (p.run (cursor xs))

end FiniteSampler

/-- A completed chunk returns an output and unused cursor. A suspended
    chunk retains the state and only the input needed to resume. -/
abbrev Chunk (A S : Type) := Sum (A × Cursor) (S × Cursor)

/-- Only a chunk transition is executable. Finite-tape semantics are
    derived from it; there is no separately stored sampler. -/
def Chunk.result : Chunk A S → Option (A × Cursor)
  | .inl r => some r
  | .inr _ => none

structure Sampler (A : Type) where
  State : Type
  initial : State
  step : State → Cursor → Chunk A State
  stateCausal : ∀ s, Causal (fun c => (step s c).result)
  resume : ∀ s c t d, step s c = .inr (t,d) →
    ∀ tail : List Byte,
      viewResult ((step s (cursor (c.view ++ tail))).result) =
      viewResult ((step t (cursor (d.view ++ tail))).result)

namespace Sampler

/-- A view for reusing the existing probability theorems. It contains
    exactly the projection of step, not an independent implementation. -/
def spec (p : Sampler A) (s : p.State) : FiniteSampler A :=
  ⟨fun c => (p.step s c).result,p.stateCausal s⟩

def run (p : Sampler A) (c : Cursor) : Option (A × Cursor) :=
  (p.step p.initial c).result

def logical (p : Sampler A) : Sampling.Tape A :=
  fun xs => viewResult (p.run (cursor xs))

noncomputable def law (p : Sampler A) : A → ℝ≥0∞ :=
  Sampling.denote p.logical

def Normalized (p : Sampler A) : Prop := ∑' a, p.law a = 1

end Sampler
end Compact
end OpenDP
