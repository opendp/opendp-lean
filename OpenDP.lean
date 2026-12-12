import Std

set_option warningAsError true

namespace OpenDP

/-- On natural numbers, bounding both directions of the inequality bounds
    absolute distance. This formulation avoids truncated subtraction. -/
structure Transformation where
  eval : Nat → Nat
  map : Nat → Nat
  stable : ∀ x y d : Nat, x ≤ y + d → eval x ≤ eval y + map d

def shift (k : Nat) : Transformation where
  eval x := x + k
  map d := d
  stable := by
    intro x y d h
    omega

def clamp (k : Nat) : Transformation where
  eval x := min x k
  map d := d
  stable := by
    intro x y d h
    omega

def chain (first second : Transformation) : Transformation where
  eval x := second.eval (first.eval x)
  map d := second.map (first.map d)
  stable x y d h := second.stable _ _ _ (first.stable x y d h)

theorem chain_abs_stable (first second : Transformation) (x y d : Nat)
    (h₁ : x ≤ y + d) (h₂ : y ≤ x + d) :
    (chain first second).eval x ≤ (chain first second).eval y + (chain first second).map d ∧
    (chain first second).eval y ≤ (chain first second).eval x + (chain first second).map d :=
  ⟨(chain first second).stable x y d h₁, (chain first second).stable y x d h₂⟩

/-- Keep the logical natural-number semantics; reject narrowing overflow. -/
def checkedUInt64 (n : Nat) : Option UInt64 :=
  if n < 2^64 then some n.toUInt64 else none

@[export odp_lean_shift]
def ffiShift (k : UInt64) : Transformation := shift k.toNat

@[export odp_lean_clamp]
def ffiClamp (k : UInt64) : Transformation := clamp k.toNat

@[export odp_lean_chain]
def ffiChain (first second : Transformation) : Transformation := chain first second

@[export odp_lean_eval]
def ffiEval (t : Transformation) (x : UInt64) : Option UInt64 :=
  checkedUInt64 (t.eval x.toNat)

@[export odp_lean_map]
def ffiMap (t : Transformation) (d : UInt64) : Option UInt64 :=
  checkedUInt64 (t.map d.toNat)

#print axioms shift
#print axioms clamp
#print axioms chain_abs_stable

end OpenDP
