module

public import OpenDP.Domains

@[expose] public section

set_option warningAsError true

namespace OpenDP


inductive AbsoluteDistance where | unit deriving DecidableEq
inductive DirectionalDistance where | unit deriving DecidableEq
inductive LengthDistance where | unit deriving DecidableEq
inductive SymmetricDistance where | unit deriving DecidableEq
inductive DiscreteDistance where | unit deriving DecidableEq

@[reducible]
instance : Metric AbsoluteDistance := ⟨Nat⟩
@[reducible]
instance : Metric DirectionalDistance := ⟨Nat × Nat⟩
@[reducible]
instance : Metric LengthDistance := ⟨Nat⟩
@[reducible]
instance : Metric SymmetricDistance := ⟨Nat⟩
@[reducible]
instance : Metric DiscreteDistance := ⟨Bool⟩

instance : MetricSpace (IntDomain Nat) AbsoluteDistance where
  close _ _ (x : Nat) (y : Nat) (d : Nat) := x ≤ y+d ∧ y ≤ x+d

instance : MetricSpace (IntDomain Int) AbsoluteDistance where
  close _ _ (x : Int) (y : Int) (d : Nat) := x ≤ y+(d : Int) ∧ y ≤ x+(d : Int)

instance : MetricSpace (IntDomain Nat) DirectionalDistance where
  close _ _ (x : Nat) (y : Nat) (d : Nat × Nat) := x ≤ y+d.1 ∧ y ≤ x+d.2

instance : MetricSpace FloatArrayDomain LengthDistance where
  close _ _ (x : FloatArray) (y : FloatArray) (d : Nat) := x.size ≤ y.size+d ∧ y.size ≤ x.size+d

/-- Unordered insertion/deletion adjacency. Common records cancel with
    multiplicity; no equality test or ordering on the carrier is required. -/
def SymmetricClose (x y : List A) (d : Nat) : Prop :=
  ∃ c a b : List A, x.Perm (c ++ a) ∧ y.Perm (c ++ b) ∧ a.length + b.length ≤ d

instance [Domain D] : MetricSpace (VectorDomain D) SymmetricDistance where
  close _ _ x y d := SymmetricClose x y d

instance : MetricSpace BoolDomain DiscreteDistance where
  close _ _ (x : Bool) (y : Bool) (d : Bool) := d = true ∨ x = y

/-- Coordinate distances on equal-length integer vectors. -/
inductive L1Distance where | unit deriving DecidableEq
/-- The distance parameter is the squared L2 radius, not its square root. -/
inductive SquaredL2Distance where | unit deriving DecidableEq

@[reducible]
instance : Metric L1Distance := ⟨Nat⟩
@[reducible]
instance : Metric SquaredL2Distance := ⟨Nat⟩

def coordinateDistance (power : Nat) (x y : List Int) : Nat :=
  (List.zipWith (fun a b => (a-b).natAbs ^ power) x y).sum

instance : MetricSpace (VectorDomain (IntDomain Int)) L1Distance where
  close _ _ x y d := x.length = y.length ∧ coordinateDistance 1 x y ≤ d

instance : MetricSpace (VectorDomain (IntDomain Int)) SquaredL2Distance where
  close _ _ x y d := x.length = y.length ∧ coordinateDistance 2 x y ≤ d

end OpenDP
