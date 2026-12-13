module

public import OpenDP.Core

@[expose] public section

set_option warningAsError true

namespace OpenDP


/-- Independently optional inclusive bounds. -/
structure Bounds (A : Type) where
  lower : Option A := none
  upper : Option A := none
  deriving DecidableEq

def Bounds.member [LE A] (b : Bounds A) (x : A) : Prop :=
  (match b.lower with | none => True | some lo => lo ≤ x) ∧
  (match b.upper with | none => True | some hi => x ≤ hi)

structure IntDomain (A : Type) where
  bounds : Bounds A := {}
  deriving DecidableEq

@[reducible]
instance [LE A] : Domain (IntDomain A) where
  Carrier := A
  member d x := d.bounds.member x

def IntDomain.memberDecidable [LE A] [DecidableRel ((· ≤ ·) : A → A → Prop)]
    (d : IntDomain A) (x : A) :
    Decidable (Domain.member d x) := by
  change Decidable (d.bounds.member x)
  unfold Bounds.member
  cases d.bounds.lower <;> cases d.bounds.upper <;> infer_instance

structure FloatDomain (A : Type) where
  bounds : Bounds A := {}
  nan : Bool := false
  deriving DecidableEq

def FloatDomain.member [LE A] (isNaN : A → Bool) (d : FloatDomain A) (x : A) : Prop :=
  if isNaN x then d.nan = true else d.bounds.member x

@[reducible]
instance : Domain (FloatDomain Float) where
  Carrier := Float
  member := FloatDomain.member Float.isNaN

@[reducible]
instance : Domain (FloatDomain Float32) where
  Carrier := Float32
  member := FloatDomain.member Float32.isNaN

structure VectorDomain (D : Type) where
  elementDomain : D
  size : Option Nat := none
  deriving DecidableEq

@[reducible]
instance [Domain D] : Domain (VectorDomain D) where
  Carrier := List (Domain.Carrier D)
  member d xs :=
    (match d.size with | none => True | some n => xs.length = n) ∧
    ∀ x ∈ xs, Domain.member d.elementDomain x

/-- Packed binary64 vectors retain their element and size descriptors. -/
structure FloatArrayDomain where
  elementDomain : FloatDomain Float := { nan := true }
  size : Option Nat := none
  deriving DecidableEq

@[reducible]
instance : Domain FloatArrayDomain where
  Carrier := FloatArray
  member d xs :=
    (match d.size with | none => True | some n => xs.size = n) ∧
    ∀ i : Fin xs.size, Domain.member d.elementDomain (xs[i.val]'i.isLt)

inductive BoolDomain where
  | all
  deriving DecidableEq

@[reducible]
instance : Domain BoolDomain where
  Carrier := Bool
  member _ _ := True

end OpenDP
