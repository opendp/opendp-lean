module

public import OpenDP.Domains

@[expose] public section

set_option warningAsError true

namespace OpenDP


/-- The caller selects the representation of the distance independently
    of the data carrier. Existing integer spaces retain their default. -/
inductive AbsoluteDistance (Q : Type := Nat) where | unit deriving DecidableEq

@[reducible]
instance {Q : Type} : Metric (AbsoluteDistance Q) := ⟨Q⟩

abbrev RatAbsoluteDistance := AbsoluteDistance Rat

instance : MetricSpace RatDomain RatAbsoluteDistance where
  close _ _ (x : Rat) (y : Rat) (d : Rat) := |x-y| ≤ d

/-- Binary64 inputs and radii are interpreted exactly, without doing
    floating-point subtraction. A finite radius cannot join a finite
    location to an infinity, or two distinct infinities. -/
def decodeFloat (x : Float) : Option Rat :=
  FloatLib.Floats.Formats.BinaryInterchange.Model.toRat? (Numerics.ofFloat x)

/-- Integral distances are bounded by a real radius exactly when they
    are bounded by its floor. Decode before flooring, not after subtraction. -/
def integralFloatRadius (d : Float) : Option Nat :=
  (decodeFloat d).map (fun q => q.floor.toNat)

def floatIntegralClose (d : Float) (close : Nat → Prop) : Prop :=
  match integralFloatRadius d with
  | none => d.toBits = 0x7ff0000000000000
  | some r => 0 ≤ d ∧ close r

theorem floatIntegralClose_of_some {d : Float} {r : Nat} {close : Nat → Prop}
    (hr : integralFloatRadius d = some r) (h : floatIntegralClose d close) :
    close r := by
  rw [floatIntegralClose, hr] at h
  exact h.2

def floatAbsoluteClose (x y d : Float) : Prop :=
  match decodeFloat d with
  | none => d.toBits = 0x7ff0000000000000
  | some q =>
    0 ≤ q ∧ match decodeFloat x, decodeFloat y with
      | some a, some b => |a-b| ≤ q
      | none, none => x.toBits = y.toBits
      | _, _ => False

instance : MetricSpace (FloatDomain Float) (AbsoluteDistance Float) where
  compatible d _ := d.nan = false
  close _ _ := floatAbsoluteClose

inductive DirectionalDistance where | unit deriving DecidableEq
inductive LengthDistance where | unit deriving DecidableEq
inductive SymmetricDistance where | unit deriving DecidableEq
inductive DiscreteDistance where | unit deriving DecidableEq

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

instance : MetricSpace (IntDomain Nat) (AbsoluteDistance Float) where
  close _ _ (x : Nat) (y : Nat) (d : Float) :=
    floatIntegralClose d (fun r => x ≤ y+r ∧ y ≤ x+r)

instance : MetricSpace (IntDomain Int) (AbsoluteDistance Float) where
  close _ _ (x : Int) (y : Int) (d : Float) :=
    floatIntegralClose d (fun r => x ≤ y+(r : Int) ∧ y ≤ x+(r : Int))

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
inductive L1Distance (Q : Type := Nat) where | unit deriving DecidableEq
/-- Euclidean distance with a caller-selected radius type. -/
inductive L2Distance (Q : Type := Float) where | unit deriving DecidableEq

@[reducible]
instance {Q : Type} : Metric (L1Distance Q) := ⟨Q⟩
@[reducible]
instance {Q : Type} : Metric (L2Distance Q) := ⟨Q⟩

def coordinateDistance (power : Nat) (x y : List Int) : Nat :=
  (List.zipWith (fun a b => (a-b).natAbs ^ power) x y).sum

instance : MetricSpace (VectorDomain (IntDomain Int)) L1Distance where
  close _ _ x y d := x.length = y.length ∧ coordinateDistance 1 x y ≤ d

instance : MetricSpace (VectorDomain (IntDomain Int)) (L1Distance Float) where
  close _ _ x y d :=
    floatIntegralClose d (fun r => x.length = y.length ∧ coordinateDistance 1 x y ≤ r)

instance : MetricSpace (VectorDomain (IntDomain Int)) (L2Distance Rat) where
  close _ _ x y (d : Rat) := 0 ≤ d ∧ x.length = y.length ∧ (coordinateDistance 2 x y : Rat) ≤ d*d

/-- Binary64 is a public radius type, independent of the integer carrier. -/
instance : MetricSpace (VectorDomain (IntDomain Int)) (L2Distance Float) where
  close _ _ x y (d : Float) :=
    match decodeFloat d with
    | none => d.toBits = 0x7ff0000000000000
    | some q => 0 ≤ q ∧ x.length = y.length ∧ (coordinateDistance 2 x y : Rat) ≤ q*q
/-- Natural-valued coordinate metrics use the exact integer embedding. -/
instance : MetricSpace (VectorDomain (IntDomain Nat)) L1Distance where
  close _ _ x y d :=
    x.length = y.length ∧ coordinateDistance 1 (x.map Int.ofNat) (y.map Int.ofNat) ≤ d

instance : MetricSpace (VectorDomain (IntDomain Nat)) (L1Distance Float) where
  close _ _ x y d := floatIntegralClose d (fun r =>
    x.length = y.length ∧ coordinateDistance 1 (x.map Int.ofNat) (y.map Int.ofNat) ≤ r)

instance : MetricSpace (VectorDomain (IntDomain Nat)) (L2Distance Float) where
  close _ _ x y (d : Float) :=
    match decodeFloat d with
    | none => d.toBits = 0x7ff0000000000000
    | some q => 0 ≤ q ∧ x.length = y.length ∧
        (coordinateDistance 2 (x.map Int.ofNat) (y.map Int.ofNat) : Rat) ≤ q*q

/-- A finite norm can compare non-finite coordinates only when their
    encodings agree. A shared infinity contributes zero distance. -/
def floatCoordinateRadius (x y : Float) : Option Rat :=
  match decodeFloat x, decodeFloat y with
  | some a, some b => some |a-b|
  | none, none => if x.toBits = y.toBits then some 0 else none
  | _, _ => none

theorem floatCoordinateRadius_comm (x y : Float) :
    floatCoordinateRadius x y = floatCoordinateRadius y x := by
  unfold floatCoordinateRadius
  cases decodeFloat x <;> cases decodeFloat y <;> simp [eq_comm,abs_sub_comm]

def floatCoordinateCost (x y : Float) : Rat :=
  (floatCoordinateRadius x y).getD 0

def floatVectorCost (power : Nat) (x y : List Float) : Rat :=
  (List.zipWith (fun a b => floatCoordinateCost a b ^ power) x y).sum

theorem floatVectorCost_comm (power : Nat) (x y : List Float) :
    floatVectorCost power x y = floatVectorCost power y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => rfl
    | cons b ys =>
      simp only [floatVectorCost,List.zipWith,List.sum_cons]
      have he : floatCoordinateCost a b = floatCoordinateCost b a := by
        unfold floatCoordinateCost
        rw [floatCoordinateRadius_comm a b]
      rw [he]
      exact congrArg (_ + ·) (ih ys)

def floatVectorCompatible (x y : List Float) : Prop :=
  ∀ a b, (a,b) ∈ x.zip y → (floatCoordinateRadius a b).isSome = true

theorem floatVectorCompatible_comm {x y : List Float}
    (h : floatVectorCompatible x y) : floatVectorCompatible y x := by
  induction x generalizing y with
  | nil => cases y <;> simp [floatVectorCompatible]
  | cons a xs ih =>
    cases y with
    | nil => simp [floatVectorCompatible]
    | cons b ys =>
      intro c d hm
      change (c,d) ∈ (b,a)::ys.zip xs at hm
      rcases List.mem_cons.mp hm with he | ht
      · cases he
        rw [floatCoordinateRadius_comm b a]
        exact h a b (by simp)
      · exact ih (fun c d hm => h c d (List.mem_cons_of_mem _ hm)) _ _ ht

def floatVectorClose (power : Nat) (x y : FloatArray) (d : Float) : Prop :=
  match decodeFloat d with
  | none => d.toBits = 0x7ff0000000000000
  | some q => 0 ≤ q ∧ x.data.toList.length = y.data.toList.length ∧
      floatVectorCompatible x.data.toList y.data.toList ∧
      floatVectorCost power x.data.toList y.data.toList ≤ q^power

instance : MetricSpace FloatArrayDomain (L1Distance Float) where
  compatible d _ := d.elementDomain.nan = false
  close _ _ := floatVectorClose 1

instance : MetricSpace FloatArrayDomain (L2Distance Float) where
  compatible d _ := d.elementDomain.nan = false
  close _ _ := floatVectorClose 2

end OpenDP

