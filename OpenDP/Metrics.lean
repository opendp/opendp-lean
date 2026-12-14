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

def decodeLocation [FloatCarrier A] (x : A) : Option Rat :=
  FloatLib.Floats.Formats.BinaryInterchange.Model.toRat? (FloatCarrier.encode x)

/-- A finite distance can compare non-finite coordinates only when their
    encodings agree. A shared infinity contributes zero distance. -/
def floatCoordinateRadius [FloatCarrier A] (x y : A) : Option Rat :=
  match decodeLocation x, decodeLocation y with
  | some a, some b => some |a-b|
  | none, none => if FloatCarrier.encode x = FloatCarrier.encode y then some 0 else none
  | _, _ => none

theorem floatCoordinateRadius_comm [FloatCarrier A] (x y : A) :
    floatCoordinateRadius x y = floatCoordinateRadius y x := by
  unfold floatCoordinateRadius
  cases decodeLocation x <;> cases decodeLocation y <;> simp [eq_comm,abs_sub_comm]

def floatCoordinateCost [FloatCarrier A] (x y : A) : Rat :=
  (floatCoordinateRadius x y).getD 0

def floatAbsoluteClose [FloatCarrier A] (x y : A) (d : Float) : Prop :=
  match decodeFloat d with
  | none => d.toBits = 0x7ff0000000000000
  | some q => 0 ≤ q ∧ (floatCoordinateRadius x y).isSome = true ∧
      floatCoordinateCost x y ≤ q

theorem floatCoordinateCost_comm [FloatCarrier A] (x y : A) :
    floatCoordinateCost x y = floatCoordinateCost y x := by
  unfold floatCoordinateCost
  rw [floatCoordinateRadius_comm]

instance [LE A] [FloatCarrier A] : MetricSpace (FloatDomain A) (AbsoluteDistance Float) where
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

def integerAbsoluteClose [IntegerCarrier A] (x y : A) (d : Nat) : Prop :=
  IntegerCarrier.embed x ≤ IntegerCarrier.embed y + (d : Int) ∧
  IntegerCarrier.embed y ≤ IntegerCarrier.embed x + (d : Int)

instance [LE A] [IntegerCarrier A] : MetricSpace (IntDomain A) AbsoluteDistance where
  close _ _ := integerAbsoluteClose

instance [LE A] [IntegerCarrier A] : MetricSpace (IntDomain A) (AbsoluteDistance Float) where
  close _ _ x y d := floatIntegralClose d (integerAbsoluteClose x y)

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

def coordinateDistance [IntegerCarrier A] (power : Nat) (x y : List A) : Nat :=
  (List.zipWith (fun a b => (IntegerCarrier.embed a-IntegerCarrier.embed b).natAbs ^ power) x y).sum

instance [LE A] [IntegerCarrier A] : MetricSpace (VectorDomain (IntDomain A)) L1Distance where
  close _ _ x y d := x.length = y.length ∧ coordinateDistance 1 x y ≤ d

instance [LE A] [IntegerCarrier A] : MetricSpace (VectorDomain (IntDomain A)) (L1Distance Float) where
  close _ _ x y d :=
    floatIntegralClose d (fun r => x.length = y.length ∧ coordinateDistance 1 x y ≤ r)

instance [LE A] [IntegerCarrier A] : MetricSpace (VectorDomain (IntDomain A)) (L2Distance Rat) where
  close _ _ x y (d : Rat) := 0 ≤ d ∧ x.length = y.length ∧ (coordinateDistance 2 x y : Rat) ≤ d*d

instance [LE A] [IntegerCarrier A] : MetricSpace (VectorDomain (IntDomain A)) (L2Distance Float) where
  close _ _ x y (d : Float) :=
    match decodeFloat d with
    | none => d.toBits = 0x7ff0000000000000
    | some q => 0 ≤ q ∧ x.length = y.length ∧ (coordinateDistance 2 x y : Rat) ≤ q*q

def floatVectorCost [FloatCarrier A] (power : Nat) (x y : List A) : Rat :=
  (List.zipWith (fun a b => floatCoordinateCost a b ^ power) x y).sum

theorem floatVectorCost_comm [FloatCarrier A] (power : Nat) (x y : List A) :
    floatVectorCost power x y = floatVectorCost power y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => rfl
    | cons b ys =>
      simp only [floatVectorCost,List.zipWith,List.sum_cons]
      have he : floatCoordinateCost a b = floatCoordinateCost b a := floatCoordinateCost_comm a b
      rw [he]
      exact congrArg (_ + ·) (ih ys)

def floatVectorCompatible [FloatCarrier A] (x y : List A) : Prop :=
  ∀ a b, (a,b) ∈ x.zip y → (floatCoordinateRadius a b).isSome = true

theorem floatVectorCompatible_comm [FloatCarrier A] {x y : List A}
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

def floatVectorClose [FloatCarrier A] (power : Nat) (x y : List A) (d : Float) : Prop :=
  match decodeFloat d with
  | none => d.toBits = 0x7ff0000000000000
  | some q => 0 ≤ q ∧ x.length = y.length ∧
      floatVectorCompatible x y ∧
      floatVectorCost power x y ≤ q^power

instance : MetricSpace FloatArrayDomain (L1Distance Float) where
  compatible d _ := d.elementDomain.nan = false
  close _ _ x y := floatVectorClose 1 x.data.toList y.data.toList

instance : MetricSpace FloatArrayDomain (L2Distance Float) where
  compatible d _ := d.elementDomain.nan = false
  close _ _ x y := floatVectorClose 2 x.data.toList y.data.toList

instance [LE A] [FloatCarrier A] : MetricSpace (VectorDomain (FloatDomain A)) (L1Distance Float) where
  compatible d _ := d.elementDomain.nan = false
  close _ _ := floatVectorClose 1

instance [LE A] [FloatCarrier A] : MetricSpace (VectorDomain (FloatDomain A)) (L2Distance Float) where
  compatible d _ := d.elementDomain.nan = false
  close _ _ := floatVectorClose 2

/-- Supremum distance with optional common weak direction of change.
    The radius type is independent of the coordinate carrier. -/
structure LInfDistance (Q : Type := Nat) where
  monotonic : Bool := false
  deriving DecidableEq

@[reducible]
instance {Q : Type} : Metric (LInfDistance Q) := ⟨Q⟩

/-- For finite radii, score coordinates are aligned, individually bounded,
    and, in the monotonic case, all changes have the same weak sign. -/
def integerLInfClose (m : LInfDistance Q) (x y : List Int) (d : Nat) : Prop :=
  x.length = y.length ∧
  (∀ p ∈ x.zip y, -(d : Int) ≤ p.1-p.2 ∧ p.1-p.2 ≤ (d : Int)) ∧
  (m.monotonic = true →
    (∀ p ∈ x.zip y, p.1 ≤ p.2) ∨ (∀ p ∈ x.zip y, p.2 ≤ p.1))

def LInfDistance.rangeBound (m : LInfDistance Q) (d : Nat) : Nat :=
  if m.monotonic then d else 2*d

/-- Bounding every pair of score differences avoids choosing extrema,
    also when the candidate set is empty or restricted during peeling. -/
theorem integerLInfClose_range {m : LInfDistance Q} {x y : List Int} {d : Nat}
    (h : integerLInfClose m x y d) {a b : Int × Int}
    (ha : a ∈ x.zip y) (hb : b ∈ x.zip y) :
    (a.1-a.2)-(b.1-b.2) ≤ (m.rangeBound d : Int) := by
  have ha' := h.2.1 a ha
  have hb' := h.2.1 b hb
  by_cases hm : m.monotonic = true
  · simp only [LInfDistance.rangeBound, ite_eq_left hm]
    rcases h.2.2 hm with hn | hp
    · have hna := hn a ha
      have hnb := hn b hb
      omega
    · have hpa := hp a ha
      have hpb := hp b hb
      omega
  · simp only [LInfDistance.rangeBound, ite_eq_right hm]
    omega

instance : MetricSpace (VectorDomain (IntDomain Int)) (LInfDistance Nat) where
  close _ m := integerLInfClose m

instance : MetricSpace (VectorDomain (IntDomain Int)) (LInfDistance Float) where
  close _ m x y d := floatIntegralClose d (integerLInfClose m x y)

instance : MetricSpace (VectorDomain (IntDomain Nat)) (LInfDistance Nat) where
  close _ m x y := integerLInfClose m (x.map Int.ofNat) (y.map Int.ofNat)

instance : MetricSpace (VectorDomain (IntDomain Nat)) (LInfDistance Float) where
  close _ m x y d := floatIntegralClose d
    (integerLInfClose m (x.map Int.ofNat) (y.map Int.ofNat))

/-- Signed coordinate change is exact for finite floating values.
    Equal exceptional encodings have zero change, as in L1/L2. -/
def floatScoreChange [FloatCarrier A] (x y : A) : Rat :=
  match decodeLocation x, decodeLocation y with
  | some a, some b => a-b
  | _, _ => 0

def floatLInfClose [FloatCarrier A] (m : LInfDistance Float) (x y : List A) (d : Float) : Prop :=
  match decodeFloat d with
  | none => d.toBits = 0x7ff0000000000000
  | some q => 0 ≤ q ∧ x.length = y.length ∧ floatVectorCompatible x y ∧
      (∀ p ∈ x.zip y, -q ≤ floatScoreChange p.1 p.2 ∧ floatScoreChange p.1 p.2 ≤ q) ∧
      (m.monotonic = true →
        (∀ p ∈ x.zip y, floatScoreChange p.1 p.2 ≤ 0) ∨
        (∀ p ∈ x.zip y, 0 ≤ floatScoreChange p.1 p.2))

instance : MetricSpace FloatArrayDomain (LInfDistance Float) where
  compatible d _ := d.elementDomain.nan = false
  close _ m x y := floatLInfClose m x.data.toList y.data.toList

instance [LE A] [FloatCarrier A] : MetricSpace (VectorDomain (FloatDomain A)) (LInfDistance Float) where
  compatible d _ := d.elementDomain.nan = false
  close _ m := floatLInfClose m

end OpenDP
