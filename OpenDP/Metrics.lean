module

public import OpenDP.Domains

@[expose] public section

set_option warningAsError true

namespace OpenDP


/-- The caller selects the representation of the distance independently
    of the data carrier. Existing integer spaces retain their default. -/
inductive AbsoluteDistance (Q : Type := Nat) where | unit

instance {Q : Type} : DecidableEq (AbsoluteDistance Q) := fun
  | .unit, .unit => isTrue rfl

@[reducible]
instance {Q : Type} : Metric (AbsoluteDistance Q) := ⟨Q⟩

abbrev RatAbsoluteDistance := AbsoluteDistance Rat

/-- Exact numeric conversion, with a separate test for positive infinity.
    Non-finite values have no rational representation. -/
class ExactRatCast (Q : Type) where
  toRat? : Q → Option Rat
  isPosInf : Q → Bool := fun _ => false

instance : ExactRatCast Nat := ⟨fun n => some n, fun _ => false⟩
instance : ExactRatCast Int := ⟨fun n => some n, fun _ => false⟩
instance : ExactRatCast Rat := ⟨some, fun _ => false⟩

def decodeLocation [FloatCarrier A] (x : A) : Option Rat :=
  FloatLib.Floats.Formats.BinaryInterchange.Model.toRat? (FloatCarrier.encode x)

instance [FloatCarrier Q] : ExactRatCast Q where
  toRat? := decodeLocation
  isPosInf x := decide (FloatCarrier.encode x =
    FloatLib.Floats.Formats.BinaryInterchange.Model.posInf (FloatCarrier.format (A := Q)).val)

/-- Decode public binary64 parameters (not just distances) exactly. -/
def decodeFloat (x : Float) : Option Rat := decodeLocation x

/-- Integer kernels use the floor of the finite nonnegative radius. -/
def integralRadius [ExactRatCast Q] (d : Q) : Option Nat := do
  let q ← ExactRatCast.toRat? d
  if 0 ≤ q then some q.floor.toNat else none

def integralRadiusClose [ExactRatCast Q] (d : Q) (close : Nat → Prop) : Prop :=
  match integralRadius d with
  | some n => close n
  | none => ExactRatCast.isPosInf d = true

theorem integralRadiusClose_of_some [ExactRatCast Q] {d : Q} {r : Nat} {close : Nat → Prop}
    (hr : integralRadius d = some r) (h : integralRadiusClose d close) :
    close r := by
  rwa [integralRadiusClose, hr] at h

@[simp] theorem integralRadius_nat (n : Nat) : integralRadius n = some n := by
  simp [integralRadius, ExactRatCast.toRat?, Rat.floor_def]

@[simp] theorem integralRadiusClose_nat (n : Nat) (close : Nat → Prop) :
    integralRadiusClose n close ↔ close n := by
  simp [integralRadiusClose]

instance [ExactRatCast Q] : MetricSpace RatDomain (AbsoluteDistance Q) where
  close _ _ (x : Rat) (y : Rat) (d : Q) :=
    match ExactRatCast.toRat? d with
    | none => ExactRatCast.isPosInf d = true
    | some q => |x-y| ≤ q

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

def floatAbsoluteClose [FloatCarrier A] [ExactRatCast Q] (x y : A) (d : Q) : Prop :=
  match ExactRatCast.toRat? d with
  | none => ExactRatCast.isPosInf d = true
  | some q => 0 ≤ q ∧ (floatCoordinateRadius x y).isSome = true ∧
      floatCoordinateCost x y ≤ q

theorem floatCoordinateCost_comm [FloatCarrier A] (x y : A) :
    floatCoordinateCost x y = floatCoordinateCost y x := by
  unfold floatCoordinateCost
  rw [floatCoordinateRadius_comm]

instance [LE A] [FloatCarrier A] [ExactRatCast Q] : MetricSpace (FloatDomain A) (AbsoluteDistance Q) where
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

instance [LE A] [IntegerCarrier A] [ExactRatCast Q] : MetricSpace (IntDomain A) (AbsoluteDistance Q) where
  close _ _ x y d := integralRadiusClose d (integerAbsoluteClose x y)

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
inductive L1Distance (Q : Type := Nat) where | unit

instance {Q : Type} : DecidableEq (L1Distance Q) := fun
  | .unit, .unit => isTrue rfl
/-- Euclidean distance with a caller-selected radius type. -/
inductive L2Distance (Q : Type := Float) where | unit

instance {Q : Type} : DecidableEq (L2Distance Q) := fun
  | .unit, .unit => isTrue rfl

@[reducible]
instance {Q : Type} : Metric (L1Distance Q) := ⟨Q⟩
@[reducible]
instance {Q : Type} : Metric (L2Distance Q) := ⟨Q⟩

def coordinateDistance [IntegerCarrier A] (power : Nat) (x y : List A) : Nat :=
  (List.zipWith (fun a b => (IntegerCarrier.embed a-IntegerCarrier.embed b).natAbs ^ power) x y).sum

instance [LE A] [IntegerCarrier A] [ExactRatCast Q] : MetricSpace (VectorDomain (IntDomain A)) (L1Distance Q) where
  close _ _ x y d :=
    integralRadiusClose d (fun r => x.length = y.length ∧ coordinateDistance 1 x y ≤ r)

instance [LE A] [IntegerCarrier A] [ExactRatCast Q] : MetricSpace (VectorDomain (IntDomain A)) (L2Distance Q) where
  close _ _ x y (d : Q) :=
    match ExactRatCast.toRat? d with
    | none => ExactRatCast.isPosInf d = true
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

def floatVectorClose [FloatCarrier A] [ExactRatCast Q] (power : Nat) (x y : List A) (d : Q) : Prop :=
  match ExactRatCast.toRat? d with
  | none => ExactRatCast.isPosInf d = true
  | some q => 0 ≤ q ∧ x.length = y.length ∧
      floatVectorCompatible x y ∧
      floatVectorCost power x y ≤ q^power

instance [ExactRatCast Q] : MetricSpace FloatArrayDomain (L1Distance Q) where
  compatible d _ := d.elementDomain.nan = false
  close _ _ x y := floatVectorClose 1 x.data.toList y.data.toList

instance [ExactRatCast Q] : MetricSpace FloatArrayDomain (L2Distance Q) where
  compatible d _ := d.elementDomain.nan = false
  close _ _ x y := floatVectorClose 2 x.data.toList y.data.toList

instance [LE A] [FloatCarrier A] [ExactRatCast Q] : MetricSpace (VectorDomain (FloatDomain A)) (L1Distance Q) where
  compatible d _ := d.elementDomain.nan = false
  close _ _ := floatVectorClose 1

instance [LE A] [FloatCarrier A] [ExactRatCast Q] : MetricSpace (VectorDomain (FloatDomain A)) (L2Distance Q) where
  compatible d _ := d.elementDomain.nan = false
  close _ _ := floatVectorClose 2

/-- Supremum distance with optional common weak direction of change.
    The radius type is independent of the coordinate carrier. -/
structure LInfDistance (Q : Type := Nat) where
  monotonic : Bool := false

instance : DecidableEq (LInfDistance Q) := fun a b =>
  if h : a.monotonic = b.monotonic then
    isTrue (by cases a; cases b; cases h; rfl)
  else isFalse (fun e => h (congrArg LInfDistance.monotonic e))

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

instance [ExactRatCast Q] : MetricSpace (VectorDomain (IntDomain Int)) (LInfDistance Q) where
  close _ m x y d := integralRadiusClose d (integerLInfClose m x y)

instance [ExactRatCast Q] : MetricSpace (VectorDomain (IntDomain Nat)) (LInfDistance Q) where
  close _ m x y d := integralRadiusClose d
    (integerLInfClose m (x.map Int.ofNat) (y.map Int.ofNat))

/-- Signed coordinate change is exact for finite floating values.
    Equal exceptional encodings have zero change, as in L1/L2. -/
def floatScoreChange [FloatCarrier A] (x y : A) : Rat :=
  match decodeLocation x, decodeLocation y with
  | some a, some b => a-b
  | _, _ => 0

def floatLInfClose [FloatCarrier A] [ExactRatCast Q] (m : LInfDistance Q) (x y : List A) (d : Q) : Prop :=
  match ExactRatCast.toRat? d with
  | none => ExactRatCast.isPosInf d = true
  | some q => 0 ≤ q ∧ x.length = y.length ∧ floatVectorCompatible x y ∧
      (∀ p ∈ x.zip y, -q ≤ floatScoreChange p.1 p.2 ∧ floatScoreChange p.1 p.2 ≤ q) ∧
      (m.monotonic = true →
        (∀ p ∈ x.zip y, floatScoreChange p.1 p.2 ≤ 0) ∨
        (∀ p ∈ x.zip y, 0 ≤ floatScoreChange p.1 p.2))

instance [ExactRatCast Q] : MetricSpace FloatArrayDomain (LInfDistance Q) where
  compatible d _ := d.elementDomain.nan = false
  close _ m x y := floatLInfClose m x.data.toList y.data.toList

instance [LE A] [FloatCarrier A] [ExactRatCast Q] : MetricSpace (VectorDomain (FloatDomain A)) (LInfDistance Q) where
  compatible d _ := d.elementDomain.nan = false
  close _ m := floatLInfClose m

end OpenDP
