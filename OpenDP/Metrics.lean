module

public import OpenDP.Domains
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

set_option warningAsError true

namespace OpenDP

open scoped BigOperators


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

/-- A decoded integral radius preserves the same closeness predicate. -/
theorem integralRadiusClose_rebase [ExactRatCast Q] {d : Q} {r : Nat} {close : Nat → Prop}
    (hr : integralRadius d = some r) (h : integralRadiusClose d close) :
    integralRadiusClose r close :=
  (integralRadiusClose_nat r _).2 (integralRadiusClose_of_some hr h)

/-- Compare decoded radii. Invalid finite or exceptional radii never
    establish coverage, except when the target is positive infinity. -/
def radiusCovers [ExactRatCast Q] (a b : Q) : Bool :=
  match ExactRatCast.toRat? b with
  | none => ExactRatCast.isPosInf b
  | some r => match ExactRatCast.toRat? a with
    | some q => decide (0 ≤ r ∧ q ≤ r)
    | none => false

theorem radiusCovers_weaken [ExactRatCast Q] {a b : Q}
    (h : radiusCovers a b = true) (P : Rat → Prop)
    (mono : ∀ q r, q ≤ r → 0 ≤ r → P q → P r)
    (hc : match ExactRatCast.toRat? a with
      | none => ExactRatCast.isPosInf a = true
      | some q => P q) :
    (match ExactRatCast.toRat? b with
      | none => ExactRatCast.isPosInf b = true
      | some r => P r) := by
  cases hb : ExactRatCast.toRat? b with
  | none => simpa [radiusCovers,hb] using h
  | some r =>
    cases ha : ExactRatCast.toRat? a with
    | none => simp [radiusCovers,ha,hb] at h
    | some q =>
      have hh : 0 ≤ r ∧ q ≤ r := by simpa [radiusCovers,ha,hb] using h
      exact mono q r hh.2 hh.1 (by simpa [ha] using hc)

def integralRadiusCovers [ExactRatCast Q] (a b : Q) : Bool :=
  match integralRadius b with
  | none => ExactRatCast.isPosInf b
  | some r => match integralRadius a with
    | some q => decide (q ≤ r)
    | none => false

theorem integralRadiusCovers_weaken [ExactRatCast Q] {a b : Q}
    (h : integralRadiusCovers a b = true) (P : Nat → Prop)
    (mono : ∀ q r, q ≤ r → P q → P r)
    (hc : integralRadiusClose a P) : integralRadiusClose b P := by
  cases hb : integralRadius b with
  | none => simpa [integralRadiusClose,hb,integralRadiusCovers] using h
  | some r =>
    cases ha : integralRadius a with
    | none => simp [integralRadiusCovers,ha,hb] at h
    | some q =>
      have hh : q ≤ r := by simpa [integralRadiusCovers,ha,hb] using h
      simpa [integralRadiusClose,hb] using mono q r hh
        (by simpa [integralRadiusClose,ha] using hc)

instance [ExactRatCast Q] : MetricSpace RatDomain (AbsoluteDistance Q) where
  close _ _ (x : Rat) (y : Rat) (d : Q) :=
    match ExactRatCast.toRat? d with
    | none => ExactRatCast.isPosInf d = true
    | some q => |x-y| ≤ q
  covers a b := ⟨radiusCovers a b, fun h _ _ (x y : Rat) hc =>
    radiusCovers_weaken h (fun q => |x-y| ≤ q) (fun _ _ hle _ hp => hp.trans hle) hc⟩

/-- Finite locations use exact rationals, with the two zero encodings
    identified. Nonfinite locations retain their original representation,
    since a finite distance requires equality at such coordinates. -/
abbrev FloatLocation (fmt : Numerics.ReleaseFormat) := Sum Rat (FloatLib.Floats.Formats.BinaryInterchange.Model fmt.val)

instance : Zero (FloatLocation fmt) := ⟨Sum.inl 0⟩

def floatLocation [FloatCarrier A] (x : A) : FloatLocation (FloatCarrier.format (A := A)) :=
  match decodeLocation x with
  | some q => .inl q
  | none => .inr (FloatCarrier.encode x)

def floatLocationDistance (x y : FloatLocation fmt) : Option Rat :=
  match x,y with
  | .inl a,.inl b => some |a-b|
  | .inr a,.inr b => if a = b then some 0 else none
  | _,_ => none

theorem floatLocationDistance_comm (x y : FloatLocation fmt) :
    floatLocationDistance x y = floatLocationDistance y x := by
  cases x <;> cases y <;> simp [floatLocationDistance,abs_sub_comm,eq_comm]

theorem floatLocationDistance_zero (x y : FloatLocation fmt) :
    floatLocationDistance x y = some 0 ↔ x = y := by
  cases x <;> cases y <;> simp [floatLocationDistance,abs_eq_zero,sub_eq_zero]

theorem floatLocationDistance_nonneg (x y : FloatLocation fmt) :
    0 ≤ (floatLocationDistance x y).getD 0 := by
  cases x <;> cases y <;> simp [floatLocationDistance]
  split <;> simp

/-- A finite distance can compare non-finite coordinates only when their
    encodings agree. A shared infinity contributes zero distance. -/
def floatCoordinateRadius [FloatCarrier A] (x y : A) : Option Rat :=
  floatLocationDistance (floatLocation x) (floatLocation y)

theorem floatCoordinateRadius_eq [FloatCarrier A] (x y : A) :
    floatCoordinateRadius x y =
      match decodeLocation x, decodeLocation y with
      | some a, some b => some |a-b|
      | none, none => if FloatCarrier.encode x = FloatCarrier.encode y then some 0 else none
      | _, _ => none := by
  unfold floatCoordinateRadius floatLocation
  cases decodeLocation x <;> cases decodeLocation y <;> rfl

theorem floatCoordinateRadius_comm [FloatCarrier A] (x y : A) :
    floatCoordinateRadius x y = floatCoordinateRadius y x :=
  floatLocationDistance_comm _ _

theorem floatCoordinateRadius_nonneg [FloatCarrier A] (x y : A) :
    0 ≤ (floatCoordinateRadius x y).getD 0 :=
  floatLocationDistance_nonneg _ _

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
  covers a b := ⟨radiusCovers a b, fun h _ _ _ _ hc =>
    radiusCovers_weaken h _ (fun _ _ hle hn hp => ⟨hn,hp.2.1,hp.2.2.trans hle⟩) hc⟩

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
  covers a b := ⟨integralRadiusCovers a b, fun h _ _ x y hc =>
    integralRadiusCovers_weaken h _ (fun q r hle hp => by
      unfold integerAbsoluteClose at *
      omega) hc⟩

instance : MetricSpace (IntDomain Nat) DirectionalDistance where
  close _ _ (x : Nat) (y : Nat) (d : Nat × Nat) := x ≤ y+d.1 ∧ y ≤ x+d.2
  covers a b := ⟨decide (a.1 ≤ b.1 ∧ a.2 ≤ b.2), fun h _ _ _ _ hc => by
    have hab := of_decide_eq_true h
    omega⟩

instance : MetricSpace FloatArrayDomain LengthDistance where
  close _ _ (x : FloatArray) (y : FloatArray) (d : Nat) := x.size ≤ y.size+d ∧ y.size ≤ x.size+d
  covers (a b : Nat) := ⟨decide (a ≤ b), fun h _ _ _ _ hc => by
    have hab : a ≤ b := of_decide_eq_true h
    omega⟩

/-- Unordered insertion/deletion adjacency. Common records cancel with
    multiplicity; no equality test or ordering on the carrier is required. -/
def SymmetricClose (x y : List A) (d : Nat) : Prop :=
  ∃ c a b : List A, x.Perm (c ++ a) ∧ y.Perm (c ++ b) ∧ a.length + b.length ≤ d

theorem SymmetricClose.weaken {x y : List A} {a b : Nat}
    (h : SymmetricClose x y a) (hab : a ≤ b) : SymmetricClose x y b := by
  obtain ⟨c,u,v,hx,hy,hd⟩ := h
  exact ⟨c,u,v,hx,hy,hd.trans hab⟩

instance [Domain D] : MetricSpace (VectorDomain D) SymmetricDistance where
  close _ _ x y d := SymmetricClose x y d
  covers (a b : Nat) := ⟨decide (a ≤ b), fun h _ _ _ _ hc =>
    SymmetricClose.weaken hc (of_decide_eq_true h)⟩

instance : MetricSpace FloatArrayDomain SymmetricDistance where
  close _ _ x y d := SymmetricClose x.data.toList y.data.toList d
  covers (a b : Nat) := ⟨decide (a ≤ b), fun h _ _ _ _ hc => by
    obtain ⟨c,u,v,hx,hy,hd⟩ := hc
    exact ⟨c,u,v,hx,hy,hd.trans (of_decide_eq_true h)⟩⟩

instance : MetricSpace BoolDomain DiscreteDistance where
  close _ _ (x : Bool) (y : Bool) (d : Bool) := d = true ∨ x = y
  covers a b := ⟨!a || b, fun h _ _ x y hc => by
    cases a <;> cases b <;> simp_all⟩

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
  covers a b := ⟨integralRadiusCovers a b, fun h _ _ _ _ hc =>
    integralRadiusCovers_weaken h _ (fun _ _ hle hp => ⟨hp.1,hp.2.trans hle⟩) hc⟩

instance [LE A] [IntegerCarrier A] [ExactRatCast Q] : MetricSpace (VectorDomain (IntDomain A)) (L2Distance Q) where
  close _ _ x y (d : Q) :=
    match ExactRatCast.toRat? d with
    | none => ExactRatCast.isPosInf d = true
    | some q => 0 ≤ q ∧ x.length = y.length ∧ (coordinateDistance 2 x y : Rat) ≤ q*q
  covers a b := ⟨radiusCovers a b, fun h _ _ x y hc =>
    radiusCovers_weaken h _ (fun q r hle hn hp => ⟨hn,hp.2.1,hp.2.2.trans (by nlinarith)⟩) hc⟩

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

theorem floatVectorClose_weaken [FloatCarrier A] [ExactRatCast Q]
    {power : Nat} {x y : List A} {a b : Q} (h : radiusCovers a b = true)
    (hc : floatVectorClose power x y a) : floatVectorClose power x y b :=
  radiusCovers_weaken h _ (fun _ _ hle hn hp =>
    ⟨hn,hp.2.1,hp.2.2.1,hp.2.2.2.trans (pow_le_pow_left₀ hp.1 hle power)⟩) hc

instance [ExactRatCast Q] : MetricSpace FloatArrayDomain (L1Distance Q) where
  compatible d _ := d.elementDomain.nan = false
  close _ _ x y := floatVectorClose 1 x.data.toList y.data.toList
  covers a b := ⟨radiusCovers a b, fun h _ _ _ _ hc => floatVectorClose_weaken h hc⟩

instance [ExactRatCast Q] : MetricSpace FloatArrayDomain (L2Distance Q) where
  compatible d _ := d.elementDomain.nan = false
  close _ _ x y := floatVectorClose 2 x.data.toList y.data.toList
  covers a b := ⟨radiusCovers a b, fun h _ _ _ _ hc => floatVectorClose_weaken h hc⟩

instance [LE A] [FloatCarrier A] [ExactRatCast Q] : MetricSpace (VectorDomain (FloatDomain A)) (L1Distance Q) where
  compatible d _ := d.elementDomain.nan = false
  close _ _ := floatVectorClose 1
  covers a b := ⟨radiusCovers a b, fun h _ _ _ _ hc => floatVectorClose_weaken h hc⟩

instance [LE A] [FloatCarrier A] [ExactRatCast Q] : MetricSpace (VectorDomain (FloatDomain A)) (L2Distance Q) where
  compatible d _ := d.elementDomain.nan = false
  close _ _ := floatVectorClose 2
  covers a b := ⟨radiusCovers a b, fun h _ _ _ _ hc => floatVectorClose_weaken h hc⟩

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

theorem integerLInfClose_weaken {Q : Type} {m : LInfDistance Q}
    {x y : List Int} {a b : Nat} (h : a ≤ b)
    (hc : integerLInfClose m x y a) : integerLInfClose m x y b := by
  refine ⟨hc.1,?_,hc.2.2⟩
  intro p hp
  have h' := hc.2.1 p hp
  omega

instance [ExactRatCast Q] : MetricSpace (VectorDomain (IntDomain Int)) (LInfDistance Q) where
  close _ m x y d := integralRadiusClose d (integerLInfClose m x y)
  covers a b := ⟨integralRadiusCovers a b, fun h _ _ _ _ hc =>
    integralRadiusCovers_weaken h _ (fun _ _ hle => integerLInfClose_weaken hle) hc⟩

instance [ExactRatCast Q] : MetricSpace (VectorDomain (IntDomain Nat)) (LInfDistance Q) where
  close _ m x y d := integralRadiusClose d
    (integerLInfClose m (x.map Int.ofNat) (y.map Int.ofNat))
  covers a b := ⟨integralRadiusCovers a b, fun h _ _ _ _ hc =>
    integralRadiusCovers_weaken h _ (fun _ _ hle => integerLInfClose_weaken hle) hc⟩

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

theorem floatLInfClose_weaken [FloatCarrier A] [ExactRatCast Q] {m : LInfDistance Q}
    {x y : List A} {a b : Q} (h : radiusCovers a b = true)
    (hc : floatLInfClose m x y a) : floatLInfClose m x y b := by
  apply radiusCovers_weaken h _ ?_ hc
  intro q r hle hn hp
  refine ⟨hn,hp.2.1,hp.2.2.1,?_,hp.2.2.2.2⟩
  intro p hp'
  have hh := hp.2.2.2.1 p hp'
  exact ⟨(neg_le_neg hle).trans hh.1,hh.2.trans hle⟩

instance [ExactRatCast Q] : MetricSpace FloatArrayDomain (LInfDistance Q) where
  compatible d _ := d.elementDomain.nan = false
  close _ m x y := floatLInfClose m x.data.toList y.data.toList
  covers a b := ⟨radiusCovers a b, fun h _ _ _ _ hc => floatLInfClose_weaken h hc⟩

instance [LE A] [FloatCarrier A] [ExactRatCast Q] : MetricSpace (VectorDomain (FloatDomain A)) (LInfDistance Q) where
  compatible d _ := d.elementDomain.nan = false
  close _ m := floatLInfClose m
  covers a b := ⟨radiusCovers a b, fun h _ _ _ _ hc => floatLInfClose_weaken h hc⟩

/-- The cost of concentrating an integer budget into saturated coordinates
    and one remainder. Used for norm bounds and discrete threshold tails. -/
noncomputable def majorizingCost (g : Nat → ℝ) (b s : Nat) : ℝ :=
  (s/b : Nat)*g b+g (s%b)

/-- Discrete convexity (increasing one-step increments) implies increasing
    differences over any interval contained in the contribution cap. -/
theorem discreteConvex_increment (g : Nat → ℝ) (b : Nat)
    (h : ∀ i j, i ≤ j → j < b → g (i+1)-g i ≤ g (j+1)-g j)
    (i j k : Nat) (hij : i ≤ j) (hk : j+k ≤ b) :
    g (i+k)-g i ≤ g (j+k)-g j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := h (i+k) (j+k) (by omega) (by omega)
    have hi := ih (by omega)
    rw [Nat.add_succ,Nat.add_succ]
    linarith

private theorem majorizingCost_of_le (g : Nat → ℝ) (b a : Nat)
    (hg : g 0 = 0) (hb : 0 < b) (ha : a ≤ b) :
    majorizingCost g b a = g a := by
  rcases lt_or_eq_of_le ha with h | rfl
  · simp [majorizingCost,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
  · simp [majorizingCost,Nat.div_self hb,hg]

private theorem majorizingCost_superadditive (g : Nat → ℝ) (b x y : Nat)
    (hg : g 0 = 0) (hb : 0 < b)
    (hconv : ∀ i j, i ≤ j → j < b → g (i+1)-g i ≤ g (j+1)-g j) :
    majorizingCost g b x+majorizingCost g b y ≤ majorizingCost g b (x+y) := by
  have hr := Nat.mod_lt x hb
  have hs := Nat.mod_lt y hb
  unfold majorizingCost
  rw [Nat.add_div hb,Nat.add_mod_eq_sub]
  by_cases h : b ≤ x%b+y%b
  · simp only [ite_eq_left h,ite_eq_right (not_lt_of_ge h)]
    have hd := discreteConvex_increment g b hconv (x%b+y%b-b) (x%b) (b-x%b)
      (by omega) (by omega)
    have h1 : x%b+y%b-b+(b-x%b) = y%b := by omega
    have h2 : x%b+(b-x%b) = b := by omega
    rw [h1,h2] at hd
    push_cast
    nlinarith only [hd]
  · simp only [ite_eq_right h,ite_eq_left (lt_of_not_ge h),Nat.sub_zero,Nat.add_zero]
    have hd := discreteConvex_increment g b hconv 0 (x%b) (y%b)
      (Nat.zero_le _) (by omega)
    simp only [Nat.zero_add,hg,sub_zero] at hd
    push_cast
    nlinarith only [hd]

theorem majorizingCost_mono (g : Nat → ℝ) (b x y : Nat)
    (hg : g 0 = 0) (hb : 0 < b)
    (hconv : ∀ i j, i ≤ j → j < b → g (i+1)-g i ≤ g (j+1)-g j)
    (hn : ∀ a ≤ b, 0 ≤ g a) (h : x ≤ y) :
    majorizingCost g b x ≤ majorizingCost g b y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have hk : 0 ≤ majorizingCost g b k := by
    unfold majorizingCost
    exact add_nonneg (mul_nonneg (by positivity) (hn b le_rfl))
      (hn _ (Nat.mod_lt _ hb).le)
  exact (le_add_of_nonneg_right hk).trans (majorizingCost_superadditive g b x k hg hb hconv)

/-- Maximally concentrating a finite budget bounds any discretely convex
    additive objective with zero origin, not just the squared norm. -/
theorem majorizingCost_bound (g : Nat → ℝ) (xs : List Nat) (b : Nat)
    (hg : g 0 = 0) (hb : 0 < b)
    (hconv : ∀ i j, i ≤ j → j < b → g (i+1)-g i ≤ g (j+1)-g j)
    (hcap : ∀ a ∈ xs, a ≤ b) :
    (xs.map g).sum ≤ majorizingCost g b xs.sum := by
  induction xs with
  | nil => simp [majorizingCost,hg]
  | cons a xs ih =>
    have ha := hcap a (by simp)
    have htail := ih (fun v hv => hcap v (List.mem_cons_of_mem _ hv))
    simp only [List.map_cons,List.sum_cons]
    calc
      _ ≤ majorizingCost g b a+majorizingCost g b xs.sum := by
        rw [majorizingCost_of_le g b a hg hb ha]
        exact add_le_add_right htail _
      _ ≤ _ := majorizingCost_superadditive g b a xs.sum hg hb hconv

/-- A discretely convex function attains an interval maximum at an endpoint. -/
private theorem discreteConvex_endpoint (g : Nat → ℝ) (b a x z : Nat)
    (h : ∀ i j, i ≤ j → j < b → g (i+1)-g i ≤ g (j+1)-g j)
    (ha : a ≤ x) (hz : x ≤ z) (hb : z ≤ b) :
    g x ≤ max (g a) (g z) := by
  by_cases he : x = z
  · rw [he]
    exact le_max_right _ _
  have hx : x < b := by omega
  by_cases hd : 0 ≤ g (x+1)-g x
  · have hm (k : Nat) (hk : x+k ≤ z) : g x ≤ g (x+k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hi := ih (by omega)
        have hh := h x (x+k) (by omega) (by omega)
        rw [Nat.add_succ]
        linarith
    have hh := hm (z-x) (by omega)
    rw [show x+(z-x) = z by omega] at hh
    exact hh.trans (le_max_right _ _)
  · have hm (k : Nat) (hk : a+k ≤ x) : g (a+k) ≤ g a := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hi := ih (by omega)
        have hh := h (a+k) x (by omega) hx
        rw [Nat.add_succ]
        linarith
    have hh := hm (x-a) (by omega)
    rw [show a+(x-a) = x by omega] at hh
    exact hh.trans (le_max_left _ _)

/-- Interval endpoints and its first and last cap multiples, clamped
    to the interval when it has no feasible multiple. -/
def majorizingCandidates (b a z : Nat) : List Nat :=
  [a,z,min z ((a/b+(if a%b = 0 then 0 else 1))*b),max a ((z/b)*b)]

/-- The cost of a concentrated allocation plus a linear support term
    attains its maximum at one of four explicitly computed candidates.
    This holds because the remainder cost is convex within each block
    and the costs at block boundaries are affine in the quotient. -/
theorem majorizingCost_candidates (g : Nat → ℝ) (t : ℝ) (b a v z : Nat)
    (hg : g 0 = 0) (hb : 0 < b)
    (hconv : ∀ i j, i ≤ j → j < b → g (i+1)-g i ≤ g (j+1)-g j)
    (ha : a ≤ v) (hz : v ≤ z) :
    ∃ w ∈ majorizingCandidates b a z,
      majorizingCost g b v-(v : ℝ)*t ≤ majorizingCost g b w-(w : ℝ)*t := by
  let F (u : Nat) := majorizingCost g b u-(u : ℝ)*t
  let qlo := a/b+(if a%b = 0 then 0 else 1)
  let qhi := z/b
  let first := min z (qlo*b)
  let last := max a (qhi*b)
  let M := max (max (F a) (F z)) (max (F first) (F last))
  let f (u : Nat) := g u-(u : ℝ)*t
  let slope := g b-(b : ℝ)*t
  have hmul (q : Nat) : F (q*b) = (q : ℝ)*slope := by
    unfold F majorizingCost slope
    rw [Nat.mul_div_cancel _ hb,show q*b%b = 0 by simp,hg]
    push_cast
    ring
  have hblock (q u : Nat) (hu : u ≤ b) :
      F (q*b+u) = (q : ℝ)*slope+f u := by
    rcases lt_or_eq_of_le hu with hu | he
    · unfold F majorizingCost slope f
      rw [Nat.add_comm (q*b) u,Nat.add_mul_div_right _ _ hb,
        Nat.add_mul_mod_self_right,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu,Nat.zero_add]
      push_cast
      ring
    · subst u
      rw [← Nat.succ_mul,hmul]
      change ((q+1 : Nat) : ℝ)*slope = (q : ℝ)*slope+f b
      unfold slope f
      push_cast
      ring
  have hfa : F a ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hfz : F z ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hff : F first ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hfl : F last ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hmultiple (q : Nat) (hqa : a ≤ q*b) (hqz : q*b ≤ z) :
      F (q*b) ≤ M := by
    have hlow : a/b ≤ q := by
      have hh := Nat.div_le_div_right (c := b) hqa
      simpa [Nat.mul_div_cancel _ hb] using hh
    have hhigh : q ≤ qhi := by
      have hh := Nat.div_le_div_right (c := b) hqz
      simpa [qhi,Nat.mul_div_cancel _ hb] using hh
    have hlo : qlo ≤ q := by
      by_cases hr : a%b = 0
      · simp [qlo,hr,hlow]
      · have hne : a/b ≠ q := by
          intro he
          have hh := Nat.div_add_mod a b
          rw [he,Nat.mul_comm b q] at hh
          omega
        simp only [qlo,hr,ite_false]
        omega
    have hfirst : first = qlo*b :=
      min_eq_right ((Nat.mul_le_mul_right b hlo).trans hqz)
    have hlast : last = qhi*b :=
      max_eq_right (hqa.trans (Nat.mul_le_mul_right b hhigh))
    by_cases hs : 0 ≤ slope
    · have hh : (q : ℝ)*slope ≤ (qhi : ℝ)*slope :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hhigh) hs
      have he : F (q*b) ≤ F (qhi*b) := by simpa only [hmul] using hh
      rw [← hlast] at he
      exact he.trans hfl
    · have hh : (q : ℝ)*slope ≤ (qlo : ℝ)*slope :=
        mul_le_mul_of_nonpos_right (by exact_mod_cast hlo) (le_of_not_ge hs)
      have he : F (q*b) ≤ F (qlo*b) := by simpa only [hmul] using hh
      rw [← hfirst] at he
      exact he.trans hff
  let q := v/b
  let base := q*b
  have hvbase : base+v%b = v := by
    simpa [base,q,Nat.mul_comm] using Nat.div_add_mod v b
  have hvlo : base ≤ v := by omega
  have hvhi : v ≤ base+b := by have := Nat.mod_lt v hb; omega
  let l := max a base
  let u := min z (base+b)
  have hlv : l ≤ v := max_le ha hvlo
  have hvu : v ≤ u := le_min hz hvhi
  have hbase : base ≤ l := le_max_right _ _
  have huend : u ≤ base+b := min_le_right _ _
  have hlM : F l ≤ M := by
    by_cases hl : a ≤ base
    · rw [show l = base from max_eq_right hl]
      exact hmultiple q hl (hvlo.trans hz)
    · rw [show l = a from max_eq_left (le_of_not_ge hl)]
      exact hfa
  have huM : F u ≤ M := by
    by_cases hu : base+b ≤ z
    · rw [show u = base+b from min_eq_right hu]
      change F (q*b+b) ≤ M
      rw [← Nat.succ_mul]
      exact hmultiple (q+1) (by simpa [Nat.succ_mul,base] using ha.trans hvhi)
        (by simpa [Nat.succ_mul,base] using hu)
    · rw [show u = z from min_eq_left (le_of_not_ge hu)]
      exact hfz
  have hfconv : ∀ i j, i ≤ j → j < b → f (i+1)-f i ≤ f (j+1)-f j := by
    intro i j hij hj
    have hh := hconv i j hij hj
    unfold f
    push_cast
    linarith
  have hd := discreteConvex_endpoint f b (l-base) (v-base) (u-base) hfconv
    (by omega) (by omega) (by omega)
  have he (x : Nat) (hx : base ≤ x) (hx' : x ≤ base+b) :
      F x = (q : ℝ)*slope+f (x-base) := by
    have hh := hblock q (x-base) (by omega)
    change F (base+(x-base)) = _ at hh
    rwa [show base+(x-base) = x by omega] at hh
  have hvM : F v ≤ M := by
    rcases le_max_iff.mp hd with hd | hd
    · have hh : F v ≤ F l := by
        rw [he v hvlo hvhi,he l hbase (hlv.trans hvhi)]
        linarith
      exact hh.trans hlM
    · have hh : F v ≤ F u := by
        rw [he v hvlo hvhi,he u (hvlo.trans hvu) huend]
        linarith
      exact hh.trans huM
  change F v ≤ max (max (F a) (F z)) (max (F first) (F last)) at hvM
  rcases le_max_iff.mp hvM with h | h
  · rcases le_max_iff.mp h with h | h
    · exact ⟨a,by simp [majorizingCandidates],h⟩
    · exact ⟨z,by simp [majorizingCandidates],h⟩
  · rcases le_max_iff.mp h with h | h
    · exact ⟨first,by simp [majorizingCandidates,first,qlo],h⟩
    · exact ⟨last,by simp [majorizingCandidates,last,qhi],h⟩

/-- At fixed positive support size, reserve one unit per coordinate,
    then majorize the excess. The cost at zero need not be continuous
    with the costs on positive coordinates. -/
theorem majorizingPositiveCost_bound (h : Nat → ℝ) (xs : List Nat) (b s : Nat)
    (hb : 1 < b) (hpos : ∀ a ∈ xs, 0 < a ∧ a ≤ b)
    (hs : xs.sum ≤ s)
    (hmono : ∀ a, 1 ≤ a → a ≤ b → h 1 ≤ h a)
    (hconv : ∀ i j, 1 ≤ i → i ≤ j → j < b →
      h (i+1)-h i ≤ h (j+1)-h j) :
    (xs.map h).sum ≤ (xs.length : ℝ)*h 1+
      majorizingCost (fun a => h (a+1)-h 1) (b-1) (s-xs.length) := by
  let g (a : Nat) : ℝ := h (a+1)-h 1
  let ys := xs.map (fun a => a-1)
  have hg : g 0 = 0 := by simp [g]
  have hc : ∀ i j : Nat, i ≤ j → j < b-1 → g (i+1)-g i ≤ g (j+1)-g j := by
    intro i j hij hj
    have hh := hconv (i+1) (j+1) (by omega) (by omega) (by omega)
    dsimp [g]
    linarith
  have hn : ∀ a : Nat, a ≤ b-1 → 0 ≤ g a := by
    intro a ha
    exact sub_nonneg.mpr (hmono (a+1) (by omega) (by omega))
  have hcap : ∀ a ∈ ys, a ≤ b-1 := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    have hh := hpos v hv
    omega
  have he (zs : List Nat) (hz : ∀ a ∈ zs, 0 < a) :
      (zs.map (fun a => a-1)).sum+zs.length = zs.sum ∧
      (zs.map h).sum = (zs.length : ℝ)*h 1+
        ((zs.map (fun a => a-1)).map g).sum := by
    induction zs with
    | nil => simp
    | cons a zs ih =>
      have ha := hz a (by simp)
      have hi := ih (fun v hv => hz v (List.mem_cons_of_mem _ hv))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      refine ⟨by omega,?_⟩
      have hh : a-1+1 = a := by omega
      simp only [g,hh,hi.2]
      ring
  have hall := he xs (fun a ha => (hpos a ha).1)
  have hsum : ys.sum ≤ s-xs.length := by
    have hs' : ys.sum+xs.length = xs.sum := hall.1
    omega
  rw [hall.2]
  apply add_le_add_right
  exact (majorizingCost_bound g ys (b-1) hg (by omega) hc hcap).trans
    (majorizingCost_mono g (b-1) ys.sum (s-xs.length) hg (by omega) hc hn hsum)

/-- All four clamped candidates lie in the feasible interval. -/
theorem majorizingCandidates_mem (b a z w : Nat) (hb : 0 < b) (haz : a ≤ z)
    (hw : w ∈ majorizingCandidates b a z) : a ≤ w ∧ w ≤ z := by
  have hceil : a ≤ (a/b+(if a%b = 0 then 0 else 1))*b := by
    have hd : a/b*b+a%b = a := by
      simpa [Nat.mul_comm] using Nat.div_add_mod a b
    have hm := Nat.mod_lt a hb
    by_cases hr : a%b = 0
    · simp [hr] at hd ⊢
      omega
    · simp only [hr,ite_false,Nat.add_mul,Nat.one_mul]
      omega
  have hfloor := Nat.div_mul_le_self z b
  simp only [majorizingCandidates,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact ⟨le_rfl,haz⟩
  · exact ⟨haz,le_rfl⟩
  · exact ⟨le_min haz hceil,min_le_left _ _⟩
  · exact ⟨le_max_left _ _,max_le haz hfloor⟩

/-- Any positive integer allocation within the joint bounds is dominated
    by one of the four concentrated candidates. If its support is too
    small to spend the full budget, pad it with positive unit entries
    before applying the fixed-support theorem. -/
theorem majorizingPositiveCost_candidates (h : Nat → ℝ) (xs : List Nat)
    (b s n : Nat) (hb : 1 < b) (hsn : s ≤ n*b)
    (hpos : ∀ a ∈ xs, 0 < a ∧ a ≤ b)
    (hs : xs.sum ≤ s) (hn : xs.length ≤ n)
    (h1 : 0 ≤ h 1)
    (hmono : ∀ a, 1 ≤ a → a ≤ b → h 1 ≤ h a)
    (hconv : ∀ i j, 1 ≤ i → i ≤ j → j < b →
      h (i+1)-h i ≤ h (j+1)-h j) :
    let lo := (s+b-1)/b
    let hi := min n s
    ∃ v ∈ majorizingCandidates (b-1) (s-hi) (s-lo),
      s ≤ (s-v)*b ∧
      (xs.map h).sum ≤ ((s-v : Nat) : ℝ)*h 1+
        majorizingCost (fun a => h (a+1)-h 1) (b-1) v := by
  let lo := (s+b-1)/b
  let hi := min n s
  have hbp : 0 < b := by omega
  have hdiv : lo*b+(s+b-1)%b = s+b-1 := by
    simpa [lo,Nat.mul_comm] using Nat.div_add_mod (s+b-1) b
  have hrem := Nat.mod_lt (s+b-1) hbp
  have hslo : s ≤ lo*b := by omega
  have hlo_le (k : Nat) (hk : s ≤ k*b) : lo ≤ k := by
    have hlt : s+b-1 < (k+1)*b := by
      rw [Nat.add_mul,Nat.one_mul]
      omega
    have hd := (Nat.div_lt_iff_lt_mul hbp).2 hlt
    change lo < k+1 at hd
    omega
  have hlo_n := hlo_le n hsn
  have hsb : s ≤ s*b := by
    simpa using Nat.mul_le_mul_left s (show 1 ≤ b by omega)
  have hlo_s := hlo_le s hsb
  have hsumBounds (ys : List Nat) (hy : ∀ a ∈ ys, 0 < a ∧ a ≤ b) :
      ys.length ≤ ys.sum ∧ ys.sum ≤ ys.length*b := by
    induction ys with
    | nil => simp
    | cons a ys ih =>
      have ha := hy a (by simp)
      have ht := ih (fun v hv => hy v (List.mem_cons_of_mem _ hv))
      simp only [List.length_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
      omega
  have hxs := hsumBounds xs hpos
  let m := max lo xs.length
  have hmlo : lo ≤ m := le_max_left _ _
  have hmxs : xs.length ≤ m := le_max_right _ _
  have hmhi : m ≤ hi := by
    exact le_min (max_le hlo_n hn) (max_le hlo_s (hxs.1.trans hs))
  have hbudget : xs.sum+(m-xs.length) ≤ s := by
    by_cases hl : lo ≤ xs.length
    · simp [m,max_eq_right hl,hs]
    · have hlt : xs.length < lo := by omega
      have hx : xs.length*b < s := by
        by_contra hnot
        have hh := hlo_le xs.length (by omega)
        omega
      have hmul : (lo-1)*b = lo*b-b := by
        rw [Nat.sub_mul,Nat.one_mul]
      have hprev : (lo-1)*b < s := by
        have hlo_pos : 0 < lo := by omega
        have hh := Nat.mul_le_mul_right b (show 1 ≤ lo by omega)
        simp only [Nat.one_mul] at hh
        omega
      have hle : xs.length ≤ lo-1 := by omega
      have he : (lo-1-xs.length)*b+xs.length*b = (lo-1)*b := by
        rw [← Nat.add_mul,Nat.sub_add_cancel hle]
      have hle' : lo-1-xs.length ≤ (lo-1-xs.length)*b := by
        simpa using Nat.mul_le_mul_left (lo-1-xs.length) (show 1 ≤ b by omega)
      have hm_eq : m = lo := max_eq_left (by omega)
      omega
  let ys := xs ++ List.replicate (m-xs.length) 1
  have hylen : ys.length = m := by
    simp [ys,Nat.add_sub_of_le hmxs]
  have hysum : ys.sum ≤ s := by
    simpa [ys,List.sum_append,List.sum_replicate] using hbudget
  have hypos : ∀ a ∈ ys, 0 < a ∧ a ≤ b := by
    intro a ha
    rcases List.mem_append.mp ha with hx | hr
    · exact hpos a hx
    · have he : a = 1 := List.eq_of_mem_replicate hr
      omega
  have hcost (k : Nat) : ((List.replicate k 1).map h).sum = (k : ℝ)*h 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.replicate_succ,List.map_cons,List.sum_cons,ih,Nat.cast_succ]
      ring
  have hpad : (xs.map h).sum ≤ (ys.map h).sum := by
    simp only [ys,List.map_append,List.sum_append,hcost]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) h1)
  have hfixed := majorizingPositiveCost_bound h ys b s hb hypos hysum hmono hconv
  rw [hylen] at hfixed
  let g (a : Nat) := h (a+1)-h 1
  have hg : g 0 = 0 := by simp [g]
  have hc : ∀ i j : Nat, i ≤ j → j < b-1 → g (i+1)-g i ≤ g (j+1)-g j := by
    intro i j hij hj
    have hh := hconv (i+1) (j+1) (by omega) (by omega) (by omega)
    dsimp [g]
    linarith
  obtain ⟨v,hv,hdom⟩ := majorizingCost_candidates g (h 1) (b-1)
    (s-hi) (s-m) (s-lo) hg (by omega) hc (by omega) (by omega)
  have hinterval := majorizingCandidates_mem (b-1) (s-hi) (s-lo) v
    (by omega) (by omega) hv
  have hms : m ≤ s := hmhi.trans (min_le_right _ _)
  have hvs : v ≤ s := hinterval.2.trans (Nat.sub_le _ _)
  have hmv : lo ≤ s-v := by omega
  have hbudget' : s ≤ (s-v)*b := hslo.trans (Nat.mul_le_mul_right b hmv)
  have hcastm : ((s-m : Nat) : ℝ) = (s : ℝ)-m := by rw [Nat.cast_sub hms]
  have hcastv : ((s-v : Nat) : ℝ) = (s : ℝ)-v := by rw [Nat.cast_sub hvs]
  rw [hcastm] at hdom
  refine ⟨v,hv,hbudget',?_⟩
  apply hpad.trans
  apply hfixed.trans
  change (m : ℝ)*h 1+majorizingCost g (b-1) (s-m) ≤ _
  rw [hcastv]
  linarith only [hdom]

/-- Exact squared L2 bound, without a square root or numerical enclosure. -/
def majorizingSquare (b s : Nat) : Nat := (s/b)*b^2+(s%b)^2

theorem majorizingSquare_bound (xs : List Nat) (b s : Nat) (hb : 0 < b)
    (hcap : ∀ a ∈ xs, a ≤ b) (hs : xs.sum ≤ s) :
    (xs.map (fun a => a^2)).sum ≤ majorizingSquare b s := by
  let g (a : Nat) : ℝ := (a : ℝ)^2
  have hg : g 0 = 0 := by simp [g]
  have hc : ∀ i j : Nat, i ≤ j → j < b → g (i+1)-g i ≤ g (j+1)-g j := by
    intro i j hij _
    have h : (i : ℝ) ≤ j := by exact_mod_cast hij
    simp only [g,Nat.cast_add,Nat.cast_one]
    nlinarith only [h]
  have hn : ∀ a : Nat, a ≤ b → 0 ≤ g a := by
    intro a _
    exact sq_nonneg _
  have h := (majorizingCost_bound g xs b hg hb hc hcap).trans
    (majorizingCost_mono g b xs.sum s hg hb hc hn hs)
  have he (ys : List Nat) : (((ys.map (fun a => a^2)).sum : Nat) : ℝ) =
      (ys.map g).sum := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_pow,g]
      rw [ih]
  have hm : (majorizingSquare b s : ℝ) = majorizingCost g b s := by
    unfold majorizingSquare majorizingCost g
    push_cast
    rfl
  rw [← he,← hm] at h
  exact_mod_cast h

/-- Rational contributions pack at the cap with one remainder whenever
    moving mass toward the cap cannot decrease the additive cost. The two
    exchange inequalities cover the cases without and with a saturated
    coordinate. Zero-valued padding does not contribute to this cost. -/
theorem rationalMajorizingCost_bound (g : Rat → ℝ) (xs : List Rat) (b s : Rat)
    (hb : 0 < b) (hs : 0 ≤ s)
    (hg : ∀ a, 0 ≤ a → a ≤ b → 0 ≤ g a)
    (hmerge : ∀ a r, 0 ≤ a → a ≤ r → r ≤ b →
      g a+g (r-a) ≤ g r)
    (hfill : ∀ a r, 0 ≤ r → r ≤ a → a ≤ b →
      g a+g (r+b-a) ≤ g b+g r)
    (hcap : ∀ a ∈ xs, 0 ≤ a ∧ a ≤ b) (hsum : xs.sum ≤ s) :
    (xs.map g).sum ≤ (⌊s/b⌋ : ℤ)*g b+g (s-(⌊s/b⌋ : ℤ)*b) := by
  have hnonneg (ys : List Rat) (hy : ∀ a ∈ ys, 0 ≤ a ∧ a ≤ b) : 0 ≤ ys.sum := by
    apply List.sum_nonneg
    exact fun a ha => (hy a ha).1
  have packed (ys : List Rat) (q : Int) (r : Rat)
      (hq : 0 ≤ q) (hr : 0 ≤ r) (hrb : r < b)
      (hy : ∀ a ∈ ys, 0 ≤ a ∧ a ≤ b)
      (ht : ys.sum ≤ (q : Rat)*b+r) :
      (ys.map g).sum ≤ (q : ℝ)*g b+g r := by
    induction ys generalizing q r with
    | nil =>
      simp only [List.map_nil,List.sum_nil]
      exact add_nonneg (mul_nonneg (by exact_mod_cast hq) (hg b hb.le le_rfl))
        (hg r hr hrb.le)
    | cons a ys ih =>
      obtain ⟨ha,hab⟩ := hy a (by simp)
      have hy' (x : Rat) (hx : x ∈ ys) := hy x (List.mem_cons_of_mem _ hx)
      simp only [List.sum_cons] at ht
      simp only [List.map_cons,List.sum_cons]
      by_cases h : a ≤ r
      · have hh := ih q (r-a) hq (sub_nonneg.mpr h) (by linarith)
          hy' (by linarith)
        linarith only [hh,hmerge a r ha h hrb.le]
      · have hq' : 0 < q := by
          by_contra! hq'
          have he : q = 0 := le_antisymm hq' hq
          subst q
          simp at ht
          linarith [hnonneg ys hy']
        have hh := ih (q-1) (r+b-a) (by omega) (by linarith) (by linarith)
          hy' (by push_cast; linarith)
        push_cast at hh
        linarith only [hh,hfill a r hr (le_of_lt (lt_of_not_ge h)) hab]
  let q := ⌊s/b⌋
  let r := s-(q : Rat)*b
  have hq : 0 ≤ q := Int.le_floor.mpr (by simpa using div_nonneg hs hb.le)
  have hr : 0 ≤ r := sub_nonneg.mpr ((le_div_iff₀ hb).mp (Int.floor_le (s/b)))
  have hrb : r < b := by
    have h := (div_lt_iff₀ hb).mp (Int.lt_floor_add_one (s/b))
    dsimp [r,q]
    nlinarith
  exact packed xs q r hq hr hrb hcap (by dsimp [r]; linarith)

/-- Exact squared L2 bound under nonnegative L1 and coordinate-cap
    constraints. The quotient and remainder are in rational units. -/
def rationalMajorizingSquare (b s : Rat) : Rat :=
  if b = 0 then 0 else
    let q := ⌊s/b⌋
    (q : Rat)*b^2+(s-(q : Rat)*b)^2

theorem rationalMajorizingSquare_sound (xs : List Rat) (b s : Rat)
    (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hcap : ∀ a ∈ xs, 0 ≤ a ∧ a ≤ b) (hsum : xs.sum ≤ s) :
    (xs.map (fun a => a^2)).sum ≤ rationalMajorizingSquare b s := by
  by_cases hb0 : b = 0
  · subst b
    simp only [rationalMajorizingSquare,ite_true]
    induction xs with
    | nil => simp
    | cons a ys ih =>
      obtain ⟨ha,hb⟩ := hcap a (by simp)
      have he : a = 0 := le_antisymm hb ha
      subst a
      simp only [List.sum_cons,zero_add] at hsum
      have hh : (ys.map (fun x => x^2)).sum ≤ 0 := by
        apply ih
        · exact hsum
        · exact fun x hx => hcap x (List.mem_cons_of_mem _ hx)
      simpa using hh
  · have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    let g (a : Rat) : ℝ := (a : ℝ)^2
    have h := rationalMajorizingCost_bound g xs b s hb' hs
      (fun _ _ _ => sq_nonneg _)
      (by
        intro a r ha har hr
        dsimp [g]
        push_cast
        have ha' : 0 ≤ (a : ℝ) := by exact_mod_cast ha
        have har' : (a : ℝ) ≤ r := by exact_mod_cast har
        nlinarith only [mul_nonneg ha' (sub_nonneg.mpr har')])
      (by
        intro a r hr hra hab
        dsimp [g]
        push_cast
        have hra' : (r : ℝ) ≤ a := by exact_mod_cast hra
        have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
        nlinarith only [mul_nonneg (sub_nonneg.mpr hab') (sub_nonneg.mpr hra')])
      hcap hsum
    have hcast (ys : List Rat) :
        (((ys.map (fun a : Rat => a^2)).sum : Rat) : ℝ) = (ys.map g).sum := by
      induction ys with
      | nil => simp
      | cons a ys ih =>
        simp only [List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_pow,g,ih]
    simp only [rationalMajorizingSquare,hb0,ite_false]
    apply (Rat.cast_le (K := ℝ)).mp
    rw [hcast]
    refine h.trans_eq ?_
    dsimp [g]
    push_cast
    rfl

/-- Joint integer contribution bounds in the units needed by linear
    query and threshold calibration. L1 to squared L2 uses the exact
    packed-vector bound. -/
def integerPartitionNorms (power n total cap : Nat) : Nat × Nat × Nat :=
  if power = 1 then
    let s := min total (n*cap)
    let b := min cap s
    (s,majorizingSquare b s,b)
  else
    let sq := min total (n*cap^2)
    let b := min cap (Nat.sqrt sq)
    (min (Nat.sqrt (n*sq)) (n*b),sq,b)

/-- Cauchy--Schwarz on list coordinates, including repeated values. -/
theorem listCauchy [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [ExistsAddOfLE R] (xs : List R) :
    xs.sum^2 ≤ (xs.length : R)*(xs.map (fun a => a^2)).sum := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin xs.length))
    (fun _ => (1 : R)) (fun i => xs[i.val])
  have hsum : (∑ i : Fin xs.length, xs[i.val]) = xs.sum := by
    rw [← List.sum_ofFn, List.ofFn_getElem]
  have hsq : (∑ i : Fin xs.length, xs[i.val]^2) = (xs.map (fun a => a^2)).sum := by
    rw [← List.sum_ofFn, List.ofFn_getElem_eq_map xs (fun a : R => a^2)]
  simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,hsum,hsq] using h

private theorem listNat_cauchy (xs : List Nat) :
    xs.sum^2 ≤ xs.length*(xs.map (fun a => a^2)).sum :=
  listCauchy xs

theorem integerPartitionNorms_sound (power n total cap : Nat)
    (hp : power = 1 ∨ power = 2) (xs : List Nat)
    (hcount : (xs.filter (fun a => decide (a ≠ 0))).length ≤ n)
    (hcost : (xs.map (fun a => a^power)).sum ≤ total)
    (hcap : ∀ a ∈ xs, a ≤ cap) :
    let d := integerPartitionNorms power n total cap
    xs.sum ≤ d.1 ∧ (xs.map (fun a => a^2)).sum ≤ d.2.1 ∧
      ∀ a ∈ xs, a ≤ d.2.2 := by
  let ys := xs.filter (fun a => decide (a ≠ 0))
  have hfilter (xs : List Nat) (p : Nat) (hp : 0 < p) :
      ((xs.filter (fun a => decide (a ≠ 0))).map (fun a => a^p)).sum =
        (xs.map (fun a => a^p)).sum := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      by_cases ha : a = 0
      · subst a
        simp only [List.filter_cons,ne_eq,not_true_eq_false,decide_false,
          List.map_cons,List.sum_cons,zero_pow (Nat.ne_of_gt hp),zero_add]
        exact ih
      · rw [List.filter_cons,ite_eq_left (by simpa using ha)]
        simp only [List.map_cons,List.sum_cons,ih]
  have hsum : ys.sum = xs.sum := by simpa [ys] using hfilter xs 1 (by decide)
  have hsq : (ys.map (fun a => a^2)).sum = (xs.map (fun a => a^2)).sum :=
    hfilter xs 2 (by decide)
  have hlen : ys.length ≤ n := hcount
  have hsumCap (ys : List Nat) (p b : Nat) (hb : ∀ a ∈ ys, a ≤ b) :
      (ys.map (fun a => a^p)).sum ≤ ys.length*b^p := by
    induction ys with
    | nil => simp
    | cons a ys ih =>
      have ha := Nat.pow_le_pow_left (hb a (by simp)) p
      have ht := ih (fun a ha => hb a (List.mem_cons_of_mem _ ha))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have hsingle (xs : List Nat) (p a : Nat) (ha : a ∈ xs) :
      a^p ≤ (xs.map (fun v => v^p)).sum := by
    induction xs with
    | nil => simp at ha
    | cons b ys ih =>
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp ha with rfl | ha
      · omega
      · have h := ih ha
        omega
  have hcap' : ∀ a ∈ ys, a ≤ cap := fun a ha => hcap a (List.mem_filter.mp ha).1
  rcases hp with rfl | rfl
  · let s := min total (n*cap)
    let b := min cap s
    have hs : xs.sum ≤ s := by
      apply le_min
      · simpa using hcost
      · rw [← hsum]
        have h := hsumCap ys 1 cap hcap'
        simp at h
        exact h.trans (Nat.mul_le_mul_right cap hlen)
    have hb (a : Nat) (ha : a ∈ xs) : a ≤ b := le_min (hcap a ha)
      ((by simpa using hsingle xs 1 a ha : a ≤ xs.sum).trans hs)
    have hsq' : (xs.map (fun a => a^2)).sum ≤ majorizingSquare b s := by
      by_cases hz : b = 0
      · have h := hsumCap xs 2 b hb
        rw [hz] at h
        exact h.trans (by simp)
      · exact majorizingSquare_bound xs b s (Nat.pos_of_ne_zero hz) hb hs
    exact ⟨hs,hsq',hb⟩
  · let sq := min total (n*cap^2)
    let b := min cap (Nat.sqrt sq)
    have hs : (xs.map (fun a => a^2)).sum ≤ sq := le_min hcost (by
      rw [← hsq]
      exact (hsumCap ys 2 cap hcap').trans (Nat.mul_le_mul_right _ hlen))
    have hb (a : Nat) (ha : a ∈ xs) : a ≤ b := le_min (hcap a ha)
      (Nat.le_sqrt'.mpr ((hsingle xs 2 a ha).trans hs))
    have hl : xs.sum ≤ Nat.sqrt (n*sq) := by
      apply Nat.le_sqrt'.mpr
      rw [← hsum]
      exact (listNat_cauchy ys).trans (Nat.mul_le_mul hlen (by rw [hsq]; exact hs))
    have hl' : xs.sum ≤ n*b := by
      rw [← hsum]
      have h := hsumCap ys 1 b (fun a ha => hb a (List.mem_filter.mp ha).1)
      simp at h
      exact h.trans (Nat.mul_le_mul_right _ hlen)
    exact ⟨le_min hl hl',hs,hb⟩

/-- The L0, Lp and L-infinity bounds on partition-wise distances. -/
structure L0PInfDistance (p : Nat) (M : Type) where
  inner : M
  deriving DecidableEq

abbrev L01InfDistance (M : Type) := L0PInfDistance 1 M
abbrev L02InfDistance (M : Type) := L0PInfDistance 2 M

@[reducible]
instance [Metric M] : Metric (L0PInfDistance p M) :=
  ⟨Nat × Metric.Distance M × Metric.Distance M⟩

/-- A finite radius constrains the cost; positive infinity does not.
    Partition counts still constrain the number of nonzero changes. -/
def partitionRadius [ExactRatCast Q] (d : Q) (P : Rat → Prop) : Prop :=
  match ExactRatCast.toRat? d with
  | none => ExactRatCast.isPosInf d = true
  | some q => 0 ≤ q ∧ P q

/-- A missing cost denotes an infinite change. It counts towards L0 and
    rules out any finite Lp or L-infinity bound. -/
def partitionClose [DecidableEq K] [ExactRatCast Q] (power : Nat)
    (keys : Finset K) (cost : K → Option Rat) (d : Nat × Q × Q) : Prop :=
  (keys.filter (fun k => cost k ≠ some 0)).card ≤ d.1 ∧
    partitionRadius d.2.1 (fun q =>
      (∀ k ∈ keys, (cost k).isSome = true) ∧
      (∑ k ∈ keys, ((cost k).getD 0)^power) ≤ q^power) ∧
    partitionRadius d.2.2 (fun q =>
      ∀ k ∈ keys, ∃ c, cost k = some c ∧ c ≤ q)

/-- A finite L1 or L2 bound also bounds every coordinate. No separate
    Linf bound is needed for this consequence of the joint metric. -/
theorem partitionClose_normCap [DecidableEq K] [ExactRatCast Q]
    (power : Nat) (hpower : power = 1 ∨ power = 2)
    (keys : Finset K) (cost : K → Option Rat) (d : Nat × Q × Q) (lp : Rat)
    (hp : ExactRatCast.toRat? d.2.1 = some lp)
    (h : partitionClose power keys cost d)
    (hn : ∀ k ∈ keys, 0 ≤ (cost k).getD 0) :
    ∀ k ∈ keys, ∃ v, cost k = some v ∧ v ≤ lp := by
  have h' := h.2.1
  rw [partitionRadius,hp] at h'
  intro k hk
  have hsum := (Finset.single_le_sum
    (f := fun j => (cost j).getD 0 ^ power)
    (fun j hj => pow_nonneg (hn j hj) _) hk).trans h'.2.2
  have hv := h'.2.1 k hk
  cases hc : cost k with
  | none => simp [hc] at hv
  | some v =>
    refine ⟨v,rfl,?_⟩
    have hv0 : 0 ≤ v := by simpa only [hc,Option.getD_some] using hn k hk
    simp only [hc,Option.getD_some] at hsum
    rcases hpower with rfl | rfl
    · simpa only [pow_one] using hsum
    · simpa only [abs_of_nonneg hv0,abs_of_nonneg h'.1] using sq_le_sq.mp hsum

/-- Exact finite consequences of a joint partition distance.
    Store the powered norm rather than introducing a rounded root. -/
structure PartitionBounds where
  powered : Rat
  cap : Rat
  deriving DecidableEq, Repr

/-- Intersect the available bounds. A missing finite radius is redundant
    when the other radius and the support size already imply a finite one. -/
def partitionBounds [ExactRatCast Q] (power : Nat) (d : Nat × Q × Q) :
    Option PartitionBounds :=
  if d.1 = 0 then some ⟨0,0⟩
  else match ExactRatCast.toRat? d.2.1, ExactRatCast.toRat? d.2.2 with
  | some p, some i =>
    let b := min p i
    some ⟨min (p^power) (d.1*b^power),b⟩
  | some p, none => some ⟨p^power,p⟩
  | none, some i => some ⟨d.1*i^power,i⟩
  | none, none => none

/-- The support bound is sufficient to control the norm whenever all
    coordinate costs have a finite common cap. -/
theorem partitionClose_sumCap [DecidableEq K] (power : Nat) (hpower : 0 < power)
    (keys : Finset K) (cost : K → Option Rat) (n : Nat) (b : Rat)
    (hcount : (keys.filter (fun k => cost k ≠ some 0)).card ≤ n)
    (hb : 0 ≤ b) (hn : ∀ k ∈ keys, 0 ≤ (cost k).getD 0)
    (hc : ∀ k ∈ keys, (cost k).getD 0 ≤ b) :
    (∑ k ∈ keys, (cost k).getD 0 ^ power) ≤ n*b^power := by
  let S := keys.filter (fun k => cost k ≠ some 0)
  calc
    _ = ∑ k ∈ S, (cost k).getD 0 ^ power := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k hk hnmem
      have he : cost k = some 0 := by
        by_contra hne
        exact hnmem (Finset.mem_filter.mpr ⟨hk,hne⟩)
      simp only [he,Option.getD_some,zero_pow (Nat.ne_of_gt hpower)]
    _ ≤ ∑ _k ∈ S, b^power :=
      Finset.sum_le_sum (fun k hk =>
        pow_le_pow_left₀ (hn k (Finset.mem_filter.mp hk).1) (hc k (Finset.mem_filter.mp hk).1) _)
    _ = (S.card : Rat)*b^power := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (pow_nonneg hb _)

theorem partitionBounds_sound [DecidableEq K] [ExactRatCast Q]
    (power : Nat) (hpower : power = 1 ∨ power = 2)
    (keys : Finset K) (cost : K → Option Rat) (d : Nat × Q × Q)
    (hn : ∀ k ∈ keys, 0 ≤ (cost k).getD 0)
    (h : partitionClose power keys cost d) (b : PartitionBounds)
    (he : partitionBounds power d = some b) :
    0 ≤ b.powered ∧ 0 ≤ b.cap ∧
      (∑ k ∈ keys, (cost k).getD 0 ^ power) ≤ b.powered ∧
      ∀ k ∈ keys, ∃ c, cost k = some c ∧ c ≤ b.cap := by
  have hpow : 0 < power := by rcases hpower with rfl | rfl <;> decide
  unfold partitionBounds at he
  split at he
  · rename_i hz
    have hb : b = ⟨0,0⟩ := (Option.some.inj he).symm
    subst b
    have hzero (k : K) (hk : k ∈ keys) : cost k = some 0 := by
      by_contra hne
      have hm : k ∈ keys.filter (fun j => cost j ≠ some 0) :=
        Finset.mem_filter.mpr ⟨hk,hne⟩
      have hp := Finset.card_pos.mpr ⟨k,hm⟩
      have h0 := h.1
      rw [hz] at h0
      omega
    refine ⟨le_rfl,le_rfl,?_,fun k hk => ⟨0,hzero k hk,le_rfl⟩⟩
    have hs : (∑ k ∈ keys, (cost k).getD 0 ^ power) = 0 := by
      calc
        _ = ∑ _k ∈ keys, (0 : Rat) := Finset.sum_congr rfl (fun k hk => by
          rw [hzero k hk,Option.getD_some,zero_pow (Nat.ne_of_gt hpow)])
        _ = 0 := by simp
    exact hs.le
  · cases hp : ExactRatCast.toRat? d.2.1 with
    | none =>
      cases hi : ExactRatCast.toRat? d.2.2 with
      | none => simp [hp,hi] at he
      | some i =>
        have hb : b = ⟨d.1*i^power,i⟩ := by
          simpa only [hp,hi,Option.some.injEq] using he.symm
        subst b
        have hi' := h.2.2
        rw [partitionRadius,hi] at hi'
        refine ⟨mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hi'.1 _),hi'.1,?_,hi'.2⟩
        exact partitionClose_sumCap power hpow keys cost d.1 i h.1 hi'.1 hn
          (fun k hk => by obtain ⟨c,hc,hle⟩ := hi'.2 k hk; simpa only [hc,Option.getD_some] using hle)
    | some p =>
      have hp' := h.2.1
      rw [partitionRadius,hp] at hp'
      have hpcap := partitionClose_normCap power hpower keys cost d p hp h hn
      cases hi : ExactRatCast.toRat? d.2.2 with
      | none =>
        have hb : b = ⟨p^power,p⟩ := by
          simpa only [hp,hi,Option.some.injEq] using he.symm
        subst b
        exact ⟨pow_nonneg hp'.1 _,hp'.1,hp'.2.2,hpcap⟩
      | some i =>
        have hb : b = ⟨min (p^power) (d.1*(min p i)^power),min p i⟩ := by
          simpa only [hp,hi,Option.some.injEq] using he.symm
        subst b
        have hi' := h.2.2
        rw [partitionRadius,hi] at hi'
        have hncap : 0 ≤ min p i := le_min hp'.1 hi'.1
        have hcap (k : K) (hk : k ∈ keys) : ∃ c, cost k = some c ∧ c ≤ min p i := by
          obtain ⟨c,hc,hcp⟩ := hpcap k hk
          obtain ⟨v,hv,hvi⟩ := hi'.2 k hk
          have hv' : c = v := Option.some.inj (hc.symm.trans hv)
          exact ⟨c,hc,le_min hcp (by rw [hv']; exact hvi)⟩
        refine ⟨le_min (pow_nonneg hp'.1 _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hncap _)),hncap,le_min hp'.2.2 ?_,hcap⟩
        exact partitionClose_sumCap power hpow keys cost d.1 (min p i) h.1 hncap hn
          (fun k hk => by obtain ⟨c,hc,hle⟩ := hcap k hk; simpa only [hc,Option.getD_some] using hle)

/-- Bounds on a finite set of coordinate costs in the normalized units. -/
def PartitionBounds.Holds [DecidableEq K] (b : PartitionBounds) (power : Nat)
    (keys : Finset K) (cost : K → Option Rat) : Prop :=
  0 ≤ b.powered ∧ 0 ≤ b.cap ∧
    (∑ k ∈ keys, (cost k).getD 0 ^ power) ≤ b.powered ∧
    ∀ k ∈ keys, ∃ c, cost k = some c ∧ c ≤ b.cap

/-- Integrality of coordinate costs permits flooring both powered
    sensitivity and the coordinate cap. -/
def PartitionBounds.round (b : PartitionBounds) (integral : Bool) : PartitionBounds :=
  if integral then ⟨(⌊b.powered⌋₊ : Rat),(⌊b.cap⌋₊ : Rat)⟩ else b

theorem PartitionBounds.round_sound [DecidableEq K] (b : PartitionBounds) (integral : Bool)
    (power : Nat) (keys : Finset K) (cost : K → Option Rat)
    (h : b.Holds power keys cost)
    (hi : integral = true → ∀ k ∈ keys, ∃ n : Nat, (cost k).getD 0 = n) :
    (b.round integral).Holds power keys cost := by
  cases integral
  · exact h
  · have hcast (k : K) (hk : k ∈ keys) :
        ((⌊(cost k).getD 0⌋₊ : Nat) : Rat) = (cost k).getD 0 := by
      obtain ⟨n,hn⟩ := hi rfl k hk
      rw [hn]
      simp
    have hsum : ((∑ k ∈ keys, ⌊(cost k).getD 0⌋₊ ^ power : Nat) : Rat) =
        ∑ k ∈ keys, (cost k).getD 0 ^ power := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl (fun k hk => by rw [Nat.cast_pow,hcast k hk])
    have hfloor : (∑ k ∈ keys, ⌊(cost k).getD 0⌋₊ ^ power : Nat) ≤ ⌊b.powered⌋₊ :=
      Nat.le_floor (by rw [hsum]; exact h.2.2.1)
    have hsum' : (∑ k ∈ keys, (cost k).getD 0 ^ power) ≤ (⌊b.powered⌋₊ : Rat) := by
      rw [← hsum]
      exact_mod_cast hfloor
    change (⟨(⌊b.powered⌋₊ : Rat),(⌊b.cap⌋₊ : Rat)⟩ : PartitionBounds).Holds power keys cost
    refine ⟨Nat.cast_nonneg _,Nat.cast_nonneg _,hsum',?_⟩
    intro k hk
    obtain ⟨c,hc,hle⟩ := h.2.2.2 k hk
    have he := hcast k hk
    rw [hc,Option.getD_some] at he
    refine ⟨c,hc,?_⟩
    have hf : ⌊c⌋₊ ≤ ⌊b.cap⌋₊ := Nat.le_floor (he.trans_le hle)
    rw [← he]
    change (⌊c⌋₊ : Rat) ≤ (⌊b.cap⌋₊ : Rat)
    exact_mod_cast hf

def PartitionBounds.isZero (b : PartitionBounds) : Bool :=
  b.powered == 0 || b.cap == 0

theorem PartitionBounds.zero_sound [DecidableEq K] (b : PartitionBounds)
    (power : Nat) (_hp : 0 < power) (keys : Finset K) (cost : K → Option Rat)
    (h : b.Holds power keys cost) (hz : b.isZero = true)
    (hn : ∀ k ∈ keys, 0 ≤ (cost k).getD 0) :
    ∀ k ∈ keys, cost k = some 0 := by
  intro k hk
  obtain ⟨v,hv,hle⟩ := h.2.2.2 k hk
  have hv0 : 0 ≤ v := by simpa only [hv,Option.getD_some] using hn k hk
  simp only [PartitionBounds.isZero,Bool.or_eq_true,beq_iff_eq] at hz
  rcases hz with hsum | hcap
  · have hsmall := (Finset.single_le_sum
      (f := fun j => (cost j).getD 0 ^ power)
      (fun j hj => pow_nonneg (hn j hj) _) hk).trans h.2.2.1
    rw [hv,Option.getD_some,hsum] at hsmall
    have he : v = 0 := by
      by_contra hne
      exact (not_lt_of_ge hsmall) (pow_pos (lt_of_le_of_ne hv0 (Ne.symm hne)) _)
    rw [hv,he]
  · rw [hcap] at hle
    rw [hv,le_antisymm hle hv0]

theorem partitionClose_weaken [DecidableEq K] [ExactRatCast Q]
    {power : Nat} {keys : Finset K} {cost : K → Option Rat} {a b : Nat × Q × Q}
    (h0 : a.1 ≤ b.1) (hp : radiusCovers a.2.1 b.2.1 = true)
    (hi : radiusCovers a.2.2 b.2.2 = true)
    (h : partitionClose power keys cost a) :
    partitionClose power keys cost b := by
  refine ⟨h.1.trans h0, ?_, ?_⟩
  · exact radiusCovers_weaken hp _ (fun q r hle hn hc =>
      ⟨hn, hc.2.1, hc.2.2.trans (pow_le_pow_left₀ hc.1 hle power)⟩) h.2.1
  · apply radiusCovers_weaken hi _ ?_ h.2.2
    intro q r hle hn hc
    refine ⟨hn, ?_⟩
    intro k hk
    obtain ⟨c, he, hc'⟩ := hc.2 k hk
    exact ⟨c, he, hc'.trans hle⟩

def partitionCovers [ExactRatCast Q] (a b : Nat × Q × Q) : Bool :=
  decide (a.1 ≤ b.1) && radiusCovers a.2.1 b.2.1 && radiusCovers a.2.2 b.2.2

theorem partitionCovers_sound [DecidableEq K] [ExactRatCast Q]
    {a b : Nat × Q × Q} {keys : Finset K} {cost : K → Option Rat} {power : Nat}
    (h : partitionCovers a b = true) (hc : partitionClose power keys cost a) :
    partitionClose power keys cost b := by
  have h' : a.1 ≤ b.1 ∧ radiusCovers a.2.1 b.2.1 = true ∧
      radiusCovers a.2.2 b.2.2 = true := by
    simpa [partitionCovers, Bool.and_eq_true, and_assoc] using h
  exact partitionClose_weaken h'.1 h'.2.1 h'.2.2 hc

def mapKeys [DecidableEq K] (xs ys : List (K × A)) : Finset K :=
  (xs.map Prod.fst).toFinset ∪ (ys.map Prod.fst).toFinset

def mapLookup [DecidableEq K] (xs : List (K × A)) (k : K) : Option A :=
  (xs.find? (fun p => decide (p.1 = k))).map Prod.snd

/-- The embedded value of a coordinate, with a designated missing value. -/
def alignedMapValue [DecidableEq K] (embed : A → C) (missing : C)
    (xs : List (K × A)) (k : K) : C :=
  ((mapLookup xs k).map embed).getD missing

/-- Missing entries are the additive identity, independently of value
    domain bounds. -/
def mapValue [DecidableEq K] (embed : A → Rat) (xs : List (K × A)) (k : K) : Rat :=
  ((mapLookup xs k).map embed).getD 0

/-- Integer-valued lookup, with zero at missing coordinates. -/
def integerMapValue [DecidableEq K] [IntegerCarrier A] (xs : List (K × A)) (k : K) : Int :=
  alignedMapValue IntegerCarrier.embed 0 xs k

theorem integerMapValue_cast [DecidableEq K] [IntegerCarrier A]
    (xs : List (K × A)) (k : K) :
    (integerMapValue xs k : Rat) =
      mapValue (fun x : A => (IntegerCarrier.embed x : Rat)) xs k := by
  unfold integerMapValue alignedMapValue mapValue
  cases mapLookup xs k <;> rfl

def integerThresholdCost (x y : Int) : Option Rat :=
  some ((x-y).natAbs : Rat)

def integerMapClose [DecidableEq K] [IntegerCarrier A] [ExactRatCast Q]
    (power : Nat) (xs ys : List (K × A)) (d : Nat × Q × Q) : Prop :=
  partitionClose power (mapKeys xs ys)
    (fun k => integerThresholdCost (integerMapValue xs k) (integerMapValue ys k)) d

instance [Domain K] [LE A] [IntegerCarrier A]
    [ExactRatCast Q] : MetricSpace (MapDomain K (IntDomain A))
      (L0PInfDistance p (AbsoluteDistance Q)) where
  compatible _ _ := 0 < p
  close _ _ x y d := by
    classical
    exact integerMapClose p x y d
  covers a b := ⟨partitionCovers a b, fun h _ _ _ _ hc => by
    classical
    exact partitionCovers_sound h hc⟩

/-- Missing entries have the same location as an explicit finite zero. -/
def floatMapCost [FloatCarrier A] (x y : Option A) : Option Rat :=
  floatLocationDistance ((x.map floatLocation).getD 0) ((y.map floatLocation).getD 0)

def floatMapClose [DecidableEq K] [FloatCarrier A] [ExactRatCast Q]
    (power : Nat) (xs ys : List (K × A)) (d : Nat × Q × Q) : Prop :=
  partitionClose power (mapKeys xs ys)
    (fun k => floatMapCost (mapLookup xs k) (mapLookup ys k)) d

instance [Domain K] [LE A] [FloatCarrier A]
    [ExactRatCast Q] : MetricSpace (MapDomain K (FloatDomain A))
      (L0PInfDistance p (AbsoluteDistance Q)) where
  compatible d _ := 0 < p ∧ d.valueDomain.nan = false
  close _ _ x y d := by
    classical
    exact floatMapClose p x y d
  covers a b := ⟨partitionCovers a b, fun h _ _ _ _ hc => by
    classical
    exact partitionCovers_sound h hc⟩

end OpenDP
