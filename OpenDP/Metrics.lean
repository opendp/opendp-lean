module

public import OpenDP.Domains
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card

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

instance [Domain D] : MetricSpace (VectorDomain D) SymmetricDistance where
  close _ _ x y d := SymmetricClose x y d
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

/-- Missing entries are the additive identity, independently of value
    domain bounds. -/
def mapValue [DecidableEq K] (embed : A → Rat) (xs : List (K × A)) (k : K) : Rat :=
  ((mapLookup xs k).map embed).getD 0

def integerMapClose [DecidableEq K] [IntegerCarrier A] [ExactRatCast Q]
    (power : Nat) (xs ys : List (K × A)) (d : Nat × Q × Q) : Prop :=
  let embed : A → Rat := fun x => (IntegerCarrier.embed x : Rat)
  partitionClose power (mapKeys xs ys)
    (fun k => some |mapValue embed xs k - mapValue embed ys k|) d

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

/-- Compare absent coordinates to zero. Shared exceptional encodings use
    the same semantics as the existing floating-point vector metrics. -/
def floatMapCost [FloatCarrier A] (x y : Option A) : Option Rat :=
  match x, y with
  | some a, some b => floatCoordinateRadius a b
  | some a, none | none, some a => (decodeLocation a).map abs
  | none, none => some 0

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
