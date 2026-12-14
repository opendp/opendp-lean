module

public import OpenDP.Core
public import OpenDP.Numerics.ReleaseRounding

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

def Bounds.memberDecidable [LE A] [DecidableRel ((· ≤ ·) : A → A → Prop)]
    (b : Bounds A) (x : A) : Decidable (b.member x) := by
  unfold Bounds.member
  cases b.lower <;> cases b.upper <;> infer_instance

/-- The optional carrier range is distinct from restrictions imposed by
    the analyst. Internal mathematical integers need no carrier range. -/
structure IntDomain (A : Type) where
  bounds : Bounds A := {}
  carrierBounds : Bounds A := {}
  deriving DecidableEq

@[reducible]
instance [LE A] : Domain (IntDomain A) where
  Carrier := A
  member d x := d.bounds.member x ∧ d.carrierBounds.member x

def IntDomain.memberDecidable [LE A] [DecidableRel ((· ≤ ·) : A → A → Prop)]
    (d : IntDomain A) (x : A) :
    Decidable (Domain.member d x) := by
  change Decidable (d.bounds.member x ∧ d.carrierBounds.member x)
  letI := d.bounds.memberDecidable x
  letI := d.carrierBounds.memberDecidable x
  infer_instance

/-- Saturation to an integer carrier, not to the analyst's data bounds. -/
def Bounds.saturate (b : Bounds Int) (x : Int) : Int :=
  let y := match b.lower with | none => x | some lo => max lo x
  match b.upper with | none => y | some hi => min hi y

def Bounds.consistent [LE A] (b : Bounds A) : Prop :=
  match b.lower, b.upper with
  | some lo, some hi => lo ≤ hi
  | _, _ => True

theorem Bounds.saturate_member (b : Bounds Int) (h : b.consistent) (x : Int) :
    b.member (b.saturate x) := by
  cases b with
  | mk lo hi =>
    cases lo <;> cases hi <;> simp [Bounds.saturate,Bounds.member,Bounds.consistent] at *; omega

theorem Bounds.saturate_le_add (b : Bounds Int) (x y : Int) (d : Nat)
    (h : x ≤ y + (d : Int)) :
    b.saturate x ≤ b.saturate y + (d : Int) := by
  cases b with
  | mk lo hi =>
    cases lo <;> cases hi <;> simp [Bounds.saturate] <;> omega

/-- The same exact interval describes every supported signed machine width. -/
def signedCarrierBounds (width : Nat) : Bounds Int :=
  let half : Int := (2 : Int) ^ (width - 1)
  { lower := some (-half), upper := some (half-1) }

theorem signedCarrierBounds_consistent (width : Nat) :
    (signedCarrierBounds width).consistent := by
  have h : 0 < (2 : Int) ^ (width - 1) := by positivity
  simp only [signedCarrierBounds, Bounds.consistent]
  omega

/-- Unsigned machine integers retain their mathematical Nat carrier.
    Only the output saturation and membership depend on the machine width. -/
def unsignedCarrierBounds (width : Nat) : Bounds Nat :=
  { upper := some (2^width - 1) }

/-- The integer noise kernel works in mathematical integers. Carrier
    instances specify only the exact embedding and deterministic release. -/
class IntegerCarrier (A : Type) where
  embed : A → Int
  release : Bounds A → Int → A

instance : IntegerCarrier Int where
  embed := id
  release := Bounds.saturate

instance : IntegerCarrier Nat where
  embed := Int.ofNat
  release b x := match b.upper with
    | none => x.toNat
    | some hi => min x.toNat hi

/-- Exact rational locations permit bounded sums to retain their exact
    dyadic values until the noise and release rounding have been applied. -/
structure RatDomain where
  bounds : Bounds Rat := {}
  deriving DecidableEq

@[reducible]
instance : Domain RatDomain where
  Carrier := Rat
  member d x := d.bounds.member x

def RatDomain.memberDecidable (d : RatDomain) (x : Rat) :
    Decidable (Domain.member d x) :=
  d.bounds.memberDecidable x

structure FloatDomain (A : Type) where
  bounds : Bounds A := {}
  nan : Bool := false
  deriving DecidableEq

def FloatDomain.member [LE A] (isNaN : A → Bool) (d : FloatDomain A) (x : A) : Prop :=
  if isNaN x then d.nan = true else d.bounds.member x

def FloatDomain.memberDecidable [LE A] [DecidableRel ((· ≤ ·) : A → A → Prop)]
    (isNaN : A → Bool) (d : FloatDomain A) (x : A) :
    Decidable (d.member isNaN x) := by
  unfold FloatDomain.member
  letI := d.bounds.memberDecidable x
  infer_instance

/-- Native floating carriers differ only in their encoding and release format. -/
class FloatCarrier (A : Type) where
  format : Numerics.ReleaseFormat
  encode : A → FloatLib.Floats.Formats.BinaryInterchange.Model format.val
  decode : FloatLib.Floats.Formats.BinaryInterchange.Model format.val → A
  isNaN : A → Bool

instance : FloatCarrier Float where
  format := Numerics.release64
  encode := Numerics.ofFloat
  decode := Numerics.toFloat
  isNaN := Float.isNaN

instance : FloatCarrier Float32 where
  format := Numerics.release32
  encode x := FloatLib.Floats.Formats.BinaryInterchange.Model.ofNatBits x.toBits.toNat
  decode x := Float32.ofBits x.toNatBits.toUInt32
  isNaN := Float32.isNaN

@[reducible]
instance [LE A] [FloatCarrier A] : Domain (FloatDomain A) where
  Carrier := A
  member := FloatDomain.member FloatCarrier.isNaN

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

def VectorDomain.memberDecidable [Domain D] (d : VectorDomain D)
    (dec : DecidablePred (Domain.member d.elementDomain)) (xs : List (Domain.Carrier D)) :
    Decidable (Domain.member d xs) := by
  change Decidable ((match d.size with | none => True | some n => xs.length = n) ∧
    ∀ x ∈ xs, Domain.member d.elementDomain x)
  letI : DecidablePred (Domain.member d.elementDomain) := dec
  letI : Decidable (match d.size with | none => True | some n => xs.length = n) := by
    cases d.size <;> infer_instance
  infer_instance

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

def FloatArrayDomain.memberDecidable (d : FloatArrayDomain) (xs : FloatArray) :
    Decidable (Domain.member d xs) := by
  -- Preserve constant-time validation of the unrestricted packed domain.
  if h : d = {} then
    exact isTrue (by
      subst d
      refine ⟨True.intro, fun _ => ?_⟩
      unfold Domain.member
      simp [FloatDomain.member, Bounds.member])
  else
    change Decidable ((match d.size with | none => True | some n => xs.size = n) ∧
      ∀ i : Fin xs.size, Domain.member d.elementDomain (xs[i.val]'i.isLt))
    letI : Decidable (match d.size with | none => True | some n => xs.size = n) := by
      cases d.size <;> infer_instance
    letI (i : Fin xs.size) : Decidable (Domain.member d.elementDomain (xs[i.val]'i.isLt)) :=
      d.elementDomain.memberDecidable Float.isNaN _
    infer_instance

/-- Finite maps contain unique keys. Entry order is not part of map
    adjacency; a release must not expose the input's iteration order. -/
structure MapDomain (K V : Type) where
  keyDomain : K
  valueDomain : V
  deriving DecidableEq

@[reducible]
instance [Domain K] [Domain V] :
    Domain (MapDomain K V) where
  Carrier := List (Domain.Carrier K × Domain.Carrier V)
  member d xs :=
    xs.Pairwise (fun a b => a.1 ≠ b.1) ∧
      ∀ p ∈ xs, Domain.member d.keyDomain p.1 ∧ Domain.member d.valueDomain p.2

def MapDomain.memberDecidable [Domain K] [Domain V] [DecidableEq (Domain.Carrier K)]
    (d : MapDomain K V) (key : DecidablePred (Domain.member d.keyDomain))
    (value : DecidablePred (Domain.member d.valueDomain))
    (xs : List (Domain.Carrier K × Domain.Carrier V)) :
    Decidable (Domain.member d xs) := by
  change Decidable (xs.Pairwise (fun a b => a.1 ≠ b.1) ∧
    ∀ p ∈ xs, Domain.member d.keyDomain p.1 ∧ Domain.member d.valueDomain p.2)
  letI := key
  letI := value
  infer_instance

inductive BoolDomain where
  | all
  deriving DecidableEq

@[reducible]
instance : Domain BoolDomain where
  Carrier := Bool
  member _ _ := True


/-- A bit vector has a public length and maximum number of set bits. -/
structure BitVectorDomain where
  size : Nat
  maxWeight : Nat
  deriving DecidableEq

def rrWeight (x : List Bool) : Nat :=
  (x.map fun b => if b then 1 else 0).sum

@[reducible]
instance : Domain BitVectorDomain where
  Carrier := List Bool
  member d x := x.length = d.size ∧ rrWeight x ≤ d.maxWeight

def BitVectorDomain.memberDecidable (d : BitVectorDomain) (x : List Bool) :
    Decidable (Domain.member d x) := by
  change Decidable (x.length = d.size ∧ rrWeight x ≤ d.maxWeight)
  infer_instance

end OpenDP
