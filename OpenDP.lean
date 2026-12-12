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

namespace OpenDP.Dynamic

/-- Reified interchange types; no registry or Cartesian product of types. -/
inductive Code where
  | nat
  | bool
  | f64Array
  | pair (left right : Code)
  deriving DecidableEq

abbrev Code.denote : Code → Type
  | .nat => Nat
  | .bool => Bool
  | .f64Array => FloatArray
  | .pair a b => a.denote × b.denote

structure Value where
  code : Code
  data : code.denote

def Value.as (v : Value) (c : Code) : Option c.denote :=
  if h : v.code = c then some (h ▸ v.data) else none

def Value.pair (a b : Value) : Value :=
  ⟨.pair a.code b.code, (a.data, b.data)⟩

def Value.first : Value → Option Value
  | ⟨.pair a _, (x, _)⟩ => some ⟨a, x⟩
  | _ => none

def Value.second : Value → Option Value
  | ⟨.pair _ b, (_, y)⟩ => some ⟨b, y⟩
  | _ => none

/-- The mathematical core does not depend on runtime type codes. -/
structure Space where
  Carrier : Type
  Distance : Type
  member : Carrier → Bool
  close : Carrier → Carrier → Distance → Prop

structure Transformation (X Y : Space) where
  eval : X.Carrier → Y.Carrier
  map : X.Distance → Y.Distance
  valid : ∀ x, X.member x = true → Y.member (eval x) = true
  stable : ∀ x y d, X.member x = true → X.member y = true →
    X.close x y d → Y.close (eval x) (eval y) (map d)

@[noinline]
def chain (f : Transformation X Y) (g : Transformation Y Z) :
    Transformation X Z where
  eval x := g.eval (f.eval x)
  map d := g.map (f.map d)
  valid x hx := g.valid _ (f.valid x hx)
  stable x y d hx hy hd :=
    g.stable _ _ _ (f.valid x hx) (f.valid y hy) (f.stable x y d hx hy hd)

def identity (s : Space) : Transformation s s where
  eval x := x
  map d := d
  valid _ h := h
  stable _ _ _ _ _ h := h

/-- Illustrative spaces: length distance, directional natural bounds,
    and the discrete Boolean metric. The three distance types differ. -/
inductive Spec where
  | nat (upper : Option Nat)
  | f64Array
  | bool
  deriving DecidableEq

abbrev Spec.code : Spec → Code
  | .nat _ => .nat
  | .f64Array => .f64Array
  | .bool => .bool

abbrev Spec.distance : Spec → Code
  | .nat _ => .pair .nat .nat
  | .f64Array => .nat
  | .bool => .bool

def Spec.member : (s : Spec) → s.code.denote → Bool
  | .nat none, _ => true
  | .nat (some k), x => decide (x ≤ k)
  | .f64Array, _ => true
  | .bool, _ => true

def Spec.close : (s : Spec) → s.code.denote → s.code.denote →
    s.distance.denote → Prop
  | .nat _, x, y, (a,b) => x ≤ y+a ∧ y ≤ x+b
  | .f64Array, x, y, d => x.size ≤ y.size+d ∧ y.size ≤ x.size+d
  | .bool, x, y, d => d = true ∨ x = y

abbrev Spec.denote (s : Spec) : Space :=
  ⟨s.code.denote, s.distance.denote, s.member, s.close⟩

def count : Transformation Spec.f64Array.denote (Spec.nat none).denote where
  eval xs := xs.size
  map d := (d,d)
  valid _ _ := rfl
  stable _ _ _ _ _ h := h

def clamp (k : Nat) : Transformation (Spec.nat none).denote (Spec.nat (some k)).denote where
  eval x := min x k
  map d := d
  valid x _ := by
    change decide (min (x : Nat) k ≤ k) = true
    exact decide_eq_true (Nat.min_le_right _ _)
  stable x y d _ _ h :=
    ⟨(OpenDP.clamp k).stable x y d.1 h.1,
      (OpenDP.clamp k).stable y x d.2 h.2⟩

def nonzero (upper : Option Nat) :
    Transformation (Spec.nat upper).denote Spec.bool.denote where
  eval x := x != 0
  map d := d.1 != 0 || d.2 != 0
  valid _ _ := rfl
  stable x y d _ _ h := by
    change x ≤ y+d.1 ∧ y ≤ x+d.2 at h
    change (d.1 != 0 || d.2 != 0) = true ∨ (x != 0) = (y != 0)
    by_cases h₁ : d.1 = 0
    · by_cases h₂ : d.2 = 0
      · right
        have hxy : (x : Nat) ≤ y := by simpa [h₁] using h.1
        have hyx : (y : Nat) ≤ x := by simpa [h₂] using h.2
        have he : x = y := Nat.le_antisymm hxy hyx
        rw [he]
      · left
        simp [h₂]
    · left
      simp [h₁]

structure Packed where
  input : Spec
  output : Spec
  value : Transformation input.denote output.denote

def Packed.chain (p q : Packed) : Option Packed :=
  if h : p.output = q.input then
    some ⟨p.input, q.output, OpenDP.Dynamic.chain (h ▸ p.value) q.value⟩
  else none

def Packed.invoke (p : Packed) (v : Value) : Option Value := do
  let x ← v.as p.input.code
  if p.input.member x then
    return ⟨p.output.code, p.value.eval x⟩
  else none

def Packed.map (p : Packed) (d : Value) : Option Value := do
  let d ← d.as p.input.distance
  return ⟨p.output.distance, p.value.map d⟩

theorem invoke_member (p : Packed) (v : Value) (x : p.input.code.denote)
    (hx : v.as p.input.code = some x) (hm : p.input.member x = true) :
    p.invoke v = some ⟨p.output.code, p.value.eval x⟩ ∧
      p.output.member (p.value.eval x) = true := by
  constructor
  · simp [Packed.invoke, hx, hm]
  · exact p.value.valid x hm

/-- Finite uniform randomness is intentionally restricted to four seeds.
    This isolates the composition experiment from the general sampler work.
    A measure is a relation between executable finite laws and a budget. -/
abbrev Law (A : Type) := Fin 4 → A

structure Measure (A : Type) where
  Budget : Type
  close : Law A → Law A → Budget → Prop

structure Measurement (X : Space) (A : Type) (M : Measure A) where
  eval : X.Carrier → Law A
  map : X.Distance → M.Budget
  private' : ∀ x y d, X.member x = true → X.member y = true →
    X.close x y d → M.close (eval x) (eval y) (map d)

@[noinline]
def thenMeasurement (f : Transformation X Y) (g : Measurement Y A M) :
    Measurement X A M where
  eval x := g.eval (f.eval x)
  map d := g.map (f.map d)
  private' x y d hx hy hd :=
    g.private' _ _ _ (f.valid x hx) (f.valid y hy) (f.stable x y d hx hy hd)

/-- Count each event under a uniform four-element source. -/
def mass (p : Law A) (event : A → Bool) : Nat :=
  ([p 0, p 1, p 2, p 3].filter event).length

/-- Multiplicative pure-DP budget: m means exp(epsilon) ≤ m.
    Here privacy is required for every Boolean event, not only point masses. -/
abbrev ratioMeasure (A : Type) : Measure A :=
  ⟨Nat, fun p q m => ∀ event, mass p event ≤ m * mass q event⟩

def rrEval (x : Bool) (r : Fin 4) : Bool := if r.val == 0 then !x else x

theorem rr_bound (x y d : Bool) (h : d = true ∨ x = y) (event : Bool → Bool) :
    mass (rrEval x) event ≤ (if d then 3 else 1) * mass (rrEval y) event := by
  cases x <;> cases y <;> cases d <;>
    simp_all [mass, rrEval] <;>
    cases h₀ : event false <;> cases h₁ : event true <;>
    simp_all

def randomizedResponse : Measurement Spec.bool.denote Bool (ratioMeasure Bool) where
  eval := rrEval
  map d := if d then 3 else 1
  private' x y d _ _ h := rr_bound x y d h

/-- Measure descriptors are separate from carrier and metric descriptors.
    This experiment has one measure family but permits any output Code. -/
inductive MeasureCode where
  | ratio
  deriving DecidableEq

abbrev MeasureCode.budget : MeasureCode → Code
  | .ratio => .nat

abbrev MeasureCode.denote (m : MeasureCode) (a : Code) : Measure a.denote :=
  match m with
  | .ratio => ratioMeasure a.denote

structure PackedMeasurement where
  input : Spec
  output : Code
  measure : MeasureCode
  value : Measurement input.denote output.denote (measure.denote output)

def Packed.thenMeasurement (p : Packed) (q : PackedMeasurement) :
    Option PackedMeasurement :=
  if h : p.output = q.input then
    some ⟨p.input, q.output, q.measure, OpenDP.Dynamic.thenMeasurement (h ▸ p.value) q.value⟩
  else none

def PackedMeasurement.invoke (p : PackedMeasurement) (v : Value) (seed : Fin 4) :
    Option Value := do
  let x ← v.as p.input.code
  if p.input.member x then
    return ⟨p.output, p.value.eval x seed⟩
  else none

def PackedMeasurement.map (p : PackedMeasurement) (d : Value) : Option Value := do
  let d ← d.as p.input.distance
  return ⟨p.measure.budget, p.value.map d⟩

@[export odp_lean_dyn_count]
def ffiCount : Unit → Packed := fun _ => ⟨.f64Array, .nat none, count⟩

@[export odp_lean_dyn_clamp]
def ffiClamp (k : UInt64) : Packed :=
  ⟨.nat none, .nat (some k.toNat), clamp k.toNat⟩

@[export odp_lean_dyn_identity_array]
def ffiIdentityArray : Unit → Packed := fun _ => ⟨.f64Array, .f64Array, identity Spec.f64Array.denote⟩

/-- A runtime-selected identity uses one generic constructor. -/
@[export odp_lean_dyn_identity_output]
def ffiIdentityOutput (p : Packed) : Packed :=
  ⟨p.output, p.output, identity p.output.denote⟩

/-- Runtime constructor dispatch matches only the input family required. -/
@[export odp_lean_dyn_nonzero]
def ffiNonzero (p : Packed) : Option Packed :=
  match p.output with
  | .nat k => some ⟨.nat k, .bool, nonzero k⟩
  | _ => none

@[export odp_lean_dyn_chain]
def ffiChain (p q : Packed) : Option Packed := p.chain q

@[export odp_lean_dyn_invoke]
def ffiInvoke (p : Packed) (v : Value) : Option Value := p.invoke v

@[export odp_lean_dyn_map]
def ffiMap (p : Packed) (d : Value) : Option Value := p.map d

@[export odp_lean_rr]
def ffiRR : Unit → PackedMeasurement := fun _ =>
  ⟨.bool, .bool, .ratio, randomizedResponse⟩

@[export odp_lean_then_measurement]
def ffiThenMeasurement (p : Packed) (q : PackedMeasurement) : Option PackedMeasurement :=
  p.thenMeasurement q

/-- Test-only entry point: caller-chosen seeds are NOT a private API.
    Production must obtain a hidden, independent uniform seed internally. -/
@[export odp_lean_measure_seeded]
def ffiMeasureSeeded (p : PackedMeasurement) (v : Value) (seed : UInt8) : Option Value :=
  if h : seed.toNat < 4 then p.invoke v ⟨seed.toNat,h⟩ else none

@[export odp_lean_measure_map]
def ffiMeasureMap (p : PackedMeasurement) (d : Value) : Option Value := p.map d

@[export odp_lean_value_nat]
def ffiNat (n : UInt64) : Value := ⟨.nat, n.toNat⟩

@[export odp_lean_value_bool]
def ffiBool (n : UInt8) : Value := ⟨.bool, n != 0⟩

@[export odp_lean_value_pair]
def ffiPair (a b : Value) : Value := a.pair b

@[export odp_lean_value_first]
def ffiFirst (v : Value) : Option Value := v.first

@[export odp_lean_value_second]
def ffiSecond (v : Value) : Option Value := v.second

@[export odp_lean_value_array]
def ffiArray (xs : FloatArray) : Value := ⟨.f64Array, xs⟩

@[export odp_lean_value_as_nat]
def ffiAsNat (v : Value) : Option UInt64 := do
  let n ← v.as .nat
  OpenDP.checkedUInt64 n

@[export odp_lean_value_as_bool]
def ffiAsBool (v : Value) : Option UInt64 := do
  let b ← v.as .bool
  return if b then 1 else 0

@[export odp_lean_value_as_array]
def ffiAsArray (v : Value) : Option FloatArray := v.as .f64Array

#print axioms Packed.chain
#print axioms invoke_member
#print axioms clamp
#print axioms nonzero
#print axioms rr_bound
#print axioms Packed.thenMeasurement
end OpenDP.Dynamic
