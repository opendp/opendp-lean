import OpenDP.PureRuntime

open OpenDP OpenDP.PureCore

/-! One family of output types indexed by depth, for a binding with a
single output type.
`Output n = Int ⊕ Deep n`, where `Deep 0` is empty and `Deep (n+1)` is a
queryable whose queries are measurements with output `Output n`. -/

/-- No release. Its universes match the queryable levels. -/
instance : Observable.{1, 1, 1} PEmpty.{2} where
  Query := PEmpty.{2}
  Answer := PUnit
  State := PUnit.{2}
  start e := e.elim
  default := ⟨⟩
  step _ q := q.elim
  normalized _ q := q.elim

/-- A level: its type, its observation, a default answer. -/
structure Level where
  T : Type 1
  obs : Observable.{1, 1, 1} T
  answer : Inhabited (obs.Answer)

attribute [instance] Level.obs Level.answer

variable (D K : Type) [Domain D] [Metric K] [MetricSpace D K]

def deep : Nat → Level
  | 0 => ⟨PEmpty.{2}, inferInstance, ⟨⟨⟩⟩⟩
  | n + 1 =>
    ⟨Queryable (Measurement D K (Int ⊕ (deep n).T)) (Int ⊕ (deep n).T), inferInstance, inferInstance⟩

abbrev Deep (n : Nat) : Type 1 := (deep D K n).T
abbrev Output (n : Nat) : Type 1 := Int ⊕ Deep D K n

instance (n : Nat) : Observable.{1, 1, 1} (Deep D K n) := (deep D K n).obs
instance (n : Nat) : Inhabited (Observable.Answer (Deep D K n)) := (deep D K n).answer

#check (Measurement D K (Output D K 5) : Type 1)

example (n : Nat) : Deep D K (n + 1) = Queryable (Measurement D K (Output D K n)) (Output D K n) := rfl

/-! Builders are parametric in the level. -/

variable [DecidableEq D] [DecidableEq K]

/-- A data release at any level. -/
def dataAt (n : Nat) (m : Measurement D K Int) : Measurement D K (Output D K n) := m.inl

/-- A compositor at level `n+1`: its children have output `Output n`. -/
def compositorAt (n : Nat) (domain : D) (metric : K) (h : MetricSpace.compatible domain metric)
    (a : Accountant) (d_in : Metric.Distance K) : Measurement D K (Output D K (n + 1)) :=
  (makeAdaptiveComposition (TO := Output D K n) domain metric h a d_in).inr

/-- The same privacy statement at every level. -/
example (n : Nat) (m : Measurement D K (Output D K n)) (E : Env) x y d g
    (h : MetricSpace.close m.inputDomain m.inputMetric x.val y.val d) (hg : m.map d = some g) :
    RosterLeafPrivacy (m.world E) x y g := m.private' E x y d g h hg

/-! Runtime: one `Live` instance at every level. -/

set_option warn.classDefReducibility false in
open Runtime in
def liveDeep : (n : Nat) → Live (Deep D K n)
  | 0 => ⟨PUnit, fun _ => pure ⟨⟩⟩
  | n + 1 =>
    letI := liveDeep n
    inferInstanceAs (Live (Queryable (Measurement D K (Output D K n)) (Output D K n)))

open Runtime in
instance (n : Nat) : Live (Deep D K n) := liveDeep D K n

/-! A level-2 session with the existing integer builders. -/

abbrev M (n : Nat) := Measurement IntegerDomain IntegerMetric (Output IntegerDomain IntegerMetric n)

def noise : Measurement IntegerDomain IntegerMetric Int := laplace 1 1 (by decide) (by decide)

def top : M 2 :=
  compositorAt _ _ 1 integerDomain integerMetric trivial (dpFixed [2, 2] (by simp)).toAccountant (1 : Nat)
def mid : M 1 :=
  compositorAt _ _ 0 integerDomain integerMetric trivial (dpFixed [1, 1] (by simp)).toAccountant (1 : Nat)

open Runtime in
def session : IO Int := do
  let r ← invoke top (integerInput 3)
  let q ← r.right
  let some r ← q.eval mid | throw (IO.userError "mid refused")
  let q ← r.right
  let some r ← q.eval (dataAt _ _ 0 noise) | throw (IO.userError "leaf refused")
  let a : Int ← r.left
  return a

/-! A level-free measurement for a binding: a builder that can produce the
measurement at any level from its minimum. Submitting it to a handle of
level `n+1` instantiates it at `n`. -/

structure AnyM : Type 1 where
  min : Nat
  build : (n : Nat) → min ≤ n → M n

def AnyM.data (m : Measurement IntegerDomain IntegerMetric Int) : AnyM := ⟨0, fun n _ => dataAt _ _ n m⟩

def AnyM.compositor (ε : Nat) : AnyM :=
  ⟨1, fun n h => match n, h with
    | k + 1, _ => compositorAt _ _ k integerDomain integerMetric trivial
        (dpFixed [ε, ε] (by simp)).toAccountant (1 : Nat)⟩

def AnyM.atLevel (m : AnyM) (n : Nat) : Option (M n) :=
  if h : m.min ≤ n then some (m.build n h) else none

open Runtime in
def anySession : IO Int := do
  let some t := (AnyM.compositor 2).atLevel 3 | throw (IO.userError "level")
  let r ← if h : integerDomain = t.inputDomain then invoke t (castValid h (integerInput 3))
    else throw (IO.userError "domain")
  let q ← r.right
  let some c := (AnyM.compositor 1).atLevel 2 | throw (IO.userError "level")
  let some r ← q.eval c | throw (IO.userError "mid refused")
  let q ← r.right
  let some c := (AnyM.data noise).atLevel 1 | throw (IO.userError "level")
  let some r ← q.eval c | throw (IO.userError "leaf refused")
  r.left

#eval do
  let _ ← session
  let _ ← anySession
  IO.println "PURE_DEPTH_OK"
