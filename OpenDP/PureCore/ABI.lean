module

public import OpenDP.PureCore.LaplaceFilter

@[expose] public section

namespace OpenDP.PureCore.ABI

open OpenDP.PureCore.Runtime

set_option warningAsError true

/-- Reports are rendered when a handle is opened, so one handle type
    serves every accountant. -/
inductive Handle where
  | filter (handle : FilterHandle String)
  | nested (handle : NestedHandle String String)

def renderFilter (h : FilterHandle R) (f : R → String) : FilterHandle String :=
  { h with report := fun t => (·.map f) <$> h.report t }

def renderNested (h : NestedHandle R S) (f : R → String) (g : S → String) :
    NestedHandle String String where
  submit i := (·.map (renderFilter · g)) <$> h.submit i
  report t := (·.map f) <$> h.report t

/-- An accountant with the text form of its reports. -/
abbrev Spec := (a : Accountant) × (a.Report → String)

def parseRat (s : String) : Option Rat :=
  match s.splitOn "/" with
  | [n] => n.toInt?.map (↑)
  | [n, d] => do
    let n ← n.toInt?
    let d ← d.toNat?
    if d = 0 then none else some ((n : Rat) / d)
  | _ => none

/-- `dp:ε` opens a pure-DP filter; `zcdp:ρ:δ` an approximate-zCDP filter.
    Invalid parameters are refused before anything is allocated. -/
def parseSpec (s : String) : Option Spec :=
  match s.splitOn ":" with
  | ["dp", e] =>
    match parseRat e with
    | some e => if h : 0 ≤ e then some ⟨(dpFilter e h).toAccountant, fun r : Rat => toString r⟩ else none
    | none => none
  | ["zcdp", r, d] =>
    match parseRat r, parseRat d with
    | some r, some d =>
      if h : 0 ≤ r ∧ 0 ≤ d ∧ d < 1 then
        some ⟨(zcdpFilter (r,d) h).toAccountant, fun b : Rat × Rat => s!"{b.1},{b.2}"⟩
      else none
    | _, _ => none
  | _ => none

inductive Reply where
  | handle (value : Handle)
  | value (text : String)
  | denied
  | chargedFailure
  | infrastructureFailure
  | busy

/-- An empty inner specification opens a single filter; otherwise the
    parent admits child filters with the inner specification. -/
@[export odp_pure_lean_open]
def openFilter (input radius : UInt64) (outer inner : String) : BaseIO (Option Handle) := do
  let x := integerInput input.toInt64.toInt
  let d := radius.toNat
  let some ⟨a, f⟩ := parseSpec outer | return none
  if inner.isEmpty then
    return some (.filter (renderFilter (← PureCore.openFilter systemFill x d a) f))
  let some ⟨b, g⟩ := parseSpec inner | return none
  return some (.nested (renderNested (← PureCore.openNested systemFill x d a b) f g))

/-- The nested handle's only request is spawn. A filter's request names a
    positive Laplace scale and a built-in output encoder. -/
@[export odp_pure_lean_submit]
def submit (h : Handle) (scale : UInt64) (declaredFailure : UInt8) : BaseIO Reply :=
  (do
    match h with
    | .nested parent =>
      if scale != 0 || declaredFailure != 0 then return .denied
      match ← parent.submit () with
      | .released child => return .handle (.filter child)
      | .denied => return .denied
      | .busy => return .busy
      | _ => return .infrastructureFailure
    | .filter filter =>
      if positive : 0 < scale.toNat then
        if declaredFailure > 1 then return .denied
        let request := if declaredFailure == 0 then .release else LaplaceRelease.declaredFailure
        match ← filter.submit (⟨scale.toNat,positive⟩,request) with
        | .released leaf =>
          match ← leaf.submit () with
          | .released (.ok x) => return .value (toString x)
          | .released (.error _) => return .chargedFailure
          | _ => return .infrastructureFailure
        | .denied => return .denied
        | .busy => return .busy
        | _ => return .infrastructureFailure
      else return .denied : IO Reply).toBaseIO.map fun
    | .ok r => r
    | .error _ => .infrastructureFailure

@[export odp_pure_lean_report]
def report (h : Handle) (d : UInt64) : BaseIO Reply := do
  let report := match h with
    | .filter handle => handle.report
    | .nested handle => handle.report
  return (← report d.toNat).elim .denied .value

@[export odp_pure_lean_tag]
def tag (result : Reply) : UInt8 :=
  match result with
  | .handle _ | .value _ => 0
  | .denied => 1
  | .chargedFailure => 2
  | .infrastructureFailure => 3
  | .busy => 4

@[export odp_pure_lean_child]
def child (result : Reply) : Option Handle :=
  match result with
  | .handle value => some value
  | _ => none

/-- Borrowing is handled by the C shim after retaining the returned option
    for the duration of the copy. -/
@[export odp_pure_lean_text]
def text (result : Reply) : Option String :=
  match result with
  | .value value => some value
  | _ => none

end OpenDP.PureCore.ABI
