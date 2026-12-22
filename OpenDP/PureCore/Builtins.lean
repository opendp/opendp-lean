module

public import OpenDP.PureCore.ZCDP
public import OpenDP.Measurements.Laplace
public import OpenDP.Protocols.PublicTurns

@[expose] public section

namespace OpenDP.PureCore

set_option warningAsError true

abbrev IntegerDomain := IntDomain Int
abbrev IntegerMetric := AbsoluteDistance Nat

def integerDomain : IntegerDomain := {}
def integerMetric : IntegerMetric := .unit

def integerInput (x : Int) : ValidInput integerDomain :=
  ⟨x, ⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩⟩

inductive LaplaceFailure where
  | declared
  deriving DecidableEq, Repr

/-- A declared failure is an ordinary observation. Applying the public
    encoder to the private sample does not create a second execution path. -/
inductive LaplaceRelease where
  | release
  | declaredFailure
  deriving DecidableEq, Repr

def laplace (scale : Nat) (positive : 0 < scale) (request : LaplaceRelease) :
    OnSpace integerDomain integerMetric Unit (Except LaplaceFailure Int) := by
  let m := makeDiscreteLaplace integerDomain integerMetric scale 1 positive (by decide)
  let encoded := m.postprocess fun x =>
    match request with
    | .release => Except.ok x
    | .declaredFailure => Except.error LaplaceFailure.declared
  let checked := reveal encoded (fun d => by
    refine Or.inl (Or.inl ?_)
    simp [encoded, m, Measurement.postprocess, Internal.MeasurementProgram.postprocess,
      makeDiscreteLaplace, Measurement.withDistance, Measurement.withInput,
      PrivacyGuarantee.symmetric, DirectionalGuarantee.pureDP,
      integralRadius_nat (d : Nat)]) (1 : Nat)
  exact ⟨checked, rfl, rfl⟩

def integerCovers (calibration d : Nat) : Bool := decide (d ≤ calibration)

/-- The full natural-number interval up to the calibration radius is
    covered. The report can re-evaluate smaller available distances. -/
def composeInteger (calibration : Nat) (a : Accountant)
    (catalogue : I → OnSpace integerDomain integerMetric Q A) :
    OnSpace integerDomain integerMetric (ConcurrentQuery I Q) (ConcurrentAnswer A) :=
  ⟨compose integerDomain integerMetric trivial calibration (integerCovers calibration)
    (by simp [integerCovers]) (by
      intro d x y covered close
      let radius : Nat := d
      have accepted : decide (radius ≤ calibration) = true := covered
      have hd : radius ≤ calibration := of_decide_eq_true accepted
      have h := (integralRadiusClose_nat radius (integerAbsoluteClose (A := Int) x y)).mp close
      apply (integralRadiusClose_nat calibration (integerAbsoluteClose (A := Int) x y)).mpr
      exact ⟨h.1.trans (by omega),h.2.trans (by omega)⟩)
    a catalogue, rfl, rfl⟩

/-- An open catalogue: the analyst can select a positive scale after any
    history. No table of mechanisms or enumeration of requests is needed. -/
abbrev LaplaceIndex := { scale : Nat // 0 < scale } × LaplaceRelease

def laplaceCatalogue (i : LaplaceIndex) := laplace i.1.val i.1.property i.2

def filterSpec (radius : Nat) (accountant : Accountant) :=
  composeInteger radius accountant laplaceCatalogue

def nestedSpec (radius : Nat) (outer inner : Accountant) :=
  composeInteger radius outer (fun _ : Unit => filterSpec radius inner)

/-- A report turn addresses either the root or an already admitted child
    handle, represented here by its logical index. No native descendant
    reports or native token-identity assumptions are needed. -/
def nestedReportAfter (radius : Nat) (outer inner : Accountant)
    (history : History (ConcurrentQuery Unit (ConcurrentQuery LaplaceIndex Unit))
      (ConcurrentAnswer (ConcurrentAnswer (Except LaplaceFailure Int))))
    (request : Option Nat × Nat) : Option (outer.Report ⊕ inner.Report) :=
  let (handle,d) := request
  do
    let (ledger,children) ← outer.replay radius (fun () => (filterSpec radius inner).val.map) history
    match handle with
    | none => (outer.reportAt (integerCovers radius) ledger d).map .inl
    | some index =>
      let (_,localHistory) ← children[index]?
      let (childLedger,_) ← inner.replay radius (fun i => (laplaceCatalogue i).val.map) localHistory
      (inner.reportAt (integerCovers radius) childLedger d).map .inr

end OpenDP.PureCore
