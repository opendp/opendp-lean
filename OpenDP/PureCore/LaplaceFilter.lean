module

public import OpenDP.PureCore.Builtins
public import OpenDP.PureCore.Runtime

@[expose] public section

namespace OpenDP.PureCore

open OpenDP.PureCore.Runtime

set_option warningAsError true

abbrev LaplaceHandle := MachineHandle Unit (Except LaplaceFailure Int)
abbrev FilterHandle (R : Type) := BudgetHandle LaplaceIndex LaplaceHandle Nat R
abbrev NestedHandle (R S : Type) := BudgetHandle Unit (FilterHandle S) Nat R

/-- The native side uses the same catalogue, map and accountant as the
    specification. A regular release is open followed by the first read. -/
def openFilter (fill : Fill) (x : ValidInput integerDomain) (radius : Nat)
    (accountant : Accountant) : BaseIO (FilterHandle accountant.Report) :=
  ownBudget accountant radius (integerCovers radius) (fun i => (laplaceCatalogue i).val.map)
    (fun i => ownMachine fill (laplaceCatalogue i).machine x)

/-- Admission charges the child's declared cap. A fresh, independently
    owned child is returned; the parent never accesses the child's ledger. -/
def openNested (fill : Fill) (x : ValidInput integerDomain) (radius : Nat)
    (outer inner : Accountant) : BaseIO (NestedHandle outer.Report inner.Report) :=
  ownBudget outer radius (integerCovers radius) (fun _ => (filterSpec radius inner).val.map)
    (fun () => monadLift (openFilter fill x radius inner))

end OpenDP.PureCore
