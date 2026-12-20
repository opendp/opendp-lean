module

public import OpenDP.Measurements.GroupedLinearFit
public import OpenDP.Measurements.MixedCovariance

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- Ordered statistics for pooled fixed effects, covariance components and
    optional person panels. Key slots are part of the checked public layout. -/
structure MixedFitLayout where
  fixed : LinearFitLayout
  blocks : List (Nat × List LinearTerm)
  lag : Bool
  factor : Option FitFactor
  panel : Nat := 0
  keySlots : Option (List (List Nat)) := none

def MixedFitLayout.base (l : MixedFitLayout) : FitPlanLayout :=
  ⟨.linear l.fixed,none,l.factor.map (fun f => ⟨[f]⟩)⟩

def MixedFitLayout.endpoints (l : MixedFitLayout) : List LinearTerm :=
  (if l.fixed.design.intercept then [[]] else []) ++ l.fixed.design.terms ++ l.fixed.design.responses.map (fun y => [y])

def MixedFitLayout.residualIndex (l : MixedFitLayout) : Nat :=
  (l.blocks.map fun (_,terms) => (mixedTriangle terms.length).size).sum

def MixedFitLayout.count (l : MixedFitLayout) : Nat := l.residualIndex + 1 + l.lag.toNat

def MixedFitLayout.covarianceRows (l : MixedFitLayout) : Nat :=
  l.count * l.endpoints.length^2 + l.count^2

inductive MixedComponentAxis where
  | random (key : Nat) (left right : LinearTerm)
  | residual
  | lag
  deriving DecidableEq

def MixedFitLayout.axes (l : MixedFitLayout) : List MixedComponentAxis :=
  (l.blocks.flatMap fun (g,terms) => (mixedTriangle terms.length).toList.map fun (i,j) =>
    .random g (normalizeLinearTerm terms[i]!) (normalizeLinearTerm terms[j]!)) ++
    [.residual] ++ if l.lag then [.lag] else []

def MixedFitLayout.select? (source target : MixedFitLayout) : Option (List Nat) := do
  let w := source.endpoints
  let a := source.axes
  let n := w.length
  let q := a.length
  if source.keySlots != target.keySlots || target.factor.any (fun f => source.factor != some f) ||
      source.fixed.design.responses != target.fixed.design.responses then none else
  let ws ← target.endpoints.mapM (fun t => w.findIdx? (· == t))
  let cs ← target.axes.mapM fun axis => a.findIdx? fun x => x == axis || match axis with
    | .random k l r => x == .random k r l
    | _ => false
  return (cs.flatMap fun k => ws.flatMap fun i => ws.map (fun j => k*n*n+i*n+j)) ++
    (cs.flatMap fun i => cs.map fun j => q*n*n+i*q+j)

/-- Validate the fixed design and the random-effect roles against the
    pre-expansion grouped domain. A time lane is never an equality key. -/
def MixedFitLayout.validFor (l : MixedFitLayout) (d : MomentGroupedDomain (List Nat)) : Bool :=
  let s := l.fixed.design
  let unit := d.vector.elementDomain
  let row := unit.vector.elementDomain
  let validBlock (b : Nat × List LinearTerm) : Bool :=
    !b.2.isEmpty && (b.2.map normalizeLinearTerm).eraseDups.length == b.2.length &&
      b.2.flatten.all (fun ref => !s.responses.contains ref && (ref.index? row.row).isSome &&
        l.factor.all (fun f => ref.1 != f.column)) &&
      (b.1 == 0 || (match l.keySlots with
        | some ks => b.1 ≤ ks.length
        | none => row.time.all (fun | .key i _ => b.1 - 1 != i)))
  let axes := l.blocks.flatMap fun (g,terms) => terms.map (fun t => (g,normalizeLinearTerm t))
  l.fixed.valid && s.responses.length == 1 && s.weight.isNone &&
    axes.eraseDups.length == axes.length && l.blocks.all validBlock &&
    (!l.lag || row.time.isSome) && unit.vector.size.isNone && d.vector.size.isNone

def MixedFitLayout.requests? (l : MixedFitLayout) : Option (Array MomentCovarianceRequest) := do
  let coordinate := l.fixed.fields.bindCoordinates
  let indices (term : LinearTerm) := term.mapM coordinate
  let groups ← l.blocks.mapM fun (g,terms) => do
    let a ← terms.mapM indices
    return mixedRandomComponents (.equality (if g == 0 then .privacyUnit else .key (g-1))) a.toArray
  let residual : MomentPairComponent := ⟨.equality .singleton,[(1,[],[])]⟩
  let adjacent : MomentPairComponent := ⟨.lagOne,[(1,[],[])]⟩
  let cs := groups.toArray.flatten.toList ++ [residual] ++ (if l.lag then [adjacent] else [])
  return momentPairRegressionRequests (← l.endpoints.mapM indices) cs

def MixedFitLayout.panelLayout? (l : MixedFitLayout) (rowCap mask : Nat) : Option GroupedLinearLayout := do
  let panel : GroupedLinearLayout := ⟨l.base,[0],[],rowCap,1,false,mask⟩
  if mask == 0 || !panel.valid then none else some panel

def mixedEqualityRequests (logical : Array MomentCovarianceRequest) : Array MomentPairRequest :=
  logical.map fun | .equality r => r | .lag _ => []

def mixedPairIndex? (logical : Array MomentPairRequest) (request : MomentPairRequest) : Option Nat := do
  let terms := momentCollectMonomials (request.terms 1)
  let i ← logical.findIdx? (fun r => (momentCollectMonomials (r.terms 1)).Perm terms)
  let _ ← certifyMomentPairView? logical request [(i,1)]
  return i

/-- Keep the covariance requests and their axis order intact. Record the
    panel's checked reads while appending only requests not already covered. -/
def MixedFitLayout.compileWorkload? (l : MixedFitLayout) (rowCap : Nat) :
    Option (Array MomentCovarianceRequest × Option (GroupedLinearLayout × Array Nat)) := do
  let covariance ← l.requests?
  if l.panel == 0 then return (covariance,none)
  let panel ← l.panelLayout? rowCap l.panel
  let mut equality := mixedEqualityRequests covariance
  let mut workload := covariance
  let mut indices := #[]
  for request in ← panel.requests? do
    if let some i := mixedPairIndex? equality request then
      indices := indices.push i
    else
      indices := indices.push workload.size
      equality := equality.push request
      workload := workload.push (.equality request)
  return (workload,some (panel,indices))

def MixedFitLayout.workload? (l : MixedFitLayout) (rowCap : Nat) : Option (Array MomentCovarianceRequest) :=
  (l.compileWorkload? rowCap).map Prod.fst

/-- The planned mask reads its recorded slots. An alternative mask can only
    select certified aliases of statistics in the actual source workload. -/
def MixedFitLayout.panelSelection? (l : MixedFitLayout) (rowCap mask : Nat) :
    Option (GroupedLinearLayout × Array Nat) := do
  let (workload,planned) ← l.compileWorkload? rowCap
  if mask == l.panel then return ← planned
  let panel ← l.panelLayout? rowCap mask
  let logical := mixedEqualityRequests workload
  return (panel, ← (← panel.requests?).mapM (mixedPairIndex? logical))

/-- Read the target through the visible covariance layout, without opening
    omitted root slots. An absent layout denotes the root. -/
def MixedFitLayout.covarianceSelection? (root : MixedFitLayout) (rows : Array (List (Nat × Rat)))
    (visible target : Option MixedFitLayout) : Option (Array (List (Nat × Rat))) := do
  if rows.size < root.covarianceRows then none else
  if visible.isNone && target.isNone then return rows.extract 0 root.covarianceRows
  let source := visible.getD root
  let indices ← source.select? (target.getD root)
  let rootIndices ← if let some v := visible then do
    let visibleToRoot := (← root.select? v).toArray
    indices.toArray.mapM (visibleToRoot[·]?)
  else some indices.toArray
  rootIndices.mapM fun i => do
    if i < root.covarianceRows then rows[i]? else none

end OpenDP
