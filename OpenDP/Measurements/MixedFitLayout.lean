module

public import OpenDP.Measurements.GroupedLinearFit
public import OpenDP.Measurements.MixedCovariance
public import OpenDP.Transformations.MomentDecoder

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- Ordered statistics for pooled fixed effects, covariance components and
    optional person panels. Key slots are part of the checked public layout. -/
structure MixedFitLayout where
  fixed : LinearFitLayout
  blocks : List (Nat × List LinearTerm)
  lag : Bool
  factor : Option FitFactorSet
  panel : Nat := 0
  keySlots : List (List Nat) := []

def MixedFitLayout.base (l : MixedFitLayout) : FitPlanLayout :=
  ⟨.linear l.fixed,none,l.factor⟩

def MixedFitLayout.endpoints (l : MixedFitLayout) : List LinearTerm :=
  (if l.fixed.design.intercept then [[]] else []) ++ l.fixed.design.terms ++ l.fixed.design.responses.map (fun y => [y])

def mixedResidualCoefficients? (l : LinearFitLayout) (fit : LinearFitState) : Option (Array Rat) := do
  let b ← (← fit.coefficients[0]?).mapM decodeFloat
  let a ← decodeFloat (← fit.intercept[0]?)
  return (if l.design.intercept then #[-a] else #[]) ++ b.map Neg.neg ++ #[1]

def MixedFitLayout.residualIndex (l : MixedFitLayout) : Nat :=
  (l.blocks.map fun (_,terms) => (mixedTriangle terms.length).size).sum

inductive MixedComponentAxis where
  | random (key : Nat) (left right : LinearTerm)
  | residual
  | lag
  deriving DecidableEq, BEq, Hashable

def MixedFitLayout.axes (l : MixedFitLayout) : List MixedComponentAxis :=
  (l.blocks.flatMap fun (g,terms) => (mixedTriangle terms.length).toList.map fun (i,j) =>
    .random g (normalizeLinearTerm terms[i]!) (normalizeLinearTerm terms[j]!)) ++
    [.residual] ++ if l.lag then [.lag] else []

def MixedComponentAxis.canonical : MixedComponentAxis → MixedComponentAxis
  | .random g l r =>
    let key (t : LinearTerm) := t.flatMap fun (i,j) => [i,j]
    if (compare (key l) (key r)).isLE then .random g l r else .random g r l
  | axis => axis

/-- The mixed covariance prefix: symmetric T followed by ordered D. Keep
    the physical decoder outside this logical index. -/
structure MixedSlotIndex where
  endpoints : Array LinearTerm
  axes : Array MixedComponentAxis

def MixedFitLayout.slotIndex (l : MixedFitLayout) : MixedSlotIndex :=
  ⟨l.endpoints.toArray,l.axes.toArray.map MixedComponentAxis.canonical⟩

def MixedSlotIndex.tStride (s : MixedSlotIndex) : Nat :=
  let n := s.endpoints.size
  n*(n+1)/2

def MixedSlotIndex.dStart (s : MixedSlotIndex) : Nat := s.axes.size * s.tStride

def MixedSlotIndex.width (s : MixedSlotIndex) : Nat := s.dStart + s.axes.size^2

def MixedFitLayout.covarianceRows (l : MixedFitLayout) : Nat := l.slotIndex.width

def MixedSlotIndex.tPairs (s : MixedSlotIndex) : Array (Nat × Nat) :=
  mixedTriangle s.endpoints.size

def MixedSlotIndex.tSlot (s : MixedSlotIndex) (a i j : Nat) : Nat :=
  let n := s.endpoints.size
  let lo := min i j
  a*s.tStride + (lo*n - lo*(lo+1)/2 + max i j)

def MixedSlotIndex.dSlot (s : MixedSlotIndex) (i j : Nat) : Nat :=
  s.dStart + i*s.axes.size+j

def MixedSlotIndex.positions [BEq α] [Hashable α] (xs : Array α) : Std.HashMap α Nat :=
  xs.toList.zipIdx.foldl (fun m (x,i) => if m.contains x then m else m.insert x i) {}

def MixedSlotIndex.find? [BEq α] [Hashable α] (xs : Array α)
    (positions : Std.HashMap α Nat) (x : α) : Option Nat := do
  let i ← positions[x]?
  if xs[i]? == some x then some i else none

def MixedFitLayout.select? (source target : MixedFitLayout) : Option (List Nat) := do
  let s := source.slotIndex
  let t := target.slotIndex
  if source.keySlots != target.keySlots || target.factor.any (fun f => source.factor != some f) ||
      source.fixed.design.responses != target.fixed.design.responses then none else
  if target.factor.isNone && source.factor.any (fun fs =>
    let refs := target.endpoints.flatten ++ target.fixed.design.weight.toList ++
      target.blocks.flatMap (fun (_,terms) => terms.flatten)
    refs.any (fun ref => fs.factors.any (fun f => ref.1 == f.column))) then none else
  let endpoints := MixedSlotIndex.positions s.endpoints
  let axes := MixedSlotIndex.positions s.axes
  let ws ← t.endpoints.mapM (MixedSlotIndex.find? s.endpoints endpoints)
  let cs ← t.axes.mapM (MixedSlotIndex.find? s.axes axes)
  let pairs := t.tPairs
  return ((cs.flatMap fun k => pairs.map fun p => s.tSlot k ws[p.1]! ws[p.2]!) ++
    (cs.flatMap fun i => cs.map (s.dSlot i))).toList

/-- Validate the fixed design and the random-effect roles against the
    pre-expansion grouped domain. A time lane is never an equality key. -/
def MixedFitLayout.validFor (l : MixedFitLayout) (d : MomentGroupedDomain (List Nat)) : Bool :=
  let s := l.fixed.design
  let unit := d.vector.elementDomain
  let row := unit.vector.elementDomain
  let validBlock (b : Nat × List LinearTerm) : Bool :=
    !b.2.isEmpty && (b.2.map normalizeLinearTerm).eraseDups.length == b.2.length &&
      b.2.flatten.all (fun ref => !s.responses.contains ref && (ref.index? row.row).isSome &&
        l.factor.all (fun fs => fs.factors.all (fun f => ref.1 != f.column))) &&
      b.1 ≤ l.keySlots.length
  let axes := l.blocks.flatMap fun (g,terms) => terms.map (fun t => (g,normalizeLinearTerm t))
  l.fixed.valid && s.eligible .covariance &&
    axes.eraseDups.length == axes.length && l.blocks.all validBlock &&
    (!l.lag || row.time.isSome) && unit.vector.size.isNone && d.vector.size.isNone

def MixedFitLayout.requests? (l : MixedFitLayout) :
    Option (Array MomentCovarianceRequest) := do
  let coordinate := l.fixed.fields.bindCoordinates
  let indices (term : LinearTerm) := term.mapM coordinate
  let groups ← l.blocks.mapM fun (g,terms) => do
    let a ← terms.mapM indices
    return mixedRandomComponents (.equality (if g == 0 then .privacyUnit else .key (g-1))) a.toArray
  let residual : MomentPairComponent := ⟨.equality .singleton,[(1,[],[])]⟩
  let adjacent : MomentPairComponent := ⟨.lagOne,[(1,[],[])]⟩
  let cs := groups.toArray.flatten.toList ++ [residual] ++ (if l.lag then [adjacent] else [])
  let index := l.slotIndex
  let design ← index.endpoints.mapM indices
  let cs := cs.toArray
  if cs.size != index.axes.size then none else
  let pairs := index.tPairs
  return (cs.flatMap fun a => pairs.map fun (i,j) => momentPairSymmetricT a design[i]! design[j]!) ++
    (cs.flatMap fun a => cs.map (momentPairD a))

def MixedFitLayout.panelLayout? (l : MixedFitLayout) (rowCap mask : Nat) : Option GroupedLinearLayout := do
  let panel : GroupedLinearLayout := ⟨l.base,[0],[],rowCap,1,mask,none⟩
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
  if covariance.size != l.covarianceRows then none else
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
def BoundMomentRelease.selectCovariance? (source : BoundMomentRelease MixedFitLayout .physical)
    (visible target : Option MixedFitLayout) : Option (BoundMomentRelease MixedFitLayout .physical) := do
  let root := source.schema
  let limit := root.covarianceRows
  if source.backing.rows.size < limit then none else
  if visible.isNone && target.isNone then
    return { source with backing := { source.backing with rows := source.backing.rows.extract 0 limit } }
  let targetLayout := target.getD root
  let selection ← MomentReleaseSelection.bindView? root visible targetLayout MixedFitLayout.select?
  source.select? targetLayout selection (some limit)

def MixedFitLayout.covarianceSelection? (root : MixedFitLayout) (release : MomentReleaseLayout)
    (visible target : Option MixedFitLayout) : Option MomentReleaseLayout :=
  ((⟨root,release⟩ : BoundMomentRelease MixedFitLayout .physical).selectCovariance? visible target).map (·.backing)

structure MixedFitResult where
  fixed : LinearFitState
  status : Nat
  covariance : Option MixedCovarianceResult
  invalidMass : Bool
  fixedRank : Bool
  diagnostics : LinearFitDiagnostics

/-- Fit fixed effects and covariance components from the same exact selected
    moments. The residual component supplies the fixed-effects summary. -/
def MixedFitLayout.fit? (l : MixedFitLayout) (data : Array Rat)
    (rows : Array (List (Nat × Rat))) (scale : Option Rat) : Option MixedFitResult := do
  let index := l.slotIndex
  let n := index.endpoints.size
  let q := index.axes.size
  if data.size != index.width || rows.size != index.width then none else
  let ids := Array.range n
  let components := Array.range q
  let d := components.map fun i => components.map fun j => data[index.dSlot i j]!
  let g := ids.map fun i => ids.map fun j => data[index.tSlot l.residualIndex i j]!
  let start := l.fixed.design.intercept.toNat
  let sums := if start == 0 then none else some (g[0]!.extract start (n-1))
  let first := g[0]!
  let last := g[n-1]!
  let summary : FitSummary := {
    mass := if start == 0 then none else some (first[0]!)
    featureSums := sums
    featureGram := some ((g.extract start (n-1)).map (·.extract start (n-1)))
    responseSums := if start == 0 then none else some #[first[n-1]!]
    featureResponse := some #[last.extract start (n-1)]
    responseGram := some #[#[last[n-1]!]] }
  let [fit] ← l.fixed.fitSummary? summary [0] (exactMass := true) | none
  let c ← mixedResidualCoefficients? l.fixed fit
  let pairs := index.tPairs
  let r := components.map fun a => pairs.foldl (fun sum (i,j) =>
    let term := c[i]! * data[index.tSlot a i j]! * c[j]!
    sum + if i != j then 2*term else term) 0
  let noise := scale.map (·, rows.extract index.dStart index.width)
  let invalidMass := summary.hasNonpositiveMass
  let fixedRank := fit.rank != l.fixed.design.terms.length
  let report := if (l.blocks.isEmpty && !l.lag) || fixedRank || invalidMass then none else
    fitMixedCovariance? (l.blocks.map (·.2.length)) l.lag d r (noise := noise)
  let personIntercept := !l.lag && l.blocks == [(0,[[]])]
  let first := d[0]!
  let mass := first[0]!
  let people := first[1]?.getD 0
  let counts := PersonInterceptCounts.bind? mass people
  let report := report.map fun a =>
    if !personIntercept then a else
    match counts with
    | none => { a with parameters := none }
    | some counts =>
      if a.rank == q && !a.noiseRatio.any (· ≥ 1) then
        let fit := counts.solve r[0]! r[1]!
        let parameters := fit.round?.map fun (person,residual) => #[person,residual]
        { a with parameters := parameters, boundary := fit.boundary }
      else a
  let status := if invalidMass then 7 else if fixedRank then 0 else
    if personIntercept && counts.isNone then 6 else
    if let some a := report then if a.rank != q then 1 else
      if a.noiseRatio.any (· ≥ 1) then 5 else
      if a.parameters.isNone then 2 else if a.boundary then 3 else 4 else 2
  return ⟨fit,status,report,invalidMass,fixedRank,l.fixed.diagnostics summary fit (exactMass := true)⟩

end OpenDP
