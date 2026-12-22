module

public import OpenDP.Measurements.FitProjection
public import OpenDP.Measurements.PersonFitSample
public import OpenDP.Transformations.MomentPairProgram

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- Actual residual cross-products using the released Gram, including for
    ridge, where the normal equations do not cancel the quadratic term. -/
def LinearFitLayout.residualCross? (l : LinearFitLayout) (s : FitSummary)
    (fit : LinearFitState) (clip : Option DesignClip := none) : Option (Array (Array Rat)) := do
  let p := l.design.terms.length
  let r := l.design.responses.length
  let xx ← s.featureGram
  let yx ← s.featureResponse
  let yy ← s.responseGram
  let a ← fit.intercept.mapM decodeFloat
  let b ← fit.coefficients.mapM (·.mapM decodeFloat)
  if a.size != r || b.size != r || b.any (·.size != p) then none else
  let (xx,yx,b) ← if l.design.intercept then do
    let n ← s.mass
    let x ← s.featureSums
    let y ← s.responseSums
    let b := b.mapIdx fun j row =>
      let intercept := a[j]! + (clip.map (fun c => fitDot c.center row)).getD 0
      #[intercept] ++ (clip.elim row (fun c => row.zipWith (· * ·) c.scale))
    let xx := #[#[n] ++ x] ++ xx.mapIdx (fun i row => #[x[i]!] ++ row)
    let yx := yx.mapIdx fun j row => #[y[j]!] ++ row
    pure (xx,yx,b)
  else
    pure (xx,yx,b.map fun row => clip.elim row (fun c => row.zipWith (· * ·) c.scale))
  let fitted := b.map fun row => xx.map (fitDot row)
  return yy.mapIdx fun i row => row.mapIdx fun j q =>
    q - fitDot b[i]! yx[j]! - fitDot b[j]! yx[i]! + fitDot b[j]! fitted[i]!

/-- Slope-design condition number on its positive, estimable subspace.
    For a design with an intercept, use the centered slope Gram. -/
def LinearFitLayout.condition? (l : LinearFitLayout) (s : FitSummary)
    (clip : Option DesignClip) (grouped : Bool) : Option Float := do
  let s := clip.elim s (·.rescale s)
  let gram ← s.featureGram
  let scatter ← if l.design.intercept then do
    let mass ← (l.design.centeringMass grouped).denominator? s.mass
    pure (linearCenteredGram gram (← s.featureSums) mass)
  else some gram
  let spectrum ← fitSymmetricSpectrum? scatter
  let magnitude := spectrum.foldl (fun m pair => max m |pair.value|) (0 : Rat)
  let cutoff : Rat := magnitude * (max 1 spectrum.size : Nat) / 2^46
  let positive := spectrum.filter (fun pair => pair.value > cutoff)
  let q ← fitRound? ((← positive[0]?).value / (← positive.back?).value)
  return q.sqrt

def LinearFitLayout.rSquared? (l : LinearFitLayout) (s : FitSummary) (residual : Array (Array Rat)) :
    Option (Array (Option Rat)) := do
  let gram ← s.responseGram
  let total := gram.mapIdx fun i row => row[i]!
  let total ← if l.design.intercept then do
    let n ← s.mass
    let y ← s.responseSums
    if n ≤ 0 then none else some (total.zipWith (fun c t => c - t^2/n) y)
  else some total
  return total.mapIdx fun j t => do
    let rss ← (← residual[j]?)[j]?
    if t ≤ 0 || rss < 0 then none else some (1-rss/t)

structure LinearFitDiagnostics where
  condition : Option Float
  residual : Option (Array (Array Rat))
  rSquared : Option (Array (Option Rat))
  centered : Bool

/-- Diagnostics for the fitted coefficients and their checked structural moments. -/
def LinearFitLayout.diagnostics (d : LinearFitLayout) (s : FitSummary) (fit : LinearFitState)
    (clip : Option DesignClip := none) (exactMass : Bool := false) : LinearFitDiagnostics :=
  let residual := d.residualCross? s fit clip
  ⟨d.condition? s clip exactMass,residual,residual.bind (d.rSquared? s),d.design.intercept⟩

structure GroupedLinearLayout where
  base : FitPlanLayout
  person : List Nat
  columns : List (List Nat)
  rowCap : Nat
  carrier : Nat
  panel : Nat
  window : Option GroupedWindowSupport := none
  deriving DecidableEq

def GroupedLinearLayout.linear (l : GroupedLinearLayout) : Option LinearFitLayout :=
  match l.base.source with
  | .linear d => some d
  | _ => none

def GroupedLinearLayout.valid (l : GroupedLinearLayout) : Bool :=
  l.linear.any (fun d =>
    !l.person.isEmpty && l.carrier ≤ 1 && l.base.clip.isNone && d.domain.vector.size.isNone &&
      l.panel ≤ 7 && (l.panel == 0 || d.design.eligible .panel) &&
      (!l.panel.testBit 1 || !d.design.terms.isEmpty) &&
      l.window.all (fun w => l.panel != 0 && w.valid && w.refs.length == l.base.inputDomain.vector.elementDomain.fields.size))

def GroupedLinearLayout.personGram (l : GroupedLinearLayout) : Bool :=
  l.panel.testBit 1 || l.panel.testBit 2

def GroupedLinearLayout.pooled (l : GroupedLinearLayout) : FitSummaryLayout :=
  let s := l.base.moments.summaryLayout
  if l.panel == 2 then { s with blocks := s.blocks.filter fun b =>
    [FitSummaryBlock.featureGram,.featureResponse,.responseGram].contains b }
  else if l.panel == 4 then { s with blocks := s.blocks.filter fun b =>
    [FitSummaryBlock.mass,.featureSums,.responseSums].contains b }
  else s

def GroupedLinearLayout.endpoints (l : GroupedLinearLayout) : List LinearTerm :=
  let s := l.base.moments.summaryLayout
  s.features ++ s.responses.map (fun y => [y])

def GroupedLinearLayout.personPairs (l : GroupedLinearLayout) : List (Nat × Nat) :=
  if !l.personGram then [] else
  let p := l.endpoints.length
  (fitUpperPairs p).filter fun (i,j) =>
    i != p-1 || j != p-1 || l.base.moments.summaryLayout.blocks.contains .responseGram

def GroupedLinearLayout.width (l : GroupedLinearLayout) : Nat :=
  l.pooled.width + l.personPairs.length

/-- Lower the ordered requirements of a row summary to singleton products
    on a checked person-level field basis. The resolver supplies the raw or
    aligned coordinate map; neither term multiplicity nor order changes. -/
def bindFitSingletonProducts? (coordinate : LinearFieldRef → Option Nat) (terms : List LinearTerm) :
    Option (Array MomentPairRequest) :=
  terms.toArray.mapM fun term => do
    return [⟨.singleton,.all,← term.mapM coordinate,[],1⟩]

def GroupedLinearLayout.requests? (l : GroupedLinearLayout) :
    Option (Array MomentPairRequest) := do
  let d ← l.linear
  let coordinate := d.fields.bindCoordinates
  let pooled ← bindFitSingletonProducts? coordinate l.pooled.monomials
  if !l.personGram then return pooled
  let endpoints ← l.endpoints.mapM (·.mapM coordinate)
  let person : List MomentPairRequest ← l.personPairs.mapM fun (i,j) => do
    return [⟨.privacyUnit,.all,← endpoints[i]?,← endpoints[j]?,1⟩]
  return pooled ++ person.toArray

def GroupedLinearLayout.sameSupport (source target : GroupedLinearLayout) : Bool :=
  source.person == target.person && source.columns == target.columns && source.rowCap == target.rowCap &&
    source.carrier == target.carrier && source.window == target.window

def GroupedLinearLayout.select? (source target : GroupedLinearLayout) : Option (List Nat) := do
  if !source.sameSupport target || !source.base.compatibleRows target.base then none else
  let selection ← source.pooled.selection? target.pooled
  let pooled := selection.indices.map Fin.val
  if !target.personGram then return pooled
  if !source.personGram then none else
  let endpoints ← target.endpoints.mapM fun t => source.endpoints.findIdx? (· == t)
  let pairs := source.personPairs
  let selected ← target.personPairs.mapM fun (i,j) => do
    let a ← endpoints[i]?
    let b ← endpoints[j]?
    return source.pooled.width + (← pairs.findIdx? (· == (min a b,max a b)))
  return pooled ++ selected

/-- A panel view is a sparse linear map on the checked logical release.
    Person products replace pooled products for between and subtract for within. -/
def GroupedLinearLayout.panelView? (source : GroupedLinearLayout) (effect : Nat) :
    Option (LinearFitLayout × List (List (Nat × Rat))) := do
  let d ← source.linear
  if effect > 2 || (effect != 0 && (!source.personGram || !d.design.eligible .panel)) then none else
  let d := if effect == 1 then { d with design := { d.design with intercept := false } } else d
  if !d.valid then none else
  let personRows := source.personPairs
  let entries := source.pooled.entries.toList
  let product (x y : LinearTerm) : Option (Nat × Rat) := do
    let i ← source.endpoints.findIdx? (· == x)
    let j ← source.endpoints.findIdx? (· == y)
    let k ← personRows.findIdx? (· == (min i j,max i j))
    return (source.pooled.width+k,if effect == 1 then -1 else 1)
  let rows ← d.summaryLayout.entries.toList.mapM fun e => do
    let p ← if effect == 0 then some none else match e with
      | .featureProduct x y => some <$> product x y
      | .featureResponse x y => some <$> product x [y]
      | .responseProduct y z => some <$> product [y] [z]
      | _ => some none
    if effect == 2 && p.isSome then return p.toList
    return (← entries.findIdx? (· == e),1) :: p.toList
  return (d,rows)

def groupedPanelRead? (rows : List (List (Nat × Rat))) (read : Nat → Option Rat) : Option (Array Rat) :=
  rows.toArray.mapM (momentReadSparse? read)

def groupedPanelData? (rows : List (List (Nat × Rat))) (data : Array Rat) : Option (Array Rat) :=
  groupedPanelRead? rows (data[·]?)

def groupedPanelSummary? (d : LinearFitLayout) (rows : List (List (Nat × Rat)))
    (read : Nat → Option Rat) : Option FitSummary := do
  d.summaryLayout.decodeBlocks? (← groupedPanelRead? rows read)

/-- Each panel effect uses only its own structural reads and can fail independently. -/
def GroupedLinearLayout.panelStates? (l : GroupedLinearLayout) (read : Nat → Option Rat) :
    Option (List (Option LinearFitState)) :=
  ([0,1,2].filter l.panel.testBit).mapM fun effect => do
    let (d,rows) ← l.panelView? effect
    return (do
      let s ← groupedPanelSummary? d rows read
      let fits ← d.fitSummary? s [0] (exactMass := true)
      fits.head?)

/-- Read only the pooled prefix. Both fixed fitting and rounded covariance
    use this summary, independently of the remaining slots. -/
def GroupedLinearLayout.pooledSummary? (l : GroupedLinearLayout) (data : Array (Option Rat)) :
    Option FitSummary :=
  (data.extract 0 l.pooled.width).mapM id >>= l.pooled.decodeBlocks?

/-- Share the eigensystem across penalties without requiring every result to
    round. An unavailable read or shared eigensystem leaves all fits absent. -/
def GroupedLinearLayout.fixedStates? (l : GroupedLinearLayout) (data : Array (Option Rat))
    (penalties : List Rat) : Option (List (Option LinearFitState)) := do
  let d ← l.linear
  if data.size != l.width || l.panel != 0 then none else
  let states := do
    let s ← l.pooledSummary? data
    d.fitSummaries? s penalties (exactMass := true)
  return states.getD (penalties.map fun _ => none)

/-- The factor map acts on fields inside one complete protected record. -/
def FitFactor.groupedRows? {K : Type} (f : FitFactor) (d : MomentGroupedDomain K) :
    Option (Transformation (MomentGroupedDomain K) SymmetricDistance
      (MomentGroupedDomain K) SymmetricDistance) := do
  let unit := d.vector.elementDomain
  let row := unit.vector.elementDomain
  if unit.vector.size.isSome || d.vector.size.isSome || !f.validSlot row.row then none else
  if h : f.other < f.width then
    let target : MomentKeyedRowDomain K := { row with row := f.fields row.row }
    let leaf (x : K × Array FloatArray) := (x.1,f.append x.2)
    let t := makeMomentUnitMap row target unit.maxRows false leaf (fun x hx =>
      ⟨momentAppendField_member _ _ _ _ hx.1 (f.row_member x.2 h),hx.2⟩)
    some (makeMomentUnitMap t.inputDomain t.outputDomain d.maxRows false t.eval t.valid)
  else none

/-- Compose checked field maps within each protected unit, in indicator-axis order. -/
def FitFactorSet.groupedRows? {K : Type} [DecidableEq K] (fs : FitFactorSet) (d : MomentGroupedDomain K) :
    Option (Transformation (MomentGroupedDomain K) SymmetricDistance
      (MomentGroupedDomain K) SymmetricDistance) := do
  if !fs.validSlot d.vector.elementDomain.vector.elementDomain.row then none else
  let first :: rest := fs.factors | none
  rest.foldlM (fun t f => do chain t (← f.groupedRows? t.outputDomain)) (← first.groupedRows? d)

end OpenDP
