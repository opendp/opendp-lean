module

public import OpenDP.Measurements.FitProjection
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

structure GroupedLinearLayout where
  base : FitPlanLayout
  person : List Nat
  columns : List (List Nat)
  rowCap : Nat
  carrier : Nat
  random : Bool
  deriving DecidableEq

def GroupedLinearLayout.linear (l : GroupedLinearLayout) : Option LinearFitLayout :=
  match l.base.source with
  | .linear d => some d
  | _ => none

def GroupedLinearLayout.valid (l : GroupedLinearLayout) : Bool :=
  l.linear.any (fun d =>
    !l.person.isEmpty && l.carrier ≤ 1 && l.base.clip.isNone && d.domain.vector.size.isNone &&
      (!l.random || (d.design.weight.isNone && d.design.responses.length == 1 && d.design.responseGram)))

def GroupedLinearLayout.pooled (l : GroupedLinearLayout) : FitSummaryLayout :=
  let s := l.base.moments.summaryLayout
  if l.random && !s.blocks.contains .mass then { s with blocks := .mass :: s.blocks } else s

def GroupedLinearLayout.endpoints (l : GroupedLinearLayout) : List LinearTerm :=
  let s := l.base.moments.summaryLayout
  (if s.blocks.contains .featureSums then [[]] else []) ++ s.features ++ s.responses.map (fun y => [y])

def GroupedLinearLayout.width (l : GroupedLinearLayout) : Nat :=
  l.pooled.width + if l.random then (fitUpperPairs l.endpoints.length).length + 1 else 0

def GroupedLinearLayout.requests? (l : GroupedLinearLayout) :
    Option (Array MomentPairRequest) := do
  let d ← l.linear
  let indices (ts : LinearTerm) := ts.mapM fun ref => do
    let _ ← ref.index? d.fields
    return ((d.fields.fields.toList.take ref.1).map (·.width)).sum+ref.2
  let pooled : List MomentPairRequest ← l.pooled.monomials.mapM fun term => do
    return [⟨.singleton,.all,← indices term,[],1⟩]
  if !l.random then return pooled.toArray
  let endpoints ← l.endpoints.mapM indices
  let person : List MomentPairRequest ← (fitUpperPairs endpoints.length).mapM fun (i,j) => do
    return [⟨.privacyUnit,.all,← endpoints[i]?,← endpoints[j]?,1⟩]
  let count : MomentPairRequest := [⟨.privacyUnit,.singleton,[],[],1⟩]
  return (pooled ++ person ++ [count]).toArray

def GroupedLinearLayout.select? (source target : GroupedLinearLayout) : Option (List Nat) := do
  if source.person != target.person || source.columns != target.columns || source.rowCap != target.rowCap ||
      source.carrier != target.carrier || !source.base.compatibleRows target.base then none else
  let selection ← source.pooled.selection? target.pooled
  let pooled := selection.indices.map Fin.val
  if !target.random then return pooled
  if !source.random then none else
  let endpoints ← target.endpoints.mapM fun t => source.endpoints.findIdx? (· == t)
  let pairs := fitUpperPairs source.endpoints.length
  let selected ← (fitUpperPairs target.endpoints.length).mapM fun (i,j) => do
    let a ← endpoints[i]?
    let b ← endpoints[j]?
    return source.pooled.width + (← pairs.findIdx? (· == (min a b,max a b)))
  return pooled ++ selected ++ [source.pooled.width + pairs.length]

inductive GroupedVariance
  | counts
  | design
  | available (boundary : Bool) (person residual : Float)
  deriving Inhabited

def GroupedLinearLayout.nonnegativeTwoColumn (n g rp ri : Rat) : Rat × Rat := Id.run do
  let raw := ((n*rp-g*ri)/(n*(n-g)), (ri-rp)/(n-g))
  if 0 ≤ raw.1 && 0 ≤ raw.2 then return raw
  let first := (max 0 ((rp+ri)/(2*n)),0)
  let second := (0,max 0 ((g*rp+n*ri)/(g^2+n^2)))
  let loss (v : Rat × Rat) := (n*v.1 + g*v.2 - rp)^2 + (n*v.1 + n*v.2 - ri)^2
  return [first, second].foldl (fun best v => if loss v < loss best then v else best) (0,0)

def GroupedLinearLayout.variance? (l : GroupedLinearLayout) (fit : LinearFitState)
    (s : FitSummary) (data : Array Rat) : Option GroupedVariance := do
  let d ← l.linear
  let n ← s.mass
  let g ← data.back?
  if !(0 < g && g < n) then return .counts
  if fit.rank != d.design.terms.length then return .design
  let p := l.endpoints.length
  let person := fitSymmetricBlock p (data.extract l.pooled.width (data.size-1))
  let a ← decodeFloat (← fit.intercept[0]?)
  let b ← (← fit.coefficients[0]?).mapM decodeFloat
  let c := (if d.design.intercept then #[-a] else #[]) ++ b.map Neg.neg ++ #[1]
  let rp := fitDot c (person.map (fitDot c))
  let ri ← ((← d.residualCross? s fit)[0]?).bind (·[0]?)
  let (v,e) := GroupedLinearLayout.nonnegativeTwoColumn n g rp ri
  return .available (v == 0 || e == 0) (← fitRound? v) (← fitRound? e)

def GroupedLinearLayout.fit? (l : GroupedLinearLayout) (data : Array Rat) (penalties : List Rat) :
    Option (List (LinearFitState × Option GroupedVariance)) := do
  let d ← l.linear
  if data.size != l.width || (l.random && penalties.any (· != 0)) then none else
  let s ← l.pooled.decodeBlocks? (data.extract 0 l.pooled.width)
  (← d.fitSummary? s penalties (exactMass := l.random)).mapM fun fit => do
    let variance ← if l.random then some <$> l.variance? fit s data else some none
    return (fit,variance)

/-- The factor map acts on fields inside one complete protected record. -/
def FitFactor.groupedRows? {K : Type} (f : FitFactor) (d : MomentGroupedDomain K) :
    Option (VerifiedTransformation (MomentGroupedDomain K) SymmetricDistance
      (MomentGroupedDomain K) SymmetricDistance) := do
  let unit := d.vector.elementDomain
  let row := unit.vector.elementDomain
  if row.time.isSome || unit.vector.size.isSome ||
      d.vector.size.isSome || !f.validSlot row.row then none else
  if h : f.other < f.width then
    let target : MomentKeyedRowDomain K := { row with row := f.fields row.row }
    let leaf (x : K × Array FloatArray) := (x.1,f.append x.2)
    let t := makeMomentUnitMap row target unit.maxRows false leaf (fun x hx =>
      ⟨momentAppendField_member _ _ _ _ hx.1 (f.row_member x.2 h),hx.2⟩)
    some (makeMomentUnitMap t.inputDomain t.outputDomain d.maxRows false t.eval t.valid)
  else none

end OpenDP
