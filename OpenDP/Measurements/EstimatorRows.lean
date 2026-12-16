module

public import OpenDP.Measurements.LinearFit
public import OpenDP.Transformations.MomentCalendar
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Conversion

@[expose] public section

namespace OpenDP

set_option warningAsError true

open FloatLib.Floats.Formats.BinaryInterchange

inductive EstimatorClip
  | keep
  | l2
  | interval (lower upper : Rat)

/-- A finite, row-local change is 1-stable under multiset adjacency.
    The output guard is internal and cannot disclose a record's validity. -/
def makeEstimatorRowMap? (d : MomentDatasetDomain MomentFieldDomain) (target : MomentFieldDomain)
    (eval : Array FloatArray → Array FloatArray) :
    Option (VerifiedTransformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
      (MomentDatasetDomain MomentFieldDomain) SymmetricDistance) :=
  if d.vector.size.isSome && d.vector.size != some d.maxRows then none else
  let zero := target.fields.map fun field => FloatArray.mk (Array.replicate field.width 0)
  letI : DecidablePred (Domain.member target) := target.memberDecidable
  if hz : Domain.member target zero then
    let f := fun row => let y := eval row; if Domain.member target y then y else zero
    some (makeMomentUnitMap d.vector.elementDomain target d.maxRows d.vector.size.isSome f
      (fun row _ => by dsimp [f]; split <;> assumption))
  else none

def estimatorClipField (d : L2FloatRowDomain) (clip : EstimatorClip) (xs : FloatArray) : FloatArray :=
  match clip with
  | .keep => xs
  | .interval lo hi =>
    ⟨xs.data.map fun x => momentDecodeRat (max lo (min hi ((decodeFloat x).getD 0)))⟩
  | .l2 =>
    let decoded := xs.data.map fun x => (decodeFloat x).getD 0
    let normSq := decoded.foldl (fun q x => q+x*x) 0
    if normSq ≤ d.radius^2 then xs else
      let factor := d.radius / momentSqrtUpper normSq
      ⟨decoded.map fun x => Numerics.toFloat (Model.ofRat FloatFormat.binary64 (x*factor) .towardZero)⟩

def EstimatorClip.valid (before after : L2FloatRowDomain) (clip : EstimatorClip) : Bool :=
  before.width == after.width && match clip with
  | .keep => before == after
  | .l2 => !after.nonnegative || before.nonnegative
  | .interval lo hi =>
    lo ≤ hi && max |lo| |hi| ≤ momentMaxFinite &&
      (after.width : Rat)*(max |lo| |hi|)^2 ≤ after.radius^2 &&
      (!after.nonnegative || lo ≥ 0)

def makeEstimatorClip? (d : MomentDatasetDomain MomentFieldDomain) (target : MomentFieldDomain)
    (specs : Array EstimatorClip) :
    Option (VerifiedTransformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
      (MomentDatasetDomain MomentFieldDomain) SymmetricDistance) := do
  let fields := d.vector.elementDomain.fields
  if specs.size != fields.size || specs.size != target.fields.size ||
      !(fields.zipWith Prod.mk target.fields |>.zipWith (fun (a,b) c => c.valid a b) specs).all id then none
  else
    makeEstimatorRowMap? d target fun row =>
      row.zipWith (fun x (field,clip) => estimatorClipField field clip x) (target.fields.zip specs)

def estimatorAffineBounds? (radii : Array Rat) (intercepts : Array Rat)
    (coefficients : Array (Array Rat)) : Option (Array Rat) := do
  if intercepts.size != coefficients.size || coefficients.any (·.size != radii.size) then none else
  return intercepts.zipWith (fun a b => |a| + fitDot radii (b.map (|·|))) coefficients

def MomentFitState.rowBounds? (state : MomentFitState) (field : L2FloatRowDomain) : Option (Array Rat) := do
  let radii := Array.replicate field.width field.radius
  match state with
  | .scaler s =>
    let mean ← s.mean.mapM decodeFloat
    let scale ← s.scale.mapM decodeFloat
    if mean.size != field.width || scale.size != field.width || scale.any (· ≤ 0) then none else
    return mean.zipWith (fun m a => (field.radius+|m|)/a) scale
  | .ridge a b =>
    estimatorAffineBounds? radii #[← decodeFloat a] #[← b.mapM decodeFloat]
  | .pca mean directions _ =>
    let m ← mean.mapM decodeFloat
    if m.size != field.width then none else
    let b ← directions.mapM (·.mapM decodeFloat)
    estimatorAffineBounds? (m.map fun x => field.radius+|x|) (Array.replicate b.size 0) b

def LinearFitState.rowBounds? (state : LinearFitState) (terms : List LinearTerm)
    (domain : MomentFieldDomain) : Option (Array Rat) := do
  let radii ← terms.toArray.mapM fun term => do
    let refs ← term.mapM (·.index? domain)
    return (refs.map (momentFieldMagnitude domain)).prod
  estimatorAffineBounds? radii (← state.intercept.mapM decodeFloat)
    (← state.coefficients.mapM (·.mapM decodeFloat))

/-- The public absolute bounds include the final rounding allowance. The
    selected carrier's L2 radius uses the sum of the coordinate bounds. -/
def makeEstimatorInference? (d : MomentDatasetDomain MomentFieldDomain) (bounds : Array Rat)
    (replace : Option Nat) (eval : Array FloatArray → Option (Array Float)) :
    Option (VerifiedTransformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
      (MomentDatasetDomain MomentFieldDomain) SymmetricDistance) := do
  if bounds.isEmpty || bounds.any (· > momentMaxFinite) then none else
  let radius := bounds.foldl (fun total b => total + (b + momentRoundoff*b + momentUnderflow)) 0
  let output : L2FloatRowDomain := ⟨bounds.size,radius,false⟩
  let fields := d.vector.elementDomain.fields
  let target : MomentFieldDomain := ⟨replace.elim (fields.push output) (fields.set! · output)⟩
  makeEstimatorRowMap? d target fun row =>
    let field : FloatArray := ⟨(eval row).getD (Array.replicate bounds.size 0)⟩
    replace.elim (row.push field) (row.set! · field)

end OpenDP
