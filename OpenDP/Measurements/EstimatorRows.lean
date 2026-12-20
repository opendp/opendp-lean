module

public import OpenDP.Measurements.LinearFit
public import OpenDP.Transformations.MomentCalendar
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Conversion
import all Init.Data.FloatArray.Basic

@[expose] public section

namespace OpenDP

set_option warningAsError true

open FloatLib.Floats.Formats.BinaryInterchange

inductive EstimatorClip
  | keep
  | l2
  | interval (lower upper : Rat)
  | centered (lower upper offset : Rat)

def estimatorClamp (lo hi q : Rat) : Rat := max lo (min hi q)

def estimatorScalarLower (d : L2FloatRowDomain) : Rat :=
  if d.nonnegative then 0 else -d.radius

def estimatorCenter (lo hi offset q : Rat) : Rat := estimatorClamp lo hi q - offset

/-- Check both exact centered endpoints for range, then check their rounded
    images against the claimed scalar domain. Rounding is monotone. -/
def estimatorCenterValid (before after : L2FloatRowDomain) (lo hi offset : Rat) : Bool :=
  let a := estimatorCenter lo hi offset (estimatorScalarLower before)
  let b := estimatorCenter lo hi offset before.radius
  decide (before.width = 1 ∧ after.width = 1 ∧ 0 ≤ before.radius ∧ lo ≤ hi ∧
    max |lo| |hi| ≤ momentMaxFinite ∧ |offset| ≤ momentMaxFinite ∧
    max |a| |b| ≤ momentMaxFinite) &&
  match decodeFloat (momentDecodeRat a), decodeFloat (momentDecodeRat b) with
  | some l, some h => decide (max |l| |h| ≤ after.radius ∧ (after.nonnegative = true → 0 ≤ l))
  | _, _ => false

def estimatorZeroRow (target : MomentFieldDomain) : Array FloatArray :=
  target.fields.map fun field => FloatArray.mk (Array.replicate field.width 0)

/-- The same whole-row fallback is used by logical and packed preprocessing. -/
def estimatorGuardRow (target : MomentFieldDomain) (y : Array FloatArray) : Array FloatArray :=
  letI : DecidablePred (Domain.member target) := target.memberDecidable
  if Domain.member target y then y else estimatorZeroRow target

theorem estimatorGuardRow_member (target : MomentFieldDomain)
    (zero : Domain.member target (estimatorZeroRow target)) (y : Array FloatArray) :
    Domain.member target (estimatorGuardRow target y) := by
  unfold estimatorGuardRow
  split <;> assumption

/-- A finite, row-local change is 1-stable under multiset adjacency.
    The output guard is internal and cannot disclose a record's validity. -/
def makeEstimatorRowMap? (d : MomentDatasetDomain MomentFieldDomain) (target : MomentFieldDomain)
    (eval : Array FloatArray → Array FloatArray) :
    Option (Transformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
      (MomentDatasetDomain MomentFieldDomain) SymmetricDistance) :=
  if d.vector.size.isSome && d.vector.size != some d.maxRows then none else
  letI : DecidablePred (Domain.member target) := target.memberDecidable
  if hz : Domain.member target (estimatorZeroRow target) then
    some (makeMomentUnitMap d.vector.elementDomain target d.maxRows d.vector.size.isSome
      (fun row => estimatorGuardRow target (eval row)) (fun row _ => estimatorGuardRow_member target hz (eval row)))
  else none

def estimatorClipField (d : L2FloatRowDomain) (clip : EstimatorClip) (xs : FloatArray) : FloatArray :=
  match clip with
  | .keep => xs
  | .interval lo hi =>
    ⟨xs.data.map fun x => momentDecodeRat (estimatorClamp lo hi ((decodeFloat x).getD 0))⟩
  | .centered lo hi offset =>
    ⟨xs.data.map fun x => momentDecodeRat (estimatorCenter lo hi offset ((decodeFloat x).getD 0))⟩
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
  | .centered lo hi offset => estimatorCenterValid before after lo hi offset

private theorem estimatorCenteredField_member (before after : L2FloatRowDomain)
    (lo hi offset : Rat) (xs : FloatArray)
    (hv : (EstimatorClip.centered lo hi offset).valid before after = true)
    (hx : Domain.member before xs) :
    Domain.member after (estimatorClipField after (.centered lo hi offset) xs) := by
  let a := estimatorCenter lo hi offset (estimatorScalarLower before)
  let b := estimatorCenter lo hi offset before.radius
  unfold EstimatorClip.valid at hv
  have h := (Bool.and_eq_true_iff.mp hv).2
  simp only [estimatorCenterValid, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  obtain ⟨⟨hw, hw', _, _, _, _, hab⟩, hend⟩ := h
  change max |a| |b| ≤ _ at hab
  obtain ⟨l, hl, hlr⟩ := momentDecodeRat_roundAt a ((le_max_left ..).trans hab)
  obtain ⟨u, hu, hur⟩ := momentDecodeRat_roundAt b ((le_max_right ..).trans hab)
  change (match decodeFloat (momentDecodeRat a), decodeFloat (momentDecodeRat b) with
    | some l, some u => decide (max |l| |u| ≤ after.radius ∧ (after.nonnegative = true → 0 ≤ l))
    | _, _ => false) = true at hend
  simp only [hl, hu, decide_eq_true_eq] at hend
  have hrad : 0 ≤ after.radius := (abs_nonneg l).trans ((le_max_left ..).trans hend.1)
  let ys := estimatorClipField after (.centered lo hi offset) xs
  have hs : ys.size = after.width := by
    change (xs.data.map _).size = after.width
    rw [Array.size_map, ← show xs.size = xs.data.size from rfl, hx.1, hw, hw']
  have hcoord (i : Fin after.width) : ∃ r : Rat,
      decodeFloat (momentRowCoordinate ys i.val) = some r ∧ l ≤ r ∧ r ≤ u := by
    let j : Fin before.width := ⟨i.val, by rw [hw, ← hw']; exact i.isLt⟩
    let x := momentRowRat xs j.val
    have hxmag := (momentRow_decode before xs hx j).2
    have hxlo : estimatorScalarLower before ≤ x := by
      by_cases hp : before.nonnegative = true
      · simpa [estimatorScalarLower, hp, x] using hx.2.2.2.2 hp j
      · simpa [estimatorScalarLower, hp] using (abs_le.mp hxmag).1
    have hxhi : x ≤ before.radius := (abs_le.mp hxmag).2
    let q := estimatorCenter lo hi offset x
    have hqlo : a ≤ q := by dsimp [a, q, estimatorCenter, estimatorClamp]; gcongr
    have hqhi : q ≤ b := by dsimp [b, q, estimatorCenter, estimatorClamp]; gcongr
    have hqmag : |q| ≤ momentMaxFinite := abs_le.mpr
      ⟨((abs_le.mp ((le_max_left ..).trans hab)).1).trans hqlo,
        hqhi.trans (abs_le.mp ((le_max_right ..).trans hab)).2⟩
    obtain ⟨r, hr, hrr⟩ := momentDecodeRat_roundAt q hqmag
    have heq : momentRowCoordinate ys i.val = momentDecodeRat q := by
      have hi : i.val < xs.data.size := by rw [← show xs.size = xs.data.size from rfl, hx.1]; exact j.isLt
      simp [q, x, j, ys, estimatorClipField, momentRowRat, momentRowCoordinate,
        FloatArray.get?, FloatArray.size, FloatArray.get, hi]
      rfl
    refine ⟨r, by rw [heq]; exact hr, ?_, ?_⟩
    · have : (l : ℝ) ≤ (r : ℝ) := by
        rw [hlr, hrr]
        exact Model.roundAt_mono _ (Rat.cast_le.mpr hqlo)
      exact_mod_cast this
    · have : (r : ℝ) ≤ (u : ℝ) := by
        rw [hrr, hur]
        exact Model.roundAt_mono _ (Rat.cast_le.mpr hqhi)
      exact_mod_cast this
  have hdecoded (i : Fin after.width) :
      decodeFloat (momentRowCoordinate ys i.val) = some (momentRowRat ys i.val) ∧
      l ≤ momentRowRat ys i.val ∧ momentRowRat ys i.val ≤ u := by
    obtain ⟨r, hr, hlo, hhi⟩ := hcoord i
    simpa only [momentRowRat, hr, Option.getD_some] using And.intro hr (And.intro hlo hhi)
  refine ⟨hs, hrad, (fun i => by rw [(hdecoded i).1]; rfl), ?_, ?_⟩
  · rw [List.sum_ofFn]
    calc
      _ ≤ ∑ _ : Fin after.width, after.radius^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sq_abs]
        apply (sq_le_sq₀ (abs_nonneg _) hrad).mpr
        exact abs_le.mpr ⟨(abs_le.mp ((le_max_left ..).trans hend.1)).1.trans (hdecoded i).2.1,
          (hdecoded i).2.2.trans (abs_le.mp ((le_max_right ..).trans hend.1)).2⟩
      _ = _ := by simp [hw']
  · intro hp i
    exact (hend.2 hp).trans (hdecoded i).2.1

def estimatorClipRow (target : MomentFieldDomain) (specs : Array EstimatorClip)
    (row : Array FloatArray) : Array FloatArray :=
  row.zipWith (fun x (field, clip) => estimatorClipField field clip x) (target.fields.zip specs)

def estimatorClipsValid (before after : MomentFieldDomain) (specs : Array EstimatorClip) : Bool :=
  specs.size == before.fields.size && specs.size == after.fields.size &&
    (before.fields.zip after.fields |>.zipWith (fun (a,b) c => c.valid a b) specs).all id

/-- In an otherwise admissible row, centered responses cannot trigger the
    whole-row guard. The premises for the unchanged operations are separate. -/
theorem estimatorClipRow_member (before after : MomentFieldDomain) (specs : Array EstimatorClip)
    (row : Array FloatArray) (hv : estimatorClipsValid before after specs = true)
    (hx : Domain.member before row)
    (hother : ∀ i : Fin after.fields.size, ∀ c ∈ specs[i.val]?,
      match c with
      | .centered .. => True
      | _ => Domain.member after.fields[i.val] (estimatorClipField after.fields[i.val] c (momentField row i.val))) :
    Domain.member after (estimatorClipRow after specs row) := by
  simp only [estimatorClipsValid, Bool.and_eq_true_iff, beq_iff_eq, Array.all_eq_true] at hv
  obtain ⟨⟨hs, ht⟩, hv⟩ := hv
  let ys := estimatorClipRow after specs row
  have hsize : ys.size = after.fields.size := by
    simp [ys, estimatorClipRow, ht, hx.1, ← hs]
  refine ⟨hsize, ?_⟩
  intro i
  have hi : i.val < specs.size := by rw [ht]; exact i.isLt
  have hj : i.val < before.fields.size := hs ▸ hi
  have hr : i.val < row.size := by rw [hx.1]; exact hj
  have hys : i.val < ys.size := by rw [hsize]; exact i.isLt
  have hc := hv i.val (by simp [hs, hj, i.isLt])
  simp only [Array.getElem_zipWith, Array.getElem_zip, id_eq] at hc
  have heq : momentField ys i.val = estimatorClipField after.fields[i.val] specs[i.val] (momentField row i.val) := by
    simp only [momentField, Array.getElem?_eq_getElem hys, Array.getElem?_eq_getElem hr, Option.getD_some]
    simp only [ys, estimatorClipRow, Array.getElem_zipWith, Array.getElem_zip]
  change Domain.member after.fields[i.val] (momentField ys i.val)
  rw [heq]
  have ho := hother i specs[i.val] (by simp [Array.getElem?_eq_getElem hi])
  cases he : specs[i.val] with
  | centered lo hi offset =>
    rw [he] at hc
    exact estimatorCenteredField_member _ _ _ _ _ _ hc (hx.2 ⟨i.val, hj⟩)
  | keep | l2 | interval => simpa only [he] using ho

def makeEstimatorClip? (d : MomentDatasetDomain MomentFieldDomain) (target : MomentFieldDomain)
    (specs : Array EstimatorClip) :
    Option (Transformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
      (MomentDatasetDomain MomentFieldDomain) SymmetricDistance) :=
  if estimatorClipsValid d.vector.elementDomain target specs then
    makeEstimatorRowMap? d target (estimatorClipRow target specs)
  else none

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
    Option (Transformation (MomentDatasetDomain MomentFieldDomain) SymmetricDistance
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
