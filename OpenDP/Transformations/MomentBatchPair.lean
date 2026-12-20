module

public import OpenDP.Transformations.MomentBatchReference
public import OpenDP.Transformations.MomentLagPair

@[expose] public section

namespace OpenDP

set_option warningAsError true

/-- Traverse offset slices in original person and row order. -/
def MomentBatch.mapUnitRows {A : Type} (b : MomentBatch) (read : Nat → A) : List (List A) :=
  (List.range b.unitCount).map fun j => (List.range (b.unitSize j)).map fun k =>
    read (b.unitStart j+k)

theorem MomentBatch.mapUnitRows_eq {A : Type} (b : MomentBatch)
    (read : (List Nat × Array FloatArray) → A) :
    b.mapUnitRows (fun i => read (b.keyedAt i)) = b.units.map (List.map read) := by
  simp [mapUnitRows,units,List.map_map,Function.comp_def]

/-- Logical reference for applying a checked design inside complete units.
    The packed moment path uses this only for validity and stability. -/
def MomentBatchRowMap.unitTransformation? {s dst} (raw : MomentGroupedDomain (List Nat))
    (m : MomentBatchRowMap s raw.vector.elementDomain.vector.elementDomain.row dst) :
    Option {t : Transformation MomentBatchDomain SymmetricDistance
      (MomentGroupedDomain (List Nat)) SymmetricDistance //
      t.inputDomain = .units raw s ∧ t.outputDomain.vector.elementDomain.vector.elementDomain.row = dst ∧
      ∀ b, t.eval b = b.mapUnitRows (fun i =>
        ((b.keyedAt i).1,m.row (b.designAt s i)))} := do
  let unit := raw.vector.elementDomain
  let src := unit.vector.elementDomain
  let target : MomentKeyedRowDomain (List Nat) := { src with row := dst }
  if h : unit.vector.size = none ∧ raw.vector.size = none then
    let leaf (x : List Nat × Array FloatArray) := (x.1,m.row
      (s.discrete.zipIdx.map (fun (kind,j) => if kind == .factor then x.1[j]?.getD 0 else 0),x.2))
    have hleaf (x : List Nat × Array FloatArray) (hx : Domain.member src x) :
        Domain.member target (leaf x) := ⟨m.valid _ hx.1,hx.2⟩
    let one := makeMomentUnitMap src target unit.maxRows false leaf hleaf
    let all := makeMomentUnitMap one.inputDomain one.outputDomain raw.maxRows false one.eval one.valid
    have hd : all.inputDomain = raw := by
      cases raw with
      | mk v cap =>
        cases v with
        | mk u n =>
          cases u with
          | mk r cap' =>
            cases r
            simp_all [all,one,unit,src,makeMomentUnitMap,momentDatasetDomain,Transformation.ofPure]
    let t : Transformation MomentBatchDomain SymmetricDistance
        (MomentGroupedDomain (List Nat)) SymmetricDistance :=
      .ofPure (.units raw s) .unit all.outputDomain .unit (fun b => all.eval b.units)
        id trivial trivial (fun b hb => all.valid b.units (hd ▸ hb.2.2))
        (fun x y k hx hy hc => all.stable x.units y.units k
          (hd ▸ hx.2.2) (hd ▸ hy.2.2) (hd ▸ hc))
    return ⟨t,rfl,rfl,fun b => by
      change b.units.map (List.map leaf) = _
      rw [← b.mapUnitRows_eq]
      apply congrArg b.mapUnitRows
      funext i
      simp only [leaf,MomentBatch.designAt,b.keyAt_eq, MomentBatch.keyedAt]⟩
  else none

/-- Execute a mapped unit program through its indexed evaluator, transferring
    the map and numerical certificate of the checked logical composition. -/
def MomentBatchDomain.runUnitsAfter? (raw : MomentGroupedDomain (List Nat)) (s : MomentInputSchema)
    (bridge : Transformation MomentBatchDomain SymmetricDistance
      (MomentGroupedDomain (List Nat)) SymmetricDistance)
    (input : bridge.inputDomain = .units raw s)
    (t : Transformation (MomentGroupedDomain (List Nat)) SymmetricDistance
      FloatArrayDomain (L2Distance Rat)) (run : MomentBatch → FloatArray)
    (sound : ∀ b, b.schema = s → run b = t.eval (bridge.eval b)) :
    Option (Transformation MomentBatchDomain SymmetricDistance FloatArrayDomain (L2Distance Rat)) := do
  if h : bridge.outputDomain = t.inputDomain then
    let chain := chainCompatible bridge t h (by cases bridge.outputMetric; cases t.inputMetric; rfl)
    let schemaOf b (hb : Domain.member bridge.inputDomain b) : b.schema = s :=
      (show Domain.member (.units raw s) b from input ▸ hb).1
    return .ofPure chain.inputDomain chain.inputMetric chain.outputDomain chain.outputMetric
      run chain.map chain.inputCompatible chain.outputCompatible
      (fun b hb => by
        rw [sound b (schemaOf b hb)]
        exact chain.valid b hb)
      (fun x y k hx hy hc => by
        rw [sound x (schemaOf x hx),sound y (schemaOf y hy)]
        exact chain.stable x y k hx hy hc)
  else none

/-- The row-local fields consumed by packed protected-unit reductions. Keys
    and offsets always come from the original batch. -/
structure MomentBatchUnitReader (d : MomentFieldDomain) where
  fields : Nat → Array FloatArray
  read : Nat → MomentFieldIndex d → Float
  sound : ∀ row i, read row i = momentFieldCoordinate d (fields row) i

def MomentBatch.unitReader (b : MomentBatch) (d : MomentFieldDomain) : MomentBatchUnitReader d :=
  let slices := b.schema.fieldSlices
  let width := b.schema.numericWidth
  ⟨b.fieldsAt,fun row i => momentPackedCoordinate slices b.numeric.buffer (row*width) i.1 i.2,
    fun row i => (b.fieldsAt_coordinate row d i).symm⟩

def MomentBatchRowMap.unitReader {s src dst} (m : MomentBatchRowMap s src dst)
    (b : MomentBatch) (h : b.schema = s) : MomentBatchUnitReader dst :=
  ⟨fun i => m.row (b.designAt s i),(m.coordinates b).read,m.sound b h⟩

def MomentBatchUnitReader.units {d} (r : MomentBatchUnitReader d) (b : MomentBatch) :=
  b.mapUnitRows fun i => ((b.keyedAt i).1,r.fields i)

@[simp] theorem MomentBatch.unitReader_units (b : MomentBatch) (d) : (b.unitReader d).units b = b.units := by
  rw [MomentBatchUnitReader.units]
  exact b.mapUnitRows_eq id |>.trans (by simp)

@[inline] def MomentBatchUnitReader.observe {d} (r : MomentBatchUnitReader d)
    (features : Array (MomentFieldIndex d)) (readKey : Nat → Nat → Nat) (row : Nat) : MomentPairObservation :=
  ⟨readKey row,fun j => if h : j < features.size then (decodeFloat (r.read row features[j])).getD 0 else 0⟩

theorem MomentBatchUnitReader.observe_eq {d} (r : MomentBatchUnitReader d) (b : MomentBatch)
    (features : Array (MomentFieldIndex d)) (key : List Nat → Nat → Nat) (readKey : Nat → Nat → Nat)
    (hk : ∀ i, readKey i = key (b.keyedAt i).1) (row : Nat) :
    r.observe features readKey row = momentPairLift key features ((b.keyedAt row).1,r.fields row) := by
  unfold observe momentPairLift
  simp only [hk]
  congr 1
  funext j
  by_cases hj : j < features.size
  · simp only [dite_eq_left hj,r.sound]
  · simp [hj]

theorem MomentBatchRowMap.cast_row {s src dst dst'} (m : MomentBatchRowMap s src dst)
    (h : dst = dst') (x : List Nat × Array FloatArray) :
    (h ▸ m : MomentBatchRowMap s src dst').row x = m.row x := by
  cases h
  rfl

/-- Read the original equality keys and the indexed fields in protected-row order. -/
def MomentBatchUnitReader.pairRows {d} (r : MomentBatchUnitReader d) (b : MomentBatch)
    (features : Array (MomentFieldIndex d)) (key : Nat → Nat → Nat) : List (List MomentPairObservation) :=
  b.mapUnitRows (r.observe features key)

theorem MomentBatchUnitReader.pairRows_eq {d} (r : MomentBatchUnitReader d) (b : MomentBatch)
    (features : Array (MomentFieldIndex d)) (key : List Nat → Nat → Nat) (readKey : Nat → Nat → Nat)
    (hk : ∀ i, readKey i = key (b.keyedAt i).1) :
    r.pairRows b features readKey = (r.units b).map (List.map (momentPairLift key features)) := by
  simp only [pairRows,units,MomentBatch.mapUnitRows,List.map_map,Function.comp_def,r.observe_eq b features _ _ hk]

/-- Reuse the exact protected-record reduction with Float operands read from
    the packed buffer. The reducer still owns grouping, arithmetic and rounding. -/
def MomentBatch.pairAt {d : MomentFieldDomain} (s : MomentInputSchema)
    (features : Array (MomentFieldIndex d)) (b : MomentBatch) : Nat → MomentPairObservation :=
  let slices := s.fieldSlices
  let width := s.numericWidth
  fun row => ⟨fun j => b.keyAt row j 0, fun j => if h : j < features.size then
    let i := features[j]
    (decodeFloat (momentPackedCoordinate slices b.numeric.buffer (row*width) i.1 i.2)).getD 0
    else 0⟩

theorem MomentBatch.pairAt_eq {d : MomentFieldDomain} (s : MomentInputSchema)
    (features : Array (MomentFieldIndex d)) (b : MomentBatch) (h : b.schema = s) (row : Nat) :
    b.pairAt s features row = momentPairLift (fun k j => k[j]?.getD 0) features (b.keyedAt row) := by
  subst s
  dsimp only [pairAt]
  unfold momentPairLift
  congr 1
  · funext j
    exact b.keyAt_eq row j 0
  · funext j
    by_cases hj : j < features.size
    · simp only [dite_eq_left hj,MomentBatch.keyedAt]
      rw [b.fieldsAt_coordinate]
    · simp [hj]

def MomentBatch.pairRows {d : MomentFieldDomain} (s : MomentInputSchema)
    (features : Array (MomentFieldIndex d)) (b : MomentBatch) : List (List MomentPairObservation) :=
  b.mapUnitRows (b.pairAt s features)

theorem MomentBatch.pairRows_eq {d : MomentFieldDomain} (s : MomentInputSchema)
    (features : Array (MomentFieldIndex d)) (b : MomentBatch) (h : b.schema = s) :
    b.pairRows s features = b.units.map (List.map (momentPairLift (fun k j => k[j]?.getD 0) features)) := by
  rw [← b.mapUnitRows_eq, pairRows]
  exact congrArg b.mapUnitRows (funext (b.pairAt_eq s features h))

def MomentBatch.lagRows {d : MomentFieldDomain} (s : MomentInputSchema)
    (features : Array (MomentFieldIndex d)) (b : MomentBatch) (time slots : Nat) : List (List MomentLagRow) :=
  let observe := b.pairAt s features
  b.mapUnitRows fun row => (b.keyAt row time slots,observe row)

theorem MomentBatch.lagRows_eq {d : MomentFieldDomain} (s : MomentInputSchema)
    (features : Array (MomentFieldIndex d)) (b : MomentBatch) (h : b.schema = s) (time slots : Nat) :
    b.lagRows s features time slots = b.units.map (momentLagLift time slots features) := by
  unfold lagRows momentLagLift
  rw [← b.mapUnitRows_eq]
  apply congrArg (b.mapUnitRows (A := MomentLagRow))
  funext row
  rw [b.keyAt_eq,b.pairAt_eq s features h]

end OpenDP
