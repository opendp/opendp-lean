module

public import OpenDP.Transformations.MomentBatchPair
public import OpenDP.Transformations.MomentTemporal
public import OpenDP.Transformations.TorchMoments
import all Init.Data.FloatArray.Basic

@[expose] public section

namespace OpenDP

set_option warningAsError true

open TorchLean

/-- Native calendar lag over exact slot keys and arbitrary row references.
The contraction keeps every public slot pair, including zero operands for
unoccupied or duplicate slots, so the binary64 addition tree is unchanged. -/
def momentCalendarLagIndexed {A : Type} {p q : Nat} (slots lag : Nat)
    (m : MomentSlotIndex A) (left : Option A → Fin p → Float)
    (right : Option A → Fin q → Float) : Tensor Float [p,q] :=
  torchCrossMomentsIndexed (n := slots-lag)
    (fun i => left (momentSlotLookup m i.val))
    (fun i => right (momentSlotLookup m (i.val+lag)))

theorem momentCalendarLagIndexed_get {A : Type} {p q : Nat} (slots lag : Nat)
    (xs : List (Nat × A)) (row : A → Array FloatArray) (zero : Array FloatArray)
    (left : Array FloatArray → Fin p → Float) (right : Array FloatArray → Fin q → Float)
    (i : Fin p) (j : Fin q) :
    Tensor.get2 (momentCalendarLagIndexed slots lag (momentSlotIndex xs)
      (fun r => left ((r.map row).getD zero)) (fun r => right ((r.map row).getD zero))) i j =
    Tensor.get2 (torchCrossMoments (fun r => left r.1) (fun r => right r.2)
      ((List.range (slots-lag)).map fun k =>
        (momentCalendarSlot zero (xs.map fun (t,r) => (t,row r)) k,
         momentCalendarSlot zero (xs.map fun (t,r) => (t,row r)) (k+lag)))) i j := by
  rw [momentCalendarLagIndexed,torchCrossMomentsIndexed_get,torchCrossMoments_get]
  unfold nativeMomentCoordinate nativeMomentCoordinateArray
  apply momentPairwiseFold_congr (by simp)
  intro a
  simp only [List.getElem_toArray,List.getElem_map,List.getElem_range,momentCalendarSlot,
    ← momentSlotLookup_eq,momentSlotLookup_map]
  rfl

theorem MomentBatchUnitReader.calendarRowRefs_eq {d : MomentGroupedDomain (List Nat)} (b : MomentBatch)
    (p : MomentPersonCalendar d) (r : MomentBatchUnitReader p.domain.row) :
    (b.mapUnitRows (fun row => (b.keyAt row p.time p.slots,row))).map
      (List.map (fun (k,row) => (k,r.fields row))) = (r.units b).map p.project := by
  unfold MomentPersonCalendar.project MomentBatchUnitReader.units
  simp only [MomentBatch.mapUnitRows,List.map_map,Function.comp_def,MomentBatch.keyAt_eq]

theorem MomentBatch.calendarRowRefs_eq {d : MomentGroupedDomain (List Nat)} (b : MomentBatch)
    (p : MomentPersonCalendar d) :
    (b.mapUnitRows (fun row => (b.keyAt row p.time p.slots,row))).map
      (List.map (fun (k,row) => (k,b.fieldsAt row))) = b.units.map p.project := by
  have h := MomentBatchUnitReader.calendarRowRefs_eq b p (b.unitReader p.domain.row)
  rw [MomentBatch.unitReader_units] at h
  exact h

/-- Native lag per person. The slot index stores only source row numbers;
only the two contraction operands read the numeric buffer. -/
def MomentBatchUnitReader.calendarLagGrams {d : MomentGroupedDomain (List Nat)} (b : MomentBatch)
    (p : MomentPersonCalendar d) (reader : MomentBatchUnitReader p.domain.row)
    (left right : Fin p.domain.row.fields.size) (lag : Nat) :
    List (Tensor Float [(p.domain.row.fields[left.val]'left.isLt).width,
                        (p.domain.row.fields[right.val]'right.isLt).width]) :=
  let zero := momentCalendarZero p.domain
  let read := fun (f : Fin p.domain.row.fields.size) (r : Option Nat)
      (j : Fin (p.domain.row.fields[f.val]'f.isLt).width) =>
    match r with
    | none => momentFieldCoordinate p.domain.row zero ⟨f,j⟩
    | some row => reader.read row ⟨f,j⟩
  (b.mapUnitRows (fun row => (b.keyAt row p.time p.slots,row))).map fun xs =>
    momentCalendarLagIndexed p.domain.slots lag (momentSlotIndex xs) (read left) (read right)

def MomentBatch.calendarLagGrams {d : MomentGroupedDomain (List Nat)} (b : MomentBatch)
    (p : MomentPersonCalendar d) (left right : Fin p.domain.row.fields.size) (lag : Nat) :=
  MomentBatchUnitReader.calendarLagGrams b p (b.unitReader p.domain.row) left right lag

theorem MomentBatchUnitReader.calendarLagGrams_get {d : MomentGroupedDomain (List Nat)} (b : MomentBatch)
    (p : MomentPersonCalendar d) (reader : MomentBatchUnitReader p.domain.row)
    (left right : Fin p.domain.row.fields.size) (lag : Nat)
    (i : Fin (p.domain.row.fields[left.val]'left.isLt).width)
    (j : Fin (p.domain.row.fields[right.val]'right.isLt).width) :
    (calendarLagGrams b p reader left right lag).map (fun g => Tensor.get2 g i j) =
    ((reader.units b).map p.project).map fun xs =>
      let zero := momentCalendarZero p.domain
      let pairs := (List.range (p.domain.slots-lag)).map fun k =>
        (momentCalendarSlot zero xs k,momentCalendarSlot zero xs (k+lag))
      Tensor.get2 (torchCrossMoments
        (fun r a => momentFieldCoordinate p.domain.row r.1 ⟨left,a⟩)
        (fun r c => momentFieldCoordinate p.domain.row r.2 ⟨right,c⟩) pairs) i j := by
  dsimp only [calendarLagGrams]
  rw [← calendarRowRefs_eq b p reader,List.map_map,List.map_map]
  apply List.map_congr_left
  intro xs _
  dsimp only [Function.comp_def]
  have h (f : Fin p.domain.row.fields.size) :
      (fun (r : Option Nat) (a : Fin (p.domain.row.fields[f.val]'f.isLt).width) =>
        match r with
        | none => momentFieldCoordinate p.domain.row (momentCalendarZero p.domain) ⟨f,a⟩
        | some row => reader.read row ⟨f,a⟩) =
      (fun r a => momentFieldCoordinate p.domain.row ((r.map reader.fields).getD
        (momentCalendarZero p.domain)) ⟨f,a⟩) := by
    funext r a
    cases r with
    | none => rfl
    | some row => exact reader.sound row ⟨f,a⟩
  rw [h left,h right]
  exact momentCalendarLagIndexed_get p.domain.slots lag xs reader.fields (momentCalendarZero p.domain)
    (fun r a => momentFieldCoordinate p.domain.row r ⟨left,a⟩)
    (fun r c => momentFieldCoordinate p.domain.row r ⟨right,c⟩) i j

theorem MomentBatchUnitReader.calendarNativeLag_eq {d : MomentGroupedDomain (List Nat)} (b : MomentBatch)
    (p : MomentPersonCalendar d) (reader : MomentBatchUnitReader p.domain.row) (l : CalendarNativeLag p.domain) :
    l.finish (calendarLagGrams b p reader l.left l.right l.lag) = l.run ((reader.units b).map p.project) := by
  unfold CalendarNativeLag.run CalendarNativeLag.finish
  rw [torchMoments_eq,torchMoments_eq]
  apply congrArg Array.ofFn
  funext i
  change nativeMomentCoordinate _ _ = nativeMomentCoordinate _ _
  simpa only [nativeMomentCoordinate_map,id_eq] using
    congrArg (nativeMomentCoordinate id) (calendarLagGrams_get b p reader l.left l.right l.lag
      (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

def calendarOccupiedRefs {A : Type} (slots : Nat) (xs : List (Nat × A)) : List A :=
  let m := momentSlotIndex xs
  (List.range slots).filterMap (momentSlotLookup m)

theorem calendarOccupiedRefs_map {A : Type} (slots : Nat) (f : A → Array FloatArray)
    (xs : List (Nat × A)) :
    (calendarOccupiedRefs slots xs).map f =
      momentCalendarOccupied slots (xs.map fun (k,r) => (k,f r)) := by
  unfold calendarOccupiedRefs momentCalendarOccupied momentCalendarSlots
  simp only [List.map_filterMap,List.filterMap_map,Function.comp_def,← momentSlotLookup_eq,
    momentSlotLookup_map,id_eq]

def MomentBatch.calendarOccupiedRows {d : MomentGroupedDomain (List Nat)}
    (b : MomentBatch) (p : MomentPersonCalendar d) : List (List Nat) :=
  (b.mapUnitRows (fun r => (b.keyAt r p.time p.slots,r))).map (calendarOccupiedRefs p.domain.slots)

theorem MomentBatchUnitReader.runCalendarOccupied_eq {d : MomentGroupedDomain (List Nat)}
    (b : MomentBatch) (p : MomentPersonCalendar d) (reader : MomentBatchUnitReader p.domain.row)
    (o : CalendarNativeOccupied p.domain) :
    o.run reader.read (b.calendarOccupiedRows p) =
      o.reference (((reader.units b).map p.project).map (momentCalendarOccupied p.domain.slots)) := by
  rw [show reader.read = fun row i => momentFieldCoordinate p.domain.row (reader.fields row) i from
    funext fun row => funext (reader.sound row), ← o.map_eq, ← calendarRowRefs_eq b p reader]
  simp only [MomentBatch.calendarOccupiedRows,List.map_map,Function.comp_def,calendarOccupiedRefs_map]

def MomentBatch.calendarSlotRows {d : MomentGroupedDomain (List Nat)}
    (b : MomentBatch) (p : MomentPersonCalendar d) : List (Nat → Option Nat) :=
  (b.mapUnitRows (fun row => (b.keyAt row p.time p.slots,row))).map fun xs =>
    momentSlotLookup (momentSlotIndex xs)

def MomentBatchUnitReader.runCalendarSlot {d : MomentGroupedDomain (List Nat)}
    (p : MomentPersonCalendar d) (reader : MomentBatchUnitReader p.domain.row)
    (run : CalendarSlotRun p.domain) (refs : List (Nat → Option Nat)) : List Float :=
  let zero := momentCalendarZero p.domain
  run (fun r i => match r with
    | none => momentFieldCoordinate p.domain.row zero i
    | some row => reader.read row i) refs

theorem MomentBatchUnitReader.runCalendarSlot_eq {d : MomentGroupedDomain (List Nat)} (b : MomentBatch)
    (p : MomentPersonCalendar d) (reader : MomentBatchUnitReader p.domain.row)
    (block : CertifiedCalendarBlock p.domain) (run) (_h : block.nativeSlot = some run) :
    runCalendarSlot p reader run.val (b.calendarSlotRows p) = block.unit.run ((reader.units b).map p.project) := by
  dsimp only [runCalendarSlot,MomentBatch.calendarSlotRows]
  rw [← calendarRowRefs_eq b p reader]
  have hr : (fun r i => match r with
    | none => momentFieldCoordinate p.domain.row (momentCalendarZero p.domain) i
    | some row => reader.read row i) =
    (fun (r : Option Nat) i => momentFieldCoordinate p.domain.row
      ((r.map reader.fields).getD (momentCalendarZero p.domain)) i) := by
    funext r i
    cases r with
    | none => rfl
    | some row => exact reader.sound row i
  rw [hr]
  apply run.property
  intro xs k
  simp only [momentCalendarSlot,← momentSlotLookup_eq,momentSlotLookup_map]

def calendarBlockHasIndexedRun {d : MomentCalendarDomain} (b : CertifiedCalendarBlock d) : Bool :=
  b.nativeLag.isSome || b.nativeOccupied.isSome || b.nativeSlot.isSome

/-- Binding checks indexed execution for every block before accessing private input.
    The logical projection is used only in the equality proof. -/
def MomentBatchUnitReader.runCalendarBlocks {d : MomentGroupedDomain (List Nat)} (b : MomentBatch)
    (p : MomentPersonCalendar d) (reader : MomentBatchUnitReader p.domain.row)
    (blocks : List (CertifiedCalendarBlock p.domain)) (_checked : blocks.all calendarBlockHasIndexedRun = true) :
    Array Float :=
  let occupied := Thunk.mk fun _ => b.calendarOccupiedRows p
  let slots := Thunk.mk fun _ => b.calendarSlotRows p
  (blocks.flatMap fun block => match block.nativeLag,block.nativeOccupied,block.nativeSlot with
    | some l,_,_ => (l.val.finish (calendarLagGrams b p reader l.val.left l.val.right l.val.lag)).toList
    | none,some o,_ => (o.val.run reader.read occupied.get).toList
    | none,none,some r => runCalendarSlot p reader r.val slots.get
    | none,none,none => []).toArray

theorem MomentBatchUnitReader.runCalendarBlocks_eq {d : MomentGroupedDomain (List Nat)} (b : MomentBatch)
    (p : MomentPersonCalendar d) (reader : MomentBatchUnitReader p.domain.row)
    (blocks : List (CertifiedCalendarBlock p.domain))
    (h : blocks.all calendarBlockHasIndexedRun = true) :
    runCalendarBlocks b p reader blocks h =
      ((CertifiedUnitBlock.concat (blocks.map CertifiedCalendarBlock.unit)).run
        ((reader.units b).map p.project)).toArray := by
  change _ = ((blocks.map CertifiedCalendarBlock.unit).flatMap
    (fun block => block.run ((reader.units b).map p.project))).toArray
  rw [List.flatMap_map]
  unfold runCalendarBlocks
  apply congrArg List.toArray
  apply List.flatMap_congr
  intro block hb
  have hrun := List.all_eq_true.mp h block hb
  split
  · rename_i l _
    rw [calendarNativeLag_eq]
    exact l.property _
  · rename_i o _ _
    change (o.val.run reader.read (b.calendarOccupiedRows p)).toList = _
    rw [runCalendarOccupied_eq]
    exact o.property _
  · rename_i r _ _ hr
    exact runCalendarSlot_eq b p reader block r hr
  · rename_i hlag hoccupied hslot
    simp [calendarBlockHasIndexedRun,hlag,hoccupied,hslot] at hrun

def MomentPersonCalendar.programWithReader? {d : MomentGroupedDomain (List Nat)}
    (p : MomentPersonCalendar d) (blocks : List (CertifiedCalendarBlock p.domain)) :
    Option ((program : MomentDatasetProgram d) ×
      {run : MomentBatch → MomentBatchUnitReader p.domain.row → Array Float //
        ∀ b reader, run b reader = (program.compute (reader.units b)).val}) :=
  if hrun : blocks.all calendarBlockHasIndexedRun = true then
    match h : p.program? blocks with
    | none => none
    | some program => some ⟨program,⟨fun b reader => MomentBatchUnitReader.runCalendarBlocks b p reader blocks hrun,
      fun b reader => by
        unfold MomentPersonCalendar.program? at h
        change MomentBatchUnitReader.runCalendarBlocks b p reader blocks hrun = _
        rw [CertifiedUnitBlock.toDatasetProgram_compute h,MomentBatchUnitReader.runCalendarBlocks_eq b p reader blocks hrun]
        rfl⟩⟩
  else none

def MomentPersonCalendar.programWithBatch? {d : MomentGroupedDomain (List Nat)}
    (p : MomentPersonCalendar d) (blocks : List (CertifiedCalendarBlock p.domain)) :
    Option ((program : MomentDatasetProgram d) ×
      {run : MomentBatch → Array Float // ∀ b, run b = (program.compute b.units).val}) := do
  let ⟨p,run⟩ ← p.programWithReader? blocks
  return ⟨p,⟨fun b => run.val b (b.unitReader _),fun b => by simpa using run.property b (b.unitReader _)⟩⟩

/-- Cache each complete window's source row numbers, not its numeric fields.
    The reducer reads requested operands directly from the original batch. -/
def MomentBatch.windowPairRows {d : MomentGroupedDomain (List Nat)} (b : MomentBatch)
    (p : MomentPersonCalendar d) (w : MomentWindow) (refs : Array (MomentWindowField p.domain.row w))
    (features : Array (MomentFieldIndex (w.fields refs))) : List (List MomentPairObservation) :=
  let slices := b.schema.fieldSlices
  let buf := b.numeric.buffer
  let width := b.schema.numericWidth
  (b.mapUnitRows (fun row => (b.keyAt row p.time p.slots,row))).map fun xs =>
    let m := momentSlotIndex xs
    (w.targets p.slots m).map fun t =>
      let sources := refs.map fun r => (r.field.val,momentSlotLookup m (t-r.offset))
      ⟨fun _ => 0, fun j => if h : j < features.size then
        let i := features[j]
        let value := match sources[i.1.val]? with
          | some (f,some row) => momentPackedCoordinate slices buf (row*width) f i.2
          | _ => 0
        (decodeFloat value).getD 0
      else 0⟩

theorem MomentBatch.windowPairRows_eq {d : MomentGroupedDomain (List Nat)} (b : MomentBatch)
    (p : MomentPersonCalendar d) (w : MomentWindow) (refs : Array (MomentWindowField p.domain.row w))
    (features : Array (MomentFieldIndex (w.fields refs))) :
    b.windowPairRows p w refs features = (b.units.map (w.align p.slots refs ∘ p.project)).map
      (List.map (momentPairLift (fun _ _ => 0) features)) := by
  dsimp only [windowPairRows]
  rw [show b.units.map (w.align p.slots refs ∘ p.project) =
    (b.units.map p.project).map (w.align p.slots refs) by rw [List.map_map], ← b.calendarRowRefs_eq p]
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro xs _
  dsimp only [MomentWindow.align]
  rw [w.targets_map,List.map_map]
  apply List.map_congr_left
  intro t _
  dsimp only [Function.comp,momentPairLift]
  congr 1
  funext j
  by_cases hj : j < features.size
  · simp only [dite_eq_left hj,momentFieldCoordinate,momentField,Array.getElem?_map]
    cases hr : refs[(features[j]).1.val]? with
    | none => simp [momentRowCoordinate,FloatArray.get?,FloatArray.empty,FloatArray.size,FloatArray.emptyWithCapacity]
    | some r =>
      simp only [Option.map_some,momentSlotLookup_map]
      cases momentSlotLookup (momentSlotIndex xs) (t-r.offset) with
      | none => simp [momentRowCoordinate,FloatArray.get?,FloatArray.empty,FloatArray.size,FloatArray.emptyWithCapacity]
      | some row =>
        change _ = (decodeFloat (momentRowCoordinate (momentField (b.fieldsAt row) r.field) _)).getD 0
        exact congrArg (fun x => (decodeFloat x).getD 0) (momentFieldsAt_coordinate _ _ _ _ _).symm
  · simp [hj]

end OpenDP
