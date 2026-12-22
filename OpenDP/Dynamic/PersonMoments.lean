module

public import OpenDP.Dynamic.RowMoments
public import OpenDP.Transformations.MomentBatchTemporal
public import OpenDP.Transformations.MomentBatchKeys
public import OpenDP.Transformations.MomentLagJoint

@[expose] public section

set_option warningAsError true

namespace OpenDP.Dynamic

local instance personMomentsDomain (k : SpaceKey) : Domain k.D := k.domainInst
local instance personMomentsMetric (k : SpaceKey) : Metric k.M := k.metricInst
local instance personMomentsSpace (k : SpaceKey) : @MetricSpace k.D k.M k.domainInst k.metricInst := k.spaceInst

open FloatLib.Floats.Formats.BinaryInterchange

/-- Original requests specify signed axes or unscaled occupied scatter
    (within, between, both, or their sum). Each logical row is a short
    sum of exact calendar atoms, independent of the selected encoding. -/
def calendarLogicalCoordinates? (d : MomentCalendarDomain) (v : Value) :
    Option (List (List (CalendarViewAtom d))) := do
  match ← (← v.first).as .nat with
  | 5 =>
    let (l,r,h,reverse) ← calendarLagRequest? d v
    return (calendarLagCoordinates d l r h reverse).map (fun c => [.lag c])
  | 12 =>
    let [arg] ← momentArgs? 1 (← v.second) | none
    let mode::fields ← arg.as .natList | none
    if fields.isEmpty then none else
    let fields ← fields.mapM fun i =>
      if h : i < d.row.fields.size then some (⟨i,h⟩ : Fin d.row.fields.size) else none
    let groups ← match mode with
      | 0 => some [[false],[true]]
      | 1 => some [[false]]
      | 2 => some [[true]]
      | 3 => some [[false,true]]
      | _ => none
    let indices := fields.flatMap (momentFieldChoices d.row)
    return groups.flatMap fun modes => indices.flatMap fun a => indices.map fun b =>
      modes.map fun k => .centered (CalendarCenteredCoordinate.normalize ⟨k,a,b⟩)
  | _ => none

/-- Offsets and exact inverse scales come from the actual physical
    blocks. No second native compilation or host-side width inference. -/
def checkCalendarMomentViews? (d : MomentCalendarDomain)
    (blocks : List (CertifiedCalendarBlock d)) (logical : List Value) :
    Option (List (List (List (Nat × Rat)))) := do
  let layout ← calendarViewLayout? blocks
  let physical := layout.terms.toArray
  let mut offsets : Std.HashMap (Nat × Nat × Nat × Nat × Nat × Nat) Nat := {}
  for i in [:physical.size] do
    let (a,q) ← physical[i]?
    if q != 0 then offsets := offsets.insert a.key i
  logical.mapM fun r => do
    let rows ← calendarLogicalCoordinates? d r
    rows.mapM fun row => do
      let cert ← certifyCalendarView? physical (fun a => offsets[a.key]?) row
      return cert.weights.map (fun (i,q) => (i.val,q))

/-- Literal (including explicitly scaled) requests are compiled from the
    logical input itself. Their identity rows span the actual block. -/
def compileCheckedCalendarViews? (d : MomentCalendarDomain) (physical logical : List Value)
    (person : Bool := false) :
    Option (List (CertifiedCalendarBlock d) × List (List (List (Nat × Rat)))) := do
  let kinds ← logical.mapM fun r => do (← r.first).as .nat
  let isView (k : Nat) := k == 5 || k == 12
  let shared := (logical.zip kinds).filterMap fun (r,k) => if isView k then some r else none
  let bs ← compileCalendarMomentList? d physical
  let mut blocks := bs.flatten.toArray
  let mut checked ← checkCalendarMomentViews? d bs.flatten shared
  let mut offset := (blocks.map fun b => b.unit.coordinates.length).sum
  let mut views := #[]
  for (r,k) in logical.zip kinds do
    if isView k then
      let w::ws := checked | none
      checked := ws
      views := views.push w
    else
      if person && !(k == 6 || k == 7 || k == 10) then none else
      let added ← compileCalendarMomentList? d [r]
      let width := (added.flatten.map fun b => b.unit.coordinates.length).sum
      views := views.push ((List.range width).map fun i => [(offset+i,1)])
      blocks := blocks ++ added.flatten.toArray
      offset := offset+width
  return (blocks.toList,views.toList)

/-- A grouped reduction uses the same scalar field order as product blocks. -/
def momentReductionFeatures (d : MomentFieldDomain) : Array (MomentFieldIndex d) :=
  ((List.ofFn (fun i : Fin d.fields.size =>
    List.ofFn (fun j : Fin (d.fields[i.val]'i.isLt).width => (⟨i,j⟩ : MomentFieldIndex d)))).flatten).toArray

def momentReductionGroup? (v : Value) : Option MomentPairGroup := do
  let [kind,index] ← v.as .natList | none
  match kind with
  | 0 => some .all
  | 1 => some (.key index)
  | 2 => some .privacyUnit
  | 3 => some .singleton
  | _ => none

def momentReductionTerm? (v : Value) : Option MomentPairTerm := do
  let [outer,inner,left,right,coefficient] ← momentArgs? 5 v | none
  let g ← momentReductionGroup? outer
  let h ← momentReductionGroup? inner
  let l ← left.as .natList
  let r ← right.as .natList
  let q ← momentViewCoefficient? coefficient
  return ⟨g,h,l,r,q⟩

def compileMomentReductions? (rs : List Value) : Option (Array MomentPairRequest) := do
  let logical ← rs.mapM fun r => do
    if (← (← r.first).as .nat) != 11 then none else
    let [terms] ← momentArgs? 1 (← r.second) | none
    let count ← (← terms.first).as .nat
    let ts ← momentArgs? count (← terms.second)
    ts.mapM momentReductionTerm?
  return logical.toArray

def momentReductionIdentity (logical : Array MomentPairRequest) :
    CertifiedMomentPairLayout logical :=
  ⟨logical,fun i => ⟨[(i,1)],by intro n d; simp⟩⟩

def momentPrecisionGroups {R S : Type} [DecidableEq S] (physical : Array R) (signature : R → S) :
    List (List (R × Nat)) :=
  let indexed := physical.toList.zipIdx
  ((physical.toList.map signature).eraseDups).map fun s => indexed.filter (fun r => signature r.1 == s)

/-- Optional public audit data: ordered physical indices, the certified
    insertion energy of their common block, and squared rounding error per
    coordinate from the enclosing final-rounding pass. -/
def momentPrecisionBlock (ids : List Nat) (energy errorSq : Rat) (magnitudes : List Rat := []) : Value :=
  .list #[.mk .natList ids, .mk .radius energy, .mk .radius errorSq,
    .list (magnitudes.map (.mk .radius ·)).toArray]

structure EqualityMomentProgram {K : Type} (d : MomentGroupedDomain K) (key : K → Nat → Nat) where
  program : MomentDatasetProgram d
  run : List (List MomentPairObservation) → FloatArray
  sound : ∀ xs, run (xs.map (List.map (momentPairLift key
    (momentReductionFeatures d.vector.elementDomain.vector.elementDomain.row)))) = ⟨(program.compute xs).val⟩

def compileEqualityMomentsProfileWithEval? {K : Type} (d : MomentGroupedDomain K)
    (keyCount : Option Nat) (key : K → Nat → Nat) (logical : Array MomentPairRequest) (views : Bool)
    (allocation : Option MomentPairAllocation) (profile : Bool) :
    Option (EqualityMomentProgram d key × List (List (Nat × Rat)) × List Value) := do
  let layout ← if views then compileMomentPairViews? logical allocation else some (momentReductionIdentity logical)
  let features := momentReductionFeatures d.vector.elementDomain.vector.elementDomain.row
  let t ← compileMomentReductionWithEval? d keyCount key features layout
  let rows := List.ofFn fun i : Fin logical.size =>
    (layout.views i).weights.map fun (j,q) => (j.val,q)
  let audit ← if profile then (momentPrecisionGroups layout.physical (momentPairJointSignature features)).flatMapM fun b => do
    let rs := b.map Prod.fst
    let scalar ← momentPairScalarEnergy? d keyCount key features rs
    let blocks := if (momentPairJointEnergy? d key features rs).any (·.sqBound ≤ scalar.sqBound) then [b]
      else b.map ([·])
    blocks.mapM fun b => do
      let e ← momentPairEnergy? d keyCount key features (b.map Prod.fst)
      let magnitudes := b.map fun (r,_) => (r.map fun t => |t.coefficient| *
        momentPairProductMagnitude (momentPairMagnitude features) (t.left++t.right)).sum
      pure (momentPrecisionBlock (b.map Prod.snd) e.sqBound
        (t.val.errorSq/(momentSqrtUpper t.val.width)^2) magnitudes)
    else some []
  return (⟨t.val,fun obs => ⟨(momentRoundVector (layout.protectedEncoding obs)).val⟩,
    fun xs => congrArg FloatArray.mk (t.property xs).symm⟩,rows,audit)

def packedUnitSchemaMatches (d : MomentGroupedDomain (List Nat)) (s : MomentInputSchema) : Bool :=
  let row := d.vector.elementDomain.vector.elementDomain
  s.fields == row.row.fields.toList.map (·.width) &&
    row.time.all (fun | .key col _ => s.discrete[col]? == some .index)

def compileEqualityMomentsProfile? {K : Type} (d : MomentGroupedDomain K)
    (keyCount : Option Nat) (key : K → Nat → Nat) (logical : Array MomentPairRequest) (views : Bool)
    (allocation : Option MomentPairAllocation) (profile : Bool) :
    Option (MomentDatasetProgram d × List (List (Nat × Rat)) × List Value) := do
  let (p,rows,audit) ← compileEqualityMomentsProfileWithEval? d keyCount key logical views allocation profile
  return (p.program,rows,audit)

def compileEqualityMoments? {K : Type} (d : MomentGroupedDomain K)
    (keyCount : Option Nat) (key : K → Nat → Nat) (logical : Array MomentPairRequest) (views : Bool)
    (allocation : Option MomentPairAllocation := none) :
    Option (MomentDatasetProgram d × List (List (Nat × Rat))) := do
  let (t,rows,_) ← compileEqualityMomentsProfile? d keyCount key logical views allocation false
  return (t,rows)

def momentUnitSpace? (s : PackedSpace) : Option (MomentGroupedDomain (List Nat) × Option MomentInputSchema) :=
  match s with
  | ⟨⟨.momentShared,.symmetric⟩,d,_,_⟩ => some (d,none)
  | ⟨⟨.momentBatch,.symmetric⟩,.units d schema,_,_⟩ => some (d,some schema)
  | _ => none

def ffiCompileMomentReductions? {K : Type} (d : MomentGroupedDomain K)
    (keyCount : Option Nat) (key : K → Nat → Nat) (rs : List Value) (views : Bool) :
    Option (MomentDatasetProgram d × List (List (Nat × Rat))) := do
  compileEqualityMoments? d keyCount key (← compileMomentReductions? rs) views

/-- Compile all grouped reductions into one checked moment program.
    Grouped product syntax is lowered to the same sparse pair requests. -/
def ffiCompileGroupedMomentRequests? {A : Type} (d : MomentGroupedDomain A)
    (keyCount : Option Nat) (key : A → Nat → Nat) (requests : Value) (views : Bool) :
    Option (Transformation (MomentGroupedDomain A) SymmetricDistance
      FloatArrayDomain (L2Distance Rat) × Option Value) := do
  let count ← (← requests.first).as .nat
  if count == 0 then none else
  let rs ← momentArgs? count (← requests.second)
  let (p,vs) ← ffiCompileMomentReductions? d keyCount key rs views
  return (← p.toTransformation?,if views then some (.list (vs.map momentSparseRowValue).toArray) else none)

def momentRequestKind? (v : Value) : Option Nat := do
  (← v.first).as .nat

def personCalendarPhysicalRequest? (d : MomentCalendarDomain) (r : Value) : Option Value := do
  match ← momentRequestKind? r with
  | 5 =>
    let (l,r,h,rev) ← calendarLagRequest? d r
    let axes := if rev then [r.val,l.val,h] else [l.val,r.val,h]
    return .product (.mk .nat 5) (.product (.mk .natList axes) (.mk .nat 0))
  | 4 | 6 | 7 | 10 => some r
  | _ => none

def personCalendarDirectIndices? (d : MomentCalendarDomain) (r : Value)
    (bs : List (CertifiedCalendarBlock d)) : Option (List Nat) := do
  if (← momentRequestKind? r) == 5 then
    let checked ← checkCalendarMomentViews? d bs [r]
    let [rows] := checked | none
    rows.mapM fun row => do
      let [(i,q)] := row | none
      if q = 1 then some i else none
  else
    return List.range ((bs.map (fun b => b.unit.coordinates.length)).sum)

inductive PersonMomentRequest
  | equality (request : MomentPairRequest)
  | lag (request : MomentLagRequest)
  | calendar (request : Value)

def personCovarianceComponent? (v : Value) : Option MomentPairComponent := do
  let [support,kernel] ← momentArgs? 2 v | none
  let code ← support.as .natList
  let support ← if code == [4,0] then some MomentPairSupport.lagOne
    else (momentReductionGroup? support).map MomentPairSupport.equality
  let count ← (← kernel.first).as .nat
  let terms ← momentArgs? count (← kernel.second)
  let terms ← terms.mapM fun t => do
    let [q,l,r] ← momentArgs? 3 t | none
    return (← momentViewCoefficient? q,← l.as .natList,← r.as .natList)
  return ⟨support,terms⟩

def personLagTerm? (v : Value) : Option (Rat × MomentLagAtom) := do
  let [key,divisor,left,right,coefficient] ← momentArgs? 5 v | none
  let key ← match ← key.as .natList with
    | [] => some none
    | [k] => some (some k)
    | _ => none
  let divisor ← match ← divisor.as .nat with
    | 0 => some MomentLagDivisor.none
    | 1 => some MomentLagDivisor.person
    | 2 => some MomentLagDivisor.key
    | _ => none
  return (← momentViewCoefficient? coefficient,⟨key,divisor,← left.as .natList,← right.as .natList⟩)

def personMomentRequests? (r : Value) : Option (List PersonMomentRequest) := do
  match ← momentRequestKind? r with
  | 11 =>
    let #[request] ← compileMomentReductions? [r] | none
    return [.equality request]
  | 13 =>
    let [terms] ← momentArgs? 1 (← r.second) | none
    let ts ← momentArgs? (← (← terms.first).as .nat) (← terms.second)
    return [.lag (← ts.mapM personLagTerm?)]
  | 14 =>
    let [design,components] ← momentArgs? 2 (← r.second) | none
    let ws ← momentArgs? (← (← design.first).as .nat) (← design.second)
    let cs ← momentArgs? (← (← components.first).as .nat) (← components.second)
    let ws ← ws.mapM (fun w => w.as .natList)
    let cs ← cs.mapM personCovarianceComponent?
    if ws.isEmpty || cs.isEmpty then none else
    return (momentPairRegressionRequests ws cs).toList.map fun
      | .equality t => .equality t
      | .lag t => .lag t
  | _ => return [.calendar r]

def personScalarCalendarRequest? (d : MomentCalendarDomain) (r : Value) :
    Option (CalendarLagCoordinate d) := do
  if (← momentRequestKind? r) != 5 then none else
  let (l,r,h,rev) ← calendarLagRequest? d r
  let [c] := calendarLagCoordinates d l r h rev | none
  if c.scalarLagOne then some c else none

/-- Choose the executor from its public geometry. A one-coordinate
    calendar block can use the row cap without losing a joint field
    bound. On shorter calendars retain the existing whole-slot block. -/
def personSharedCalendarRequests? {d : MomentGroupedDomain (List Nat)} (p : MomentPersonCalendar d)
    (features : Array (MomentFieldIndex p.domain.row)) (rs : List Value)
    (lags : List MomentLagRequest) (sparse : Bool) : Option (List Value) := do
  let rs ← rs.mapM (personCalendarPhysicalRequest? p.domain)
  let rest := rs.filter (fun r => (personScalarCalendarRequest? p.domain r).isNone)
  if sparse then return rest
  let axes (c : CalendarLagCoordinate p.domain) := (c.left.1.val,c.right.1.val)
  let ordinary := rs.filterMap (personScalarCalendarRequest? p.domain)
  let reductions := lags.filterMap (momentLagScalarCoordinate? (d := p.domain) features ∘ momentLagCanonical)
  let ordered := ((ordinary ++ reductions).map axes).dedup.mergeSort
    (fun a b => decide (a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 ≤ b.2))
  return (ordered.map fun (l,r) =>
    Value.product (.mk .nat 5) (.product (.mk .natList [l,r,1]) (.mk .nat 0))) ++ rest

def personLowerScalarCalendar {d : MomentGroupedDomain (List Nat)} (p : MomentPersonCalendar d)
    (features : Array (MomentFieldIndex p.domain.row)) (r : PersonMomentRequest) : PersonMomentRequest :=
  match r with
  | .calendar v =>
    let lower := do
      let c ← personScalarCalendarRequest? p.domain v
      let seed ← momentLagCalendarSeed? p features (.lag c,1)
      return PersonMomentRequest.lag seed.request
    lower.getD r
  | _ => r

/-- Checked packed lag planning. The time slot still identifies a physical
index lane; only equality atoms use the logical key projection. Validate even
atoms removed by canonicalization, so a cancelled atom cannot hide a bad slot. -/
def compilePackedLagViews? (d : MomentGroupedDomain (List Nat)) (s : MomentInputSchema)
    (slots : List (List Nat)) (logical : Array MomentLagRequest) :
    Option (Transformation MomentBatchDomain SymmetricDistance FloatArrayDomain (L2Distance Rat) ×
      List (List (Nat × Rat))) := do
  if !packedUnitSchemaMatches d s then none else
  let ps ← s.keyProjections? slots
  let p ← momentPersonCalendar? d
  let features := momentReductionFeatures d.vector.elementDomain.vector.elementDomain.row
  if !logical.all (fun r => r.all (fun (_,a) =>
      a.valid features.size && a.key.all (fun j => j < ps.val.size))) then none else
  let layout ← compileMomentLagViews? logical #[] (momentLagScalarRepresentative (d := p.domain) features)
  let l ← compileMomentLagReductionWithEval? d features layout.physical (MomentKeyProjection.logicalKey ps.val)
  let t ← l.program.toTransformationWithEval?
  let rows := List.ofFn fun i : Fin logical.size =>
    (layout.views i).weights.map fun (j,q) => (j.val,q)
  let run b := ⟨l.run (b.projectedLagRows s ps.val features l.calendar.time l.calendar.slots)⟩
  return (MomentBatchDomain.liftUnitsWith s t.val run (fun b h => by
    dsimp only [run]
    rw [b.projectedLagRows_eq s ps.val features h,l.sound,t.property]),rows)

structure PersonMomentProgram (d : MomentGroupedDomain (List Nat)) where
  program : MomentDatasetProgram d
  batch : Option {run : MomentBatch → MomentBatchUnitReader d.vector.elementDomain.vector.elementDomain.row → FloatArray //
    ∀ b reader, run b reader = ⟨(program.compute (reader.units b)).val⟩} := none

def PersonMomentProgram.indexed? {d : MomentGroupedDomain (List Nat)}
    (p : PersonMomentProgram d) : Option (IndexedPersonMoments d) := do
  let ⟨run,sound⟩ ← p.batch
  return ⟨p.program,run,sound⟩

/-- Explicit custom requests over logical records can read their declared list
    positions. This input has no packed evaluator. -/
abbrev personKeyRead (keys : Option (Array MomentKeyProjection)) : List Nat → Nat → Nat :=
  keys.elim (fun k j => k[j]?.getD 0) MomentKeyProjection.logicalKey

def personPackedKey (keys : Array MomentKeyProjection) (b : MomentBatch) (row slot : Nat) : Nat :=
  (MomentKeyProjection.read? keys (fun j => b.keyAt row j 0) slot).getD 0

theorem personPackedKey_eq (keys : Array MomentKeyProjection) (b : MomentBatch) (row : Nat) :
    personPackedKey keys b row = MomentKeyProjection.logicalKey keys (b.keyedAt row).1 := by
  funext slot
  exact congrArg (·.getD 0) (b.projectedKey_eq keys row slot)

def personPairReader {d : MomentFieldDomain} (keys : Array MomentKeyProjection)
    (features : Array (MomentFieldIndex d)) (b : MomentBatch) (reader : MomentBatchUnitReader d) :=
  reader.pairRows b features (personPackedKey keys b)

theorem personPairReader_eq {d : MomentFieldDomain} (keys : Array MomentKeyProjection)
    (features : Array (MomentFieldIndex d)) (b : MomentBatch) (reader : MomentBatchUnitReader d) :
    personPairReader keys features b reader = (reader.units b).map
      (List.map (momentPairLift (MomentKeyProjection.logicalKey keys) features)) :=
  reader.pairRows_eq b features _ _ (personPackedKey_eq keys b)

def personLagReader {d : MomentFieldDomain} (keys : Array MomentKeyProjection)
    (features : Array (MomentFieldIndex d)) (b : MomentBatch) (reader : MomentBatchUnitReader d) (time slots : Nat) :=
  let observe := reader.observe features (personPackedKey keys b)
  b.mapUnitRows fun row => (b.keyAt row time slots,observe row)

theorem personLagReader_eq {d : MomentFieldDomain} (keys : Array MomentKeyProjection)
    (features : Array (MomentFieldIndex d)) (b : MomentBatch) (reader : MomentBatchUnitReader d) (time slots : Nat) :
    personLagReader keys features b reader time slots = (reader.units b).map
      (fun rows => momentLagLift time slots features rows (MomentKeyProjection.logicalKey keys)) := by
  simp only [personLagReader,momentLagLift,MomentBatchUnitReader.units,MomentBatch.mapUnitRows,List.map_map,
    Function.comp_def,reader.observe_eq b features _ _ (personPackedKey_eq keys b),b.keyAt_eq]

def personMomentProgramWithEval {d : MomentGroupedDomain (List Nat)}
    (features : Array (MomentFieldIndex d.vector.elementDomain.vector.elementDomain.row))
    (keys : Option (Array MomentKeyProjection))
    (pair : EqualityMomentProgram d (personKeyRead keys))
    (lag : MomentLagProgram d features (personKeyRead keys)) (calendar : MomentDatasetProgram d)
    (calendarRun : {f : MomentBatch → MomentBatchUnitReader d.vector.elementDomain.vector.elementDomain.row → Array Float //
      ∀ b reader, f b reader = (calendar.compute (reader.units b)).val}) :
    PersonMomentProgram d :=
  match keys with
  | none => ⟨(pair.program.append lag.program).append calendar,none⟩
  | some keys =>
    let pairFeatures := momentReductionFeatures d.vector.elementDomain.vector.elementDomain.row
    ⟨(pair.program.append lag.program).append calendar,some ⟨fun b reader => ⟨(pair.run (personPairReader keys pairFeatures b reader)).data ++
      lag.run (personLagReader keys features b reader lag.calendar.time lag.calendar.slots) ++ calendarRun.val b reader⟩,
      fun b reader => by
        dsimp only
        have pairSound := pair.sound (reader.units b)
        have lagSound := lag.sound (reader.units b)
        simp only [personKeyRead,Option.elim] at pairSound lagSound
        rw [personPairReader_eq,personLagReader_eq,pairSound,lagSound,calendarRun.property]
        rfl⟩⟩

abbrev PersonMomentViewRows := Array (Array (List (Nat × Rat)))

def personMomentViewRowsValue (rows : PersonMomentViewRows) : Value :=
  .list (rows.map fun group => .list (group.map momentSparseRowValue))

/-- All reductions operate on the same original person records. With no
    physical proposals, direct calls preserve request order by an isometric
    permutation. `some []` instead requests checked views without seeds. -/
def compilePersonMomentProgram? (d : MomentGroupedDomain (List Nat))
    (groups : List (List PersonMomentRequest)) (proposals : Option (List Value))
    (allocation : Option MomentPairAllocation := none) (profile : Bool := false)
    (keys : Option (Array MomentKeyProjection) := none) : Option (PersonMomentProgram d × Option PersonMomentViewRows × List Value) := do
  if keys.isSome && proposals.isNone then none else
  if groups.isEmpty then none else
  let calendar ← momentPersonCalendar? d
  let features := momentReductionFeatures d.vector.elementDomain.vector.elementDomain.row
  let sparse := d.vector.elementDomain.maxRows < calendar.slots-1
  let groups := if proposals.isSome && sparse then groups.map (List.map (personLowerScalarCalendar calendar features))
    else groups
  let workload := groups.flatten
  let pairRequests := workload.filterMap fun | .equality r => some r | _ => none
  let lagRequests := workload.filterMap fun | .lag r => some r | _ => none
  let calendarRequests := workload.filterMap fun | .calendar r => some r | _ => none
  let (pairEval,pairRows,pairAudit) ← compileEqualityMomentsProfileWithEval? d (keys.map (·.size))
    (personKeyRead keys) pairRequests.toArray proposals.isSome allocation profile
  let pair := pairEval.program
  if !lagRequests.all (fun r => r.all (fun (_,a) =>
      a.valid features.size && a.key.all (fun j => keys.all (fun ps => j < ps.size)))) then none else
  if let some rs := proposals then
    let physical ← personSharedCalendarRequests? calendar features rs lagRequests sparse
    let (blocks,checked) ← compileCheckedCalendarViews? calendar.domain physical calendarRequests true
    let ⟨p,calendarRun⟩ ← calendar.programWithReader? blocks
    let mut seeds : Array (Nat × MomentLagRequest) := #[]
    let mut offset := 0
    if !lagRequests.isEmpty then
      for b in blocks do
        if let some source := calendarViewLayout? [b] then
          let reusable := momentLagCalendarSeeds calendar features source
          seeds := seeds ++ reusable.map (fun s => (offset+s.1.val,s.2.request))
        offset := offset+b.unit.coordinates.length
    let proposals := seeds.map Prod.snd
    let layout ← compileMomentLagViews? lagRequests.toArray proposals
      (momentLagScalarRepresentative (d := calendar.domain) features)
    if layout.physical.extract 0 proposals.size != proposals then none else
    let lagEval ← compileMomentLagReductionWithEval? d features
      (layout.physical.extract proposals.size layout.physical.size) (personKeyRead keys)
    let lag := lagEval.program
    let mut lags ← (List.finRange lagRequests.toArray.size).mapM fun i =>
      (layout.views i).weights.mapM fun (j,q) => do
        if j.val < seeds.size then
          return (pair.width+lag.width+(← seeds[j.val]?).1,q)
        else
          return (pair.width+j.val-seeds.size,q)
    let mut rows := #[]
    let mut pairs := pairRows
    let mut calendars := checked
    for requests in groups do
      let mut group := #[]
      for request in requests do
        match request with
        | .equality _ =>
          let w::ws := pairs | none
          pairs := ws
          group := group.push w
        | .lag _ =>
          let w::ws := lags | none
          lags := ws
          group := group.push w
        | .calendar _ =>
          let w::ws := calendars | none
          calendars := ws
          group := group ++ (w.map (List.map fun (i,q) => (pair.width+lag.width+i,q))).toArray
      rows := rows.push group
    let lagAudit ← if profile then
      if h : ∀ f : Fin features.size, 0 ≤ momentFieldMagnitude calendar.domain.row features[f.val] then do
        let physical := layout.physical.extract proposals.size layout.physical.size
        (momentPrecisionGroups physical (momentLagJointSignature features)).mapM fun b => do
          let e ← momentLagEnergy? calendar features (momentPairMagnitude_nonneg features h) (b.map Prod.fst)
            (personKeyRead keys)
          pure (momentPrecisionBlock (b.map (pair.width+·.2)) e.sqBound (lag.errorSq/(momentSqrtUpper lag.width)^2))
      else none
      else some []
    let mut calendarAudit := []
    if profile then
      let mut first := pair.width+lag.width
      for b in blocks do
        let width := b.unit.coordinates.length
        calendarAudit := calendarAudit ++ [momentPrecisionBlock ((List.range width).map (first+·))
          b.unit.sqBound p.errorSq]
        first := first+width
    return (personMomentProgramWithEval features keys pairEval lagEval p calendarRun,
      some rows,pairAudit ++ lagAudit ++ calendarAudit)
  else
    let lag ← compileMomentLagReduction? d features lagRequests.toArray
    let physical ← calendarRequests.mapM (personCalendarPhysicalRequest? calendar.domain)
    let blocks ← compileCalendarMomentList? calendar.domain physical
    let orders ← (calendarRequests.zip blocks).mapM fun (r,bs) =>
      personCalendarDirectIndices? calendar.domain r bs
    let p ← calendar.program? blocks.flatten
    let mut ids := #[]
    let mut j := 0
    let mut k := pair.width
    let mut offset := pair.width+lag.width
    let mut orders := orders
    for request in workload do
      match request with
      | .equality _ =>
        ids := ids.push j
        j := j+1
      | .lag _ =>
        ids := ids.push k
        k := k+1
      | .calendar _ =>
        let order::rest := orders | none
        orders := rest
        ids := ids ++ (order.map (offset+·)).toArray
        offset := offset+order.length
    return (⟨← ((pair.append lag).append p).reorder? ids,none⟩,none,[])

def ffiCompilePersonMoments? (d : MomentGroupedDomain (List Nat)) (requests : Value)
    (logical : Option Value) : Option (MomentDatasetProgram d × Option Value) := do
  let physical ← momentRequestList? requests
  let original ← logical.elim (some physical) momentRequestList?
  let groups ← original.mapM personMomentRequests?
  let (p,vs,_) ← compilePersonMomentProgram? d groups (logical.map fun _ => physical)
  return (p.program,vs.map personMomentViewRowsValue)

def compileSharedEqualityViews? (d : MomentGroupedDomain (List Nat))
    (groups : List (List PersonMomentRequest)) (allocation : Option MomentPairAllocation) (profile : Bool)
    (keys : Option (Array MomentKeyProjection)) : Option (EqualityMomentProgram d (personKeyRead keys) × PersonMomentViewRows × List Value) := do
  let groups ← groups.mapM (List.mapM fun | .equality r => some r | _ => none)
  let (p,rows,audit) ← compileEqualityMomentsProfileWithEval? d (keys.map (·.size))
    (personKeyRead keys) groups.flatten.toArray true allocation profile
  let mut rest := rows
  let mut views := #[]
  for g in groups do
    views := views.push (rest.take g.length).toArray
    rest := rest.drop g.length
  return (p,views,audit)

def compileSharedPairViewsWithEval? (d : MomentGroupedDomain (List Nat))
    (groups : List (List PersonMomentRequest)) (allocation : Option MomentPairAllocation) (profile : Bool)
    (keys : Array MomentKeyProjection) : Option (IndexedPersonMoments d × PersonMomentViewRows × List Value) := do
  if d.vector.elementDomain.vector.elementDomain.time.isSome then
    let (p,vs,audit) ← compilePersonMomentProgram? d groups (some []) allocation profile (some keys)
    return (← p.indexed?, ← vs, audit)
  else
    let (p,views,audit) ← compileSharedEqualityViews? d groups allocation profile (some keys)
    let features := momentReductionFeatures d.vector.elementDomain.vector.elementDomain.row
    return (⟨p.program,fun b reader => p.run (personPairReader keys features b reader),fun b reader => by
      rw [personPairReader_eq]
      simpa only [personKeyRead,Option.elim] using p.sound (reader.units b)⟩,views,audit)

def compileSharedPairViews? (d : MomentGroupedDomain (List Nat))
    (groups : List (List PersonMomentRequest)) (allocation : Option MomentPairAllocation) (profile : Bool := false) :
    Option (MomentDatasetProgram d × Value × List Value) := do
  if d.vector.elementDomain.vector.elementDomain.time.isSome then
    let (p,views,audit) ← compilePersonMomentProgram? d groups (some []) allocation profile
    return (p.program,personMomentViewRowsValue (← views),audit)
  else
    let (p,views,audit) ← compileSharedEqualityViews? d groups allocation profile none
    return (p.program,personMomentViewRowsValue views,audit)

@[export odp_lean_compile_shared_pair_views]
def ffiCompileSharedPairViews (s : PackedSpace) (requests scaling : Value) (profile : UInt8) : Option Packed := do
  let ⟨⟨.momentShared,.symmetric⟩,d,_,_⟩ := s | none
  let groups ← (← momentRequestList? requests).mapM personMomentRequests?
  if profile > 1 || groups.isEmpty || groups.flatten.any (fun | .calendar _ => true | _ => false) then none else
  let allocation ← if let some g := scaling.as .f64Array then
      some (some (.physical (← g.data.mapM decodeFloat)))
    else if scaling.as .nat == some 0 then some none else do
      let ids ← (← scaling.first).as .natList
      let gain ← decodeFloat (← (← scaling.second).as .float)
      pure (some (.priority ids gain))
  let (p,rows,audit) ← compileSharedPairViews? d groups allocation (profile == 1)
  return packTransformation ⟨.momentShared,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ (← p.toTransformation?)
    (some (.product rows (.list audit.toArray)))

def ffiCalendarWorkload? (d : MomentCalendarDomain) (requests : Value) (logical : Option Value) :
    Option (List (CertifiedCalendarBlock d) × Option Value) := do
  match logical with
  | none =>
    let blocks ← compileCalendarMomentRequests? d requests
    return (blocks.flatten,none)
  | some logical =>
    let (blocks,rows) ← compileCheckedCalendarViews? d (← momentRequestList? requests)
      (← momentRequestList? logical)
    if blocks.isEmpty then none else
    return (blocks,some (.list (rows.map (fun r => .list (r.map momentSparseRowValue).toArray)).toArray))

/-- Compile the common ordered workload on its declared input geometry.
    Compose before numerical error accounting and noise calibration. -/
def ffiMakeMomentsWith (s : PackedSpace) (requests : Value)
    (logical : Option Value) (reductionViews : Bool := false) : Option Packed := do
  if let some (d,batch) := momentRowSpace? s then
    if logical.isSome || reductionViews then none else
    if d.vector.size.isSome && d.vector.size != some d.maxRows then none else
    let domain := d.vector.elementDomain
    let blocks := (← compileMomentRequests? domain requests).flatten
    let t ← makeCertifiedFieldBlocksWithEval? domain d.maxRows blocks d.vector.size.isSome
    return ← packRowMomentInput? d blocks (batch.elim .logical .batch) t.val t.property none none
  match s with
  | ⟨⟨.momentCalendar,.symmetric⟩,d,_,_⟩ =>
    if reductionViews then none else
    if d.vector.size.isSome && d.vector.size != some d.maxRows then none else
    let domain := d.vector.elementDomain
    let (bs,views) ← ffiCalendarWorkload? domain requests logical
    let t ← makeCertifiedUnitBlocks? domain d.maxRows
      (bs.map CertifiedCalendarBlock.unit) d.vector.size.isSome
    return packTransformation ⟨.momentCalendar,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t views
  | ⟨⟨.momentGroupedCalendar,.symmetric⟩,d,_,_⟩ =>
    if reductionViews then none else
    if d.vector.size.isSome then none else
    let domain := d.vector.elementDomain
    let (bs,views) ← ffiCalendarWorkload? domain.calendar requests logical
    let t ← makeGroupedCalendarBlocks? domain d.maxRows bs
    return packTransformation ⟨.momentGroupedCalendar,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t views
  | ⟨⟨.momentGrouped,.symmetric⟩,d,_,_⟩ =>
    if logical.isSome then none else
    let (t,views) ← ffiCompileGroupedMomentRequests? d (some 1) (fun k _ => k) requests reductionViews
    return packTransformation ⟨.momentGrouped,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t views
  | ⟨⟨.momentShared,.symmetric⟩,d,_,_⟩ =>
    let (t,views) ← if !reductionViews && d.vector.elementDomain.vector.elementDomain.time.isSome then do
        let (p,views) ← ffiCompilePersonMoments? d requests logical
        let t ← p.toTransformation?
        pure (t,views)
      else if logical.isSome then none else
        ffiCompileGroupedMomentRequests? d none (fun k j => k[j]?.getD 0) requests reductionViews
    return packTransformation ⟨.momentShared,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ t views
  | _ => none

@[export odp_lean_make_moments]
def ffiMakeMoments (s : PackedSpace) (requests : Value) : Option Packed := do
  if ((← requests.first).as .nat).isSome then
    ffiMakeMomentsWith s requests none
  else
    let [physical,logical] ← momentViewProposalArgs? 2 requests | none
    ffiMakeMomentsWith s physical (some logical)

@[export odp_lean_compile_reduction_views]
def ffiCompileReductionViews (s : PackedSpace) (requests : Value) : Option Packed :=
  ffiMakeMomentsWith s requests none true

/-- Verified whole-unit packing feeds the ordinary moment compiler. -/
def ffiMakeCalendarPackWith (s : PackedSpace) (occupancy : Bool) : Option Packed := do
  match s with
  | ⟨⟨.momentCalendar,.symmetric⟩,d,_,_⟩ =>
    if d.vector.size.isSome && d.vector.size != some d.maxRows then none else
    let t ← makeMomentCalendar? d.vector.elementDomain d.maxRows d.vector.size.isSome occupancy
    return packTransformation ⟨.momentCalendar,.symmetric⟩ ⟨.momentRows,.symmetric⟩ t
  | ⟨⟨.momentGroupedCalendar,.symmetric⟩,d,_,_⟩ =>
    if d.vector.size.isSome then none else
    let t ← makeGroupedMomentCalendar? d.vector.elementDomain d.maxRows occupancy
    return packTransformation ⟨.momentGroupedCalendar,.symmetric⟩ ⟨.momentRows,.symmetric⟩ t
  | _ => none

@[export odp_lean_make_calendar_pack]
def ffiMakeCalendarPack (s : PackedSpace) (mode : UInt8) : Option Packed :=
  if mode > 1 then none else ffiMakeCalendarPackWith s (mode == 1)

end OpenDP.Dynamic
