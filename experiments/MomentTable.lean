import OpenDP

/-!
Stage 1 carrier checks (MOMENT_MODEL_DESIGN.md, "Carrier").

The carrier is `MomentTableDomain`: a numeric tensor plus key columns, with
public invariants and no person structure. Its distance is a set of
(grouping, L0, L∞) bounds, as in OpenDP Polars. This file checks:

1. table membership agrees with the old `.rows` batch domain;
2. evaluation through `make_moment_table_rows ≫ fit` is bitwise equal to the
   old fit on the batch, and the map at `{∅: per_group k}` equals the old map
   at `k`;
3. bound derivation is sound on keyed fixtures (by computing the multiset
   symmetric difference explicitly);
4. `covers`, reading, rejecting an underivable bound set, and invariants.

Run with `lake env lean experiments/MomentTable.lean`.
-/

open OpenDP OpenDP.Dynamic

namespace MomentTableExperiment

def scalar (r : Rat) (nonneg : Bool := false) : L2FloatRowDomain := ⟨1,r,nonneg⟩

def wobble (i j : Nat) : Float :=
  let k := (i*7919 + j*104729 + 13) % 2001
  (k.toFloat - 1000) / 1000

def scaled (v : Array Float) (r : Float) : FloatArray :=
  let norm := Float.sqrt (v.foldl (fun s x => s + x*x) 0)
  if norm ≤ r then ⟨v⟩ else ⟨v.map (· * (r / norm) * 0.999)⟩

/-- Row-major numeric buffer for `count` rows inside each field's radius. -/
def numericFor (f : MomentFieldDomain) (count : Nat) (shift : Nat := 0) : FloatArray :=
  ⟨((List.range count).flatMap fun i =>
    (f.fields.mapIdx fun j fd =>
      let v := (Array.range fd.width).map fun k =>
        let x := wobble (i+shift) (10*j+k)
        if fd.nonnegative then x.abs else x
      (scaled v (momentDecodeRat fd.radius)).data.toList).toList.flatten).toArray⟩

/-- Key columns, column-major, as 64-bit little-endian two's complement words. -/
def keyBytes (cols : List (List Int)) : ByteArray :=
  cols.foldl (fun acc col => col.foldl (fun acc (k : Int) =>
    let w : UInt64 := if k ≥ 0 then k.toNat.toUInt64 else (0 : UInt64) - (-k).toNat.toUInt64
    (List.range 8).foldl (fun acc b => acc.push ((w >>> (8*b).toUInt64) &&& 0xff).toUInt8) acc) acc)
    ByteArray.empty

def bitsEq (a b : FloatArray) : Bool :=
  a.size == b.size && (a.data.zip b.data).all fun (x,y) => x.toBits == y.toBits

def linear (fields : MomentFieldDomain) (n : Nat) (fixed : Bool) (design : LinearFitDesign) : FitPlanLayout :=
  ⟨.linear ⟨momentDatasetDomain fields n fixed,design⟩,none,none⟩

structure Workload where
  label : String
  layout : Nat → Bool → FitPlanLayout
  /-- Public discrete roles of the packed schema (keys ride along, unused by the fit). -/
  roles : List Nat := []

def scalars (k : Nat) (r : Rat) : MomentFieldDomain := ⟨Array.replicate k (scalar r)⟩

def workloads : List Workload := [
  ⟨"scalar Gram, intercept", fun n f =>
    linear (scalars 5 1) n f ⟨[(4,0)],(List.range 4).map (fun j => [(j,0)]),true,none,false⟩, []⟩,
  ⟨"vector Gram + y², one equality key lane", fun n f =>
    linear ⟨#[⟨4,2,false⟩, scalar 1]⟩ n f ⟨[(1,0)],(List.range 4).map (fun j => [(0,j)]),true,none,true⟩, [0]⟩,
  ⟨"scalar Gram radius 2, no intercept, equality + index lanes", fun n f =>
    linear (scalars 4 2) n f ⟨[(3,0)],(List.range 3).map (fun j => [(j,0)]),false,none,false⟩, [0,1]⟩,
  ⟨"weighted Gram, weight ≤ 3", fun n f =>
    linear ⟨(scalars 4 1).fields.push (scalar 3 true)⟩ n f
      ⟨[(3,0)],(List.range 3).map (fun j => [(j,0)]),true,some (4,0),false⟩, []⟩,
  ⟨"clipped design (radius 2 of 4 scalars radius 10)", fun n f =>
    ⟨.linear ⟨momentDatasetDomain (scalars 5 10) n f,⟨[(4,0)],(List.range 4).map (fun j => [(j,0)]),true,none,false⟩⟩,
      some ⟨2,Array.replicate 4 0,Array.replicate 4 1⟩,none⟩, []⟩
]

def rowBound (k : Nat) : List MomentBound := [{lanes := [], perGroup := some k}]

structure Outcome where
  label : String
  fixed : Bool
  membership : List (String × Bool × Bool × Bool)  -- case, old invoke ok, table invoke ok, table member
  bitwise : Bool
  maps : List (Nat × Option Rat × Option Rat)

/-- One workload at `n` rows: the old batch fit and the bridged table fit. -/
def run (w : Workload) (n : Nat) (fixed : Bool) : Except String Outcome := do
  let l := w.layout n fixed
  let rows := l.inputDomain
  let some ⟨.momentBatch,bd⟩ := ffiDomainMomentBatch ⟨.momentRows,rows⟩ (.mk .natList w.roles) | throw "batch domain"
  let some ⟨.momentTable,td⟩ := ffiDomainMomentTable ⟨.momentRows,rows⟩ (.mk .natList w.roles) (.mk .natList [0])
    | throw "table domain"
  let some bs := makeSpace .momentBatch bd 7 | throw "batch space"
  let some ts := makeSpace .momentTable td 81 | throw "table space"
  let some p := ffiMakeFitLayout bs (fitPlanLayoutValue l) (linearTermsValue []) | throw "fit"
  let some bridge := ffiMakeMomentTableRows ts | throw "bridge"
  let c ← (bridge.chain p).mapError (fun _ => "chain")
  let fields := rows.vector.elementDomain
  let schema := td.schema
  let batch (count : Nat) (shift : Nat := 0) (numeric : Option FloatArray := none) : Option MomentBatch :=
    MomentBatch.decode? schema count ((numeric.getD (numericFor fields count shift)))
      (keyBytes (w.roles.map fun r => (List.range count).map fun (i : Nat) =>
        if r == 0 then (i : Int) - 3 else ((i % 4 : Nat) : Int))) none
  let outOfBound := (numericFor fields n).set! 0 1e6
  let cases : List (String × Option MomentBatch) :=
    [("n rows", batch n), ("n-1 rows", batch (n-1) 1), ("n+1 rows", batch (n+1) 2),
     ("empty", batch 0), ("field out of bound", batch n 0 (some outOfBound))]
  let membership := cases.map fun (name,b) => match b with
    | none => (name, false, false, false)
    | some b =>
      ((name, (p.invoke (.mk .momentBatch b)).toOption.isSome, (c.invoke (.mk .momentBatch b)).toOption.isSome,
        @decide _ (td.memberDecidable b)))
  let some b := batch n | throw "fixture"
  let old := (p.invoke (.mk .momentBatch b)).toOption.bind (·.as .f64Array)
  let new := (c.invoke (.mk .momentBatch b)).toOption.bind (·.as .f64Array)
  let bitwise := match old, new with | some a, some b => bitsEq a b | _, _ => false
  let maps := [1,2,3].map fun k =>
    (k, (p.map (.mk .nat k)).toOption.bind (·.as .radius),
     (c.map (.mk .momentBounds (rowBound k))).toOption.bind (·.as .radius))
  return ⟨w.label, fixed, membership, bitwise, maps⟩

/-! ### Keyed fixtures: lane 0 is an id (equality), lane 1 a period (index). -/

def keyedSchema : MomentInputSchema := ⟨[1],[.equality,.index],[]⟩

def keyedBatch (rows : List (Int × Nat × Float)) : Option MomentBatch :=
  MomentBatch.decode? keyedSchema rows.length ⟨(rows.map (·.2.2)).toArray⟩
    (keyBytes [rows.map (·.1), rows.map (fun r => (r.2.1 : Int))]) none

/-- A comparable form of a keyed row. -/
def rep (r : MomentKeyedRow) : List Nat × List (List UInt64) :=
  (r.1, r.2.toList.map (·.data.toList.map Float.toBits))

/-- `xs - ys` as multisets. -/
def msDiff (xs ys : List MomentKeyedRow) : List MomentKeyedRow :=
  (xs.foldl (fun (acc, rest) x =>
    match rest.findIdx? (rep · == rep x) with
    | some i => (acc, rest.eraseIdx i)
    | none => (acc ++ [x], rest)) ([], ys)).1

def symDiff (x y : MomentBatch) : List MomentKeyedRow :=
  msDiff x.keyedRows y.keyedRows ++ msDiff y.keyedRows x.keyedRows

def actualPerGroup (D : List MomentKeyedRow) (lanes : List Nat) : Nat :=
  (D.map (momentGroupCount lanes D)).foldl max 0

def holds (bs : List MomentBound) (D : List MomentKeyedRow) : Bool :=
  bs.all fun q =>
    q.perGroup.all (fun k => D.all fun r => momentGroupCount q.lanes D r ≤ k) &&
    q.groups.all (fun k => momentGroupsTouched q.lanes D ≤ k)

def groupings : List (List Nat) := [[], [0], [1], [0,1]]

/-- Derived bounds against the actual symmetric difference, for every grouping. -/
def derivedSound (bs : List MomentBound) (D : List MomentKeyedRow) : Bool :=
  (momentTotal? bs).all (D.length ≤ ·) &&
  groupings.all fun L =>
    (momentPerGroup? bs L).all (actualPerGroup D L ≤ ·) &&
    (momentGroups? bs L).all (momentGroupsTouched L D ≤ ·)

def base : List (Int × Nat × Float) :=
  [(-7,0,0.1),(-7,1,0.2),(-7,2,0.3),(2,0,0.4),(2,1,0.5),(5,0,0.6),(5,1,0.7),(5,2,0.8),(9,3,0.9)]

/-- (label, x, y): drop id -7 entirely; also change one of id 2's rows; replace one row; add one row. -/
def pairs : List (String × List (Int × Nat × Float) × List (Int × Nat × Float)) :=
  [("drop id -7 (3 rows)", base, base.filter (·.1 != -7)),
   ("drop id -7, change one row of id 2", base,
     (base.filter (·.1 != -7)).map fun r => if r == (2,1,0.5) then (2,1,-0.5) else r),
   ("replace one row", base, base.map fun r => if r == (9,3,0.9) then (9,3,0.0) else r),
   ("add one row", base, base ++ [(11,0,0.25)]),
   ("reorder only", base, base.reverse)]

def boundSets : List (String × List MomentBound) :=
  [("{∅: per_group 1}", rowBound 1),
   ("{∅: per_group 2}", rowBound 2),
   ("{id: L0 1, L∞ 3}", [{lanes := [0], groups := some 1, perGroup := some 3}]),
   ("{id: L0 2, L∞ 3}", [{lanes := [0], groups := some 2, perGroup := some 3}]),
   ("{id: L0 2, L∞ 3}, {id,period: L∞ 1}",
     [{lanes := [0], groups := some 2, perGroup := some 3}, {lanes := [0,1], perGroup := some 1}]),
   ("{id: L0 2, L∞ 3}, {∅: per_group 4}",
     [{lanes := [0], groups := some 2, perGroup := some 3}, {lanes := [], perGroup := some 4}])]

/-- Words for `odp_lean_value_moment_bounds`. -/
def boundWords (bs : List MomentBound) : List Nat :=
  bs.length :: bs.flatMap fun q =>
    q.lanes.length :: q.lanes ++ (q.groups.elim [0] ([1,·])) ++ (q.perGroup.elim [0] ([1,·])) ++
      [if q.exclusive then 1 else 0]

/-- A table space with two key columns (an id and a period). -/
def boundSpace : Option PackedSpace := do
  let rows := momentDatasetDomain (⟨#[scalar 1]⟩ : MomentFieldDomain) 6 false
  let ⟨.momentTable,td⟩ ← ffiDomainMomentTable ⟨.momentRows,rows⟩ (.mk .natList [0,1]) (.mk .natList [0]) | none
  makeSpace .momentTable td 81

def readWords (ws : List Nat) : Option Value := do ffiValueMomentBounds (← boundSpace) (.mk .natList ws)

def readBounds (bs : List MomentBound) : Option (List MomentBound) :=
  (readWords (boundWords bs)).bind (·.as .momentBounds)

def valid (bs : List MomentBound) : Bool :=
  ((readWords (boundWords bs)).map (Value.validDistance .momentBounds)).getD false

def neg (k : Nat) : Nat := 2^64 - k

/-- Closeness with exclusive groupings, decided on the least split: start
    from the smallest difference and move every unchanged row that shares an
    exclusive group with a changed row to both sides, until none is left. -/
def closeExclusive (bs : List MomentBound) (x y : MomentBatch) : Bool :=
  let c0 := msDiff x.keyedRows (msDiff x.keyedRows y.keyedRows)
  let shares (D : List MomentKeyedRow) (s : MomentKeyedRow) : Bool :=
    bs.any fun q => q.exclusive && D.any fun r => momentGroupKey q.lanes r.1 == momentGroupKey q.lanes s.1
  let (_,D) := (List.range (c0.length+1)).foldl (fun (c,D) _ =>
    let moved := c.filter (shares D)
    (c.filter (!shares D ·), D ++ moved ++ moved)) (c0, symDiff x y)
  holds bs D

def idBound (k : Nat) (exclusive : Bool) : List MomentBound :=
  [{lanes := [0], groups := some 1, perGroup := some k, exclusive}]

end MomentTableExperiment

open MomentTableExperiment in
#eval show IO Unit from do
  let mut failures := 0
  IO.println "## Row workloads: table vs old `.rows`"
  IO.println "| workload | fixed | membership (old/table/member) | bitwise | map k=1,2,3 (old = table) |"
  IO.println "|---|---|---|---|---|"
  for w in workloads do
    for fixed in [false,true] do
      match run w 8 fixed with
      | .error e => IO.println s!"| {w.label} | {fixed} | FAILED: {e} |"; failures := failures + 1
      | .ok o =>
        let agree := o.membership.all fun (_,a,b,c) => a == b && b == c
        let mapsOk := o.maps.all fun (_,a,b) => a.isSome && a == b
        unless agree && o.bitwise && mapsOk do failures := failures + 1
        let mem := ", ".intercalate (o.membership.map fun (n,a,b,c) => s!"{n}: {a}/{b}/{c}")
        let ms := ", ".intercalate (o.maps.map fun (_,a,b) =>
          s!"{(a.map momentDecodeRat).getD 0}{if a == b then "" else s!" ≠ {(b.map momentDecodeRat).getD 0}"}")
        IO.println s!"| {o.label} | {fixed} | {mem} | {o.bitwise} | {ms} |"
  IO.println ""
  IO.println "## Keyed fixtures: bounds on the explicit symmetric difference"
  IO.println "| pair | |D| | per bound set: holds (close), derived bounds sound |"
  IO.println "|---|---|---|"
  for (label,xs,ys) in pairs do
    let some x := keyedBatch xs | IO.println s!"| {label} | FIXTURE |"; failures := failures + 1
    let some y := keyedBatch ys | IO.println s!"| {label} | FIXTURE |"; failures := failures + 1
    let D := symDiff x y
    let cells := boundSets.map fun (bl,bs) =>
      let h := holds bs D
      let s := !h || derivedSound bs D
      (s, s!"{bl}: {h}{if s then "" else " UNSOUND"}")
    if cells.any (!·.1) then failures := failures + 1
    IO.println s!"| {label} | {D.length} | {"; ".intercalate (cells.map (·.2))} |"
  -- Expected closeness: a replacement is two changes on ∅; dropping id -7 is three rows in one id.
  let expect : List (Nat × Nat × Bool) :=
    [(2,0,false),(2,1,true),(0,2,true),(0,1,false),(1,3,true),(1,4,false),(3,0,true),(4,4,true)]
  for (pi,bi,e) in expect do
    let some (_,xs,ys) := pairs[pi]? | failures := failures + 1
    let some (_,bs) := boundSets[bi]? | failures := failures + 1
    let some x := keyedBatch xs | failures := failures + 1
    let some y := keyedBatch ys | failures := failures + 1
    if holds bs (symDiff x y) != e then
      IO.println s!"unexpected closeness: pair {pi}, bounds {bi}"; failures := failures + 1
  IO.println ""
  IO.println "## Derivation, reading and covers"
  let byId : List MomentBound := [{lanes := [0], groups := some 2, perGroup := some 3}]
  let checks : List (String × Bool) := [
    ("total from L0·L∞ = 6", momentTotal? byId == some 6),
    ("total from ∅ per_group = 4", momentTotal? (rowBound 4) == some 4),
    ("min over derivations = 4", momentTotal? (byId ++ rowBound 4) == some 4),
    ("per_group on finer {id,period} ≤ 3", momentPerGroup? byId [0,1] == some 3),
    ("per_group on coarser ∅ is the total 6", momentPerGroup? byId [] == some 6),
    ("L0 on coarser ∅ = 1", momentGroups? byId [] == some 1),
    ("L0 on {id} from {id,period} L0 5",
      momentGroups? [{lanes := [0,1], groups := some 5, perGroup := some 1}] [0] == some 5),
    ("L0 on finer {id,period} is the total 6", momentGroups? byId [0,1] == some 6),
    ("no total without L∞", momentTotal? [{lanes := [0], groups := some 2}] == none),
    ("read round trip", readBounds (byId ++ rowBound 4) == some (byId ++ rowBound 4)),
    ("read rejects trailing words", (readWords (boundWords byId ++ [0])).isNone),
    ("read rejects bad option tag", (readWords [1,0,2]).isNone),
    ("read round trip with exclusive", readBounds (idBound 3 true ++ byId) == some (idBound 3 true ++ byId)),
    ("read rejects a bad exclusive flag", (readWords [1, 1,0, 1,1, 1,3, 2]).isNone),
    ("exclusive {id} makes {id,period} exclusive", momentExclusive (idBound 3 true) [0,1]),
    ("exclusive {id} does not make ∅ exclusive", !momentExclusive (idBound 3 true) []),
    ("exclusive {id} does not make {period} exclusive", !momentExclusive (idBound 3 true) [1]),
    ("no flag, not exclusive", !momentExclusive (idBound 3 false) [0]),
    ("covers: exclusive covers the same bound without the flag",
      decide (momentBoundsCover (idBound 3 true) (idBound 3 false))),
    ("covers: no flag does not cover exclusive",
      !decide (momentBoundsCover (idBound 3 false) (idBound 3 true))),
    ("covers: exclusive {id} covers exclusive {id,period: L∞ 3}",
      decide (momentBoundsCover (idBound 3 true) [{lanes := [0,1], perGroup := some 3, exclusive := true}])),
    ("read rejects a column that is not a key column",
      (readBounds [{lanes := [2], groups := some 1, perGroup := some 3}]).isNone),
    ("valid: derivable total", valid byId),
    ("invalid: L0 only", !valid [{lanes := [0], groups := some 2}]),
    ("invalid: L∞ on {id} only", !valid [{lanes := [0], perGroup := some 3}]),
    ("invalid: empty set", !valid []),
    ("covers: {id: 2,3} covers {∅: 6}", decide (momentBoundsCover byId (rowBound 6))),
    ("covers: {∅: 6} does not cover {id: 2,3}", !decide (momentBoundsCover (rowBound 6) byId)),
    ("covers: {id: 2,3} covers {id,period: L∞ 3}", decide (momentBoundsCover byId [{lanes := [0,1], perGroup := some 3}])),
    ("covers: {id: 2,3} does not cover {∅: 5}", !decide (momentBoundsCover byId (rowBound 5))),
    ("covers: {∅: 1} covers {∅: 2}", decide (momentBoundsCover (rowBound 1) (rowBound 2))),
    ("covers: {∅: 2} does not cover {∅: 1}", !decide (momentBoundsCover (rowBound 2) (rowBound 1)))]
  for (name,ok) in checks do
    IO.println s!"- {name}: {ok}"
    unless ok do failures := failures + 1
  IO.println ""
  IO.println "## Exclusive groupings"
  let grown := base ++ [(2,2,0.55)]
  let exChecks : List (String × Option Bool) := [
    ("drop id -7 is within exclusive {id: L0 1, L∞ 3}", do
      return closeExclusive (idBound 3 true) (← keyedBatch base) (← keyedBatch (base.filter (·.1 != -7)))),
    ("one more row for id 2 is within {id: L0 1, L∞ 3} without the flag", do
      return closeExclusive (idBound 3 false) (← keyedBatch base) (← keyedBatch grown)),
    ("with the flag it is not: id 2's two kept rows are charged too", do
      return !closeExclusive (idBound 3 true) (← keyedBatch base) (← keyedBatch grown)),
    ("with the flag it is within L∞ 5 (2 removed + 3 added)", do
      return closeExclusive (idBound 5 true) (← keyedBatch base) (← keyedBatch grown)),
    ("with the flag it is not within L∞ 4", do
      return !closeExclusive (idBound 4 true) (← keyedBatch base) (← keyedBatch grown))]
  for (name,ok) in exChecks do
    IO.println s!"- {name}: {ok == some true}"
    unless ok == some true do failures := failures + 1
  IO.println ""
  IO.println "## Invariants"
  let rows := momentDatasetDomain (⟨#[scalar 1]⟩ : MomentFieldDomain) 6 false
  let roles := Value.mk .natList [0,1]
  -- id length table: id -3 has 2 rows, id 4 has 1 row.
  let lengthWords := [1, 1,0, 0, 1, 2, neg 3,2, 4,1]
  let tableWith (ws : List Nat) := ffiDomainMomentTable ⟨.momentRows,rows⟩ roles (.mk .natList ws)
  let member (ws : List Nat) (ids : List Int) (periods : List Nat) : Option Bool := do
    let ⟨.momentTable,d⟩ ← tableWith ws | none
    let b ← MomentBatch.decode? d.schema ids.length ⟨(ids.map fun _ => 0.5).toArray⟩
      (keyBytes [ids, periods.map (·)]) none
    return @decide _ (d.memberDecidable b)
  let invChecks : List (String × Bool) := [
    ("length table with a negative id: matching data is a member", member lengthWords [-3,4,-3] [0,1,2] == some true),
    ("length table: one row short is not", member lengthWords [-3,4] [0,1] == some false),
    ("length table: unlisted id is not", member lengthWords [-3,4,-3,5] [0,1,2,3] == some false),
    ("key range on index lane 1 accepted", (tableWith [1, 1,1, 1,4, 0]).isSome),
    ("key range on index lane: period 3 < 4 is a member", member [1, 1,1, 1,4, 0] [0,0] [3,1] == some true),
    ("key range on index lane: period 4 is not", member [1, 1,1, 1,4, 0] [0,0] [4,1] == some false),
    ("key range on equality lane 0 refused", (tableWith [1, 1,0, 1,4, 0]).isNone),
    ("key range of wrong arity refused", (tableWith [1, 1,1, 1,4,4, 0]).isNone),
    ("lane out of range refused", (tableWith [1, 1,2, 0, 0]).isNone),
    ("repeated group in length table refused", (tableWith [1, 1,0, 0, 1, 2, 4,1, 4,1]).isNone),
    ("no person structure: offsets are never members",
      (do let ⟨.momentTable,d⟩ ← tableWith [0] | none
          let b ← MomentBatch.decode? d.schema 2 ⟨#[0.5,0.5]⟩ (keyBytes [[1,1],[0,1]]) (some (keyBytes [[0,2]]))
          return !@decide _ (d.memberDecidable b)) == some true)]
  for (name,ok) in invChecks do
    IO.println s!"- {name}: {ok}"
    unless ok do failures := failures + 1
  IO.println ""
  IO.println s!"failures: {failures}"

#print axioms OpenDP.MomentTableDomain.toRows
#print axioms OpenDP.MomentBoundsClose.symmetric
#print axioms OpenDP.MomentBoundsClose.weaken
#print axioms OpenDP.momentExclusive_holds
#print axioms OpenDP.momentPerGroup_le
#print axioms OpenDP.momentGroups_le
#print axioms OpenDP.MomentTableDomain.ofRows_member_iff
#print axioms OpenDP.Dynamic.ffiMakeMomentTableRows
