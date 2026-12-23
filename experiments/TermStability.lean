import OpenDP

/-!
Stage 3 step 1: one statistic under the bounds distance.

`MomentStatTerm.close_le` (OpenDP/Transformations/MomentTermStability.lean)
bounds how far one term moves between tables that are close under a bounds
set. This file compares its radius with the old per-term radius
(`momentPairScalarRadius`, the tight branch of `momentPairScalarEnergy?`).

* Part A: every outer/inner shape, person-level bounds
  `{by: (id,), num_groups: 1, per_group: b, exclusive}` against the old
  person-level radius with at most `b` rows per person.
* Part B: the stage 0 workloads, row-level bounds `{by: (), per_group: d}`.
  The sum of squared per-term radii is set against the old person family's
  ideal squared radius (which also uses joint certificates) and the row
  family's (which uses structured block certificates). These certificates
  are ported in step 3 (P1–P5), so gaps here are expected and are not losses
  of the term bound.

Run with `lake env lean experiments/TermStability.lean`.
-/

open OpenDP OpenDP.Dynamic

namespace TermStability

def toF (q : Rat) : Float := momentDecodeRat q

def fmt (q : Rat) : String :=
  let x := toF q
  if x == 0 then "0" else toString ((x*1e4).round/1e4)

/-! ## Part A: shapes -/

def groupName : MomentPairGroup → String
  | .all => "all" | .key _ => "site" | .privacyUnit => "person" | .singleton => "singleton"

/-- Person lane 0, so `ofPair` maps the person to `keys [0]` and site 0 to `keys [1]`. -/
def personBounds (b : Nat) (k : Nat := 1) : List MomentBound :=
  [{lanes := [0], groups := some k, perGroup := some b, exclusive := true}]

/-- Magnitudes: field 0 at most 2, field 1 at most 1. -/
def mag (j : Nat) : Rat := if j = 0 then 2 else 1

def oldRadius (t : MomentPairTerm) (b : Nat) : Rat :=
  let A := momentPairProductMagnitude mag t.left
  let B := momentPairProductMagnitude mag t.right
  let R := momentSqrtUpper (momentPairTermEnergy mag t)
  min (momentPairInsertionFactor t.outer t.inner*(b : Rat)*R^2)
    (momentPairScalarRadius t.outer t.inner t.left t.right b A B R)

def newRadius (t : MomentPairTerm) (bs : List MomentBound) : Option Rat :=
  (MomentStatTerm.ofPair t).radius? bs (momentPairProductMagnitude mag t.left)
    (momentPairProductMagnitude mag t.right)

def groups : List MomentPairGroup := [.singleton,.all,.key 0,.privacyUnit]

def shapes : List MomentPairTerm :=
  (groups.flatMap fun g => groups.map fun h => ⟨g,h,[0],[1],1⟩) ++
    [⟨.privacyUnit,.singleton,[],[],1⟩,⟨.privacyUnit,.all,[],[],1⟩,⟨.key 0,.singleton,[],[],1⟩]

def shapeLine (t : MomentPairTerm) (b : Nat) : String :=
  let o := oldRadius t b
  let n := newRadius t (personBounds b)
  let n2 := newRadius t (personBounds b 2)
  let atom := match (MomentStatTerm.ofPair t).normalize with
    | .row .. => "row" | .diagonal .. => "diagonal" | .pair .. => "pair"
  let mono := if t.left.isEmpty then "1·1" else "x·y"
  s!"| {groupName t.outer} | {groupName t.inner} | {mono} | {atom} | {b} | {fmt o} | {fmt (2*o)} | {n.map fmt |>.getD "none"} | {n.map (fun q => fmt (if o = 0 then 0 else q/o)) |>.getD ""} | {n2.map fmt |>.getD "none"} | {n2.map (fun q => fmt (if o = 0 then 0 else q/(2*o))) |>.getD ""} |"

/-! ## Part B: stage 0 workloads -/

def scalar (r : Rat) (nonneg : Bool := false) : L2FloatRowDomain := ⟨1,r,nonneg⟩

/-- Deterministic values in [-1,1]. -/
def wobble (i j : Nat) : Float :=
  let k := (i*7919 + j*104729 + 13) % 2001
  (k.toFloat - 1000) / 1000

def scaled (v : Array Float) (r : Float) : FloatArray :=
  let norm := Float.sqrt (v.foldl (fun s x => s + x*x) 0)
  if norm ≤ r then ⟨v⟩ else ⟨v.map (· * (r / norm) * 0.999)⟩

/-- Rows for a field domain, inside each field's radius. -/
def rowsFor (f : MomentFieldDomain) (count : Nat) : List (Array FloatArray) :=
  (List.range count).map fun i =>
    f.fields.mapIdx fun j fd =>
      let v := (Array.range fd.width).map fun k =>
        let x := wobble i (10*j+k)
        if fd.nonnegative then x.abs else x
      scaled v (toF fd.radius)

def linear (fields : MomentFieldDomain) (n : Nat) (fixed : Bool) (design : LinearFitDesign) : FitPlanLayout :=
  ⟨.linear ⟨momentDatasetDomain fields n fixed,design⟩,none,none⟩



/-- Overwrite field `hot` (width k) with a one-hot of level i mod k, and the raw
    code column `code` with the level, so factor identities hold on the fixture. -/
def levelCode (code k : Nat) (i : Nat) (row : Array FloatArray) : Array FloatArray :=
  row.set! code ⟨#[((i*3) % k).toFloat]⟩

def oneHot (code k : Nat) (row : Array FloatArray) : Array FloatArray :=
  let level := (row[code]!.get! 0).toUInt64.toNat
  row.push ⟨(Array.range k).map fun j => if j == level then 1 else 0⟩

/-- Identity clip (center 0, scale 1, rows already inside the radius). -/
def clipLift (fields : List Nat) (row : Array FloatArray) : Array FloatArray :=
  row.push ⟨(fields.map fun i => row[i]!.get! 0).toArray⟩

structure Workload where
  label : String
  layout : Nat → Bool → Option FitPlanLayout
  fixup : Nat → Array FloatArray → Array FloatArray := fun _ r => r
  /-- The row map (clip or factor expansion) applied to one raw row. -/
  lift : Array FloatArray → Array FloatArray := id

def unitScalars (k : Nat) : Array L2FloatRowDomain := Array.replicate k (scalar 1)

def vectorGram (intercept responseGram : Bool) (p : Nat := 4) : MomentFieldDomain × LinearFitDesign :=
  (⟨#[⟨p,2,false⟩, scalar 1]⟩,
   ⟨[(1,0)],(List.range p).map (fun j => [(0,j)]),intercept,none,responseGram⟩)

def scalarGram (radius : Rat) (intercept : Bool) (p : Nat := 4) : MomentFieldDomain × LinearFitDesign :=
  (⟨Array.replicate (p+1) (scalar radius)⟩,
   ⟨[(p,0)],(List.range p).map (fun j => [(j,0)]),intercept,none,false⟩)

def ofDesign (fd : MomentFieldDomain × LinearFitDesign) (n : Nat) (fixed : Bool) : Option FitPlanLayout :=
  some (linear fd.1 n fixed fd.2)

def factorFive : FitFactor := ⟨1,"site",["a","b","c","d","e"],0,4⟩

def workloads : List Workload := [
  ⟨"1 scaler (vector X, sums + squares)", fun n fixed =>
    some ⟨.vector ⟨momentDatasetDomain ⟨#[⟨4,2,false⟩]⟩ n fixed,0,none,false,false,false⟩,none,none⟩, fun _ r => r, id⟩,
  ⟨"2a Gram, vector X, intercept", ofDesign (vectorGram true false), fun _ r => r, id⟩,
  ⟨"2b Gram, vector X, no intercept", ofDesign (vectorGram false false), fun _ r => r, id⟩,
  ⟨"2c Gram + response square, vector X", ofDesign (vectorGram true true), fun _ r => r, id⟩,
  ⟨"2d Gram, unit scalar fields, intercept", ofDesign (scalarGram 1 true), fun _ r => r, id⟩,
  ⟨"2e Gram, unit scalar fields, no intercept", ofDesign (scalarGram 1 false), fun _ r => r, id⟩,
  ⟨"2g complete Gram (with y²), unit scalars, intercept", fun n fixed =>
    let fd := scalarGram 1 true; ofDesign (fd.1,{fd.2 with responseGram := true}) n fixed, fun _ r => r, id⟩,
  ⟨"2h complete Gram (with y²), unit scalars, 8 features", fun n fixed =>
    let fd := scalarGram 1 true 8; ofDesign (fd.1,{fd.2 with responseGram := true}) n fixed, fun _ r => r, id⟩,
  ⟨"2f Gram, scalar fields radius 2, intercept", ofDesign (scalarGram 2 true), fun _ r => r, id⟩,
  ⟨"3 clipped design (radius 2 of 4 scalars radius 10)", fun n fixed => do
    let fd := scalarGram 10 true
    some ⟨.linear ⟨momentDatasetDomain fd.1 n fixed,fd.2⟩,some ⟨2,Array.replicate 4 0,Array.replicate 4 1⟩,none⟩,
    fun _ r => r, clipLift [0,1,2,3]⟩,
  ⟨"4 factor, 5 levels, plus one numeric", fun n fixed => do
    let raw : MomentFieldDomain := ⟨#[scalar 1, scalar 4, scalar 1]⟩
    let design : LinearFitDesign := ⟨[(2,0)],[[(0,0)],[(1,0)]],true,none,false⟩
    let fs : FitFactorSet := ⟨[factorFive]⟩
    let l ← fs.expand? (momentDatasetDomain raw n fixed) design
    some ⟨.linear l,none,some fs⟩,
    levelCode 1 5, oneHot 1 5⟩,
  ⟨"5 weighted Gram, vector X, weight ≤ 3", fun n fixed =>
    let fd := vectorGram true false
    some (linear ⟨fd.1.fields.push (scalar 3 true)⟩ n fixed {fd.2 with weight := some (2,0)}), fun _ r => r, id⟩,
  ⟨"5b weighted Gram, unit scalar fields, weight ≤ 3", fun n fixed =>
    let fd := scalarGram 1 true
    some (linear ⟨fd.1.fields.push (scalar 3 true)⟩ n fixed {fd.2 with weight := some (5,0)}), fun _ r => r, id⟩,
  ⟨"5c weighted Gram, scalar fields radius 2, weight ≤ 3", fun n fixed =>
    let fd := scalarGram 2 true
    some (linear ⟨fd.1.fields.push (scalar 3 true)⟩ n fixed {fd.2 with weight := some (5,0)}), fun _ r => r, id⟩,
  ⟨"6 IV reduced design (x, d; z1, z2), unit scalars", fun n fixed => do
    let fields : MomentFieldDomain := ⟨unitScalars 5⟩
    let spec : LinearModelSpec := ⟨⟨[(4,0)],[[(0,0)]],true,none,false⟩,none⟩
    let .instrumental reduced _ ← spec.bind? (momentDatasetDomain fields n fixed)
      (.instrumental [(1,0)] [(2,0),(3,0)] false) | none
    some ⟨.linear reduced.val,none,none⟩, fun _ r => r, id⟩
]


/-- Coordinate magnitudes in `bindCoordinates` order: each field's radius
    repeated over its width. -/
def coordinateMagnitudes (f : MomentFieldDomain) : Array Rat :=
  f.fields.foldl (fun acc fd => acc ++ Array.replicate fd.width fd.radius) #[]

def requestRadius (bs : List MomentBound) (B : Nat → Rat) (r : MomentPairRequest) : Option Rat :=
  r.foldlM (fun s t => do
    let q ← (MomentStatTerm.ofPair t).radius? bs (momentPairProductMagnitude B t.left)
      (momentPairProductMagnitude B t.right)
    return s + (abs t.coefficient)*q) 0

def rowBounds (d : Nat) : List MomentBound := [{lanes := [], perGroup := some d}]

structure Line where
  label : String
  terms : Nat
  newSq1 : Rat
  newSq2 : Rat
  personSq : Rat
  rowSq : Rat

def line? (w : Workload) (n : Nat) : Option Line := do
  let l ← w.layout n false
  let fw ← (FitRowBlock.single l).workload?
  let fields := fw.domain.vector.elementDomain
  let monomials := l.moments.summaryLayout.monomials
  let requests ← bindFitSingletonProducts? fields.bindCoordinates monomials
  let mags := coordinateMagnitudes fields
  let B (j : Nat) : Rat := mags[j]?.getD 0
  let r1 ← requests.toList.mapM (requestRadius (rowBounds 1) B)
  let r2 ← requests.toList.mapM (requestRadius (rowBounds 2) B)
  let d := momentDatasetDomain (momentDatasetDomain ({row := fields} : MomentKeyedRowDomain (List Nat)) 1 false) n false
  let (prog,_,_) ← compileEqualityMomentsProfileWithEval? d none (fun _ _ => 0) requests true none true
  let ⟨plan,_⟩ ← planCertifiedRowMoments? fw.domain fw.requests true
  return ⟨w.label,requests.size,(r1.map (·^2)).sum,(r2.map (·^2)).sum,prog.program.radiusSq,
    (plan.blocks.map (·.sqBound)).sum⟩

end TermStability

open TermStability in
#eval show IO Unit from do
  IO.println "Part A: one term, old person-level radius (≤ b rows per person) vs new radius under {by: (id,), num_groups: 1, per_group: b, exclusive}. |x| ≤ 2, |y| ≤ 1."
  IO.println "| outer | inner | monomials | atom | b | old d=1 | old d=2 | new groups 1 | ratio d=1 | new groups 2 | ratio d=2 |"
  IO.println "|---|---|---|---|---|---|---|---|---|---|---|"
  for b in [1,3] do
    for t in shapes do
      IO.println (shapeLine t b)
  IO.println ""
  IO.println "Part B: stage 0 workloads (n = 10^4, free size), per-term radii under {by: (), per_group: d}."
  IO.println "| workload | statistics | new Σρ² d=1 | person ideal r² d=1 | row ideal r² d=1 | new Σρ² d=2 | new / person | new / row |"
  IO.println "|---|---|---|---|---|---|---|---|"
  for w in workloads do
    match line? w 10000 with
    | none => IO.println s!"| {w.label} | FAILED |"
    | some x =>
      IO.println s!"| {x.label} | {x.terms} | {fmt x.newSq1} | {fmt x.personSq} | {fmt x.rowSq} | {fmt x.newSq2} | {fmt (x.newSq1/x.personSq)} | {fmt (x.newSq1/x.rowSq)} |"
