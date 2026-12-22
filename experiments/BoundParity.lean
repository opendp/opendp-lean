import OpenDP

/-!
Stage 0 bound parity experiment (MOMENT_MODEL_DESIGN.md, "Risk gate").

For each workload the same logical statistics (the row layout's ordered
summary monomials) are compiled twice:

* row family: `planCertifiedRowMoments?` on the row layout's requests, which
  is what `ffiMakeFitLayout` runs (checked against it below);
* person family: the monomials lowered by `bindFitSingletonProducts?` and
  compiled by `compileEqualityMomentsProfileWithEval?` on the person domain
  with at most one row per person (`L1 = 1`).

Both decode one small fixture at scale zero; the decoded logical statistics
must agree before any bound is compared. Run with
`lake env lean experiments/BoundParity.lean`. No production code is touched.
-/

open OpenDP OpenDP.Dynamic

namespace BoundParity

def toF (q : Rat) : Float := momentDecodeRat q

def fmt (q : Rat) : String :=
  let x := toF q
  if x == 0 then "0" else
  let e := (Float.log10 x.abs).floor
  if e.abs ≤ 4 then toString ((x*1e6).round/1e6) else
  s!"{(x/10^e*1e4).round/1e4}e{e.toInt64}"

/-- Squared decoder weight of each logical row: the noise variance of that
    statistic in units of σ². -/
def decoderSq (rows : List (List (Nat × Rat))) : Rat :=
  (rows.map fun r => (momentPairCompactWeights r).foldl (fun s (_,q) => s+q*q) 0).sum

structure Side where
  width : Nat
  map1 : Rat
  map2 : Rat
  idealSq : Rat          -- add/remove squared radius (ideal, no rounding)
  replSq : Option Rat    -- replacement squared diameter, when certified
  decSq : Rat            -- Σ over logical rows of Σ q²
  decoded : FloatArray
  note : String

structure Report where
  label : String
  n : Nat
  fixed : Bool
  row : Side
  person : Option Side
  gate : Option Bool

def close (a b : FloatArray) : Bool :=
  a.size == b.size && (a.data.zip b.data).all fun (x,y) =>
    (x-y).abs ≤ 1e-9 * (1 + x.abs + y.abs)

def logicalCoordinates (d : MomentFieldDomain) (terms : List LinearTerm) :
    Option (List (MomentCoordinate (MomentFieldIndex d))) :=
  terms.mapM fun t => rowPolynomial? d [⟨1,t⟩]

/-- The row family exactly as production builds it (`ffiMakeFitLayout` on the
    raw input), plus the ideal block bounds of the same plan on the mapped domain. -/
def rowSide (l : FitPlanLayout) (w : FitRowWorkload) (raw : List (Array FloatArray)) (decode : Bool) : Option Side := do
  let s ← makeSpace .momentRows l.inputDomain 7
  let p ← ffiMakeFitLayout s (fitPlanLayoutValue l) (linearTermsValue [])
  let (_,width,rows) ← fitPlanRows? p
  let decoded ← if !decode then some (⟨#[]⟩ : FloatArray) else do
    let z ← (p.invoke (.mk .momentRows raw)).toOption.bind (·.as .f64Array)
    momentDecodeSparseRows? z rows
  let m1 ← (p.map (.mk .nat 1)).toOption.bind (·.as .radius)
  let m2 ← (p.map (.mk .nat 2)).toOption.bind (·.as .radius)
  let ⟨plan,_⟩ ← planCertifiedRowMoments? w.domain w.requests true
  let fixed := w.domain.vector.size.isSome
  return ⟨width, m1, m2, (plan.blocks.map (·.sqBound)).sum,
    if fixed then some (plan.blocks.map (·.replacementSqBound)).sum else none,
    decoderSq rows, decoded,
    if plan.basis.isEmpty then s!"{plan.blocks.length} certified blocks" else "joint row-norm encoding (jointRowMoments?)"⟩

/-- The person family: same monomials, outer group singleton, one row per person. -/
def personSide (fields : MomentFieldDomain) (n : Nat) (fixed : Bool) (monomials : List LinearTerm)
    (data : List (Array FloatArray)) (decode : Bool) : Option Side := do
  let d := momentDatasetDomain (momentDatasetDomain ({row := fields} : MomentKeyedRowDomain (List Nat)) 1 false) n fixed
  let requests ← bindFitSingletonProducts? fields.bindCoordinates monomials
  let (prog,rows,audit) ← compileEqualityMomentsProfileWithEval? d none (fun _ _ => 0) requests true none true
  let t ← prog.program.toTransformationWithEval?
  let decoded ← if !decode then some (⟨#[]⟩ : FloatArray) else
    momentDecodeSparseRows? (t.val.eval (data.map fun r => [([],r)])) rows
  return ⟨prog.program.width, t.val.map (1 : Nat), t.val.map (2 : Nat), prog.program.radiusSq, none,
    decoderSq rows, decoded, s!"{audit.length} energy blocks"⟩

def report (label : String) (l : FitPlanLayout) (raw mapped : List (Array FloatArray))
    (decode : Bool := true) : Option Report := do
  let w ← (FitRowBlock.single l).workload?
  let monomials := l.moments.summaryLayout.monomials
  let d := w.domain
  let row ← rowSide l w raw decode
  let person := personSide d.vector.elementDomain d.maxRows d.vector.size.isSome monomials mapped decode
  return ⟨label,d.maxRows,d.vector.size.isSome,row,person,
    person.map (fun p => close row.decoded p.decoded)⟩

def ratio (a b : Rat) : Rat := if b == 0 then 0 else a/b

def Report.line (r : Report) : String :=
  let base := s!"| {r.label} | {r.n} | {if r.fixed then "fixed" else "free"} | {r.row.width} | {if r.fixed then "—" else fmt r.row.map1} | {fmt r.row.map2} "
  match r.person with
  | none => base ++ "| unsupported | | | | | | |"
  | some p =>
    let vr := ratio (p.map1^2*p.decSq) (r.row.map1^2*r.row.decSq)
    let vr2 := ratio (p.map2^2*p.decSq) (r.row.map2^2*r.row.decSq)
    -- Same-size datasets are never at distance 1: on a fixed-size domain
    -- the d = 1 map is a rounding allowance only and is not compared.
    let d1 (q : Rat) := if r.fixed then "—" else fmt q
    base ++ s!"| {p.width} | {d1 p.map1} | {fmt p.map2} | {d1 (ratio p.map1 r.row.map1)} | {fmt (ratio p.map2 r.row.map2)} | {d1 vr} | {fmt vr2} | {r.gate.getD false} |"

def Report.detail (r : Report) : String :=
  let p := match r.person with
    | some p => s!"person idealSq={fmt p.idealSq} decSq={fmt p.decSq} [{p.note}]"
    | none => "person: unsupported"
  s!"  {r.label} n={r.n}: row idealSq={fmt r.row.idealSq} replSq={r.row.replSq.map fmt} decSq={fmt r.row.decSq} [{r.row.note}]; {p}"

/-! Fixtures -/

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

/-- Bounds come from the layout at `n`. A fixed-size domain admits only
    datasets of exactly `n` rows, so the scale-zero gate runs on the same
    workload built at the fixture size (8 rows, same fixedness). -/
def run (w : Workload) (n : Nat) (fixed : Bool) : Option Report := do
  let gateN := 8
  let small ← w.layout gateN fixed
  let raw := (rowsFor small.inputDomain.vector.elementDomain gateN).zipIdx.map fun (r,i) => w.fixup i r
  let g ← report w.label small raw (raw.map w.lift)
  let l ← w.layout n fixed
  let r ← report w.label l raw (raw.map w.lift) (decode := !fixed)
  return {r with gate := g.gate}

end BoundParity

open BoundParity in
#eval show IO Unit from do
  IO.println "| workload | n | size | row width | row map(1) | row map(2) | person width | person map(1) | person map(2) | map ratio d=1 | map ratio d=2 | variance ratio d=1 | variance ratio d=2 | gate |"
  IO.println "|---|---|---|---|---|---|---|---|---|---|---|---|---|---|"
  let mut details := #[]
  for w in workloads do
    for fixed in [false,true] do
      for n in [10000,1000000] do
        match run w n fixed with
        | none => IO.println s!"| {w.label} | {n} | {fixed} | FAILED TO BUILD |"
        | some r => IO.println r.line; details := details.push r.detail
  IO.println ""
  for d in details do IO.println d
