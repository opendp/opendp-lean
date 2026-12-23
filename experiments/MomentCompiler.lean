import OpenDP

/-!
Stage 3 step 2: the compiler on the moment table.

`compileMomentTable?` (OpenDP/Transformations/MomentStatCompiler.lean) takes
statistic requests on a table and returns a checked layout and one
transformation whose map is a function of the bounds set. This file checks it
end to end against two oracles:

* Part A, a grouped fixture: the 105 regression statistics of
  `tests/moment_pair_compiler.lean` (person, site and singleton groups) on a
  table with person and site key columns. Decoded statistics are compared
  with the independent dense reference, exactly; privacy maps with the old
  person-level compiler at distances 1 and 2.
* Part B, the stage 0 row-level workloads, workloads 3 (clip) and 4 (factor)
  through their row map: decoded statistics at scale zero against the old row
  family; ideal squared radii.

Run with `lake env lean experiments/MomentCompiler.lean`.
-/

open OpenDP OpenDP.Dynamic
open scoped BigOperators

namespace MomentCompilerExperiment

def toF (q : Rat) : Float := momentDecodeRat q

def fmt (q : Rat) : String :=
  let x := toF q
  if x == 0 then "0" else toString ((x*1e4).round/1e4)

def keyBytes (cols : List (List Int)) : ByteArray :=
  cols.foldl (fun acc col => col.foldl (fun acc (k : Int) =>
    let w : UInt64 := if k ≥ 0 then k.toNat.toUInt64 else (0 : UInt64) - (-k).toNat.toUInt64
    (List.range 8).foldl (fun acc b => acc.push ((w >>> (8*b).toUInt64) &&& 0xff).toUInt8) acc) acc)
    ByteArray.empty

/-- Exact physical coordinates, decoded exactly. -/
def decodeExact {d : MomentTableDomain} {logical : Array MomentStatRequest}
    (p : MomentTableProgram d logical) (b : MomentBatch) : Array Rat :=
  let z := p.layout.physical.map fun r => r.run (d.rows p.map b)
  (List.finRange (logical.map p.rewrite).size).toArray.map fun i =>
    ((p.layout.views i).weights.map fun (j,q) => q*z[j.val]!).sum

/-- The released floats at scale zero, decoded. -/
def decodeReleased {d : MomentTableDomain} {logical : Array MomentStatRequest}
    (p : MomentTableProgram d logical) (b : MomentBatch) : Option (Array Rat) := do
  let out : FloatArray := p.transformation.eval b
  let z ← out.data.toList.mapM decodeFloat
  let z := z.toArray
  return (List.finRange (logical.map p.rewrite).size).toArray.map fun i =>
    ((p.layout.views i).weights.map fun (j,q) => q*z[j.val]!).sum

def near (a b : Array Rat) : Bool :=
  a.size == b.size && (a.toList.zip b.toList).all fun (x,y) =>
    toF (abs (x-y)) ≤ 1e-9 * (1 + toF (abs x) + toF (abs y))

/-! ## Part A: grouped regression fixture -/

structure RegressionRow where
  person : Nat
  site : Nat
  t : Rat
  x : Rat
  y : Rat
  slot : Nat := 0

def regressionFixture : Array RegressionRow :=
  #[⟨0,0,-1,2,1,0⟩,⟨0,1,0,1,2,1⟩,⟨0,0,1,2,4,2⟩,
    ⟨1,0,-1,0,3,0⟩,⟨1,1,2,1,1,3⟩,⟨2,1,1,1,2,2⟩,⟨2,0,2,0,-2,3⟩,⟨2,1,0,3,1,1⟩]

def regressionFieldDomain : MomentFieldDomain := ⟨#[⟨1,3,false⟩,⟨1,2,false⟩,⟨1,4,false⟩]⟩

def regressionFeatures : Array (MomentFieldIndex regressionFieldDomain) :=
  #[⟨⟨0,by decide⟩,⟨0,by decide⟩⟩,⟨⟨1,by decide⟩,⟨0,by decide⟩⟩,⟨⟨2,by decide⟩,⟨0,by decide⟩⟩]

def regressionDomain : MomentGroupedDomain (Vector Nat 1) :=
  momentDatasetDomain (momentDatasetDomain {row := regressionFieldDomain} 3 false) 3 false

-- An independent dense definition of K, Q, T and D. No symbolic products,
-- grouping executor, normalized atoms or compiler decisions are reused.
def denseRegression (rows : Array RegressionRow) (components : Nat := 5) : Array Rat := Id.run do
  let unique (r : RegressionRow) := (rows.filter (fun q => q.person == r.person && q.slot == r.slot)).size == 1
  let same (a : Fin components) (i j : Fin rows.size) : Bool :=
    if a.val < 3 then rows[i.val].person == rows[j.val].person
    else if a.val = 3 then rows[i.val].site == rows[j.val].site
    else if a.val = 4 then i == j
    else
      let u := rows[i.val]
      let v := rows[j.val]
      u.person == v.person && unique u && unique v &&
        (u.slot + 1 == v.slot || v.slot + 1 == u.slot)
  let K (a : Fin components) (i j : Fin rows.size) : Rat :=
    if same a i j then
      if a.val = 1 then rows[i.val].t+rows[j.val].t
      else if a.val = 2 then rows[i.val].t*rows[j.val].t else 1
    else 0
  let Q (a : Fin components) (i j : Fin rows.size) : Rat :=
    if a.val = 5 then K a i j else
      K a i j / ((Finset.univ.filter (fun k => same a i k)).card : Rat)
  let W (i : Fin rows.size) (j : Fin 4) : Rat :=
    if j.val = 0 then 1 else if j.val = 1 then rows[i.val].x
    else if j.val = 2 then rows[i.val].t else rows[i.val].y
  let mut out := #[]
  for a in List.ofFn (fun i : Fin components => i) do
    for l in List.ofFn (fun i : Fin 4 => i) do
      for r in List.ofFn (fun i : Fin 4 => i) do
        out := out.push (∑ i, ∑ j, W i l * Q a i j * W j r)
  for a in List.ofFn (fun i : Fin components => i) do
    for b in List.ofFn (fun i : Fin components => i) do
      out := out.push (∑ i, ∑ j, Q a i j * K b j i)
  return out

def design : List (List Nat) := [[],[0],[1],[2]]

def components : List MomentPairComponent :=
  [⟨.equality .privacyUnit,[(1,[],[])]⟩,
   ⟨.equality .privacyUnit,[(1,[],[1]),(1,[1],[])]⟩,
   ⟨.equality .privacyUnit,[(1,[1],[1])]⟩,
   ⟨.equality (.key 0),[(1,[],[])]⟩,
   ⟨.equality .singleton,[(1,[],[])]⟩]

def regressionNative (rows : Array RegressionRow) :
    List (List (Vector Nat 1 × Array FloatArray)) :=
  (List.range 3).filterMap fun p =>
    let us := (rows.filter (fun r => r.person == p)).toList.map fun r =>
      (Vector.ofFn (fun _ => r.site),
       #[⟨#[momentDecodeRat r.x]⟩,⟨#[momentDecodeRat r.t]⟩,⟨#[momentDecodeRat r.y]⟩])
    if us.isEmpty then none else some us

def schema : MomentInputSchema := ⟨[1,1,1],[.equality,.equality],[]⟩

/-- Person (lane 0) and site (lane 1) key columns; at most 3 people of 3 rows. -/
def table : MomentTableDomain := ⟨schema,regressionFieldDomain,9,[]⟩

def batchOf (rows : Array RegressionRow) : Option MomentBatch :=
  MomentBatch.decode? schema rows.size
    ⟨(rows.toList.flatMap fun r => [toF r.x,toF r.t,toF r.y]).toArray⟩
    (keyBytes [rows.toList.map (fun r => (r.person : Int)),rows.toList.map (fun r => (r.site : Int))]) none

def personBounds (k : Nat) : List MomentBound :=
  [{lanes := [0], groups := some k, perGroup := some 3, exclusive := true}]

def partA : IO Unit := do
  let some requests := (momentPairRegressionRequests design components).mapM fun
      | .equality r => some r
      | .lag _ => none
    | throw (IO.userError "lag request")
  let logical := requests.map MomentPairRequest.toTerms
  let some oldLayout := compileMomentPairViews? requests | throw (IO.userError "old layout")
  let some oldProgram := compileMomentReduction? regressionDomain (some 1) (fun k j => k[j]?.getD 0)
    regressionFeatures oldLayout | throw (IO.userError "old program")
  let some oldTx := oldProgram.toTransformation? | throw (IO.userError "old transformation")
  let some p := compileMomentTable? table (MomentBatchRowMap.identity table.schema table.row)
    (MomentIndicators.empty _) logical | throw (IO.userError "new compiler refused")
  IO.println s!"Part A: {logical.size} statistics; physical width old {oldLayout.physical.size}, new {p.layout.physical.size}"
  let fixtures : List (String × Array RegressionRow) :=
    [("fixture",regressionFixture),("empty",#[])] ++
      (List.range 3).map fun q => (s!"without person {q}",regressionFixture.filter (·.person != q))
  for (name,rows) in fixtures do
    let some b := batchOf rows | throw (IO.userError s!"batch {name}")
    let member := @decide _ (table.memberDecidable b)
    let reference := denseRegression rows
    let exact := decodeExact p b
    let released := decodeReleased p b
    IO.println s!"  {name}: member {member}, exact decode = dense reference {exact == reference}, released decode near reference {released.all (near · reference)}"
  IO.println "| bounds | old ideal r² | new ideal r² | old map | new map |"
  IO.println "|---|---|---|---|---|"
  for k in ([1,2] : List Nat) do
    let oldMap : Rat := oldTx.map (k : Nat)
    let newMap : Rat := p.transformation.map (personBounds k)
    IO.println s!"| person, num_groups {k}, per_group 3 (old d = {k}) | {fmt ((k : Rat)^2*oldProgram.radiusSq)} | {fmt (p.energy (personBounds k))} | {fmt oldMap} | {fmt newMap} |"

/-! ## Part B: stage 0 row-level workloads -/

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



/-- Step 3 gate: the row certificate as a plain computation at d = 1.
    φ_c(row) = Σ_t coef·m_t(row); Σ_c φ_c² ≤ Σ_m w_m·m², w_m = Σ_c L1_c·|coef_{c,m}|,
    and per field class Σ_m m² ≤ Π r_f² (complete product). -/
def rowCertificate (fields : MomentFieldDomain) (physical : Array MomentStatRequest) : Option Rat := do
  let coords := momentCoordinates fields
  let fieldOf (j : Nat) : Option Nat := coords[j]?.map (fun i => i.1.val)
  let radius (f : Nat) : Rat := (fields.fields[f]?.map (·.radius)).getD 0
  let ws ← physical.toList.foldlM (init := ([] : List (List Nat × Rat))) fun acc r => do
    let l1 := (r.map fun t => abs t.coefficient).sum
    r.foldlM (init := acc) fun acc t => do
      if t.outer != .singleton || t.sample != .rows || (t.left ++ t.right).any (·.offset != 0) then none
      let m := ((t.left ++ t.right).map (·.field)).mergeSort (· ≤ ·)
      let w := l1*abs t.coefficient
      match acc.find? (·.1 == m) with
      | some _ => pure (acc.map fun (k,v) => if k == m then (k,v+w) else (k,v))
      | none => pure ((m,w)::acc)
  let classed ← ws.mapM fun (m,w) => do
    let fs ← m.mapM fieldOf
    pure (fs,w)
  -- orderings of a monomial that keep its field pattern
  let orders (m : List Nat) : Rat :=
    ((m.permutations.filter fun o => o.map fieldOf == m.map fieldOf).eraseDups.length : Nat)
  let perOrder ← ws.mapM fun (m,w) => do
    let fs ← m.mapM fieldOf
    pure (fs,w/orders m)
  let classes := (perOrder.map (·.1)).dedup
  let _ := classed
  return (classes.map fun fs =>
    let maxw := (perOrder.filter (·.1 == fs)).foldl (fun a x => max a x.2) 0
    maxw*(fs.map fun f => radius f ^ 2).prod).sum

def rowBound (k : Nat) : List MomentBound := [{lanes := [], perGroup := some k}]

def tableOf (rows : MomentDatasetDomain MomentFieldDomain) : MomentTableDomain :=
  MomentTableDomain.ofRows ⟨rows.vector.elementDomain.fields.toList.map (·.width),[],[]⟩ rows

def blockMonomials : FitRowBlock → List LinearTerm
  | .single l => l.moments.summaryLayout.monomials
  | .joint j => j.monomials

def blockTag : FitRowBlock → Value
  | .single l => fitPlanLayoutValue l
  | .joint j => jointFitLayoutValue j

def blockRows (p : Packed) : FitRowBlock → Option (List (List (Nat × Rat)))
  | .single _ => (fitPlanRows? p).map (·.2.2)
  | .joint _ => (jointFitPlan? p).map (·.2.2.2)

def logicalOfBlock (b : FitRowBlock) : Option (MomentFieldDomain × Array MomentStatRequest) := do
  let fw ← b.workload?
  let fields := fw.domain.vector.elementDomain
  let requests ← bindFitSingletonProducts? fields.bindCoordinates (blockMonomials b)
  return (fields,requests.map MomentPairRequest.toTerms)

def logicalOf (l : FitPlanLayout) : Option (MomentFieldDomain × Array MomentStatRequest) :=
  logicalOfBlock (.single l)

def oldDecoded (l : FitPlanLayout) (raw : List (Array FloatArray)) : Option (Array Rat) := do
  let s ← makeSpace .momentRows l.inputDomain 7
  let p ← ffiMakeFitLayout s (fitPlanLayoutValue l) (linearTermsValue [])
  let (_,_,rows) ← fitPlanRows? p
  let z ← (p.invoke (.mk .momentRows raw)).toOption.bind (·.as .f64Array)
  let dec ← momentDecodeSparseRows? z rows
  dec.data.toList.toArray.mapM decodeFloat

structure Line where
  label : String
  width : Nat
  gate : Bool
  e1 : Rat
  e2 : Rat
  m1 : Rat
  m2 : Rat
  cert : Option Rat
  var : Rat
  oldVar : Option Rat

/-- The workload's row map, built as the packed row path builds it: factor
    fields, then the clip field. -/
def rowMapOf (t : MomentTableDomain) (blk : FitRowBlock) :
    Option ((f : MomentFieldDomain) × (m : MomentBatchRowMap t.schema t.row f) × MomentIndicators m) := do
  let fw ← blk.workload?
  let ident := MomentBatchRowMap.identity t.schema t.row
  let some map := fw.mapping | some ⟨_,ident,MomentIndicators.empty _⟩
  let ⟨_,m,ind⟩ ← map.factor.elim (some ⟨_,ident,MomentIndicators.empty _⟩) fun fs => do
    if !fs.validSlot t.row then none
    fs.factors.foldlM (init := (⟨t.row,ident,MomentIndicators.empty _⟩ :
        (f : MomentFieldDomain) × (m : MomentBatchRowMap t.schema t.row f) × MomentIndicators m))
      fun ⟨_,m,ind⟩ f => do
        let ⟨m',ind'⟩ ← f.appendIndicators? m ind
        pure ⟨_,m',ind'⟩
  match map.clip with
  | some c =>
    if hr : 0 ≤ c.config.radius then
      let m' := m.append (c.config.field c.terms.length) (designTermsRow c.terms c.config)
        (fun row => designTermsRow_member c.terms c.config row hr)
      -- a clip appends a field; the factor's indicator fields keep their positions
      some ⟨_,m',MomentIndicators.empty _⟩
    else none
  | none => some ⟨_,m,ind⟩

def compileBlock? (blk : FitRowBlock) (compact : Bool := true) :
    Option ((t : MomentTableDomain) × Σ logical, MomentTableProgram t logical) := do
  let (fields,logical) ← logicalOfBlock blk
  let t := tableOf (← blk.inputDomain?)
  let ⟨f,m,ind⟩ ← rowMapOf t blk
  if f != fields then none
  let p ← compileMomentTable? t m ind logical
  if !compact then return ⟨t,logical,p⟩
  let p' ← compileMomentTable? t m ind logical (some p.compactGains)
  return ⟨t,logical,p'⟩

def compileWorkload? (l : FitPlanLayout) (compact : Bool := true) :
    Option ((t : MomentTableDomain) × Σ logical, MomentTableProgram t logical) :=
  compileBlock? (.single l) compact

def decoderSq (rows : List (List (Nat × Rat))) : Rat :=
  (rows.map fun r => (momentPairCompactWeights r).foldl (fun s (_,q) => s+q*q) 0).sum

/-- Total decoded noise variance at equal privacy (map(1)² · Σ decoder weight²). -/
def variance {d : MomentTableDomain} {logical : Array MomentStatRequest}
    (p : MomentTableProgram d logical) (k : Nat := 1) : Rat :=
  let m1 : Rat := p.transformation.map (rowBound k)
  m1^2 * decoderSq ((List.finRange (logical.map p.rewrite).size).map fun i =>
    (p.layout.views i).weights.map fun (j,q) => (j.val,q))

/-- The same for the row family as production builds it. -/
def oldVariance (l : FitPlanLayout) (k : Nat := 1) : Option Rat := do
  let s ← makeSpace .momentRows l.inputDomain 7
  let op ← ffiMakeFitLayout s (fitPlanLayoutValue l) (linearTermsValue [])
  let (_,_,rows) ← fitPlanRows? op
  let m1 ← (op.map (.mk .nat k)).toOption.bind (·.as .radius)
  return m1^2 * decoderSq rows

def partBLine? (w : Workload) : Option Line := do
  let small ← w.layout 8 false
  let ⟨t8,_,p8⟩ ← compileWorkload? small
  let raw := (rowsFor small.inputDomain.vector.elementDomain 8).zipIdx.map fun (r,i) => w.fixup i r
  let b ← MomentBatch.decode? t8.schema 8
    ⟨(raw.flatMap fun r => r.toList.flatMap (·.data.toList)).toArray⟩ ByteArray.empty none
  let old ← oldDecoded small raw
  let new ← decodeReleased p8 b
  let l ← w.layout 10000 false
  let ⟨_,_,p⟩ ← compileWorkload? l
  return ⟨w.label,p.layout.physical.size,near old new,p.energy (rowBound 1),p.energy (rowBound 2),
    p.transformation.map (rowBound 1),p.transformation.map (rowBound 2),
    rowCertificate p.target p.layout.physical,variance p,oldVariance l⟩

def partB : IO Unit := do
  IO.println ""
  IO.println "Part B: stage 0 row-level workloads (n = 10^4, free size), bounds {by: (), per_group: d}."
  IO.println "| workload | physical width | decode = row family (8 rows) | ideal r² d=1 | ideal r² d=2 | map d=1 | map d=2 | row cert d=1 | variance d=1 | row family variance d=1 | ratio |"
  IO.println "|---|---|---|---|---|---|---|---|---|---|---|"
  for w in workloads do
    match partBLine? w with
    | none => IO.println s!"| {w.label} | FAILED |"
    | some x => IO.println s!"| {x.label} | {x.width} | {x.gate} | {fmt x.e1} | {fmt x.e2} | {fmt x.m1} | {fmt x.m2} | {(x.cert.map fmt).getD "n/a"} | {fmt x.var} | {(x.oldVar.map fmt).getD "n/a"} | {(x.oldVar.map fun o => fmt (x.var/o)).getD "n/a"} |"


/-- Fixed size: n rows, so d = 2 is one replacement. -/
def fixedLine? (w : Workload) : Option (String × Nat × Bool × Rat × Rat × Option Rat) := do
  let small ← w.layout 8 true
  let ⟨t8,_,p8⟩ ← compileWorkload? small
  let raw := (rowsFor small.inputDomain.vector.elementDomain 8).zipIdx.map fun (r,i) => w.fixup i r
  let b ← MomentBatch.decode? t8.schema 8
    ⟨(raw.flatMap fun r => r.toList.flatMap (·.data.toList)).toArray⟩ ByteArray.empty none
  let old ← oldDecoded small raw
  let new ← decodeReleased p8 b
  let l ← w.layout 10000 true
  let ⟨_,_,p⟩ ← compileWorkload? l
  return (w.label,p.layout.physical.size,near old new,p.energy (rowBound 2),variance p 2,oldVariance l 2)

def partFixed : IO Unit := do
  IO.println ""
  IO.println "Part C: the same workloads at fixed size (n = 10^4), bounds {by: (), per_group: 2} (one replacement)."
  IO.println "| workload | physical width | decode = row family (8 rows) | ideal r² d=2 | variance d=2 | row family variance d=2 | ratio |"
  IO.println "|---|---|---|---|---|---|---|"
  for w in workloads do
    match fixedLine? w with
    | none => IO.println s!"| {w.label} | FAILED |"
    | some (label,width,gate,e2,var,old) =>
      IO.println s!"| {label} | {width} | {gate} | {fmt e2} | {fmt var} | {(old.map fmt).getD "n/a"} | {(old.map fun o => fmt (var/o)).getD "n/a"} |"

/-! ## Part D: row and joint family fixtures (step 4)

The fixtures of `tests/moment_pair_compiler.lean` that the row and joint
families compile (`rowParity`, `packedFactorParity`, `structuredFactorSetParity`).
Each block is compiled by both stacks on its legacy row space. Decoded statistics
are compared at scale zero; maps at distances 0, 1, 2 (`{by: (), per_group: k}`
against the old map at `k`). -/

structure BlockCase where
  label : String
  block : FitRowBlock
  rows : Nat
  fixup : Nat → Array FloatArray → Array FloatArray := fun _ r => r

def oldBlock? (blk : FitRowBlock) : Option Packed := do
  let s ← makeSpace .momentRows (← blk.inputDomain?) 7
  ffiMakeFitLayout s (blockTag blk) (linearTermsValue [])

def oldMapAt (p : Packed) (k : Nat) : Option Rat := (p.map (.mk .nat k)).toOption.bind (·.as .radius)

def blockLine? (c : BlockCase) : Option (String × Nat × Bool × List (Rat × Rat)) := do
  let ⟨t,_,p⟩ ← compileBlock? c.block
  let old ← oldBlock? c.block
  let input ← c.block.inputDomain?
  let raw := (rowsFor input.vector.elementDomain c.rows).zipIdx.map fun (r,i) => c.fixup i r
  let b ← MomentBatch.decode? t.schema c.rows
    ⟨(raw.flatMap fun r => r.toList.flatMap (·.data.toList)).toArray⟩ ByteArray.empty none
  let new ← decodeReleased p b
  let rows ← blockRows old c.block
  let z ← (old.invoke (.mk .momentRows raw)).toOption.bind (·.as .f64Array)
  let dec ← momentDecodeSparseRows? z rows
  let oldDec ← dec.data.toList.toArray.mapM decodeFloat
  let maps ← [0,1,2].mapM fun k => do
    pure ((p.transformation.map (rowBound k) : Rat),← oldMapAt old k)
  return (c.label,p.layout.physical.size,near oldDec new,maps)

def fixtureFields : MomentFieldDomain := ⟨#[⟨1,4,false⟩,⟨1,16,false⟩]⟩
def fixtureDesign : LinearFitDesign := ⟨[(1,0)],[[(0,0)]],true,none,true⟩

def factorA : FitFactor := ⟨1,"a",["base","other"],0,1⟩
def factorB : FitFactor := ⟨3,"b",["other","base"],1,0⟩

/-- `packedFactorParity`: codes in fields 1 and 3. -/
def factorCodes (i : Nat) (row : Array FloatArray) : Array FloatArray :=
  (row.set! 1 ⟨#[(i % 2).toFloat]⟩).set! 3 ⟨#[((i/2) % 2).toFloat]⟩

def structuredCodes (count : Nat) (i : Nat) (row : Array FloatArray) : Array FloatArray :=
  (List.range count).foldl (fun r j => r.set! (4+j) ⟨#[((i >>> j) % 2).toFloat]⟩) row

def blockCases : List BlockCase := Id.run do
  let mut cs : List BlockCase := []
  for fixed in [false,true] do
    let size := if fixed then "fixed" else "free"
    let d := momentDatasetDomain fixtureFields 4 fixed
    let l : LinearFitLayout := ⟨d,fixtureDesign⟩
    cs := cs ++ [⟨s!"rowParity single ({size})",.single ⟨.linear l,none,none⟩,4,fun _ r => r⟩,
      ⟨s!"rowParity joint ({size})",.joint ⟨[l],none,none⟩,4,fun _ r => r⟩]
    let fs : FitFactorSet := ⟨[factorA,factorB]⟩
    let logical : MomentFieldDomain := ⟨#[⟨2,2,false⟩,⟨1,1,false⟩,⟨1,32,false⟩,⟨1,1,true⟩]⟩
    let d := momentDatasetDomain logical 12 fixed
    let x : LinearFieldRef := (0,0)
    let t : LinearFieldRef := (1,0)
    let u : LinearFieldRef := (3,0)
    match fs.expand? d ⟨[(2,0)],[[x],[t],[u],[x,t],[x,u],[t,u],[x,t,u]],true,none,true⟩,
        fs.expand? d ⟨[(2,0)],[[x],[t],[u]],true,none,true⟩ with
    | some l, some smaller =>
      cs := cs ++ [⟨s!"packedFactorParity single ({size})",.single ⟨.linear l,none,some fs⟩,12,factorCodes⟩,
        ⟨s!"packedFactorParity joint ({size})",.joint ⟨[l,smaller],some ⟨d,none,some fs⟩,none⟩,12,factorCodes⟩]
    | _,_ => pure ()
  for count in [1,2] do
    let fs : FitFactorSet := ⟨(List.range count).map fun i => ⟨4+i,s!"g{i}",["a","b"],0,1⟩⟩
    let d := momentDatasetDomain (⟨#[⟨1,2,false⟩,⟨1,4,false⟩,⟨1,3,true⟩,⟨1,2,false⟩] ++
      (Array.range count).map (fun _ => ⟨1,1,true⟩)⟩ : MomentFieldDomain) 64 false
    let terms := (List.range count).foldl (fun ts i => ts ++ ts.map (fun t => t ++ [(4+i,0)]))
      ([[],[(0,0)]] : List LinearTerm)
    let design : LinearFitDesign := ⟨[(1,0)],terms.filter (!·.isEmpty) ++ [[(3,0)],[(3,0),(4,0)]],true,some (2,0),true⟩
    match fs.expand? d design, fs.expand? d { design with terms := terms.filter (!·.isEmpty),responseGram := false } with
    | some l, some simpler =>
      let base : FitPlanLayout := ⟨.linear l,none,some fs⟩
      cs := cs ++ [⟨s!"structuredFactorSetParity {count} single",.single base,16,structuredCodes count⟩,
        ⟨s!"structuredFactorSetParity {count} joint",.joint ⟨[l,simpler],some base.rowMap,none⟩,16,structuredCodes count⟩]
    | _,_ => pure ()
  return cs

def partD : IO Unit := do
  IO.println ""
  IO.println "Part D: row and joint family fixtures. Map ratio new/old at {by: (), per_group: k}."
  IO.println "| fixture | width | decode = old | map k=0 (new, old) | ratio k=1 | ratio k=2 | no larger |"
  IO.println "|---|---|---|---|---|---|---|"
  for c in blockCases do
    match blockLine? c with
    | none => IO.println s!"| {c.label} | FAILED |"
    | some (label,width,gate,maps) =>
      let ratio (i : Nat) := match maps[i]? with
        | some (n,o) => if o == 0 then (if n == 0 then "0/0" else "inf") else fmt (n/o)
        | none => "n/a"
      let zero := match maps[0]? with | some (n,o) => s!"{fmt n}, {fmt o}" | none => "n/a"
      let ok := maps.all fun (n,o) => n ≤ o
      IO.println s!"| {label} | {width} | {gate} | {zero} | {ratio 1} | {ratio 2} | {ok} |"

/-- P3 gate: the one-hot rewrite as a plain function (no proof). Coordinates
    in `C` form one one-hot field: e_j·e_k = 0 (j ≠ k), e_j² = e_j. -/
def oneHotSide (C : List Nat) (m : List MomentFactor) : Option (List MomentFactor) :=
  let hot := (m.filter fun f => f.field ∈ C).map (·.field)
  if hot.dedup.length > 1 then none
  else some ((m.filter fun f => f.field ∉ C) ++ (hot.dedup.map fun j => ({field := j} : MomentFactor)))

def oneHotTerm (C : List Nat) (t : MomentStatTerm) : Option MomentStatTerm :=
  if t.outer == .singleton then do
    let m ← oneHotSide C (t.left ++ t.right)
    some {t with left := m, right := []}
  else do
    let l ← oneHotSide C t.left
    let r ← oneHotSide C t.right
    some {t with left := l, right := r}

def oneHotRequest (C : List Nat) (r : MomentStatRequest) : MomentStatRequest :=
  r.filterMap (oneHotTerm C)

/-- Completeness (Σ_j e_j = 1): a row term without a one-hot factor is split by level. -/
def sliceRequest (C : List Nat) (r : MomentStatRequest) : MomentStatRequest :=
  r.flatMap fun t =>
    if t.outer == .singleton && !(t.left ++ t.right).any (·.field ∈ C) then
      C.map fun j => {t with left := t.left ++ t.right ++ [{field := j}], right := []}
    else [t]

def p3Gate : IO Unit := do
  IO.println ""
  IO.println "P3 gate (simulated rewrite, workload 4):"
  let some w := workloads.find? (·.label.startsWith "4 ") | throw (IO.userError "no 4")
  let some l := w.layout 10000 false | throw (IO.userError "layout")
  let some (fields,logical) := logicalOf l | throw (IO.userError "logical")
  let t := tableOf l.inputDomain
  let some ⟨f,m,_⟩ := rowMapOf t (.single l) | throw (IO.userError "map")
  let coords := momentCoordinates f
  let hotField := f.fields.size - 1
  let C := (List.range coords.size).filter fun j => (coords[j]?.map (·.1.val)) == some hotField
  IO.println s!"  one-hot coordinates {C}; fields equal {f == fields}"
  let report (name : String) (rs : Array MomentStatRequest) : IO Unit :=
    match compileMomentTable? t m (MomentIndicators.empty _) rs with
    | none => IO.println s!"  {name}: refused"
    | some p => IO.println s!"  {name}: width {p.layout.physical.size}, ideal r² d=1 {fmt (p.energy (rowBound 1))}, total variance {fmt (variance p)}"
  report "no rewrite" logical
  report "zero + idempotent" (logical.map (oneHotRequest C))
  report "zero + idempotent + sliced" (logical.map fun r => oneHotRequest C (sliceRequest C r))

/-! ## Part E: weighted mass (step 4)

Keyed terms whose mass sums a nonnegative weight field, with the weight once in
each monomial. Decoded values are compared with the term's reference value
(`momentTermValue`); each statistic's map, compiled alone, with the radius
`factor·T·W·A·B` (factor 1 for diagonals and exclusive buckets, 3 otherwise). -/

def weightedFields : MomentFieldDomain := ⟨#[⟨1,3,false⟩,⟨1,4,false⟩,⟨1,2,true⟩]⟩

def weightedTable : MomentTableDomain := ⟨schema,weightedFields,9,[]⟩

def weightOf (r : RegressionRow) : Rat := (r.slot : Rat)/2

def weightedBatch (rows : Array RegressionRow) : Option MomentBatch :=
  MomentBatch.decode? schema rows.size
    ⟨(rows.toList.flatMap fun r => [toF r.x,toF r.y,toF (weightOf r)]).toArray⟩
    (keyBytes [rows.toList.map (fun r => (r.person : Int)),rows.toList.map (fun r => (r.site : Int))]) none

def weightedRows (rows : Array RegressionRow) : MomentTermRows :=
  rows.toList.map fun r => ([r.person,r.site],fun c => if c = 0 then r.x else if c = 1 then r.y else weightOf r)

def wterm (outer inner : MomentTermGroup) (l r : List Nat) : MomentStatTerm :=
  {outer, inner, left := (2::l).map fun c => ⟨c,0⟩, right := (2::r).map fun c => ⟨c,0⟩,
   mass := ⟨.rows,some 2⟩}

/-- Statistic, and its expected radius per unit of total `T` (factor·W·A·B). -/
def weightedStats : List (String × MomentStatTerm × Rat) :=
  [("site weighted mean product x·y (shared buckets)",wterm (.keys [1]) (.keys []) [0] [1],3*2*3*4),
   ("person weighted mean square x·x (exclusive buckets)",wterm (.keys [0]) (.keys []) [0] [0],1*2*3*3),
   ("person-site cell x·y (exclusive)",wterm (.keys [0]) (.keys [1]) [0] [1],1*2*3*4),
   ("site diagonal x·y",wterm (.keys [1]) .singleton [0] [1],1*2*3*4),
   ("site weighted mass (both sides w only)",wterm (.keys [1]) (.keys []) [] [],3*2*1*1)]

def partE : IO Unit := do
  IO.println ""
  IO.println "Part E: weighted mass. Bounds {by: [person], num_groups: k, per_group: 3, exclusive}; T = 3k."
  let logical : Array MomentStatRequest := (weightedStats.map fun (_,t,_) => [t]).toArray
  let some p := compileMomentTable? weightedTable (MomentBatchRowMap.identity weightedTable.schema weightedTable.row)
    (MomentIndicators.empty _) logical | throw (IO.userError "weighted: compiler refused")
  let fixtures : List (String × Array RegressionRow) :=
    [("fixture",regressionFixture),("empty",#[])] ++
      (List.range 3).map fun q => (s!"without person {q}",regressionFixture.filter (·.person != q))
  for (name,rows) in fixtures do
    let some b := weightedBatch rows | throw (IO.userError s!"batch {name}")
    let reference := logical.map fun r => r.value (MomentTermData.ofRows (weightedRows rows))
    let released := decodeReleased p b
    IO.println s!"  {name}: member {@decide _ (weightedTable.memberDecidable b)}, exact decode = reference {decodeExact p b == reference}, released near reference {released.all (near · reference)}"
  IO.println "| statistic | map k=1 | expected k=1 | map k=2 | expected k=2 |"
  IO.println "|---|---|---|---|---|"
  for (label,t,per) in weightedStats do
    match compileMomentTable? weightedTable (MomentBatchRowMap.identity weightedTable.schema weightedTable.row)
        (MomentIndicators.empty _) #[[t]] with
    | none => IO.println s!"| {label} | REFUSED |"
    | some q =>
      let m (k : Nat) : Rat := q.transformation.map (personBounds k)
      IO.println s!"| {label} | {fmt (m 1)} | {fmt (per*3)} | {fmt (m 2)} | {fmt (per*6)} |"

/-! ## Part F: lag windows (step 4)

The lag request of `packedLagTupleParity` (tests/moment_pair_compiler.lean)
plus three more atoms, on the regression fixture with a time lane. Each old
lag atom becomes a window term as in stage 1 (`experiments/MomentTerm.lean`,
`ofLag`): a {1} window on the person (and site, when the atom is keyed),
left monomial one step back, mass over raw rows. Decoded values are compared
with the term reference (`momentTermValue`) and with the old atom value
(`MomentLagAtom.value`); maps with the old lag compiler's at person distance
k on a person-exclusive bound. -/

def ofLag (a : MomentLagAtom) : MomentStatTerm :=
  { sample := .windows ([0] ++ a.key.toList.map (fun _ => 1)) 2 [1],
    outer := match a.divisor with
      | .none => .singleton
      | .person => .keys [0]
      | .key => .keys [1]
      | .dataset => .all,
    inner := .singleton,
    left := a.left.map (⟨·,1⟩), right := a.right.map (⟨·,0⟩),
    mass := {sample := .rows} }

def ofLagRequest (r : MomentLagRequest) : MomentStatRequest :=
  r.map fun (q,a) => {ofLag a with coefficient := q}

def lagRequests : Array MomentLagRequest :=
  #[momentLagSymmetricTerm (some 0) .none 1 [0] [1], momentLagSymmetricTerm (some 0) .key 1 [0] [1],
    momentLagSymmetricTerm none .none 1 [0] [1], momentLagSymmetricTerm none .person 1 [0] [2],
    [(1,⟨some 0,.key,[0],[0]⟩)]]

/-- Atoms the old lag compiler refuses. -/
def lagExtra : Array MomentLagRequest := #[momentLagSymmetricTerm none .dataset 1 [2] [2]]

def lagSchema : MomentInputSchema := ⟨[1,1,1],[.equality,.equality,.index],[]⟩

def lagTable : MomentTableDomain := ⟨lagSchema,regressionFieldDomain,9,[]⟩

def lagBatch (rows : Array RegressionRow) : Option MomentBatch :=
  MomentBatch.decode? lagSchema rows.size
    ⟨(rows.toList.flatMap fun r => [toF r.x,toF r.t,toF r.y]).toArray⟩
    (keyBytes [rows.toList.map (fun r => (r.person : Int)),rows.toList.map (fun r => (r.site : Int)),
      rows.toList.map (fun r => (r.slot : Int))]) none

def coordinate (r : RegressionRow) (j : Nat) : Rat :=
  if j = 0 then r.x else if j = 1 then r.t else r.y

def lagTableRows (rows : Array RegressionRow) : MomentTermRows :=
  rows.toList.map fun r => ([r.person,r.site,r.slot],coordinate r)

def lagUnits (rows : Array RegressionRow) : List (List MomentLagRow) :=
  (List.range 3).filterMap fun p =>
    let us := (rows.filter (fun r => r.person == p)).toList
    if us.isEmpty then none else some (us.map fun r => (r.slot,⟨fun _ => r.site,coordinate r⟩))

def openBounds (k : Nat) : List MomentBound := [{lanes := [0], groups := some k, perGroup := some 3}]

def partF : IO Unit := do
  IO.println ""
  IO.println "Part F: lag windows."
  let logical := lagRequests.map ofLagRequest
  let some p := compileMomentTable? lagTable (MomentBatchRowMap.identity lagTable.schema lagTable.row)
    (MomentIndicators.empty _) logical | throw (IO.userError "lag: compiler refused")
  let row : MomentKeyedRowDomain (List Nat) := {row := regressionFieldDomain, time := some (.key 1 8)}
  let d := momentDatasetDomain (momentDatasetDomain row 3 false) 3 false
  let some cal := momentPersonCalendar? d | throw (IO.userError "calendar")
  let features := momentReductionFeatures regressionFieldDomain
  let some l := compileMomentLagViews? lagRequests #[] (momentLagScalarRepresentative (d := cal.domain) features)
    | throw (IO.userError "old lag views")
  let some legacy := compileMomentLagReduction? d features l.physical | throw (IO.userError "old lag program")
  let some oldTx := legacy.toTransformation? | throw (IO.userError "old lag transformation")
  IO.println s!"  {logical.size} statistics; physical width old {l.physical.size}, new {p.layout.physical.size}"
  let fixtures : List (String × Array RegressionRow) :=
    [("fixture",regressionFixture),("reversed",regressionFixture.reverse),("empty",#[]),
     ("duplicate time, same site",regressionFixture.push ⟨0,1,0,0,0,1⟩)] ++
      (List.range 3).map fun q => (s!"without person {q}",regressionFixture.filter (·.person != q))
  for (name,rows) in fixtures do
    let some b := lagBatch rows | throw (IO.userError s!"batch {name}")
    let reference := logical.map fun r => r.value (MomentTermData.ofRows (lagTableRows rows))
    let old := lagRequests.map fun r => momentLagRequestValue r (lagUnits rows)
    let released := decodeReleased p b
    IO.println s!"  {name}: member {@decide _ (lagTable.memberDecidable b)}, exact decode = term reference {decodeExact p b == reference}, = old atom value {reference == old}, released near {released.all (near · reference)}"
  IO.println "| bounds | old map d=k | new map | ratio | old map d=2k |"
  IO.println "|---|---|---|---|---|"
  for k in ([0,1,2] : List Nat) do
    let oldMap : Rat := oldTx.map k
    let newMap : Rat := p.transformation.map (personBounds k)
    let ratio := if k == 0 then "-" else fmt (newMap/oldMap)
    IO.println s!"| person exclusive, num_groups {k}, per_group 3 | {fmt oldMap} | {fmt newMap} | {ratio} | {fmt (oldTx.map (2*k))} |"
  let big : MomentTableDomain := {lagTable with maxRows := 10000}
  let some pBig := compileMomentTable? big (MomentBatchRowMap.identity big.schema big.row)
    (MomentIndicators.empty _) logical | throw (IO.userError "lag: big table refused")
  for k in ([1,2] : List Nat) do
    let o : Rat := oldTx.map k
    let n9 : Rat := p.transformation.map (openBounds k)
    let nb : Rat := pBig.transformation.map (openBounds k)
    IO.println s!"| person not exclusive, num_groups {k}, max_rows 9 | {fmt o} | {fmt n9} | {fmt (n9/o)} | - |"
    IO.println s!"| person not exclusive, num_groups {k}, max_rows 10^4 | {fmt o} | {fmt nb} | {fmt (nb/o)} | - |"
  -- one statistic per request, compiled alone
  IO.println "| request | old map k=1 | new map k=1 | old map k=2 | new map k=2 |"
  IO.println "|---|---|---|---|---|"
  for r in lagRequests ++ lagExtra do
    let some l1 := compileMomentLagViews? #[r] #[] (momentLagScalarRepresentative (d := cal.domain) features)
      | IO.println s!"| {(r.head?.map (·.2)).map repr} | old refused | |"
    let new1 := (compileMomentTable? lagTable (MomentBatchRowMap.identity lagTable.schema lagTable.row)
        (MomentIndicators.empty _) #[ofLagRequest r]).map fun q => fmt (q.transformation.map (personBounds 1))
    let some o1 := (compileMomentLagReduction? d features l1.physical).bind (·.toTransformation?)
      | IO.println s!"| {(r.head?.map (·.2)).map repr} | old refused | {new1.getD "REFUSED"} |"
    match compileMomentTable? lagTable (MomentBatchRowMap.identity lagTable.schema lagTable.row)
        (MomentIndicators.empty _) #[ofLagRequest r] with
    | none => IO.println s!"| {repr r} | {fmt (o1.map (1 : Nat))} | REFUSED |"
    | some q => IO.println s!"| {(r.head?.map (·.2)).map repr} | {fmt (o1.map (1 : Nat))} | {fmt (q.transformation.map (personBounds 1))} | {fmt (o1.map (2 : Nat))} | {fmt (q.transformation.map (personBounds 2))} |"

/-! ## Part G: one release, three families (step 4)

A lag term, a weighted grouped mean and a factor term in one compile, on one
table: lanes person, site, slot; fields x, t, y, a nonnegative weight w and a
factor code; the factor's indicator field appended by the row map. -/

def mixedRaw : MomentFieldDomain := ⟨#[⟨1,3,false⟩,⟨1,2,false⟩,⟨1,4,false⟩,⟨1,2,true⟩,⟨1,1,true⟩]⟩

def mixedSchema : MomentInputSchema := ⟨[1,1,1,1,1],[.equality,.equality,.index],[]⟩

def mixedTable : MomentTableDomain := ⟨mixedSchema,mixedRaw,9,[]⟩

def mixedFactor : FitFactor := ⟨4,"g",["a","b"],0,1⟩

def codeOf (r : RegressionRow) : Nat := r.slot % 2

def mixedBatch (rows : Array RegressionRow) : Option MomentBatch :=
  MomentBatch.decode? mixedSchema rows.size
    ⟨(rows.toList.flatMap fun r => [toF r.x,toF r.t,toF r.y,toF (weightOf r),toF (codeOf r)]).toArray⟩
    (keyBytes [rows.toList.map (fun r => (r.person : Int)),rows.toList.map (fun r => (r.site : Int)),
      rows.toList.map (fun r => (r.slot : Int))]) none

def mixedRows (rows : Array RegressionRow) : MomentTermRows :=
  rows.toList.map fun r => ([r.person,r.site,r.slot],fun c =>
    if c < 3 then coordinate r c else if c = 3 then weightOf r else if c = 4 then (codeOf r : Rat)
    else if c = 5 + codeOf r then 1 else 0)

def mixedStats : List (String × MomentStatRequest) :=
  [("lag x·t, site series, site mean", ofLagRequest (momentLagSymmetricTerm (some 0) .key 1 [0] [1])),
   ("weighted site mean x·y", [{outer := .keys [1], inner := .keys [], left := [⟨3,0⟩,⟨0,0⟩], right := [⟨3,0⟩,⟨2,0⟩], mass := ⟨.rows,some 3⟩}]),
   ("factor level a: Σ x", [{outer := .singleton, inner := .all, left := [⟨5,0⟩], right := [⟨0,0⟩]}]),
   ("factor level b: Σ y", [{outer := .singleton, inner := .all, left := [⟨6,0⟩], right := [⟨2,0⟩]}])]

def partG : IO Unit := do
  IO.println ""
  IO.println "Part G: one release with a lag term, a weighted grouped mean and factor terms."
  let ident := MomentBatchRowMap.identity mixedTable.schema mixedTable.row
  let some ⟨m,ind⟩ := mixedFactor.appendIndicators? ident (MomentIndicators.empty _)
    | throw (IO.userError "factor map")
  let compile (rs : Array MomentStatRequest) := compileMomentTable? mixedTable m ind rs
  let logical := (mixedStats.map (·.2)).toArray
  let some p := compile logical | throw (IO.userError "mixed: compiler refused")
  IO.println s!"  {logical.size} statistics, physical width {p.layout.physical.size}"
  let fixtures : List (String × Array RegressionRow) :=
    [("fixture",regressionFixture),("empty",#[])] ++
      (List.range 3).map fun q => (s!"without person {q}",regressionFixture.filter (·.person != q))
  for (name,rows) in fixtures do
    let some b := mixedBatch rows | throw (IO.userError s!"batch {name}")
    let reference := logical.map fun r => r.value (MomentTermData.ofRows (mixedRows rows))
    IO.println s!"  {name}: member {@decide _ (mixedTable.memberDecidable b)}, exact decode = term reference {decodeExact p b == reference}, released near {(decodeReleased p b).all (near · reference)}"
  IO.println "| statistic | map alone k=1 | map alone k=2 |"
  IO.println "|---|---|---|"
  let mut sq1 : Rat := 0
  let mut sq2 : Rat := 0
  for (label,r) in mixedStats do
    match compile #[r] with
    | none => IO.println s!"| {label} | REFUSED | |"
    | some q =>
      let m1 : Rat := q.transformation.map (personBounds 1)
      let m2 : Rat := q.transformation.map (personBounds 2)
      sq1 := sq1 + m1^2
      sq2 := sq2 + m2^2
      IO.println s!"| {label} | {fmt m1} | {fmt m2} |"
  IO.println s!"| one release | {fmt (p.transformation.map (personBounds 1))} | {fmt (p.transformation.map (personBounds 2))} |"
  IO.println s!"| √(Σ alone²) | {fmt (momentSqrtUpper sq1)} | {fmt (momentSqrtUpper sq2)} |"

/-! ## Part H: grouped windows, mass over windows (step 4)

Part A's regression requests over window fields, as the windowed grouped plans
compile them: a grouped window map (one person in, one person out) chained
with the pair reduction on the aligned rows. New terms read the same fields
with offsets, on the person series, with mass counted over complete windows. -/

def windowSpecs : List (String × List Nat × List (Nat × Nat)) :=
  [("lags {1}: x, y, lag(y,1)", [1], [(0,0),(2,0),(2,1)]),
   ("lags {1,2}: x, lag(x,2), lag(y,1)", [1,2], [(0,0),(0,2),(2,1)])]

def onWindows (lags : List Nat) (refs : List (Nat × Nat)) (t : MomentStatTerm) : MomentStatTerm :=
  let sample := MomentTermSample.windows [0] 2 lags
  let factor (f : MomentFactor) : MomentFactor := let (c,o) := refs[f.field]!; ⟨c,o⟩
  {t with sample, mass := {sample}, left := t.left.map factor, right := t.right.map factor}

def partH : IO Unit := do
  IO.println ""
  IO.println "Part H: grouped windows, mass over complete windows."
  let some requests := (momentPairRegressionRequests design components).mapM fun
      | .equality r => some r
      | .lag _ => none
    | throw (IO.userError "lag request")
  let row : MomentKeyedRowDomain (List Nat) := {row := regressionFieldDomain, time := some (.key 1 8)}
  let d := momentDatasetDomain (momentDatasetDomain row 3 false) 3 false
  let some cal := momentPersonCalendar? d | throw (IO.userError "calendar")
  for (spec,lags,refs) in windowSpecs do
    let some ⟨w,fields⟩ := PersonSampleSpec.bindFields? cal.domain.row lags refs false | throw (IO.userError s!"bind {spec}")
    let align := cal.groupedWindowMap w fields false
    let out := align.outputDomain
    let some oldLayout := compileMomentPairViews? requests | throw (IO.userError "old layout")
    let some oldProgram := compileMomentReduction? out (some 1) (fun k j => k[j]?.getD 0)
      (momentReductionFeatures out.vector.elementDomain.vector.elementDomain.row) oldLayout
      | throw (IO.userError "old program")
    let some oldTx := oldProgram.toTransformation? | throw (IO.userError "old transformation")
    let logical := requests.map fun r => r.toTerms.map (onWindows lags refs)
    let some p := compileMomentTable? lagTable (MomentBatchRowMap.identity lagTable.schema lagTable.row)
      (MomentIndicators.empty _) logical | throw (IO.userError s!"{spec}: compiler refused")
    IO.println s!"  {spec}: {logical.size} statistics; physical width old {oldLayout.physical.size}, new {p.layout.physical.size}"
    let fixtures : List (String × Array RegressionRow) :=
      [("fixture",regressionFixture),("empty",#[]),("duplicate time, same site",regressionFixture.push ⟨0,1,0,0,0,1⟩)] ++
        (List.range 3).map fun q => (s!"without person {q}",regressionFixture.filter (·.person != q))
    let mut ok := true
    let mut oldOk := true
    for (_,rows) in fixtures do
      let some b := lagBatch rows | throw (IO.userError "batch")
      let reference := logical.map fun r => r.value (MomentTermData.ofRows (lagTableRows rows))
      ok := ok && @decide _ (lagTable.memberDecidable b) && decodeExact p b == reference &&
        (decodeReleased p b).all (near · reference)
      -- the old pipeline: align each person's windows, reduce, decode its views
      let people := (List.range 3).filterMap fun q =>
        let us := (rows.filter (·.person == q)).toList.map fun r =>
          ([r.site,r.slot],#[⟨#[toF r.x]⟩,⟨#[toF r.t]⟩,⟨#[toF r.y]⟩])
        if us.isEmpty then none else some us
      let z : FloatArray := oldTx.eval (align.eval people)
      let some zs := z.data.toList.mapM decodeFloat | throw (IO.userError "old decode")
      let zs := zs.toArray
      let oldDecoded := (List.finRange requests.size).toArray.map fun i =>
        ((oldLayout.views i).weights.map fun (j,q) => q*zs[j.val]!).sum
      oldOk := oldOk && near oldDecoded reference
    IO.println s!"    {fixtures.length} fixtures: member, exact decode = term reference, released near: {ok}; old pipeline decode near term reference: {oldOk}"
    IO.println "| bounds | old map | new map | ratio |"
    IO.println "|---|---|---|---|"
    for k in ([0,1,2] : List Nat) do
      let oldMap : Rat := oldTx.map k
      let newMap : Rat := p.transformation.map (personBounds k)
      IO.println s!"| person exclusive, num_groups {k}, per_group 3 | {fmt oldMap} | {fmt newMap} | {if k == 0 then "-" else fmt (newMap/oldMap)} |"

/-! ## Part I: two models sharing statistics (step 4)

A grouped mixed model (Part A's 105 statistics) and a pooled least-squares
fit on the same design, which needs the pooled Gram the mixed model also
requests. Each model compiled alone, then both in one release; maps compared
in squares (zCDP at equal noise). -/

def partI : IO Unit := do
  IO.println ""
  IO.println "Part I: a mixed model and a pooled OLS fit sharing the pooled Gram."
  let eqs (cs : List MomentPairComponent) : Option (Array MomentStatRequest) := do
    let rs ← (momentPairRegressionRequests design cs).mapM fun (q : MomentCovarianceRequest) => match q with
      | .equality r => some r
      | .lag _ => none
    return rs.map MomentPairRequest.toTerms
  let some mixed := eqs components | throw (IO.userError "mixed")
  let some ols := eqs [⟨.equality .singleton,[(1,[],[])]⟩] | throw (IO.userError "ols")
  let compile (rs : Array MomentStatRequest) := compileMomentTable? table
    (MomentBatchRowMap.identity table.schema table.row) (MomentIndicators.empty _) rs
  let some pm := compile mixed | throw (IO.userError "mixed refused")
  let some po := compile ols | throw (IO.userError "ols refused")
  let some pj := compile (mixed ++ ols) | throw (IO.userError "joint refused")
  let shared := (ols.filter fun r => mixed.contains r).size
  IO.println s!"  statistics: mixed {mixed.size}, OLS {ols.size} ({shared} requested identically by both); physical width mixed {pm.layout.physical.size}, OLS {po.layout.physical.size}, joint {pj.layout.physical.size}"
  for (name,rows) in [("fixture",regressionFixture),("without person 1",regressionFixture.filter (·.person != 1))] do
    let some b := batchOf rows | throw (IO.userError "batch")
    let reference := (mixed ++ ols).map fun r => r.value (MomentTermData.ofRows (rows.toList.map fun r =>
      ([r.person,r.site],fun c => if c = 0 then r.x else if c = 1 then r.t else r.y)))
    IO.println s!"  {name}: joint exact decode = term reference {decodeExact pj b == reference}"
  IO.println "| bounds | mixed map² | OLS map² | separate total | joint map² | joint / separate |"
  IO.println "|---|---|---|---|---|---|"
  for k in ([1,2] : List Nat) do
    let sq (q : Rat) : Rat := q^2
    let a := sq (pm.transformation.map (personBounds k))
    let o := sq (po.transformation.map (personBounds k))
    let j := sq (pj.transformation.map (personBounds k))
    IO.println s!"| person exclusive, num_groups {k} | {fmt a} | {fmt o} | {fmt (a+o)} | {fmt j} | {fmt (j/(a+o))} |"

/-! ## Part J: keyed person, grouped and mixed fixtures (step 4)

The statistics of the person, grouped and mixed fixtures of
`tests/moment_pair_compiler.lean`, on their data (rows (x, y) = (0,0), (1,1),
(2,4), (4,16), fields of radius 4 and 16). The old side is the old compiler
on its person domain (map at person distance k, decode of its release); the
new side is the same requests on a table with lanes person, then the
fixture's keys, under {by: [person], num_groups: k, per_group: cap,
exclusive}. -/

def pfFields : MomentFieldDomain := ⟨#[⟨1,4,false⟩,⟨1,16,false⟩]⟩

abbrev PfPerson := List (List Nat × Rat × Rat)

def pfTable (lanes cap people : Nat) : MomentTableDomain :=
  ⟨⟨[1,1],List.replicate (lanes+1) .equality,[]⟩,pfFields,cap*people,[{lanes := [0], maxLength := some cap}]⟩

def pfBatch (lanes : Nat) (persons : List PfPerson) : Option MomentBatch :=
  let rows := persons.zipIdx.flatMap fun (p,i) => p.map fun (ks,x,y) => (i :: ks,x,y)
  MomentBatch.decode? ⟨[1,1],List.replicate (lanes+1) .equality,[]⟩ rows.length
    ⟨(rows.flatMap fun (_,x,y) => [toF x,toF y]).toArray⟩
    (keyBytes ((List.range (lanes+1)).map fun j => rows.map fun (ks,_,_) => ((ks[j]?.getD 0 : Nat) : Int))) none

def pfRowsOf (persons : List PfPerson) : MomentTermRows :=
  persons.zipIdx.flatMap fun (p,i) => p.map fun (ks,x,y) => (i :: ks,fun c => if c = 0 then x else y)

def pfOld (persons : List PfPerson) : List (List (List Nat × Array FloatArray)) :=
  persons.map (·.map fun (ks,x,y) => (ks,#[⟨#[toF x]⟩,⟨#[toF y]⟩]))

def capBounds (k cap : Nat) : List MomentBound :=
  [{lanes := [0], groups := some k, perGroup := some cap, exclusive := true}]

def pfData : List PfPerson := [[([0],0,0),([1],1,1)],[([1],2,4),([0],4,16)]]
def pfSingles : List PfPerson := [[([0],0,0)],[([1],1,1)],[([1],2,4)],[([0],4,16)]]
def pfInterleaved : List PfPerson := [[([0],0,0),([1],2,4)],[([1],1,1),([0],4,16)]]

/-- Decode a release through sparse rows, exactly. -/
def sparseDecode (z : FloatArray) (rows : List (List (Nat × Rat))) : Option (Array Rat) := do
  let zs := (← z.data.toList.mapM decodeFloat).toArray
  return (rows.map fun r => (r.map fun (j,q) => q*zs[j]!).sum).toArray

/-- Remap the key groups of a term (pair key `i` is table lane `i+1`). -/
def remapGroup (f : List Nat → List Nat) : MomentTermGroup → MomentTermGroup
  | .keys ls => .keys (f ls)
  | .singleton => .singleton

structure PortCase where
  label : String
  lanes : Nat
  cap : Nat
  people : Nat
  persons : List PfPerson
  logical : Array MomentPairRequest
  oldMap : Nat → Option Rat
  oldDecode : Option (Array Rat)
  oldWidth : Nat
  regroup : List Nat → List Nat := id
  allocation : Option MomentPairAllocation := none

def portLine (c : PortCase) : IO Unit := do
  let t := pfTable c.lanes c.cap c.people
  let logical := c.logical.map fun r => r.toTerms.map fun u =>
    {u with outer := remapGroup c.regroup u.outer, inner := remapGroup c.regroup u.inner}
  let some p := compileMomentTable? t (MomentBatchRowMap.identity t.schema t.row) (MomentIndicators.empty _) logical
      c.allocation
    | IO.println s!"| {c.label} | REFUSED |"
  let some b := pfBatch c.lanes c.persons | throw (IO.userError s!"{c.label}: batch")
  let reference := logical.map fun r => r.value (MomentTermData.ofRows (pfRowsOf c.persons))
  let exact := decodeExact p b == reference
  let released := (decodeReleased p b).all (near · reference)
  let old := match c.oldDecode with
    | some o => if near o reference then "yes" else s!"NO {o.toList.map fmt} vs {reference.toList.map fmt}"
    | none => "-"
  let newMap (k : Nat) : Rat := p.transformation.map (capBounds k c.cap)
  let ratio (k : Nat) : String := match c.oldMap k with
    | some o => if o == 0 then s!"{fmt (newMap k)}/0" else fmt (newMap k/o)
    | none => "n/a"
  let zero := match c.oldMap 0 with
    | some o => s!"{fmt (newMap 0)}, {fmt o}" | none => "n/a"
  let ok := ([1,2] : List Nat).all fun k => match c.oldMap k with
    | some o => newMap k ≤ o | none => false
  let gap := match c.oldMap 1 with
    | some o => s!"{toF ((newMap 1 - o)/o * 1e12)}e-12 rel; rounding allowance 2E new {toF (2*p.allowance*1e12)}e-12, old {toF ((c.oldMap 0).getD 0*1e12)}e-12; sqrt part equal: {momentSqrtUpper (p.energy (capBounds 1 c.cap)) == o - (c.oldMap 0).getD 0}"
    | none => "n/a"
  IO.println s!"| {c.label} | {c.oldWidth}/{p.layout.physical.size} | {@decide _ (t.memberDecidable b)} | {exact && released} | {old} | {zero} | {ratio 1} | {ratio 2} | {ok} | {gap} |"

def pfDomain (cap people : Nat) (time : Option (MomentTimeAxis (List Nat)) := none) :=
  momentDatasetDomain (momentDatasetDomain ({row := pfFields, time} : MomentKeyedRowDomain (List Nat)) cap false) people false

def personCase (label : String) (cap people : Nat) (persons : List PfPerson) (requests : Array MomentPairRequest)
    (allocation : Option MomentPairAllocation := none) : Option PortCase := do
  let d := pfDomain cap people
  let work : PersonFitEqualityWorkload d := ⟨.rows,.unkeyed,requests,allocation⟩
  let (program,rows) ← work.compile?
  let tx ← program.program.toTransformationWithEval?
  let z : FloatArray := tx.val.eval (pfOld persons)
  return { label := label, lanes := 1, cap := cap, people := people, persons := persons, logical := requests, oldMap := fun k => some (tx.val.map k), oldDecode := sparseDecode z rows, oldWidth := z.size, allocation := allocation }

def groupedCase (label : String) (slots : List Nat) (persons : List PfPerson) (requests : Array MomentPairRequest) :
    Option PortCase := do
  let s ← MomentInputSchema.ofCodes? [1,1] [0,0,1]
  let keys ← s.keyProjections? [slots]
  let d := pfDomain 2 3
  let work : PersonFitEqualityWorkload d := ⟨.rows,.grouped keys.val,requests,none⟩
  let (program,_) ← work.compile?
  let tx ← program.program.toTransformationWithEval?
  return { label := label, lanes := 3, cap := 2, people := 3, persons := persons, logical := requests, oldMap := fun k => some (tx.val.map k), oldDecode := none, oldWidth := program.program.width, regroup := fun ls => if ls == [1] then slots.map (·+1) else ls }

def mixedCase (label : String) (persons : List PfPerson) (spec : Value) (gain : Float) (mode : UInt8) :
    Option PortCase := do
  let d := pfDomain 2 3
  let sp ← makeSpace .momentShared d 7
  let design : LinearFitDesign := ⟨[(1,0)],[[(0,0)]],true,none,true⟩
  let p ← ffiMakeMixedFitLayout sp (linearDesignValue design) spec (.mk .float gain) mode
  let (tag,width,rows) ← fitPlanRows? p
  let layout ← readMixedFitLayout? tag
  let logical := mixedEqualityRequests (← layout.workload? 2)
  let index := layout.slotIndex
  let g := index.tSlot layout.residualIndex 0 0
  let q ← decodeFloat gain
  let allocation : Option MomentPairAllocation := if gain == 1 then none else
    some (.priority ((List.range (index.tStride-1)).map (g+·)) q)
  let z ← (p.invoke (.mk .momentSharedGroups (pfOld persons))).toOption.bind (·.as .f64Array)
  return { label := label, lanes := 1, cap := 2, people := 3, persons := persons, logical := logical, oldMap := oldMapAt p, oldDecode := sparseDecode z rows, oldWidth := width, allocation := allocation }

def mixedSpec (group : Nat) (slopes : List (List (Nat × Nat))) : Value :=
  .list #[.list #[.product (.mk .nat group) (linearTermsValue slopes)],.list #[.mk .natList [0]]]

def partJ : IO Unit := do
  IO.println ""
  IO.println "Part J: keyed person, grouped and mixed fixtures. Map ratio new/old at person distance k."
  IO.println "| fixture | width old/new | member | decode = term reference | old decode = reference | map k=0 (new, old) | ratio k=1 | ratio k=2 | no larger |"
  IO.println "|---|---|---|---|---|---|---|---|---|"
  let pooled : MomentPairRequest := [⟨.singleton,.all,[0],[0],1⟩]
  let person : MomentPairRequest := [⟨.privacyUnit,.all,[0],[0],1⟩]
  let groupingData : List PfPerson :=
    [[([0,7,1],0,0),([1,7,2],1,1)],[([1,7,3],2,4),([0,7,4],4,16)]]
  let cases : List (Option PortCase) :=
    [personCase "capOnePairCost (cap 1): pooled" 1 4 pfSingles #[pooled],
     personCase "capOnePairCost (cap 1): pooled + person x²" 1 4 pfSingles #[pooled,person],
     personCase "capOnePairCost (cap 2): pooled + person x²" 2 4 pfData #[pooled,person],
     personCase "repeatedPriorityAlias (no priority gain): person, pooled" 2 3 pfData #[person,pooled],
     personCase "repeatedPriorityAlias: pooled, person, priority 2 on pooled" 2 3 pfData #[pooled,person]
       (some (.priority [0] 2)),
     groupedCase "packedGroupingNeighbors: parent-child key (0,1)" [0,1] groupingData #[[⟨.key 0,.key 0,[0],[0],1⟩]],
     groupedCase "packedGroupingNeighbors: child key (1)" [1] groupingData #[[⟨.key 0,.key 0,[0],[0],1⟩]],
     mixedCase "mixedBasisStructure: person, slopes {1, x}" pfData (mixedSpec 0 [[],[(0,0)]]) 1 0,
     mixedCase "mixedBasisStructure: person, slopes {1, x}, panel 7" pfData (mixedSpec 0 [[],[(0,0)]]) 1 14,
     mixedCase "mixedBasisStructure: site, intercept" pfData (mixedSpec 1 [[]]) 1 0,
     mixedCase "mixedBasisStructure: site, intercept, panel 7" pfData (mixedSpec 1 [[]]) 1 14,
     mixedCase "unitParity (gain 1)" pfData (mixedSpec 1 [[]]) 1 14,
     mixedCase "unitParity (gain 1, interleaved)" pfInterleaved (mixedSpec 1 [[]]) 1 14,
     mixedCase "unitParity (gain 0.5)" pfData (mixedSpec 1 [[]]) 0.5 14]
  for c in cases do
    match c with
    | some c => portLine c
    | none => IO.println "| (old side refused) |"
  let some two := pfBatch 1 pfData | throw (IO.userError "batch")
  IO.println s!"  membership: two rows per person on the cap-1 table {@decide _ ((pfTable 1 1 4).memberDecidable two)}, on the cap-2 table {@decide _ ((pfTable 1 2 4).memberDecidable two)}"

end MomentCompilerExperiment

#eval show IO Unit from do
  MomentCompilerExperiment.partA
  MomentCompilerExperiment.partB
  MomentCompilerExperiment.partFixed
  MomentCompilerExperiment.partD
  MomentCompilerExperiment.p3Gate
  MomentCompilerExperiment.partE
  MomentCompilerExperiment.partF
  MomentCompilerExperiment.partG
  MomentCompilerExperiment.partH
  MomentCompilerExperiment.partI
  MomentCompilerExperiment.partJ
