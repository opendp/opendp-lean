import OpenDP

/-!
Stage 4 step 1: the read operation (`OpenDP/Transformations/MomentReader.lean`).

On Part A's compiled program (105 grouped regression statistics, 46 physical
coordinates) released at scale zero, and on a factor table:

* every requested statistic reads back, near the dense reference, with the
  variance of the compile's own decoder row;
* a combination of requested statistics reads exactly as that combination;
  a statistic outside the span is unavailable;
* failure is local: an infinite coordinate fails only the reads that use it;
* visibility: hiding a coordinate makes exactly those reads unavailable;
* two blocks (the same program released twice) read;
* a factor-free total reads through the release's one-hot rewrite;
* timing of all reads.

Run with `lake env lean experiments/MomentReader.lean`.
-/

open OpenDP OpenDP.Dynamic
open scoped BigOperators

namespace MomentReaderExperiment

/-- Equality-only covariance requests (T, then D), a local copy of the
    `momentPairRegressionRequests` that stage 7 deleted, restricted to
    equality supports (a lag-one component gives `none`, as it did). -/
def equalityRegressionRequests? (design : List (List Nat)) (components : List MomentPairComponent) :
    Option (Array MomentPairRequest) := do
  let gs ← components.mapM fun a => match a.support with
    | .equality g => some (g,a.kernel)
    | .lagOne => none
  let t := gs.flatMap fun (g,k) => design.flatMap fun l => design.map fun r =>
    k.map fun (q,u,v) => (⟨g,.all,u++l,v++r,q⟩ : MomentPairTerm)
  let d := gs.flatMap fun (g,k) => gs.map fun (h,k') =>
    (k.flatMap fun (q,u,v) => k'.map fun (s,x,y) => (q*s,u++y,v++x)).map fun (q,l,r) =>
      (⟨g,h,l,r,q⟩ : MomentPairTerm)
  return (t ++ d).toArray

def toF (q : Rat) : Float := momentDecodeRat q

def fmt (q : Rat) : String :=
  let x := toF q
  if x == 0 then "0" else toString ((x*1e4).round/1e4)

def keyBytes (cols : List (List Int)) : ByteArray :=
  cols.foldl (fun acc col => col.foldl (fun acc (k : Int) =>
    let w : UInt64 := if k ≥ 0 then k.toNat.toUInt64 else (0 : UInt64) - (-k).toNat.toUInt64
    (List.range 8).foldl (fun acc b => acc.push ((w >>> (8*b).toUInt64) &&& 0xff).toUInt8) acc) acc)
    ByteArray.empty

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
    (keyBytes [rows.toList.map (fun r => (r.person : Int)),rows.toList.map (fun r => (r.site : Int))])


def scaled (r : MomentStatRequest) (q : Rat) : MomentStatRequest := r.map fun t => {t with coefficient := q*t.coefficient}

structure Read where
  value : Rat
  variance : Rat
  weights : List (Nat × Rat)

def readOf (R : MomentRelease) (S : MomentSearch) (r : MomentStatRequest) : Option Read :=
  (R.read? S r).map fun x => ⟨x.value,x.variance,x.weights⟩

def near1 (a b : Rat) : Bool := toF (abs (a-b)) ≤ 1e-9 * (1 + toF (abs a) + toF (abs b))

def partA : IO Unit := do
  let some requests := equalityRegressionRequests? design components
    | throw (IO.userError "lag request")
  let logical := requests.map MomentPairRequest.toTerms
  let some p := compileMomentTable? table (MomentBatchRowMap.identity table.schema table.row)
    (MomentIndicators.empty _) logical | throw (IO.userError "refused")
  let some b := batchOf regressionFixture | throw (IO.userError "batch")
  let draw : FloatArray := p.transformation.eval b
  let reference := denseRegression regressionFixture
  let R := MomentRelease.ofProgram p draw 1
  let reads := logical.map (readOf R R.search)
  let ok := (List.range logical.size).all fun i => match reads[i]! with
    | some x => near1 x.value reference[i]!
    | none => false
  -- variance against the compile's own decoder row (unit scale)
  let decoderVar (i : Fin logical.size) : Rat :=
    momentReadVariance R.columns ((p.layout.views ⟨i.val,by simp⟩).weights.map fun w => (w.1.val,w.2))
  let varOk := (List.finRange logical.size).all fun i => match reads[i.val]! with
    | some x => x.variance == decoderVar i
    | none => false
  IO.println s!"Part A: {logical.size} statistics, {p.layout.physical.size} columns"
  IO.println s!"  every statistic reads, near the dense reference: {ok}; variance = compile's decoder row: {varOk}"
  -- a combination and an unavailable statistic
  let combo := scaled logical[3]! 2 ++ scaled logical[17]! (-1)
  match readOf R R.search combo, reads[3]!, reads[17]! with
  | some x, some a, some c => IO.println s!"  2·s3 − s17 reads {x.value == 2*a.value - c.value}; variance {fmt x.variance} (s3 {fmt a.variance}, s17 {fmt c.variance})"
  | _, _, _ => IO.println "  combination: UNAVAILABLE"
  let cube : MomentStatRequest := [{outer := .singleton, inner := .singleton, left := [⟨0,0⟩,⟨0,0⟩], right := [⟨0,0⟩]}]
  IO.println s!"  Σ x³ (never released) unavailable: {(R.read? R.search cube).isNone}"
  -- local failure and visibility, per column
  let mut localOk := true
  let mut visOk := true
  for j in List.range p.layout.physical.size do
    let bad : FloatArray := ⟨draw.data.set! j (Float.ofBits 0x7ff0000000000000)⟩
    let Rb := MomentRelease.ofProgram p bad 1
    let all := (List.range p.layout.physical.size).filter (· != j)
    let Rv : MomentRelease := {R with visible := some (all.map (0,·))}
    for i in List.range logical.size do
      match reads[i]! with
      | some x =>
        let uses := x.weights.any (·.1 == j)
        let xb := readOf Rb Rb.search logical[i]!
        localOk := localOk && (if uses then xb.isNone else xb.any (·.value == x.value))
        let xv := readOf Rv Rv.search logical[i]!
        visOk := visOk && (if uses then xv.isNone else xv.any (·.value == x.value))
      | none => pure ()
  IO.println s!"  an infinite column fails exactly the reads that use it: {localOk}; hiding a column makes exactly those unavailable: {visOk}"
  -- two blocks
  let R2 := MomentRelease.ofBlocks [(⟨_,p,fun _ => rfl,draw,1⟩ : MomentTableBlock table p.map),⟨_,p,fun _ => rfl,draw,2⟩]
  let two := logical.map (readOf R2 R2.search)
  let singleVar := reads.map fun x => (x.map (·.variance)).getD 0
  let lower := (List.range logical.size).all fun i => match two[i]! with
    | some x => x.variance < singleVar[i]! && singleVar[i]! > 0 || singleVar[i]! == 0
    | none => false
  let ratioOk := (List.range logical.size).all fun i => match two[i]! with
    | some x => x.variance * 5 == singleVar[i]! * 4
    | none => false
  IO.println s!"  two blocks (σ 1 and 2): all read {two.all (·.isSome)}, values near {(List.range logical.size).all fun i => match two[i]!, reads[i]! with | some a, some c => near1 a.value c.value | _, _ => false}"
  IO.println s!"    variance lower than either copy for every statistic: {lower}; exactly 1/(1 + 1/4) of the σ = 1 copy: {ratioOk} (s3: {(two[3]!.map (fmt ·.variance))} vs {fmt singleVar[3]!})"
  -- joint reads
  let ls := logical.toList
  let some J := R.readJoint? R.search ls | throw (IO.userError "joint")
  let C := momentJointCovariance R.columns J
  let diagOk := (List.range ls.length).all fun i => some (C[i]!)[i]! == (reads[i]!).map (·.variance)
  let c33 := (C[3]!)[3]!
  let c1717 := (C[17]!)[17]!
  let c317 := (C[3]!)[17]!
  let comboVar := ((readOf R R.search combo).map (·.variance)).getD 0
  IO.println s!"  joint read of all {J.length}: covariance diagonal = variances {diagOk}; var(2·s3 − s17) = 4·C33 + C17,17 − 4·C3,17: {comboVar == 4*c33 + c1717 - 4*c317} (C3,17 = {fmt c317})"
  let pairs := (List.range ls.length).flatMap fun i => (List.range ls.length).filterMap fun j =>
    if i < j && (C[i]!)[j]! != 0 then some (i,j) else none
  let pairOk := pairs.all fun (i,j) =>
    ((readOf R R.search (logical[i]! ++ logical[j]!)).map (·.variance)) == some ((C[i]!)[i]! + (C[j]!)[j]! + 2*(C[i]!)[j]!)
  IO.println s!"    {pairs.length} pairs with nonzero covariance; var(si + sj) = Cii + Cjj + 2·Cij for all of them: {pairOk}"
  let some J2 := R2.readJoint? R2.search ls | throw (IO.userError "joint2")
  let C2 := momentJointCovariance R2.columns J2
  let scaledOk := (List.range ls.length).all fun i => (List.range ls.length).all fun j =>
    (C2[i]!)[j]! * 5 == (C[i]!)[j]! * 4
  IO.println s!"    two blocks: joint covariance = 4/5 of one block's, entrywise: {scaledOk}"
  -- projection
  let n := p.layout.physical.size
  let P1 := R2.project ((List.range n).map (0,·))
  let P2 := R2.project ((List.range n).map (1,·))
  let p1 := logical.map (readOf P1 P1.search)
  let p2 := logical.map (readOf P2 P2.search)
  let projOk := (List.range ls.length).all fun i => match p1[i]!, p2[i]! with
    | some a, some c => a.variance == singleVar[i]! && c.variance == 4*singleVar[i]! && near1 a.value c.value
    | _, _ => false
  IO.println s!"  projection of the two-block release to block 0 / block 1: variances 1× / 4× one block: {projOk}; columns {P1.columns.size} / {P2.columns.size}"
  let Rd : MomentRelease := {R with visible := some (((List.range n).map (0,·)) ++ ((List.range n).map (0,·)))}
  let dupOk := (List.range ls.length).all fun i => ((readOf Rd Rd.search logical[i]!).map (·.variance)) == some singleVar[i]!
  IO.println s!"  every column listed twice in visible: same variances {dupOk}; columns {Rd.columns.size}"
  let tm0 ← IO.monoMsNow
  let rd2 := readOf R2 R2.search
  let mut n2 := 0
  for r in logical do
    if (rd2 r).isSome then n2 := n2 + 1
  let tm1 ← IO.monoMsNow
  IO.println s!"    timing, two blocks (92 columns, {R2.nullSpace.length} identities): {n2} reads in {tm1-tm0} ms, search data included"
  -- timing
  let t0 ← IO.monoMsNow
  let rd := readOf R R.search
  let mut n := 0
  for r in logical do
    if (rd r).isSome then n := n + 1
  let t1 ← IO.monoMsNow
  IO.println s!"  timing: {n} reads in {t1-t0} ms"

/-! ## A factor-free total through the one-hot rewrite -/

def facRaw : MomentFieldDomain := ⟨#[⟨1,3,false⟩,⟨1,1,true⟩]⟩
def facSchema : MomentInputSchema := ⟨[1,1],[.equality],[]⟩
def facTable : MomentTableDomain := ⟨facSchema,facRaw,8,[]⟩
def facFactor : FitFactor := ⟨1,"g",["a","b"],0,1⟩

def partB : IO Unit := do
  let ident := MomentBatchRowMap.identity facTable.schema facTable.row
  let some ⟨m,ind⟩ := facFactor.appendIndicators? ident (MomentIndicators.empty _) | throw (IO.userError "factor")
  let level (c : Nat) : MomentStatRequest := [{outer := .singleton, inner := .all, left := [⟨c,0⟩], right := [⟨0,0⟩]}]
  let total : MomentStatRequest := [{outer := .singleton, inner := .all, left := [], right := [⟨0,0⟩]}]
  let some p := compileMomentTable? facTable m ind #[level 2,level 3] | throw (IO.userError "refused")
  let xs : List Int := [2,-1,3,0,1]
  let codes : List Nat := [0,1,1,0,1]
  let some b := MomentBatch.decode? facSchema 5 ⟨((xs.zip codes).flatMap fun (x,c) => [toF x,toF c]).toArray⟩
      (keyBytes [xs.map fun _ => (0 : Int)]) | throw (IO.userError "batch")
  let R := MomentRelease.ofProgram p (p.transformation.eval b) 1
  let plain : MomentRelease := {R with cols := [], slices := []}
  IO.println ""
  IO.println s!"Factor table: per-level Σx released ({p.layout.physical.size} columns)"
  IO.println s!"  total Σx through the rewrite: {(R.read? R.search total).map (fmt ·.value)} (Σx = {xs.sum}); without the rewrite unavailable: {(plain.read? plain.search total).isNone}"

/-! ## Parts and a total in two blocks -/

def rowsTable : MomentTableDomain := ⟨⟨[1,1],[],[]⟩,⟨#[⟨1,3,false⟩,⟨1,3,false⟩]⟩,8,[]⟩

def partC : IO Unit := do
  let sx : MomentStatRequest := [{outer := .singleton, inner := .singleton, left := [], right := [⟨0,0⟩]}]
  let sy : MomentStatRequest := [{outer := .singleton, inner := .singleton, left := [], right := [⟨1,0⟩]}]
  let id := MomentBatchRowMap.identity rowsTable.schema rowsTable.row
  let some ⟨pa,ha⟩ := MomentTableBlock.compile? rowsTable id (MomentIndicators.empty _) #[sx,sy] | throw (IO.userError "a")
  let some ⟨pb,hb⟩ := MomentTableBlock.compile? rowsTable id (MomentIndicators.empty _) #[sx ++ sy] | throw (IO.userError "b")
  let xs : List (Int × Int) := [(1,2),(-3,1),(2,2)]
  let some b := MomentBatch.decode? rowsTable.schema 3 ⟨(xs.flatMap fun (x,y) => [toF x,toF y]).toArray⟩ ByteArray.empty
    | throw (IO.userError "batch")
  let R := MomentRelease.ofBlocks [⟨_,pa,ha,pa.transformation.eval b,1⟩,⟨_,pb,hb,pb.transformation.eval b,1⟩]
  let parts := MomentRelease.ofBlocks [⟨_,pa,ha,pa.transformation.eval b,1⟩]
  IO.println ""
  IO.println "Parts and a total: block 1 releases Σx, Σy; block 2 releases Σ(x+y); σ = 1."
  for (name,r) in [("Σx",sx),("Σy",sy),("Σ(x+y)",sx ++ sy)] do
    let one := (readOf parts parts.search r).map fun x => (fmt x.value,fmt x.variance)
    let both := (readOf R R.search r).map fun x => (fmt x.value,fmt x.variance)
    IO.println s!"  {name}: block 1 alone {one}; both blocks, reconciled {both}"
  IO.println s!"  identities found: {R.nullSpace.length}"

end MomentReaderExperiment

#eval show IO Unit from do
  MomentReaderExperiment.partA
  MomentReaderExperiment.partB
  MomentReaderExperiment.partC
