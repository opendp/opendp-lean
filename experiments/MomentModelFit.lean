import OpenDP

/-!
Stage 5 step 2: row estimators fitted from a release by term, against the old
row family.

Old: the old plan's noiseless release, decoded through its summary layout,
fitted by `LinearFitLayout.fitSummaries?` / `fitIV?` / the vector estimators.
New: the model's requirements compiled on the table (`compileMomentTable?`),
released noiselessly, every statistic read by term (`MomentRelease.read?`),
fitted by the same solvers (`MomentEquation.fitLinear?`, `fitScaler?`,
`fitPca?`).

Run with `lake env lean experiments/MomentModelFit.lean`.
-/

open OpenDP OpenDP.Dynamic

namespace MomentModelFitExperiment

/-! ## Frozen oracle: values computed by the old modules on 2026-12-23 before stage 7 deleted them

For each row and role case: the old state (the old plan's noiseless release through
`ffiMakeFitLayout`, decoded by its summary layout and fitted by `LinearFitLayout.fitSummaries?`,
or, for the roles, bound by `LinearModelSpec.bind?` and fitted by `fitSummaries?` after
`subtractOffset?` / by `fitIV?`), then the old solver on the exact logical statistics
(`bindFitSingletonProducts?` over the old summary monomials), when the experiment computed one.
Floats are bit-exact. -/

def frozenRowStates : List (String × Option (List LinearFitState) × Option (List LinearFitState)) := [
  ("OLS, 3 features, intercept", (some [⟨3,#[Float.ofBits 0xbf9377f7491629fc],#[#[Float.ofBits 0x3fb605816058160c,Float.ofBits 0xbfe1344d1344d134,Float.ofBits 0xbff483e5574d6484]]⟩]), (some [⟨3,#[Float.ofBits 0xbf9377f749162a06],#[#[Float.ofBits 0x3fb605816058160b,Float.ofBits 0xbfe1344d1344d135,Float.ofBits 0xbff483e5574d6484]]⟩])),
  ("OLS, 3 features, no intercept", (some [⟨3,#[Float.ofBits 0x0],#[#[Float.ofBits 0x3fb1a4d4aaf0cbc8,Float.ofBits 0xbfe10dbe066bdbfc,Float.ofBits 0xbff42fa5e429382a]]⟩]), (some [⟨3,#[Float.ofBits 0x0],#[#[Float.ofBits 0x3fb1a4d4aaf0cbc0,Float.ofBits 0xbfe10dbe066bdbfa,Float.ofBits 0xbff42fa5e4293828]]⟩])),
  ("OLS, 8 features", (some [⟨6,#[Float.ofBits 0x3f8ea23d715ae961],#[#[Float.ofBits 0x3fdf89467e2519f8,Float.ofBits 0xbfcbd37a6f4de9f3,Float.ofBits 0xbfd1b31743c95a3a,Float.ofBits 0x3f9dae6076b97ffe,Float.ofBits 0xbfd0b21642c8592a,Float.ofBits 0xbfd1b31743c95a29,Float.ofBits 0xbfd0b21642c85932,Float.ofBits 0xbfd1b31743c95a2b]]⟩]), (some [⟨6,#[Float.ofBits 0x3f8ea23d715ae9c4],#[#[Float.ofBits 0x3fdf89467e2519fa,Float.ofBits 0xbfcbd37a6f4de9cf,Float.ofBits 0xbfd1b31743c95a25,Float.ofBits 0x3f9dae6076b98112,Float.ofBits 0xbfd0b21642c85921,Float.ofBits 0xbfd1b31743c95a1b,Float.ofBits 0xbfd0b21642c85926,Float.ofBits 0xbfd1b31743c95a1b]]⟩])),
  ("ridge 0.5", (some [⟨3,#[Float.ofBits 0x3fa28512f2e49217],#[#[Float.ofBits 0x3faed45c9f208c71,Float.ofBits 0xbfd8d6084679bee1,Float.ofBits 0xbfed7a565ff3cf76]]⟩]), (some [⟨3,#[Float.ofBits 0x3fa28512f2e49213],#[#[Float.ofBits 0x3faed45c9f208c6d,Float.ofBits 0xbfd8d6084679bee3,Float.ofBits 0xbfed7a565ff3cf76]]⟩])),
  ("matrix penalty diag(1, 2, 0)", (some [⟨3,#[Float.ofBits 0x3f80cd2d8c4ff85d],#[#[Float.ofBits 0x3fbd08069819523d,Float.ofBits 0xbfd75e91eb21aefd,Float.ofBits 0xbff1c0c9773b59c0]]⟩]), (some [⟨3,#[Float.ofBits 0x3f80cd2d8c4ff822],#[#[Float.ofBits 0x3fbd080698195241,Float.ofBits 0xbfd75e91eb21aefd,Float.ofBits 0xbff1c0c9773b59c3]]⟩])),
  ("interaction x0 + x1 + x0·x1", (some [⟨3,#[Float.ofBits 0x3fb41ed4860c485e],#[#[Float.ofBits 0x3fe3e33fce9eefee,Float.ofBits 0xbfe454040a325867,Float.ofBits 0x4001a975a1d68ba0]]⟩]), (some [⟨3,#[Float.ofBits 0x3fb41ed4860c486e],#[#[Float.ofBits 0x3fe3e33fce9eeff8,Float.ofBits 0xbfe454040a32586a,Float.ofBits 0x4001a975a1d68ba7]]⟩])),
  ("weight w", (some [⟨2,#[Float.ofBits 0xbfb81e9412aefd7c],#[#[Float.ofBits 0x3fb3de302df8c738,Float.ofBits 0xbfd2d66c48d21436]]⟩]), (some [⟨2,#[Float.ofBits 0xbfb81e9412aefd7c],#[#[Float.ofBits 0x3fb3de302df8c73a,Float.ofBits 0xbfd2d66c48d21436]]⟩])),
  ("offset(o)", (some [⟨1,#[Float.ofBits 0x3fd068a8cf9c771c],#[#[Float.ofBits 0x3fda01d4f08e582e]]⟩]), none),
  ("iv(d, z)", (some [⟨2,#[Float.ofBits 0x3fcd60acd97729c0],#[#[Float.ofBits 0xbfb5e1865069e8dc,Float.ofBits 0x3fd677eced262516]]⟩]), none)
]

def frozenOld (label : String) : Option (List LinearFitState) :=
  ((frozenRowStates.find? (·.1 == label)).map (·.2.1)).join

def frozenExact (label : String) : Option (List LinearFitState) :=
  ((frozenRowStates.find? (·.1 == label)).map (·.2.2)).join

/-- The old vector statistics (`ffiMakeFitLayout` release of a vector `FitPlanLayout`,
    decoded, `vectorStatistics?`) through `fitScaler?`: mean, variance, scale. -/
def frozenScaler : MomentScalerState := ⟨#[Float.ofBits 0x3fc574bc6a7ef9dc,Float.ofBits 0xbfa898ead65b7a34,Float.ofBits 0xbfc71529a485cd7c,Float.ofBits 0x3fc804189374bc6a],#[Float.ofBits 0x3fba04f66102f0a3,Float.ofBits 0x3fcab0f23c51902c,Float.ofBits 0x3fb177ebf9a0e1bc,Float.ofBits 0x3fba04f66102f0a4],#[Float.ofBits 0x3fd467578fe92843,Float.ofBits 0x3fdd39ad64ed7ea9,Float.ofBits 0x3fd0b7d5e0fd9ae4,Float.ofBits 0x3fd467578fe92843]⟩

/-- The same statistics through `fitPca? _ 2 (fitSpectrum? _)`: mean, components, variances. -/
def frozenPca : Array Float × Array (Array Float) × Array Float := (#[Float.ofBits 0x3fc574bc6a7ef9dc,Float.ofBits 0xbfa898ead65b7a34,Float.ofBits 0xbfc71529a485cd7c,Float.ofBits 0x3fc804189374bc6a],#[#[Float.ofBits 0xbfdcb9f4d0e3d1d5,Float.ofBits 0x3fe66d119a441dfb,Float.ofBits 0xbfd4d469b2354c63,Float.ofBits 0xbfdcb9f4d0e3d1d4],#[Float.ofBits 0x3fe179fd4e9bb925,Float.ofBits 0x3fe2d0adf5acc4ca,Float.ofBits 0xbfcec24fab1112cb,Float.ofBits 0x3fe179fd4e9bb927]],#[Float.ofBits 0x3fd6ae4a9bcc6323,Float.ofBits 0x3fbfc36b1ec29606])


def toF (q : Rat) : Float := momentDecodeRat q

def wobble (i j : Nat) : Float :=
  let k := (i*7919 + j*104729 + 13) % 2001
  (k.toFloat - 1000) / 1000

def scalar (r : Rat) (nonneg : Bool := false) : L2FloatRowDomain := ⟨1,r,nonneg⟩

/-- Rows of a field domain, inside each field's radius. A nonnegative field
    reads a positive value (weights). -/
def rowsFor (f : MomentFieldDomain) (count : Nat) : List (Array FloatArray) :=
  (List.range count).map fun i =>
    f.fields.mapIdx fun j fd =>
      let v := (Array.range fd.width).map fun k =>
        let x := wobble i (10*j+k)
        if fd.nonnegative then 0.25 + x.abs/2 else x
      let r := toF fd.radius / ((fd.width : Float).sqrt + 1)
      ⟨v.map (· * r)⟩

/-- The table of an unkeyed row domain (one field per column group, a fixed row
    count as an invariant). -/
def tableOf (rows : MomentDatasetDomain MomentFieldDomain) : MomentTableDomain :=
  ⟨⟨rows.vector.elementDomain.fields.toList.map (·.width),[],[]⟩, rows.vector.elementDomain, rows.maxRows,
    match rows.vector.size with
    | some n => [{lanes := [], lengths := some [([], n)]}]
    | none => []⟩

/-- Exact pooled moments of an equation on the raw rows. -/
def exactRead (e : MomentEquation) (raw : List (Array FloatArray)) (m : MomentModelTerm) : Option Rat := do
  let rows : MomentTermRows ← raw.mapM fun r => do
    let xs ← (r.toList.flatMap (·.data.toList)).mapM decodeFloat
    return ([],fun c => xs.getD c 0)
  return MomentStatRequest.value [e.pooled m] (MomentTermData.ofRows rows)

/-- The release of a model on raw rows, noiseless. -/
def newRelease? (dom : MomentDatasetDomain MomentFieldDomain) (M : MomentModel) (raw : List (Array FloatArray)) :
    Option MomentRelease := do
  let t := tableOf dom
  let p ← compileMomentTable? t (MomentBatchRowMap.identity t.schema t.row) (MomentIndicators.empty _) M.requests.toArray
  let b ← MomentBatch.decode? t.schema raw.length ⟨(raw.flatMap fun r => r.toList.flatMap (·.data.toList)).toArray⟩
    ByteArray.empty
  return MomentRelease.ofProgram p (p.transformation.eval b) 1

def bits (xs : Array Float) : Array UInt64 := xs.map Float.toBits

def maxUlp (a b : Array Float) : Nat :=
  (a.zip b).foldl (fun acc (x,y) =>
    let d := if x.toBits ≥ y.toBits then x.toBits - y.toBits else y.toBits - x.toBits
    max acc d.toNat) 0

def stateUlp (a b : LinearFitState) : Option Nat :=
  if a.rank != b.rank || a.coefficients.size != b.coefficients.size then none else
  some (max (maxUlp a.intercept b.intercept)
    ((a.coefficients.zip b.coefficients).foldl (fun acc (x,y) => max acc (maxUlp x y)) 0))

def fmtState (s : LinearFitState) : String :=
  s!"rank {s.rank}, a {s.intercept.toList}, b {s.coefficients.toList.map Array.toList}"

def v (c : Nat) : MomentModelTerm := [⟨c,0⟩]

structure Case where
  label : String
  fields : MomentFieldDomain
  equation : MomentEquation
  /-- The old state (frozen). -/
  old : Option (List LinearFitState) := frozenOld label
  /-- The old solver on the exact statistics, when available (frozen). -/
  exact : Option (List LinearFitState) := frozenExact label

def runCase (c : Case) (n : Nat := 16) : IO Unit := do
  let dom := momentDatasetDomain c.fields n false
  let raw := rowsFor c.fields n
  let old := c.old
  let M : MomentModel := ⟨[("e",c.equation)]⟩
  let new : Option (List LinearFitState) := do
    let R ← newRelease? dom M raw
    c.equation.fitLinear? (R.reads R.search)
  let cmp := match old, new with
    | some [a], some [b] => match stateUlp a b with
      | some 0 => "identical"
      | some u => s!"max {u} ulp"
      | none => s!"DIFFER: old {fmtState a}; new {fmtState b}"
    | none, none => "both unavailable"
    | o, w => s!"old {o.map (List.map fmtState)} new {w.map (List.map fmtState)}"
  let newExact := c.equation.fitLinearWith? fun a b => exactRead c.equation raw (a ++ b)
  let ex := match c.exact, newExact with
    | some [a], some [b] => match stateUlp a b with | some 0 => "identical" | some u => s!"{u} ulp" | none => "DIFFER"
    | _, _ => "-"
  IO.println s!"| {c.label} | {(new.bind (·.head?)).map (·.rank)} | {cmp} | {ex} |"

def rowCases : List Case :=
  let sc (p : Nat) : MomentFieldDomain := ⟨Array.replicate (p+1) (scalar 2)⟩
  let eq (p : Nat) (icpt : Bool) : MomentEquation := {responses := [p], terms := (List.range p).map v, intercept := icpt}
  let wf : MomentFieldDomain := ⟨#[scalar 2,scalar 2,scalar 2,scalar 1 true]⟩
  let mk (label : String) (f : MomentFieldDomain) (e : MomentEquation) : Case := {label, fields := f, equation := e}
  [mk "OLS, 3 features, intercept" (sc 3) (eq 3 true),
   mk "OLS, 3 features, no intercept" (sc 3) (eq 3 false),
   mk "OLS, 8 features" (sc 8) (eq 8 true),
   mk "ridge 0.5" (sc 3) {eq 3 true with penalty := .ridge (1/2)},
   mk "matrix penalty diag(1, 2, 0)" (sc 3) {eq 3 true with penalty := .matrix [[1,0,0],[0,2,0],[0,0,0]]},
   mk "interaction x0 + x1 + x0·x1" (sc 2) {responses := [2], terms := [v 0,v 1,[⟨0,0⟩,⟨1,0⟩]]},
   mk "weight w" wf {responses := [2], terms := [v 0,v 1], weight := some 3}]

/-- Offset and instruments: the old `LinearModelSpec.bind?` path (frozen). -/
def roleCases : List Case :=
  -- x 0, z 1, d 2, y 3, o 4
  let f : MomentFieldDomain := ⟨Array.replicate 5 (scalar 2)⟩
  [{label := "offset(o)", fields := f, equation := {responses := [3], terms := [v 0], offset := some 4}, exact := none},
   {label := "iv(d, z)", fields := f, equation := {responses := [3], terms := [v 0], endogenous := [⟨2,0⟩], instruments := [⟨1,0⟩]},
    exact := none}]

/-- Scaler and PCA on a vector field: old vector statistics vs reads. -/
def vectorPart : IO Unit := do
  let f : MomentFieldDomain := ⟨#[⟨4,2,false⟩]⟩
  let dom := momentDatasetDomain f 16 false
  let raw := rowsFor f 16
  let e : MomentEquation := {responses := [], terms := (List.range 4).map v}
  let some R := newRelease? dom ⟨[("e",e)]⟩ raw | throw (IO.userError "release")
  let S := R.search
  let oldScaler := some frozenScaler
  let newScaler := e.fitScaler? (R.reads S)
  let sameScaler := match oldScaler, newScaler with
    | some a, some b => s!"mean {maxUlp a.mean b.mean} ulp, variance {maxUlp a.variance b.variance} ulp, scale {maxUlp a.scale b.scale} ulp"
    | _, _ => "UNAVAILABLE"
  let pcaOf (st : Option MomentFitState) : Option (Array Float × Array (Array Float) × Array Float) :=
    match st with | some (.pca m c v) => some (m,c,v) | _ => none
  let oldPca := some frozenPca
  let newPca := pcaOf (e.fitPca? (R.reads S) 2)
  let samePca := match oldPca, newPca with
    | some (m,c,v), some (m',c',v') =>
      s!"mean {maxUlp m m'} ulp, variances {maxUlp v v'} ulp, components {(c.zip c').foldl (fun acc (x,y) => max acc (maxUlp x y)) 0} ulp"
    | _, _ => "UNAVAILABLE"
  IO.println s!"| scaler, vector X (4) | {sameScaler} |"
  IO.println s!"| PCA, 2 components | {samePca} |"

/-! ## Python fixtures (literal values and numpy references) -/

/-- A model's release on literal rows (each row: its coordinates in order). -/
def pyRelease? (fields : MomentFieldDomain) (n : Nat) (fixed : Bool) (M : MomentModel) (rows : List (List Rat)) :
    Option MomentRelease := do
  let t := tableOf (momentDatasetDomain fields n fixed)
  let p ← compileMomentTable? t (MomentBatchRowMap.identity t.schema t.row) (MomentIndicators.empty _) M.requests.toArray
  let b ← MomentBatch.decode? t.schema rows.length ⟨(rows.flatMap fun r => r.map toF).toArray⟩ ByteArray.empty
  return MomentRelease.ofProgram p (p.transformation.eval b) 1

def near (a b : Float) (tol : Float) : Bool := (a - b).abs ≤ tol

def allNear (a b : Array Float) (tol : Float) : Bool := a.size == b.size && (a.zip b).all fun (x,y) => near x y tol

/-- Gaussian elimination with partial pivoting (binary64), for references. -/
def solveF (A : Array (Array Float)) (b : Array Float) : Array Float := Id.run do
  let n := b.size
  let mut M := (List.range n).toArray.map fun i => A[i]!.push b[i]!
  for c in [:n] do
    let mut piv := c
    for r in [c+1:n] do
      if (M[r]!)[c]!.abs > (M[piv]!)[c]!.abs then piv := r
    let tmp := M[c]!
    M := (M.set! c M[piv]!).set! piv tmp
    for r in [:n] do
      if r != c then
        let f := (M[r]!)[c]! / (M[c]!)[c]!
        let pr := M[c]!
        M := M.set! r ((List.range (n+1)).toArray.map fun j => (M[r]!)[j]! - f*pr[j]!)
  return (List.range n).toArray.map fun i => (M[i]!)[n]! / (M[i]!)[i]!

/-- The largest eigenvalue of a symmetric matrix (power iteration). -/
def topEigen (S : Array (Array Float)) : Float := Id.run do
  let n := S.size
  let mut x := (List.range n).toArray.map fun i => 1 + (i : Nat).toFloat/7
  let mut lam : Float := 0
  for _ in [:2000] do
    let y := S.map fun row => ((List.range n).map fun j => row[j]! * x[j]!).sum
    let norm := (y.foldl (fun a v => a + v*v) 0).sqrt
    lam := ((List.range n).map fun j => x[j]! * y[j]!).sum / ((x.foldl (fun a v => a + v*v) 0))
    x := y.map (· / norm)
  return lam

def check (label : String) (ok : Bool) (detail : String := "") : IO Unit :=
  IO.println s!"| {label} | {ok} | {detail} |"

/-- `test_native_fitting`: Ridge(1), Ridge(1, standardized), StandardScaler,
    PCA(1) at scale 0, against the test's numpy references (atol 5e-12) and
    its literal intercept 73/29 (atol 5e-14). -/
def pyNative : IO Unit := do
  let y : List Rat := [1,1,2,4]
  let cases : List (List (List Rat) × Bool) :=
    [([[0,1],[1,0],[2,-1],[0,0]],true),([[0,-1,1],[1,1,1],[2,3,1],[3,5,1]],false)]
  for (X,fixed) in cases do
    let p := X.head!.length
    let n : Rat := 4
    let fields : MomentFieldDomain := ⟨#[⟨p,6,false⟩,⟨1,6,false⟩]⟩
    let terms := (List.range p).map v
    let ridge : MomentEquation := {responses := [p], terms, penalty := .ridge 1}
    let std : MomentEquation := {ridge with standardize := true}
    let scaler : MomentEquation := {responses := [], terms, diagonal := true}
    let pca : MomentEquation := {responses := [], terms}
    let M : MomentModel := ⟨[("ridge",ridge),("std",std),("scaler",scaler),("pca",pca)]⟩
    let rows := (X.zip y).map fun (x,yy) => x ++ [yy]
    let some R := pyRelease? fields (if fixed then 4 else 6) fixed M rows | throw (IO.userError "release")
    let S := R.search
    -- references
    let mu := (List.range p).toArray.map fun j => (X.map (·[j]!)).sum / n
    let xc := X.map fun x => (List.range p).toArray.map fun j => x[j]! - mu[j]!
    let var := (List.range p).toArray.map fun j => (xc.map fun r => r[j]!^2).sum / n
    let scat := (List.range p).toArray.map fun i => (List.range p).toArray.map fun j => (xc.map fun r => r[i]!*r[j]!).sum
    let cy := (List.range p).toArray.map fun i => ((xc.zip y).map fun (r,yy) => r[i]!*yy).sum
    let ybar := y.sum / n
    let beta := (momentSolveExact (scat.mapIdx fun i row => row.mapIdx fun j q => q + if i == j then 1 else 0)
      (cy.map (#[·]))).map (·[0]!)
    let icpt := ybar - ((List.range p).map fun j => mu[j]!*beta[j]!).sum
    let some [rs] := ridge.fitLinear? (R.reads S) | throw (IO.userError "ridge")
    let rOk := near rs.intercept[0]! (toF icpt) 5e-12 && allNear rs.coefficients[0]! (beta.map toF) 5e-12
    let lit := if fixed then s!", intercept vs 73/29: {near rs.intercept[0]! (73/29) 5e-14}" else ""
    let sc := var.map fun q => if q == 0 then (1 : Float) else (toF q).sqrt
    let Z := xc.map fun r => (List.range p).toArray.map fun j => toF r[j]! / sc[j]!
    let ZZ := (List.range p).toArray.map fun i => (List.range p).toArray.map fun j =>
      (Z.map fun r => r[i]!*r[j]!).sum + if i == j then 1 else 0
    let Zy := (List.range p).toArray.map fun i => ((Z.zip y).map fun (r,yy) => r[i]!*toF yy).sum
    let bz := solveF ZZ Zy
    let braw := (List.range p).toArray.map fun j => bz[j]! / sc[j]!
    let iraw := toF ybar - ((List.range p).map fun j => toF mu[j]! * braw[j]!).sum
    let some [ss] := std.fitLinear? (R.reads S) | throw (IO.userError "std")
    let sOk := near ss.intercept[0]! iraw 5e-12 && allNear ss.coefficients[0]! braw 5e-12
    let some st := scaler.fitScaler? (R.reads S) | throw (IO.userError "scaler")
    let scOk := allNear st.mean (mu.map toF) 5e-12 && allNear st.variance (var.map toF) 5e-12 && allNear st.scale sc 5e-12
    let pcaVar := match pca.fitPca? (R.reads S) 1 with | some (.pca _ _ vs) => vs[0]? | _ => none
    let lam := topEigen (scat.map (·.map toF))
    let pOk := pcaVar.any (near · (lam/3) 5e-12)
    let label := if fixed then "fixed rows, p = 2" else "free rows, p = 3"
    check s!"native {label}: ridge(1) = numpy{lit}" rOk
    check s!"native {label}: standardized ridge = numpy" sOk
    check s!"native {label}: scaler mean/var/scale = numpy" scOk
    check s!"native {label}: PCA(1) explained variance = top eigenvalue / 3" pOk s!"{pcaVar} vs {lam/3}"

/-- `test_linear_models`: weighted y1 + y2 ~ x1 * x2 on the CSV fixture. -/
def pyLinear : IO Unit := do
  let csv : List (List Rat) := [[-1,-1,1,0,1/8],[-1,1,2,-1,1/4],[1,-1,4,3,1/8],[1,1,0,2,1/8],[0,0,3,1,1/8],[0,1,6,1,0]]
  let rows := csv.zipIdx.map fun (r,i) => r ++ [(i : Rat)/8]
  let fields : MomentFieldDomain := ⟨#[scalar 2,scalar 2,scalar 6,scalar 3,scalar 1 true,scalar 1 true]⟩
  let terms := [v 0,v 1,[⟨0,0⟩,⟨1,0⟩]]
  let ols : MomentEquation := {responses := [2,3], terms, weight := some 4, responseGram := true}
  let ridge : MomentEquation := {ols with penalty := .ridge (1/8)}
  let mean : MomentEquation := {responses := [2], terms := [], weight := some 4}
  let origin : MomentEquation := {responses := [2], terms := [v 0], intercept := false, weight := some 4}
  let M : MomentModel := ⟨[("ols",ols),("ridge",ridge),("mean",mean),("origin",origin)]⟩
  let some R := pyRelease? fields 6 false M rows | throw (IO.userError "release")
  let S := R.search
  let some [so] := ols.fitLinear? (R.reads S) | throw (IO.userError "ols")
  let some [sr] := ridge.fitLinear? (R.reads S) | throw (IO.userError "ridge")
  let predict (st : LinearFitState) : Array Float :=
    (List.range 2).toArray.map fun k => st.intercept[k]! + ((st.coefficients[k]!).zip #[2,-1,-2]).foldl (fun a (b,x) => a + b*x) 0
  check "linear models: OLS rank 3" (so.rank == 3)
  check "linear models: OLS prediction at (2, -1) = (449/78, 9/2)" (allNear (predict so) #[449/78,9/2] 2e-12) s!"{predict so}"
  check "linear models: ridge 1/8 prediction = (5, 19/5)" (allNear (predict sr) #[5,19/5] 2e-12) s!"{predict sr}"
  let rd := ols.read? (R.reads S)
  let some mass := rd [] | throw (IO.userError "mass")
  let some yy := [[⟨2,0⟩,⟨2,0⟩],[⟨2,0⟩,⟨3,0⟩],[⟨3,0⟩,⟨3,0⟩]].mapM rd | throw (IO.userError "gram")
  check "linear models: mass 3/4, response Gram (17/4, 11/8, 2)" (mass == 3/4 && yy == [17/4,11/8,2])
  -- residual matrices C - BᵀH - HᵀB + HᵀAH from the released summary
  let some s := ols.summary? (fun a b => rd (a ++ b)) terms ols.outcomes true | throw (IO.userError "summary")
  let toFm (m : Array (Array Rat)) := m.map (·.map toF)
  let some G := s.featureGram | throw (IO.userError "G")
  let some sums := s.featureSums | throw (IO.userError "sums")
  let some cross := s.featureResponse | throw (IO.userError "cross")
  let some tot := s.responseSums | throw (IO.userError "tot")
  let some C := s.responseGram | throw (IO.userError "C")
  let A := toFm (#[#[mass] ++ sums] ++ G.mapIdx fun i row => #[sums[i]!] ++ row)
  let B := toFm ((List.range 2).toArray.map fun k => #[tot[k]!] ++ cross[k]!)  -- B[k] = column k
  let recovered (st : LinearFitState) : Array (Array Float) :=
    let H := (List.range 2).toArray.map fun k => #[st.intercept[k]!] ++ st.coefficients[k]!
    let dot (a b : Array Float) : Float := (a.zip b).foldl (fun acc (x,y) => acc + x*y) (0 : Float)
    let AH := H.map fun h => A.map fun row => dot row h
    (List.range 2).toArray.map fun i => (List.range 2).toArray.map fun j =>
      toF (C[i]!)[j]! - dot B[i]! H[j]! - dot H[i]! B[j]! + dot H[i]! AH[j]!
  let e0 : Array (Array Float) := #[#[25/156,0],#[0,0]]
  let e1 : Array (Array Float) := #[#[11/54,91/5400],#[91/5400,23/540]]
  let mNear (a b : Array (Array Float)) := (a.zip b).all fun (x,y) => allNear x y 2e-12
  check "linear models: residual matrix, OLS = diag(25/156, 0)" (mNear (recovered so) e0) s!"{recovered so}"
  check "linear models: residual matrix, ridge 1/8 = [[11/54, 91/5400], [91/5400, 23/540]]" (mNear (recovered sr) e1) s!"{recovered sr}"
  let some [sm] := mean.fitLinear? (R.reads S) | throw (IO.userError "mean")
  let wmean : Rat := (csv.map fun r => r[2]!*r[4]!).sum / (3/4)
  check "linear models: y1 ~ 1 rank 0, prediction = Σ y1 w / 0.75" (sm.rank == 0 && near sm.intercept[0]! (toF wmean) 1e-15) s!"{sm.intercept}"
  let some [s0] := origin.fitLinear? (R.reads S) | throw (IO.userError "origin")
  check "linear models: y1 ~ 0 + x1 intercept (0)" (s0.intercept == #[0])

/-- `check_instrumental_variables`: y = 1 + 2x + 3d + 2v + 2z1 − z2 on the
    16 sign corners; literal states (1, 2, 3), (1, 5/3, 10/3), (1, 0, 5),
    (0; 2, 3), atol 1e-12. -/
def pyIV : IO Unit := do
  let rows : List (List Rat) := Id.run do
    let mut out := []
    for x in [-1,1] do for z1 in [-1,1] do for z2 in [-1,1] do for vv in [-1,1] do
      let d : Rat := x+z1+2*z2+vv
      out := out ++ [[x,z1,z2,d,1+2*x+3*d+2*vv+2*z1-z2]]
    return out
  let fields : MomentFieldDomain := ⟨#[scalar 1,scalar 1,scalar 1,scalar 5,scalar 21]⟩
  -- x 0, z1 1, z2 2, d 3, y 4
  let iv : MomentEquation := {responses := [4], terms := [v 0], endogenous := [⟨3,0⟩], instruments := [⟨1,0⟩,⟨2,0⟩]}
  let ols : MomentEquation := {responses := [4], terms := [v 0,v 3]}
  let single : MomentEquation := {iv with instruments := [⟨1,0⟩]}
  let origin : MomentEquation := {iv with intercept := false}
  let M : MomentModel := ⟨[("iv",iv),("ols",ols),("single",single),("origin",origin)]⟩
  let some R := pyRelease? fields 16 false M rows | throw (IO.userError "release")
  let S := R.search
  let flat (st : LinearFitState) : Array Float := #[st.intercept[0]!] ++ st.coefficients[0]!
  let one (e : MomentEquation) : Option (Array Float) := (e.fitLinear? (R.reads S)).bind (·.head?) |>.map flat
  check "iv: y ~ x + iv(d, z1 + z2) = (1, 2, 3)" ((one iv).any (allNear · #[1,2,3] 1e-12)) s!"{one iv}"
  check "iv: OLS y ~ x + d = (1, 5/3, 10/3)" ((one ols).any (allNear · #[1,5/3,10/3] 1e-12)) s!"{one ols}"
  check "iv: one instrument = (1, 0, 5)" ((one single).any (allNear · #[1,0,5] 1e-12)) s!"{one single}"
  check "iv: no intercept = (0; 2, 3)" ((one origin).any fun a => a[0]! == 0 && allNear (a.extract 1 3) #[2,3] 1e-12) s!"{one origin}"

/-- `check_offset_column_layout`: y ~ x + offset(o), alpha 2 gives slope 1,
    alpha 0 slope 2 (literal). -/
def pyOffset : IO Unit := do
  -- columns x 0, z 1, o 2, y 3
  let rows : List (List Rat) := [[-1,-3,-1,-2],[0,0,0,1],[1,3,1,4]]
  let fields : MomentFieldDomain := ⟨Array.replicate 4 (scalar 4)⟩
  let e : MomentEquation := {responses := [3], terms := [v 0], offset := some 2, penalty := .ridge 2, responseGram := true}
  let e0 : MomentEquation := {e with penalty := .none}
  let some R := pyRelease? fields 3 true ⟨[("a",e),("b",e0)]⟩ rows | throw (IO.userError "release")
  let S := R.search
  let slope (x : MomentEquation) := ((x.fitLinear? (R.reads S)).bind (·.head?)).map (·.coefficients)
  check "offset: alpha 2 slope (1), alpha 0 slope (2)" (slope e == some #[#[1]] && slope e0 == some #[#[2]]) s!"{slope e} {slope e0}"

/-- `check_equation_weight_union`: y ~ x weighted by w, by v and unweighted,
    against the closed-form weighted slope and intercept. -/
def pyWeights : IO Unit := do
  -- x 0, y 1, w 2, v 3
  let rows : List (List Rat) := [[-2,1,1,4],[-1,-1,2,1],[1,2,4,2],[2,5,1,3]]
  let fields : MomentFieldDomain := ⟨#[scalar 2,scalar 5,scalar 4 true,scalar 4 true]⟩
  let base : MomentEquation := {responses := [1], terms := [v 0]}
  let eqs : List (String × MomentEquation × Option Nat) :=
    [("w",{base with weight := some 2},some 2),("v",{base with weight := some 3},some 3),("plain",{base with responseGram := true},none)]
  let some R := pyRelease? fields 4 false ⟨eqs.map fun (n,e,_) => (n,e)⟩ rows | throw (IO.userError "release")
  let S := R.search
  for (name,e,w) in eqs do
    let ws := rows.map fun r => match w with | some c => r[c]! | none => 1
    let mass := ws.sum
    let mx := ((ws.zip rows).map fun (q,r) => q*r[0]!).sum / mass
    let my := ((ws.zip rows).map fun (q,r) => q*r[1]!).sum / mass
    let slope := ((ws.zip rows).map fun (q,r) => q*(r[0]!-mx)*(r[1]!-my)).sum / ((ws.zip rows).map fun (q,r) => q*(r[0]!-mx)^2).sum
    let st := (e.fitLinear? (R.reads S)).bind (·.head?)
    let ok := st.any fun s => near (s.coefficients[0]!)[0]! (toF slope) 1e-14 && near s.intercept[0]! (toF (my - slope*mx)) 1e-14
    check s!"weights: {name}: closed-form slope and intercept" ok

/-- `test_formula_factor_rows`: y ~ x * factor(g), weight w, levels (B, C, A),
    reference A, other C; literal coefficients for alpha 0 and 1 (atol 3e-13)
    and the prediction at x = 2, g = C. -/
def pyFactor : IO Unit := do
  -- raw: g code 0 (B 0, C 1, A 2), x 1, y 2, w 3; indicators 4 (B), 5 (C), 6 (A)
  let codes : List Rat := [2,0,1,2,1,0]
  let data : List (List Rat) := [[-1,-1,1],[0,-1,2],[1,3,1],[1,3,2],[0,4,1],[2,1,1]]
  let rows := (codes.zip data).map fun (c,r) => c :: r
  let raw : MomentFieldDomain := ⟨#[⟨1,3,true⟩,scalar 2,scalar 4,scalar 2 true]⟩
  let fac : FitFactor := ⟨0,"g",["B","C","A"],2,1⟩
  let terms : List MomentModelTerm := [v 1,v 4,v 5,[⟨1,0⟩,⟨4,0⟩],[⟨1,0⟩,⟨5,0⟩]]
  let e0 : MomentEquation := {responses := [2], terms, weight := some 3}
  let e1 : MomentEquation := {e0 with penalty := .ridge 1}
  let M : MomentModel := ⟨[("a",e0),("b",e1)]⟩
  for fixed in [false,true] do
    let t := tableOf (momentDatasetDomain raw (if fixed then 6 else 8) fixed)
    let ident := MomentBatchRowMap.identity t.schema t.row
    let some ⟨m,ind⟩ := fac.appendIndicators? ident (MomentIndicators.empty _) | throw (IO.userError "factor")
    let some p := compileMomentTable? t m ind M.requests.toArray | throw (IO.userError "compile")
    let some b := MomentBatch.decode? t.schema 6 ⟨(rows.flatMap fun r => r.map toF).toArray⟩ ByteArray.empty
      | throw (IO.userError "batch")
    let R := MomentRelease.ofProgram p (p.transformation.eval b) 1
    let S := R.search
    let expected : List (Array Float) := [#[1,2,-2,3,-1,-3],
      #[314/271,683/542,-411/271,679/542,-126/271,-91/271]]
    let preds : List Float := [2,2309/542]
    let mut ok := true
    let mut detail := ""
    for (e,ex,pr) in [(e0,expected[0]!,preds[0]!),(e1,expected[1]!,preds[1]!)] do
      match (e.fitLinear? (R.reads S)).bind (·.head?) with
      | some st =>
        let flat := #[st.intercept[0]!] ++ st.coefficients[0]!
        -- prediction at x = 2, g = C: indicators (0, 1)
        let pred := flat[0]! + flat[1]!*2 + flat[3]! + flat[5]!*2
        ok := ok && allNear flat ex 3e-13 && near pred pr 3e-13
        detail := detail ++ s!"{flat.toList} "
      | none => ok := false
    check s!"factor rows ({if fixed then "fixed" else "free"} size): coefficients and prediction, alpha 0 and 1" ok detail

end MomentModelFitExperiment

open MomentModelFitExperiment in
#eval show IO Unit from do
  IO.println "Row estimators: new (read by term) vs old (decoded summary), noiseless, 16 rows."
  IO.println "| estimator | rank | new vs old | both on exact statistics |"
  IO.println "|---|---|---|---|"
  for c in rowCases ++ roleCases do
    runCase c
  vectorPart
  IO.println ""
  IO.println "Python fixtures:"
  IO.println "| check | ok | detail |"
  IO.println "|---|---|---|"
  pyNative
  pyLinear
  pyIV
  pyOffset
  pyWeights
  pyFactor
