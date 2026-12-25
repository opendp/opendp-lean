import OpenDP

/-!
The design's acceptance test (MOMENT_MODEL_DESIGN.md, "Build order and
acceptance criteria"): one model that no old family can express, fitted from
one release:

    y ~ x + factor(region) + lag(x, 1) + iv(d, z) + (1 + x | id) + (1 | site)

with a weight, a lasso penalty and statistics released at the region level.
Twelve people with four slots each; region is fixed per person, site varies
by slot. The sample is the complete windows (rows with a predecessor).

There is no old estimator to compare with. The checks are:
* every statistic the model reads, against its reference value on the rows;
* α = 0 against weighted two-stage least squares computed from the rows;
* α > 0: the lasso optimality conditions on the system computed from the rows;
* the variance components are estimated (from the 2SLS-lasso residuals);
* per region, the level fits against 2SLS and the lasso conditions within the region;
* the new feature (the adaptive lasso, `experiments/acceptance_feature.diff`):
  the same requirements, its optimality conditions, and unit factors = lasso.

Compiled, not interpreted: run with `lake exe momentAcceptance` (seconds; the
interpreter took about 30 minutes on the reads and refits).
-/

open OpenDP

namespace Acceptance

def toF (q : Rat) : Float := momentDecodeRat q
def near (a b : Float) (tol : Float) : Bool := (a - b).abs ≤ tol
initialize failures : IO.Ref Nat ← IO.mkRef 0

def check (label : String) (ok : Bool) (detail : String := "") : IO Unit := do
  unless ok do failures.modify (· + 1)
  IO.println s!"| {label} | {ok} | {detail} |"

def keyBytesOf (cols : List (List Int)) : ByteArray :=
  cols.foldl (fun acc col => col.foldl (fun acc (k : Int) =>
    let w : UInt64 := if k ≥ 0 then k.toNat.toUInt64 else (0 : UInt64) - (-k).toNat.toUInt64
    (List.range 8).foldl (fun acc b => acc.push ((w >>> (8*b).toUInt64) &&& 0xff).toUInt8) acc) acc) ByteArray.empty

def solveRat (A : Array (Array Rat)) (c : Array Rat) : Option (Array Rat) := Id.run do
  let n := c.size
  let mut M := (A.zip c).map fun (r,x) => r.push x
  for k in [:n] do
    let some p := (List.range n).find? (fun i => i ≥ k && (M[i]!)[k]! != (0 : Rat)) | return none
    let rk := M[p]!
    M := (M.set! p M[k]!).set! k rk
    for i in [:n] do
      if i != k then
        let f := (M[i]!)[k]! / (M[k]!)[k]!
        M := M.set! i ((M[i]!).zipWith (fun a b => a - f*b) (M[k]!))
  return some ((Array.range n).map fun i => (M[i]!)[n]! / (M[i]!)[i]!)

/-- Σ w a bᵀ. -/
def wgram (W : Array Rat) (X Y : Array (Array Rat)) : Array (Array Rat) :=
  let p := (X[0]!).size
  let q := (Y[0]!).size
  (Array.range p).map fun i => (Array.range q).map fun j =>
    ((Array.range W.size).map fun r => W[r]! * (X[r]!)[i]! * (Y[r]!)[j]!).foldl (· + ·) 0

def ratMatMul (A B : Array (Array Rat)) : Array (Array Rat) :=
  A.map fun row => (Array.range (B[0]!).size).map fun j =>
    ((Array.range row.size).map fun k => row[k]! * (B[k]!)[j]!).foldl (· + ·) 0

def transpose (A : Array (Array Rat)) : Array (Array Rat) :=
  (Array.range (A[0]!).size).map fun j => A.map (·[j]!)

/-- (Z'WZ)⁻¹ B, column by column. -/
def solveCols (A B : Array (Array Rat)) : Option (Array (Array Rat)) := do
  let cols ← (transpose B).mapM (solveRat A)
  return transpose cols

/-! ## Data: person p (id), slot t; region p % 3; site (p + t) % 3 -/

structure Row where
  p : Nat
  t : Nat
  site : Nat
  region : Nat
  x : Rat
  d : Rat
  z : Rat
  w : Rat
  y : Rat

def zm (a m : Nat) : Int := (a % m : Nat)

def xOf (p t : Nat) : Rat := (zm (p*7 + t*3) 5 - 2) / 2

def rows : List Row := (List.range 12).flatMap fun p => (List.range 4).map fun t =>
  let x := xOf p t
  let lx : Rat := if t = 0 then 0 else xOf p (t-1)
  let z : Rat := (zm (p*5 + t*11) 7 - 3) / 3
  let u : Rat := (zm (p*3 + t*13) 5 - 2) / 4
  let d := z + u + x/2
  let region := p % 3
  let site := (p + t) % 3
  let a : Rat := (zm (p*11) 5 - 2) / 4
  let slope : Rat := (zm (p*7) 3 - 1) / 4
  let eps : Rat := (zm (p*13 + t*17) 7 - 3) / 6
  let y := 1 + 2*x + lx/2 + 3*d + (region : Rat)/2 + a + slope*x + ((site : Rat) - 1)/3 + 2*u + eps
  ⟨p,t,site,region,x,d,z,1 + ((p+t) % 2 : Nat),y⟩

def lagX (r : Row) : Rat := if r.t = 0 then 0 else xOf r.p (r.t-1)

/-! ## The table: x 0, d 1, z 2, w 3, y 4, region 5; indicators 6 7 8. Keys id 0, site 1, slot 2. -/

def fields : MomentFieldDomain := ⟨#[⟨1,1,false⟩,⟨1,3,false⟩,⟨1,1,false⟩,⟨1,2,true⟩,⟨1,16,false⟩,⟨1,2,true⟩]⟩
def schema : MomentInputSchema := ⟨[1,1,1,1,1,1],[.equality,.equality,.index],[]⟩
def table : MomentTableDomain := ⟨schema,fields,48,[{lanes := [0], maxLength := some 4},{lanes := [2], keyRange := some [4]}]⟩

def batch : Option MomentBatch :=
  MomentBatch.decode? schema rows.length
    ⟨(rows.flatMap fun r => [toF r.x,toF r.d,toF r.z,toF r.w,toF r.y,toF (r.region : Rat)]).toArray⟩
    (keyBytesOf [rows.map (fun r => (r.p : Int)),rows.map (fun r => (r.site : Int)),rows.map (fun r => (r.t : Int))])

def σ : MomentFormulaSchema := ⟨["x","d","z","w","y","region"],["id","site","slot"],[("region",[7,8])],[],[],[]⟩

def formula := "y ~ x + factor(region) + lag(x, 1) + iv(d, z) + (1 + x | id) + (1 | site)"

def options (alpha : Rat) : MomentFormulaOptions :=
  {weight := some "w", penalty := .lasso alpha, series := some (["id"],"slot"), levels := ["region"]}

def levels : List (List Nat) := [[7,8]]

def release? (e : MomentEquation) (scale : Rat) : Option MomentRelease := do
  let ident := MomentBatchRowMap.identity table.schema table.row
  let ⟨m,i⟩ ← (⟨5,"region",["A","B","C"],0,0⟩ : FitFactor).appendIndicators? ident (MomentIndicators.empty _)
  let M : MomentModel := ⟨[("wage",e)]⟩
  let p ← compileMomentTable? table m i M.requests.toArray
  let b ← batch
  return MomentRelease.ofProgram p (p.transformation.eval b) scale

/-! ## The direct computation: weighted 2SLS on the units with a predecessor -/

def units (keep : Row → Bool) : List Row := rows.filter fun r => r.t ≥ 1 && keep r

def ind (r : Row) (k : Nat) : Rat := if r.region = k then 1 else 0

/-- The structural system (intercept first): X̂'WX̂ and X̂'Wy, with X̂ the
    projection of [1, x, r1, r2, lag x, d] on [1, x, r1, r2, lag x, z]. -/
def projected (us : List Row) (regions : Bool) : Option (Array (Array Rat) × Array Rat) := do
  let ctrl (r : Row) : Array Rat := #[1,r.x] ++ (if regions then #[ind r 1,ind r 2] else #[]) ++ #[lagX r]
  let X := us.toArray.map fun r => ctrl r ++ #[r.d]
  let Z := us.toArray.map fun r => ctrl r ++ #[r.z]
  let Y := us.toArray.map fun r => #[r.y]
  let W := us.toArray.map (·.w)
  let zz := wgram W Z Z
  let zx := wgram W Z X
  let zy := wgram W Z Y
  let a ← solveCols zz zx
  let b ← solveCols zz zy
  let xzx := ratMatMul (transpose zx) a
  let xzy := ratMatMul (transpose zx) b
  return (xzx,xzy.map (·[0]!))

def tsls (us : List Row) (regions : Bool) : Option (Array Rat) := do
  let (A,c) ← projected us regions
  solveRat A c

/-- The lasso optimality conditions on the direct system: the objective
    (1/2m)·RSS + α‖b‖₁ with the intercept unpenalized. -/
def kkt (us : List Row) (regions : Bool) (alpha : Rat) (a : Float) (b : Array Float)
    (factors : Option (Array Rat) := none) : Option Float := do
  let (A,c) ← projected us regions
  let m := (A[0]!)[0]!
  let p := b.size
  let G := (Array.range p).map fun j => (Array.range p).map fun k =>
    toF (((A[j+1]!)[k+1]! - (A[0]!)[j+1]! * (A[0]!)[k+1]! / m) / m)
  let q := (Array.range p).map fun j => toF ((c[j+1]! - (A[0]!)[j+1]! * c[0]! / m) / m)
  let worst := (List.range p).foldl (fun w j =>
    let l1 := toF (alpha * ((factors.bind (·[j]?)).getD 1))
    let g := (List.range p).foldl (fun s k => s + (G[j]!)[k]! * b[k]!) 0 - q[j]!
    let v := if b[j]! > 0 then (g + l1).abs else if b[j]! < 0 then (g - l1).abs else max 0 (g.abs - l1)
    max w v) 0
  -- the intercept: ȳ − x̄ᵀb
  let ai := toF (c[0]!/m) - (List.range p).foldl (fun s j => s + toF ((A[0]!)[j+1]!/m) * b[j]!) 0
  return max worst (a - ai).abs

def flat (s : LinearFitState) : Array Float := #[s.intercept[0]!] ++ s.coefficients[0]!

def run : IO Unit := do
  IO.println "Acceptance: y ~ x + factor(region) + lag(x, 1) + iv(d, z) + (1 + x | id) + (1 | site), weight w, lasso, levels [region]."
  let .ok e := parseMomentEquation? σ (options (1/20)) formula | throw (IO.userError "parse")
  let .ok e0 := parseMomentEquation? σ (options 0) formula | throw (IO.userError "parse")
  IO.println s!"  equation: terms {repr e.terms}, endogenous {repr e.endogenous}, instruments {repr e.instruments}, blocks {e.blocks.length}, sample lags {e.lags}"
  let some R := release? e 0 | throw (IO.userError "compile")
  let some R0 := release? e0 0 | throw (IO.userError "compile")
  let S := R.search
  check "one release" true s!"{R.columns.size} columns"
  -- every statistic the model reads, against its reference value on the rows
  let termRows : MomentTermRows := rows.map fun r => ([r.p,r.site,r.t],fun c =>
    match c with
    | 0 => r.x | 1 => r.d | 2 => r.z | 3 => r.w | 4 => r.y | 5 => (r.region : Rat)
    | 6 => ind r 0 | 7 => ind r 1 | 8 => ind r 2 | _ => 0)
  let D := MomentTermData.ofRows termRows
  let reqs := (MomentModel.requests ⟨[("wage",e)]⟩)
  let bad := reqs.filter fun q => match R.read? S q with
    | some x => let a := toF x.value; let b := toF (q.value D); (a - b).abs > 1e-9 * (1 + b.abs)
    | none => true
  check s!"all {reqs.length} requests read from the release = their reference values on the rows (rel 1e-9)" bad.isEmpty s!"{bad.length} differ"
  -- α = 0: the lasso stage is OLS on the projected system, so weighted 2SLS
  let some ts := tsls (units fun _ => true) true | throw (IO.userError "tsls")
  let f0 := (e0.fitLinearWith? (e0.fixed? (R0.reads R0.search)) (some (e0.read? (R0.reads R0.search) []))).bind (·.head?)
  check "α = 0: fixed effects = weighted 2SLS on the window sample (1e-9)" (f0.any fun s => (flat s).size == ts.size && ((flat s).zip (ts.map toF)).all fun (u,w) => near u w 1e-9) s!"{f0.map flat} vs {ts.map toF}"
  -- α > 0: the lasso stage is reached and its conditions hold on the direct system
  let some mixed := e.fitMixed? (R.reads S) | throw (IO.userError "mixed")
  let s := mixed.fixed
  let v := kkt (units fun _ => true) true (1/20) s.intercept[0]! s.coefficients[0]!
  check "α = 1/20: lasso fixed effects satisfy the optimality conditions of the direct system (1e-9)" (v.any (· ≤ 1e-9)) s!"{flat s}, violation {v}"
  check "α = 1/20: lasso differs from 2SLS" (((flat s).zip (ts.map toF)).any fun (u,w) => !near u w 1e-6)
  IO.println s!"  variance components: status {mixed.status}, parameters {(mixed.covariance.bind (·.parameters))}, rank {(mixed.covariance.map (·.rank))}"
  check "variance components estimated (status 3 or 4)" (mixed.status == 3 || mixed.status == 4)
  -- levels: per region, from the same release
  let fits := e0.fitLevels? (R0.reads R0.search)
  let keys : List Nat := [1,2,0]
  for (k,fit) in keys.zip (fits[0]!) do
    let some direct := tsls (units (·.region == k)) false | throw (IO.userError "region")
    let got := fit.bind (·.head?) |>.map flat
    check s!"level region {k}: 2SLS within the region (1e-9)" (got.any fun a => a.size == direct.size && (a.zip (direct.map toF)).all fun (u,w) => near u w 1e-9) s!"{got} vs {direct.map toF}"
  let lf := e.fitLevels? (R.reads S)
  for (k,fit) in keys.zip (lf[0]!) do
    let got := fit.bind (·.head?)
    let v := got.bind fun s => kkt (units (·.region == k)) false (1/20) s.intercept[0]! s.coefficients[0]!
    check s!"level region {k}: lasso conditions within the region (1e-9)" (v.any (· ≤ 1e-9)) s!"{got.map flat}"
  -- the new feature: the adaptive lasso, factors 1/|2SLS slope|
  let fs : List Rat := (ts.toList.drop 1).map fun b => 1 / |b|
  let .ok ea := parseMomentEquation? σ {options (1/20) with penalty := .adaptive (1/20) fs} formula | throw (IO.userError "parse")
  check "adaptive lasso: same requirements as the lasso (requests_penalty)" (MomentModel.requests ⟨[("wage",ea)]⟩ == MomentModel.requests ⟨[("wage",e)]⟩)
  let fa := (ea.fitLinearWith? (ea.fixed? (R.reads S)) (some (ea.read? (R.reads S) []))).bind (·.head?)
  let va := fa.bind fun s => kkt (units fun _ => true) true (1/20) s.intercept[0]! s.coefficients[0]! (some fs.toArray)
  check "adaptive lasso from the same release: optimality conditions with per-coefficient weights (1e-9)" (va.any (· ≤ 1e-9)) s!"{fa.map flat}, violation {va}"
  let ones := (ea.atLevel []).terms.map fun _ => (1 : Rat)
  let eo : MomentEquation := {ea with penalty := .adaptive (1/20) (ones ++ [1])}
  let fo := (eo.fitLinearWith? (eo.fixed? (R.reads S)) (some (eo.read? (R.reads S) []))).bind (·.head?)
  check "adaptive lasso with unit factors = lasso" ((fo.map flat) == some (flat s)) s!"{fo.map flat}"
  -- noise-aware variances, against the delta method in closed form and the scale² law
  let some R1 := release? e0 (1/1000) | throw (IO.userError "scaled")
  let some R2 := release? e0 (2/1000) | throw (IO.userError "scaled")
  let reqs0 := MomentModel.requests ⟨[("wage",e0)]⟩
  let Q1 := R1.reads R1.search reqs0
  let Q2 := R2.reads R2.search reqs0
  -- the weighted mean Σwy/Σw on the window sample, from two reads
  let some vm := momentNoiseVariances? Q1 (fun Q => do return #[toF ((← e0.read? Q [⟨4,0⟩]) / (← e0.read? Q []))])
    | throw (IO.userError "mean variance")
  let some (sv,sw) := Q1.read? [e0.pooled [⟨4,0⟩]] | throw (IO.userError "sum")
  let some (nv,nw) := Q1.read? [e0.pooled []] | throw (IO.userError "mass")
  let cov (u v : List (Nat × Rat)) : Rat := (u.map fun (i,a) => (v.map fun (j,b) => if i == j then a*b*(Q1.scales[i]!)^2 else 0).sum).sum
  let closed := cov sw sw / nv^2 - 2 * sv * cov sw nw / nv^3 + sv^2 * cov nw nw / nv^4
  check "weighted mean: noise variance = delta method in closed form (rel 1e-6)" (near vm[0]! (toF closed) (1e-6 * toF closed)) s!"{vm} vs {toF closed}"
  let v1 := e0.coefficientVariances? Q1
  let v2 := e0.coefficientVariances? Q2
  let ratio := match v1, v2 with
    | some a, some b => some ((a.zip b).map fun (p : Float × Float) => p.2/p.1)
    | _, _ => none
  check "2SLS: noise variances scale with scale² (ratio 4, rel 1e-4)" (ratio.any fun r => r.size == 6 && r.all fun q => near q 4 4e-4) s!"{v1}, ratios {ratio}"
  let Qa := R1.reads R1.search (MomentModel.requests ⟨[("wage",e)]⟩)
  let vmix := e.mixedVariances? Qa
  check "lasso with variance components: noise variances of the fixed effects and θ are finite and nonnegative" (vmix.any fun (a : Array Float) => a.size == 11 && a.all fun (x : Float) => x ≥ 0 && x.isFinite) s!"{vmix}"
  -- noise
  let some Rn := release? e (1/1000000) | throw (IO.userError "noisy")
  let some mn := e.fitMixed? (Rn.reads Rn.search) | throw (IO.userError "noisy fit")
  check "scale 1e-6: fixed effects within 1e-4 of exact" (((flat mn.fixed).zip (flat s)).all fun (u,w) => near u w 1e-4) s!"{flat mn.fixed}"

end Acceptance

def main : IO UInt32 := do
  Acceptance.run
  let n ← Acceptance.failures.get
  if n > 0 then IO.eprintln s!"{n} acceptance checks failed"
  return if n > 0 then 1 else 0
