import OpenDP

/-!
Stage 5 step 4: the formula parser (`OpenDP/Measurements/MomentFormula.lean`).

* Part A: every equation written by hand in steps 2 and 3, parsed from the
  Python fixture's formula with the same options, compared structurally; and
  the parser's errors.
* Part B: `check_configured_equations` (tests/python_api.py, blocked in
  Python by its pandas import): five formulas in one model on one release,
  against exact least squares and the numpy 2SLS reference, with the
  equation-order and penalty checks of the test.

Run with `lake env lean experiments/MomentFormula.lean`.
-/

open OpenDP OpenDP.Dynamic

namespace MomentFormulaExperiment

def toF (q : Rat) : Float := momentDecodeRat q
def v (c : Nat) : MomentModelTerm := [⟨c,0⟩]
def near (a b : Float) (tol : Float) : Bool := (a - b).abs ≤ tol

def keyBytesOf (col : List Int) : ByteArray :=
  col.foldl (fun acc (k : Int) =>
    let w : UInt64 := if k ≥ 0 then k.toNat.toUInt64 else (0 : UInt64) - (-k).toNat.toUInt64
    (List.range 8).foldl (fun acc b => acc.push ((w >>> (8*b).toUInt64) &&& 0xff).toUInt8) acc) ByteArray.empty

def check (label : String) (ok : Bool) (detail : String := "") : IO Unit :=
  IO.println s!"| {label} | {ok} | {detail} |"

/-! ## Part A: the hand-written equations of steps 2 and 3, by formula -/

def partA : IO Unit := do
  IO.println "Part A: each hand-written fixture equation of steps 2 and 3, parsed from its Python formula."
  IO.println "| formula | equal | |"
  IO.println "|---|---|---|"
  let cases : List (String × MomentFormulaSchema × MomentFormulaOptions × String × MomentEquation) := [
    ("mixed", ⟨["x","t","y"],["id","site","slot"],[],[],[],[]⟩, {responseGram := true, series := some (["id"],"slot"), residualLag := true},
      "y ~ x + t + (1+t | id) + (1 | site)",
      { responses := [2], terms := [v 0,v 1], responseGram := true
        blocks := [{keys := [0], terms := [[],v 1]},{keys := [1]}], residualLag := some ([0],2) }),
    ("mixed, untimed", ⟨["x","t","y"],["id","site","slot"],[],[],[],[]⟩, {responseGram := true},
      "y ~ x + t + (1+t | id) + (1 | site)",
      { responses := [2], terms := [v 0,v 1], responseGram := true, blocks := [{keys := [0], terms := [[],v 1]},{keys := [1]}] }),
    ("factor", ⟨["g","x","y","w"],[],[("g",[4,5])],[],[],[]⟩, {weight := some "w"}, "y ~ x*factor(g)",
      { responses := [2], terms := [v 1,v 4,v 5,[⟨1,0⟩,⟨4,0⟩],[⟨1,0⟩,⟨5,0⟩]], weight := some 3 }),
    ("iv", ⟨["x","z1","z2","d","y"],[],[],[],[],[]⟩, {}, "y ~ x + iv(d, z1 + z2)",
      { responses := [4], terms := [v 0], endogenous := [⟨3,0⟩], instruments := [⟨1,0⟩,⟨2,0⟩] }),
    ("iv, no intercept", ⟨["x","z1","z2","d","y"],[],[],[],[],[]⟩, {}, "y ~ 0 + x + iv(d, z1 + z2)",
      { responses := [4], terms := [v 0], endogenous := [⟨3,0⟩], instruments := [⟨1,0⟩,⟨2,0⟩], intercept := false }),
    ("offset", ⟨["x","z","o","y"],[],[],[],[],[]⟩, {penalty := .ridge 2, responseGram := true}, "y ~ x + offset(o)",
      { responses := [3], terms := [v 0], offset := some 2, penalty := .ridge 2, responseGram := true }),
    ("random intercept", ⟨["x","y"],["person"],[],[],[],[]⟩, {responseGram := true}, "y ~ x + (1 | person)",
      { responses := [1], terms := [v 0], responseGram := true, blocks := [{keys := [0]}] }),
    ("lagged covariance", ⟨["x","y"],["person","site","slot"],[],[],[],[]⟩, {responseGram := true, series := some (["person"],"slot")},
      "y ~ lag(x,1) + (1 | site)",
      { responses := [1], terms := [[⟨0,1⟩]], responseGram := true, series := some ([0],2), blocks := [{keys := [1]}] }),
    ("absorbed", ⟨["x","y"],["person","key"],[],[],[],[]⟩, {}, "y ~ x + absorb(person)",
      { responses := [1], terms := [v 0], blocks := [{keys := [0], kind := .absorbed}] }),
    ("two absorbed", ⟨["x","y"],["person","key"],[],[],[],[]⟩, {}, "y ~ x + absorb(person) + absorb(key)",
      { responses := [1], terms := [v 0], blocks := [{keys := [0], kind := .absorbed},{keys := [1], kind := .absorbed}] }),
    ("between", ⟨["x","y"],["person"],[],[],[],[]⟩, {}, "y ~ x + between(person)",
      { responses := [1], terms := [v 0], blocks := [{keys := [0], kind := .between}] }),
    ("window mean (series, no lag)", ⟨["y"],["id","slot"],[],[],[],[]⟩, {series := some (["id"],"slot")}, "y ~ 1",
      { responses := [0], terms := [], series := some ([0],1) }),
    ("raw mean (sample rows)", ⟨["y"],["id","slot"],[],[],[],[]⟩, {series := some (["id"],"slot"), rows := true}, "y ~ 1",
      { responses := [0], terms := [] }),
    ("two responses", ⟨["x1","x2","y1","y2"],[],[],[],[],[]⟩, {weight := some "x2"}, "y1 + y2 ~ x1",
      { responses := [2,3], terms := [v 0], weight := some 1 }),
    ("tuple responses, rank 0", ⟨["x1","y1"],[],[],[],[],[]⟩, {}, "(y1, x1) ~ 1",
      { responses := [1,0], terms := [] }),
    ("nested key", ⟨["x","t","y"],["id","site","team"],[],[],[],[]⟩, {}, "y ~ x+t+(1 | site)+(1 | site:team)",
      { responses := [2], terms := [v 0,v 1], blocks := [{keys := [1]},{keys := [1,2]}] }),
    ("reordered", ⟨["x","t","y"],["id","site"],[],[],[],[]⟩, {}, "y ~ t+x+(1 | site)+(0+t+1 | id)",
      { responses := [2], terms := [v 1,v 0], blocks := [{keys := [1]},{keys := [0], terms := [[],v 1]}] }),
    ("interaction", ⟨["x1","x2","y"],[],[],[],[],[]⟩, {}, "y ~ x1:x2 - 1",
      { responses := [2], terms := [[⟨0,0⟩,⟨1,0⟩]], intercept := false })]
  for (label,σ,o,f,expected) in cases do
    match parseMomentEquation? σ o f with
    | .ok e => check s!"{label}: `{f}`" (e == expected) (if e == expected then "" else s!"{repr e}")
    | .error m => check s!"{label}: `{f}`" false m
  IO.println ""
  IO.println "Errors (syntax and names only):"
  let σ : MomentFormulaSchema := ⟨["x","y","o"],["id"],[],[],[],[]⟩
  for f in ["y ~ x + q", "y ~ between(x)", "y ~ x ~ o", "y ~ x + offset(o) + offset(o)", "y ~ (0 | id)", "y ~ x + (1 | x)",
      "y ~ lag(x, 0)", "y ~ x +", "y ~ x $ o", "y ~ factor(x)"] do
    match parseMomentEquation? σ {} f with
    | .ok e => IO.println s!"  `{f}`: accepted {repr e}"
    | .error m => IO.println s!"  `{f}`: {m}"

/-! ## Part B: `check_configured_equations`, end to end -/

/-- Gaussian elimination over Rat: solve A b = c (A square, nonsingular). -/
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

def gram (X : Array (Array Rat)) (Y : Array (Array Rat)) : Array (Array Rat) :=
  let p := (X[0]!).size
  let q := (Y[0]!).size
  (Array.range p).map fun i => (Array.range q).map fun j => ((X.zip Y).map fun (a,b) => a[i]!*b[j]!).foldl (· + ·) 0

def ols (X : Array (Array Rat)) (y : Array Rat) : Option (Array Rat) :=
  solveRat (gram X X) ((gram X (y.map (#[·]))).map (·[0]!))

def partB : IO Unit := do
  IO.println ""
  IO.println "Part B: check_configured_equations (pandas-blocked in Python): five formulas in one model."
  let base : List (List Rat) := Id.run do
    let mut out := []
    for a in [-1,1] do for b in [-1,1] do for c in [-1,1] do for d in [-1,1] do
      out := out ++ [[a,b,c,d]]
    return out
  -- coordinates: x 0, z1 1, z2 2, z3 3, d1 4, d2 5, y 6, u 7, g code 8; indicators lo 9, hi 10
  let rows : List (List Rat) := base.map fun r =>
    let (x,z1,z2,z3) := (r[0]!,r[1]!,r[2]!,r[3]!)
    let d1 := z1 + z3 + x*z1
    let d2 := z2 - z3 + x*z2
    let y := 1 + x + 2*d1 - 3*d2 + x*z1*z2
    [x,z1,z2,z3,d1,d2,y,2*y+1,if z3 < 0 then 0 else 1]
  let σ : MomentFormulaSchema := ⟨["x","z1","z2","z3","d1","d2","y","u"],[],[("g",[10])],[],[],[]⟩
  let equations (alpha : Rat) : List (String × MomentFormulaOptions × String) :=
    [("base",{},"y ~ x"),("adjusted",{responseGram := true},"y ~ x+d1"),("ridge",{penalty := .ridge alpha},"y ~ x+d1"),
     ("iv",{},"y ~ x+iv(d1+d2,z1+z2+z3)"),("second",{},"u ~ x*factor(g)")]
  let .ok M := parseMomentModel? σ (equations 2) | throw (IO.userError "parse")
  let .ok M3 := parseMomentModel? σ (equations 3) | throw (IO.userError "parse")
  let raw : MomentFieldDomain := ⟨#[⟨1,1,false⟩,⟨1,1,false⟩,⟨1,1,false⟩,⟨1,1,false⟩,⟨1,3,false⟩,⟨1,3,false⟩,⟨1,18,false⟩,⟨1,37,false⟩,⟨1,2,true⟩]⟩
  let t := MomentTableDomain.ofRows ⟨raw.fields.toList.map (·.width),[],[]⟩ (momentDatasetDomain raw 16 false)
  let fac : FitFactor := ⟨8,"g",["lo","hi"],0,0⟩
  let ident := MomentBatchRowMap.identity t.schema t.row
  let some ⟨m,ind⟩ := fac.appendIndicators? ident (MomentIndicators.empty _) | throw (IO.userError "factor")
  let release (M : MomentModel) : Option MomentRelease := do
    let p ← compileMomentTable? t m ind M.requests.toArray
    let b ← MomentBatch.decode? t.schema 16 ⟨(rows.flatMap fun r => r.map toF).toArray⟩ ByteArray.empty
    return MomentRelease.ofProgram p (p.transformation.eval b) 1
  let some R := release M | throw (IO.userError "release")
  let S := R.search
  let flat (s : LinearFitState) : Array Float := #[s.intercept[0]!] ++ s.coefficients[0]!
  let states (M : MomentModel) := M.equations.map fun (_,e) => ((e.fitLinear? (R.reads S)).bind (·.head?)).map flat
  let st := states M
  -- 2SLS: project [1, x, d1, d2] onto span(1, x, z1, z2, z3), regress y
  let Z : Array (Array Rat) := rows.toArray.map fun r => #[1,r[0]!,r[1]!,r[2]!,r[3]!]
  let X : Array (Array Rat) := rows.toArray.map fun r => #[1,r[0]!,r[4]!,r[5]!]
  let y := rows.toArray.map (·[6]!)
  let some P := (Array.range 4).mapM (fun j => ols Z (X.map (·[j]!))) | throw (IO.userError "first stage")
  let Xhat := Z.map fun z => P.map fun coef => ((z.zip coef).map fun (a,b) => a*b).foldl (· + ·) 0
  let some iv := ols Xhat y | throw (IO.userError "2SLS")
  let ok := (st[3]!).any fun a => a.size == 4 && (a.zip (iv.map toF)).all fun (p,q) => near p q 1e-12
  check "iv: y ~ x+iv(d1+d2,z1+z2+z3) = numpy 2SLS (atol 1e-12)" ok s!"{st[3]!} vs {iv.map toF}"
  let some b := ols (rows.toArray.map fun r => #[1,r[0]!]) y | throw (IO.userError "ols")
  check "base: y ~ x = exact least squares" ((st[0]!).any fun a => (a.zip (b.map toF)).all fun (p,q) => near p q 1e-12) s!"{st[0]!}"
  let some b := ols (rows.toArray.map fun r => #[1,r[0]!,r[4]!]) y | throw (IO.userError "ols")
  check "adjusted: y ~ x+d1 = exact least squares" ((st[1]!).any fun a => (a.zip (b.map toF)).all fun (p,q) => near p q 1e-12) s!"{st[1]!}"
  let hi (r : List Rat) : Rat := if r[8]! == 1 then 1 else 0
  let some b := ols (rows.toArray.map fun r => #[1,r[0]!,hi r,r[0]!*hi r]) (rows.toArray.map (·[7]!)) | throw (IO.userError "ols")
  check "second: u ~ x*factor(g) = exact least squares on [1, x, hi, x·hi]" ((st[4]!).any fun a => (a.zip (b.map toF)).all fun (p,q) => near p q 1e-12) s!"{st[4]!}"
  -- the same draw, equations reversed: same states by name
  let rev : MomentModel := ⟨M.equations.reverse⟩
  let some R' := release rev | throw (IO.userError "release")
  let st' := rev.equations.map fun (_,e) => ((e.fitLinear? (R'.reads R'.search)).bind (·.head?)).map flat
  check "reversed equation order: same states" (st'.reverse == st) ""
  check "reversed: the same compiled requirements" (rev.requests.toArray.size == M.requests.toArray.size) s!"{M.requests.length} requests"
  let ridge3 := (((M3.equations[2]?).map (·.2)).bind fun e => e.fitLinear? (R.reads S)).bind (·.head?) |>.map flat
  check "ridge alpha 3 differs from alpha 2 on the same release" (ridge3 != st[2]! && ridge3.isSome) ""
  let .ok under := parseMomentEquation? σ {} "y ~ iv(d1+d2,z1)" | throw (IO.userError "parse")
  check "y ~ iv(d1+d2,z1): fewer instruments than endogenous, refused by the solve (no state)" ((under.fitLinear? (R.reads S)).isNone) ""


/-! ## Part C: `check_grouped_factor_set`, y ~ x * factor(g) * factor(h), pooled and within -/

def partC : IO Unit := do
  IO.println ""
  IO.println "Part C: check_grouped_factor_set: y ~ x * factor(g) * factor(h), pooled and absorb(id), against exact least squares."
  let cases : List (Rat × Rat × Rat) := Id.run do
    let mut out := []
    for x in [(-1 : Rat),1] do for g in [(0 : Rat),1] do for h in [(0 : Rat),1] do
      out := out ++ [(x,g,h)]
    return out
  -- rows (person, x, g, h, y); person p skips case p
  let rows : List (Nat × Rat × Rat × Rat × Rat) := (List.range 4).flatMap fun p =>
    (cases.zipIdx.filter (·.2 != p)).map fun ((x,g,h),_) => (p,x,g,h,x + 2*g - 3*h + 4*x*g*h + p)
  let design (r : Nat × Rat × Rat × Rat × Rat) : Array Rat :=
    let (_,x,g,h,_) := r
    #[x,g,x*g,h,x*h,g*h,x*g*h]
  let some pooled := ols (rows.toArray.map fun r => #[1] ++ design r) (rows.toArray.map (·.2.2.2.2)) | throw (IO.userError "pooled")
  let mean (xs : List (Array Rat)) : Array Rat := (Array.range 7).map fun j => (xs.map (·[j]!)).sum / xs.length
  let byPerson := (List.range 4).map fun p => rows.filter (·.1 == p)
  let Xw : List (Array Rat) := byPerson.flatMap fun g =>
    let m := mean (g.map design)
    g.map fun r => (design r).zipWith (· - ·) m
  let Yw : List Rat := byPerson.flatMap fun g =>
    let m : Rat := (g.map (·.2.2.2.2)).sum / (g.length : Rat)
    g.map fun r => r.2.2.2.2 - m
  let some within := ols Xw.toArray Yw.toArray | throw (IO.userError "within")
  -- raw x 0, g 1, h 2, y 3; indicators g: A 4, B 5; h: A 6, B 7
  let raw : MomentFieldDomain := ⟨#[⟨1,1,false⟩,⟨1,1,true⟩,⟨1,1,true⟩,⟨1,16,false⟩]⟩
  let schema : MomentInputSchema := ⟨[1,1,1,1],[.equality],[]⟩
  let t : MomentTableDomain := ⟨schema,raw,40,[{lanes := [0], maxLength := some 8}]⟩
  let ident := MomentBatchRowMap.identity t.schema t.row
  let some ⟨m1,i1⟩ := (⟨1,"g",["A","B"],0,1⟩ : FitFactor).appendIndicators? ident (MomentIndicators.empty _) | throw (IO.userError "g")
  let some ⟨m2,i2⟩ := (⟨2,"h",["A","B"],0,1⟩ : FitFactor).appendIndicators? m1 i1 | throw (IO.userError "h")
  let σ : MomentFormulaSchema := ⟨["x","g","h","y"],["id"],[("g",[5]),("h",[7])],[],[],[]⟩
  let .ok M := parseMomentModel? σ [("pooled",{},"y ~ x * factor(g) * factor(h)"),("within",{},"y ~ x * factor(g) * factor(h) + absorb(id)")]
    | throw (IO.userError "parse")
  let some p := compileMomentTable? t m2 i2 M.requests.toArray | throw (IO.userError "compile")
  let some b := MomentBatch.decode? schema rows.length ⟨(rows.flatMap fun (_,x,g,h,y) => [toF x,toF g,toF h,toF y]).toArray⟩
    (keyBytesOf (rows.map fun r => (r.1 : Int))) | throw (IO.userError "batch")
  let R := MomentRelease.ofProgram p (p.transformation.eval b) 1
  let fits := M.equations.map fun (_,e) => (e.fitLinear? (R.reads R.search)).bind (·.head?)
  let pf := (fits[0]!).map fun s => #[s.intercept[0]!] ++ s.coefficients[0]!
  let wf := (fits[1]!).map fun s => s.coefficients[0]!
  check "pooled = least squares on [1, x, g, x:g, h, x:h, g:h, x:g:h] (atol 1e-12)" (pf.any fun a => a.size == 8 && (a.zip (pooled.map toF)).all fun (u,w) => near u w 1e-12) s!"{pf}"
  check "within = least squares on person-centered rows (atol 1e-12)" (wf.any fun a => a.size == 7 && (a.zip (within.map toF)).all fun (u,w) => near u w 1e-12) s!"{wf}"

end MomentFormulaExperiment

#eval do
  MomentFormulaExperiment.partA
  MomentFormulaExperiment.partB
  MomentFormulaExperiment.partC
