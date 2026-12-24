import OpenDP

/-!
Stage 5 step 5: lasso and elastic net, checked by their optimality (KKT)
conditions.

The objective is `(1/2m)·RSS + α·ρ‖b‖₁ + (α(1−ρ)/2)‖b‖²`, m the released
mass, with the intercept unpenalized (scikit-learn's `ElasticNet`; `lasso α`
is ρ = 1). Coordinate descent is the search; `fitElasticNet?` returns a
state only when the KKT conditions hold on the released Gram system. There
is no old estimator to compare with: the checks are a closed form, the
conditions recomputed here from the raw rows, and the limits α = 0 (least
squares), ρ = 0 (ridge), and α ≥ α_max (all zero).

Run with `lake env lean experiments/MomentModelPenalty.lean`.
-/

open OpenDP OpenDP.Dynamic

namespace MomentModelPenaltyExperiment

def toF (q : Rat) : Float := momentDecodeRat q
def v (c : Nat) : MomentModelTerm := [⟨c,0⟩]
def near (a b : Float) (tol : Float) : Bool := (a - b).abs ≤ tol
def check (label : String) (ok : Bool) (detail : String := "") : IO Unit :=
  IO.println s!"| {label} | {ok} | {detail} |"

def release? (fields : MomentFieldDomain) (rows : List (List Rat)) (M : MomentModel) (scale : Rat := 1)
    (noise : Float := 0) : Option MomentRelease := do
  let t := MomentTableDomain.ofRows ⟨fields.fields.toList.map (·.width),[],[]⟩ (momentDatasetDomain fields rows.length false)
  let p ← compileMomentTable? t (MomentBatchRowMap.identity t.schema t.row) (MomentIndicators.empty _) M.requests.toArray
  let b ← MomentBatch.decode? t.schema rows.length ⟨(rows.flatMap fun r => r.map toF).toArray⟩ ByteArray.empty
  let draw := p.transformation.eval b
  let draw : FloatArray := ⟨draw.data.mapIdx fun i x => x + noise * (((i*7919 + 13) % 2001).toFloat - 1000) / 1000⟩
  return MomentRelease.ofProgram p draw scale

/-- The KKT violation recomputed from the raw rows (weights 1), in Float. -/
def kkt (rows : List (List Rat)) (xs : List Nat) (y : Nat) (b : Array Float) (alpha ratio : Float)
    (intercept : Bool := true) : Float :=
  let n := rows.length.toFloat
  let col (j : Nat) := rows.map fun r => toF r[j]!
  let mean (c : List Float) := if intercept then c.foldl (· + ·) 0 / n else 0
  let X := xs.map fun j => (col j).map (· - mean (col j))
  let Y := (col y).map (· - mean (col y))
  let resid := (List.range rows.length).map fun i =>
    Y[i]! - (List.range xs.length).foldl (fun s j => s + (X[j]!)[i]! * b[j]!) 0
  (List.range xs.length).foldl (fun worst j =>
    let g := -((X[j]!).zip resid).foldl (fun s (a,r) => s + a*r) 0 / n + alpha*(1-ratio)*b[j]!
    let l1 := alpha*ratio
    max worst (if b[j]! > 0 then (g + l1).abs else if b[j]! < 0 then (g - l1).abs else max 0 (g.abs - l1))) 0

def wobble (i j : Nat) : Rat := (((i*7919 + j*104729 + 13) % 2001 : Nat) : Rat) / 1000 - 1

def corrRows : List (List Rat) := (List.range 24).map fun i =>
  let x1 := wobble i 0
  let x2 := x1/2 + wobble i 1 / 2
  let x3 := wobble i 2
  [x1,x2,x3,1 + 2*x1 - x2 + x3/10 + wobble i 3 / 5]

def corrFields : MomentFieldDomain := ⟨#[⟨1,1,false⟩,⟨1,1,false⟩,⟨1,1,false⟩,⟨1,4,false⟩]⟩

def partA : IO Unit := do
  IO.println "| check | ok | detail |"
  IO.println "|---|---|---|"
  -- orthogonal design: x1, x2 = ±1, y = 1 + 3 x1 + x2/2 + x1 x2; centered G = I, c = (3, 1/2)
  let rows : List (List Rat) := ([[-1,-1],[-1,1],[1,-1],[1,1]] : List (List Rat)).map fun r =>
    [r[0]!,r[1]!,1 + 3*r[0]! + r[1]!/2 + r[0]!*r[1]!]
  let fields : MomentFieldDomain := ⟨#[⟨1,1,false⟩,⟨1,1,false⟩,⟨1,5,false⟩]⟩
  let lasso : MomentEquation := {responses := [2], terms := [v 0,v 1], penalty := .lasso 1}
  let enet : MomentEquation := {lasso with penalty := .elasticNet 1 (1/2)}
  let some R := release? fields rows ⟨[("l",lasso),("e",enet)]⟩ | throw (IO.userError "release")
  let S := R.search
  let l := (lasso.fitLinear? (R.reads S)).bind (·.head?)
  let e := (enet.fitLinear? (R.reads S)).bind (·.head?)
  check "orthogonal, lasso α = 1: soft threshold (2, 0), intercept 1, active set 1"
    (l.any fun s => s.coefficients == #[#[2,0]] && s.intercept == #[1] && s.rank == 1) s!"{l.map (·.coefficients)}"
  check "orthogonal, elastic net α = 1, ρ = 1/2: (5/3, 0)"
    (e.any fun s => near (s.coefficients[0]!)[0]! (5/3) 1e-14 && (s.coefficients[0]!)[1]! == 0) s!"{e.map (·.coefficients)}"

def partB : IO Unit := do
  let xs := [0,1,2]
  let base : MomentEquation := {responses := [3], terms := xs.map v}
  let grid : List (Rat × Rat) := [(1/100,1),(1/10,1),(1/2,1),(1/100,1/2),(1/10,1/2),(1,1/2),(1/10,1/10)]
  let eqs := grid.map fun (a,r) => (s!"{toF a},{toF r}",{base with penalty := .elasticNet a r})
  let ols : MomentEquation := base
  let zero : MomentEquation := {base with penalty := .lasso 0}
  let ridgeEN : MomentEquation := {base with penalty := .elasticNet (1/4) 0}
  let ridgeOld : MomentEquation := {base with penalty := .ridge (6 : Rat)}
  let huge : MomentEquation := {base with penalty := .lasso 10}
  let M : MomentModel := ⟨eqs ++ [("ols",ols),("zero",zero),("ridgeEN",ridgeEN),("ridgeOld",ridgeOld),("huge",huge)]⟩
  let some R := release? corrFields corrRows M | throw (IO.userError "release")
  let S := R.search
  let mut worst : Float := 0
  let mut sparsity : List Nat := []
  for ((a,r),(_,e)) in grid.zip eqs do
    match (e.fitLinear? (R.reads S)).bind (·.head?) with
    | some s =>
      worst := max worst (kkt corrRows xs 3 (s.coefficients[0]!) (toF a) (toF r))
      sparsity := sparsity ++ [s.rank]
    | none => worst := Float.inf
  check s!"correlated design, {grid.length} (α, ρ) pairs: KKT recomputed from the raw rows ≤ 1e-10" (worst ≤ 1e-10) s!"max violation {worst}; active sets {sparsity}"
  let fit (e : MomentEquation) := (e.fitLinear? (R.reads S)).bind (·.head?)
  let close (a b : Option LinearFitState) (tol : Float) := match a, b with
    | some x, some y => near x.intercept[0]! y.intercept[0]! tol &&
      ((x.coefficients[0]!).zip (y.coefficients[0]!)).all fun (p,q) => near p q tol
    | _, _ => false
  check "α = 0: least squares" (close (fit zero) (fit ols) 1e-10) s!"{(fit zero).map (·.coefficients)} vs {(fit ols).map (·.coefficients)}"
  check "ρ = 0, α = 1/4: ridge with penalty α·m = 6 on the unnormalized Gram" (close (fit ridgeEN) (fit ridgeOld) 1e-10)
    s!"{(fit ridgeEN).map (·.coefficients)} vs {(fit ridgeOld).map (·.coefficients)}"
  let ybar := toF ((corrRows.map (·[3]!)).sum / 24)
  check "α = 10 ≥ α_max: all zero, intercept = mean y" ((fit huge).any fun s => s.coefficients == #[#[(0 : Float),0,0]] && near s.intercept[0]! ybar 1e-14 && s.rank == 0)
    s!"{(fit huge).map (·.intercept)}"

def partC : IO Unit := do
  -- weight, two responses, no intercept, an absorbed block
  let rows : List (List Rat) := corrRows.zipIdx.map fun (r,i) => r ++ [r[3]! * 2 - r[0]!, (1 : Rat) + ((i % 3 : Nat) : Rat)/2]
  let fields : MomentFieldDomain := ⟨#[⟨1,1,false⟩,⟨1,1,false⟩,⟨1,1,false⟩,⟨1,4,false⟩,⟨1,9,false⟩,⟨1,2,true⟩]⟩
  let two : MomentEquation := {responses := [3,4], terms := [v 0,v 1,v 2], penalty := .elasticNet (1/20) (1/2)}
  let origin : MomentEquation := {responses := [3], terms := [v 0,v 1,v 2], intercept := false, penalty := .lasso (1/20)}
  let weighted : MomentEquation := {responses := [3], terms := [v 0,v 1,v 2], weight := some 5, penalty := .lasso (1/20)}
  let some R := release? fields rows ⟨[("two",two),("origin",origin),("weighted",weighted)]⟩ | throw (IO.userError "release")
  let S := R.search
  let t := (two.fitLinear? (R.reads S)).bind (·.head?)
  let vt := t.map fun s => max (kkt rows [0,1,2] 3 (s.coefficients[0]!) (1/20) (1/2)) (kkt rows [0,1,2] 4 (s.coefficients[1]!) (1/20) (1/2))
  check "two responses: each satisfies its KKT conditions" (vt.any (· ≤ 1e-10)) s!"{vt}"
  let o := (origin.fitLinear? (R.reads S)).bind (·.head?)
  let vo := o.map fun s => kkt rows [0,1,2] 3 (s.coefficients[0]!) (1/20) 1 (intercept := false)
  check "no intercept: uncentered KKT conditions, intercept 0" (vo.any (· ≤ 1e-10) && o.any (·.intercept == #[0])) s!"{vo}"
  -- weighted: replicate rows by weight 2w (integer) and check unweighted KKT on the replicated rows
  let reps := rows.flatMap fun r => List.replicate ((2 : Rat)*r[5]!).num.toNat r
  let w := (weighted.fitLinear? (R.reads S)).bind (·.head?)
  let vw := w.map fun s => kkt reps [0,1,2] 3 (s.coefficients[0]!) (1/20) 1
  check "weight: KKT conditions of the replicated rows" (vw.any (· ≤ 1e-10)) s!"{vw}"
  -- noisy release: either certified by its own KKT conditions or no state
  let some Rn := release? fields rows ⟨[("two",two)]⟩ (1/100) 0.01 | throw (IO.userError "release")
  let n := (two.fitLinear? (Rn.reads Rn.search)).bind (·.head?)
  -- the conditions on the released centered Gram, recomputed from term reads
  let rdn (a b : MomentModelTerm) : Option Rat := two.read? (Rn.reads Rn.search) (a ++ b)
  let released : Option Float := do
    let s ← n
    let m ← rdn [] []
    let xs : List MomentModelTerm := [v 0,v 1,v 2]
    let sums ← xs.mapM (rdn [])
    let worst ← [(0,3),(1,4)].mapM fun (r,y) => do
      let ys ← rdn [] (v y)
      let G : List (List Rat) ← xs.mapM fun a => xs.mapM fun b => do
        let ab ← rdn a b
        let sa ← rdn [] a
        let sb ← rdn [] b
        return (ab - sa*sb/m)/m
      let c : List Rat ← (xs.zip sums).mapM fun (a,sa) => do
        let ay ← rdn a (v y)
        return (ay - sa*ys/m)/m
      let b := s.coefficients[r]!
      return (List.range 3).foldl (fun acc j =>
        let g := (List.range 3).foldl (fun t k => t + toF ((G[j]!)[k]!) * b[k]!) 0 - toF c[j]! + (1/40)*b[j]!
        max acc (if b[j]! > 0 then (g + 1/40).abs else if b[j]! < 0 then (g - 1/40).abs else max 0 (g.abs - 1/40))) 0
    return worst.foldl max 0
  check "noisy release (draws perturbed by up to 0.01): certified state satisfies the KKT conditions on the released Gram (or no state)"
    (n.isNone || released.any (· ≤ 1e-9)) s!"{n.map (·.coefficients)}, violation {released}"

#eval do
  partA
  partB
  partC

end MomentModelPenaltyExperiment
