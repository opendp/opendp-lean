import OpenDP

/-!
Stage 5 step 3: random and absorbed blocks, the lag-one residual covariance
and noise-aware variance components, against the old mixed and grouped
families.

* Part A: every T and D entry of `y ~ x + t + (1+t | id) + (1 | site)`, with
  and without the lag-one residual (`residual_covariance="lag_one"`),
  against `covariance_reference` of `check_mixed_covariance`
  (tests/python_api.py), ported here, by position, on the test's four data
  sets.
* Part B: the old fit (`MixedFitLayout.fit?`) and the new one
  (`MomentEquation.fitMixedWith?`) on the same statistics: the exact ones,
  and Python's perturbed release (the logical values were dumped from the
  Python plan; the 1e-8 literals of the test are computed from them).
* Part C: the compiled release: the fit by term reads (`fitMixed?`), the
  noise ratio at scale 1e-6 and 1e6, and the residual diagnostics against a
  direct computation.
* Part D: absorbed blocks, the within slopes of the old unit panel.

Run with `lake env lean experiments/MomentModelBlocks.lean`.
-/

open OpenDP OpenDP.Dynamic

namespace MomentModelBlocksExperiment

def toF (q : Rat) : Float := momentDecodeRat q

def fmt (q : Rat) : String :=
  let x := toF q
  if x == 0 then "0" else toString ((x*1e9).round/1e9)

def keyBytes (cols : List (List Int)) : ByteArray :=
  cols.foldl (fun acc col => col.foldl (fun acc (k : Int) =>
    let w : UInt64 := if k ≥ 0 then k.toNat.toUInt64 else (0 : UInt64) - (-k).toNat.toUInt64
    (List.range 8).foldl (fun acc b => acc.push ((w >>> (8*b).toUInt64) &&& 0xff).toUInt8) acc) acc)
    ByteArray.empty

def v (c : Nat) : MomentModelTerm := [⟨c,0⟩]

/-! ## Data: rows (site, slot, x, t, y) per person -/

abbrev Row := Nat × Nat × Int × Int × Int

def ragged : List (List Row) :=
  [[(0,0,2,-1,1),(1,1,1,0,2),(0,2,2,1,4)],
   [(0,0,0,-1,3),(1,3,1,2,1)],
   [(1,2,1,1,2),(0,3,0,2,-2),(1,1,3,0,1)]]

def duplicate : List (List Row) := [((0,1,2,-1,1) : Row) :: (ragged[0]!).drop 1] ++ ragged.drop 1

def sets : List (String × List (List Row)) :=
  [("ragged",ragged),("ragged[1:]",ragged.drop 1),("[[ragged[0][0]], *ragged[1:]]",[[(ragged[0]!)[0]!]] ++ ragged.drop 1),
   ("duplicate",duplicate)]

def flat (units : List (List Row)) : List (Nat × Row) :=
  units.zipIdx.flatMap fun (u,p) => u.map (p,·)

/-- Coordinates x 0, t 1, y 2; lanes person 0, site 1, slot 2. -/
def termRows (units : List (List Row)) : MomentTermRows :=
  (flat units).map fun (p,s,τ,x,t,y) => ([p,s,τ],fun c => if c = 0 then (x : Rat) else if c = 1 then (t : Rat) else if c = 2 then (y : Rat) else 0)

def fields : MomentFieldDomain := ⟨#[⟨1,3,false⟩,⟨1,4,false⟩,⟨1,4,false⟩]⟩
def schema : MomentInputSchema := ⟨[1,1,1],[.equality,.equality,.index],[]⟩
/-- max_units 3, max_rows_per_unit 3, slots 4. -/
def table : MomentTableDomain := ⟨schema,fields,9,[{lanes := [0], maxLength := some 3},{lanes := [2], keyRange := some [4]}]⟩

def batch (units : List (List Row)) : Option MomentBatch :=
  let rows := flat units
  MomentBatch.decode? schema rows.length ⟨(rows.flatMap fun (_,_,_,x,t,y) => [toF x,toF t,toF y]).toArray⟩
    (keyBytes [rows.map (fun r => (r.1 : Int)),rows.map (fun r => (r.2.1 : Int)),rows.map (fun r => (r.2.2.1 : Int))])

def equation (lag : Bool) : MomentEquation :=
  { responses := [2], terms := [v 0,v 1], responseGram := true
    blocks := [{keys := [0], terms := [[],v 1]},{keys := [1]}]
    residualLag := if lag then some ([0],2) else none }

/-! ## `covariance_reference`, ported -/

/-- T (6 × 4 × 4, endpoints 1, x, t, y) and D (6 × 6) over the components
    person 1·1, person (1·t + t·1), person t·t, site 1·1, residual, lag one. -/
def reference (units : List (List Row)) : Array (Array (Array Rat)) × Array (Array Rat) := Id.run do
  let rows := (flat units).map fun (p,s,τ,x,t,y) => (p,s,τ,#[(1 : Rat),x,t,y])
  let count (f : Nat × Nat × Nat × Array Rat → Bool) : Rat := (rows.filter f).length
  let mut T : Array (Array (Array Rat)) := Array.replicate 6 (Array.replicate 4 (Array.replicate 4 0))
  let mut D : Array (Array Rat) := Array.replicate 6 (Array.replicate 6 0)
  for (i,(p,s,τ,wi)) in rows.zipIdx.map (fun (r,i) => (i,r)) do
    for (j,(p',s',τ',wj)) in rows.zipIdx.map (fun (r,i) => (i,r)) do
      let P : Rat := if p == p' then 1 else 0
      let S : Rat := if s == s' then 1 else 0
      let adj := τ + 1 == τ' || τ' + 1 == τ
      let L : Rat := if p == p' && adj && count (fun r => r.1 == p && r.2.2.1 == τ) == 1 &&
        count (fun r => r.1 == p' && r.2.2.1 == τ') == 1 then 1 else 0
      let k : Array Rat := #[P,P*(wi[2]!+wj[2]!),P*wi[2]!*wj[2]!,S,if i == j then 1 else 0,L]
      let np := count (fun r => r.1 == p)
      let ns := count (fun r => r.2.1 == s)
      let div : Array Rat := #[np,np,np,ns,1,1]
      let q := (k.zip div).map fun (a,b) => a/b
      for a in [:6] do
        for l in [:4] do
          for r in [:4] do
            T := T.modify a (·.modify l (·.modify r (· + wi[l]!*q[a]!*wj[r]!)))
        for b in [:6] do
          D := D.modify a (·.modify b (· + q[a]!*k[b]!))
  return (T,D)

/-- The new terms' exact values on the rows (the term semantics). -/
def newExact (e : MomentEquation) (units : List (List Row)) :
    Array (Array (Array Rat)) × Array (Array Rat) :=
  let d := MomentTermData.ofRows (termRows units)
  let cs := e.components.toArray
  let E := e.endpoints.toArray
  (cs.map fun c => E.map fun l => E.map fun r => (e.tRequest c l r).value d,
   cs.map fun a => cs.map fun b => (e.dRequest a b).value d)

def partA : IO Unit := do
  IO.println "Part A: T and D by position against covariance_reference."
  IO.println "| data | lag | T entries equal | D entries equal | differing D positions |"
  IO.println "|---|---|---|---|---|"
  for (name,units) in sets do
    let (rt,rd) := reference units
    for lag in [true,false] do
      let q := if lag then 6 else 5
      let (nt,nd) := newExact (equation lag) units
      let tEq := (List.range q).all fun a => (List.range 4).all fun l => (List.range 4).all fun r =>
        l > r || ((nt[a]!)[l]!)[r]! == ((rt[a]!)[l]!)[r]!
      let diff := (List.range q).flatMap fun a => (List.range q).filterMap fun b =>
        let x := (nd[a]!)[b]!
        let y := (rd[a]!)[b]!
        if x == y then none else some s!"D[{a}][{b}] new {fmt x} old {fmt y}"
      let tCount := q*10
      IO.println s!"| {name} | {lag} | {tEq} ({tCount}) | {diff.isEmpty} ({q*q}) | {diff} |"
  let (_,rd) := reference ragged
  IO.println s!"  Python literals on ragged: D[0][3] = 13/3: {(rd[0]!)[3]! == 13/3}, D[3][0] = 3: {(rd[3]!)[0]! == 3}; new: {((newExact (equation true) ragged).2[0]!)[3]! == 13/3}, {((newExact (equation true) ragged).2[3]!)[0]! == 3}"

/-! ## Part B: old and new fits on the same statistics -/

/-! ### Frozen oracle: values computed by the old modules on 2026-12-23 before stage 7 deleted them

The old fit `MixedFitLayout.fit?` of the layout `y ~ x + t + (1 + t | id) + (1 | site)`
(lag-one residual when `lag`) on the old data order (per component the upper triangle of
T, then D): on `covariance_reference` of each data set, and on Python's perturbed release
(`pyTimed`, `pyPlain` below). Only the fields that `resultEq` compares are kept: status,
fixed state, and the covariance's rank, parameters and boundary flag. Floats are bit-exact. -/

structure OldMixedFit where
  status : Nat
  fixed : LinearFitState
  covariance : Option (Nat × Option (Array Float) × Bool)

def frozenOldFits : List ((String × Bool) × Option OldMixedFit) := [
  (("ragged", true), (some ⟨3, ⟨2,#[Float.ofBits 0x3ff752edf8c9ea5e],#[#[Float.ofBits 0x3fd039b0ad120736,Float.ofBits 0xbfe193d4bb7e327a]]⟩, (some (6, (some #[Float.ofBits 0x3fba863a6ad505c1,Float.ofBits 0x3fbc7be6c37c7264,Float.ofBits 0x3fbe96a39b7e0e8b,Float.ofBits 0x0,Float.ofBits 0x3ffb9108db72614c,Float.ofBits 0xbfeb9108db72614c]), true))⟩)),
  (("ragged", false), (some ⟨3, ⟨2,#[Float.ofBits 0x3ff752edf8c9ea5e],#[#[Float.ofBits 0x3fd039b0ad120736,Float.ofBits 0xbfe193d4bb7e327a]]⟩, (some (5, (some #[Float.ofBits 0x3fa38c26d8b04980,Float.ofBits 0x3fb1482b19959d94,Float.ofBits 0x3fbe8ecf83ec71d6,Float.ofBits 0x0,Float.ofBits 0x3ffb061333a54874]), true))⟩)),
  (("ragged[1:]", true), (some ⟨3, ⟨2,#[Float.ofBits 0x3ffd442e4fc24052],#[#[Float.ofBits 0xbf749539e3b2d024,Float.ofBits 0xbff07b7f5b5630e2]]⟩, (some (6, (some #[Float.ofBits 0x3f71d043a8445dd7,Float.ofBits 0x3f68b783a3354d30,Float.ofBits 0x3f6125d0b8e5c655,Float.ofBits 0x0,Float.ofBits 0x3ff909949edc9bdc,Float.ofBits 0xbfe909949edc9bdc]), true))⟩)),
  (("ragged[1:]", false), (some ⟨3, ⟨2,#[Float.ofBits 0x3ffd442e4fc24052],#[#[Float.ofBits 0xbf749539e3b2d024,Float.ofBits 0xbff07b7f5b5630e2]]⟩, (some (5, (some #[Float.ofBits 0x3fb7ac2071970afd,Float.ofBits 0x3f9c47384f13f63d,Float.ofBits 0x3f80e3dcb7daaaf9,Float.ofBits 0x0,Float.ofBits 0x3ff0ab2cbe7d3992]), true))⟩)),
  (("[[ragged[0][0]], *ragged[1:]]", true), (some ⟨3, ⟨2,#[Float.ofBits 0x3ff8ba2e8ba2e8bb],#[#[Float.ofBits 0xbfc1745d1745d177,Float.ofBits 0xbfe8ba2e8ba2e8bc]]⟩, (some (6, (some #[Float.ofBits 0x3f8b6dc12438d8ac,Float.ofBits 0x3f7de6df79ebd079,Float.ofBits 0x3f704c89d33e356c,Float.ofBits 0x0,Float.ofBits 0x3ff63a3437dda8c0,Float.ofBits 0xbfe63a3437dda8c0]), true))⟩)),
  (("[[ragged[0][0]], *ragged[1:]]", false), (some ⟨3, ⟨2,#[Float.ofBits 0x3ff8ba2e8ba2e8bb],#[#[Float.ofBits 0xbfc1745d1745d177,Float.ofBits 0xbfe8ba2e8ba2e8bc]]⟩, (some (5, (some #[Float.ofBits 0x3fb3fb5879e77dc9,Float.ofBits 0xbf723ee36df5f301,Float.ofBits 0x3f30a90c7b0d5776,Float.ofBits 0x3fd325ae273482c1,Float.ofBits 0x3fea1012ad8ddf10]), true))⟩)),
  (("duplicate", true), (some ⟨3, ⟨2,#[Float.ofBits 0x3ff752edf8c9ea5e],#[#[Float.ofBits 0x3fd039b0ad120736,Float.ofBits 0xbfe193d4bb7e327a]]⟩, (some (6, (some #[Float.ofBits 0x3fa94508cf12c281,Float.ofBits 0x3fb39be53b5101dc,Float.ofBits 0x3fbe6ec2cac9addc,Float.ofBits 0x0,Float.ofBits 0x3ffe0e0dbe188df7,Float.ofBits 0xbfee0e0dbe188df7]), true))⟩)),
  (("duplicate", false), (some ⟨3, ⟨2,#[Float.ofBits 0x3ff752edf8c9ea5e],#[#[Float.ofBits 0x3fd039b0ad120736,Float.ofBits 0xbfe193d4bb7e327a]]⟩, (some (5, (some #[Float.ofBits 0x3fa38c26d8b04980,Float.ofBits 0x3fb1482b19959d94,Float.ofBits 0x3fbe8ecf83ec71d6,Float.ofBits 0x0,Float.ofBits 0x3ffb061333a54874]), true))⟩)),
  (("timed", true), (some ⟨3, ⟨2,#[Float.ofBits 0x3ff7544ff80d85f9],#[#[Float.ofBits 0x3fd0370ff1bf829b,Float.ofBits 0xbfe194a0fbbd576d]]⟩, (some (6, (some #[Float.ofBits 0x3fba7a53609ff738,Float.ofBits 0x3fbc7c33beac5744,Float.ofBits 0x3fbea5095254767e,Float.ofBits 0x0,Float.ofBits 0x3ffb8ab953f445fe,Float.ofBits 0xbfeb8ab953f445fe]), true))⟩)),
  (("plain", false), (some ⟨3, ⟨2,#[Float.ofBits 0x3ff7544ff80d85f9],#[#[Float.ofBits 0x3fd0370ff1bf829b,Float.ofBits 0xbfe194a0fbbd576d]]⟩, (some (5, (some #[Float.ofBits 0x3fa3620762f11531,Float.ofBits 0x3fb13b557b1d2f95,Float.ofBits 0x3fbea3831df05e9d,Float.ofBits 0x0,Float.ofBits 0x3ffafff44f2b22e1]), true))⟩))
]

def frozenOldFit (name : String) (lag : Bool) : Option OldMixedFit :=
  ((frozenOldFits.find? (·.1 == (name,lag))).map (·.2)).join

/-- The inverse: T and D from the old data order. -/
def ofData (q : Nat) (z : Array Rat) : Array (Array (Array Rat)) × Array (Array Rat) :=
  let tri := mixedTriangle 4
  let T := (Array.range q).map fun a => (Array.range 4).map fun i => (Array.range 4).map fun j =>
    z[a*10 + ((tri.findIdx? (· == (min i j,max i j))).getD 0)]!
  let D := (Array.range q).map fun a => (Array.range q).map fun b => z[q*10 + a*q + b]!
  (T,D)

/-- The fixed effects read from the residual component's T (the pooled Gram),
    as the old fit does. -/
def newFit (lag : Bool) (T : Array (Array (Array Rat))) (D : Array (Array Rat)) : Option MixedFitResult :=
  let e := equation lag
  let E := e.endpoints
  let res := e.components.length - (if lag then 2 else 1)
  e.fitMixedWith? (fun a b => do let i ← E.idxOf? a; let j ← E.idxOf? b; ((← T[res]?)[min i j]?).bind (·[max i j]?))
    (fun a i j => do some (((← T[a]?)[i]?).bind (·[j]?)).get!)
    (fun a b => do (← D[a]?)[b]?) none

def resultEq (a b : MixedFitResult) : Bool :=
  a.status == b.status && a.fixed.coefficients == b.fixed.coefficients && a.fixed.intercept == b.fixed.intercept &&
    a.fixed.rank == b.fixed.rank &&
    (a.covariance.map fun c => (c.rank,c.parameters,c.boundary)) == (b.covariance.map fun c => (c.rank,c.parameters,c.boundary))

/-- `resultEq` against a frozen old fit. -/
def oldEq (a : OldMixedFit) (b : MixedFitResult) : Bool :=
  a.status == b.status && a.fixed.coefficients == b.fixed.coefficients && a.fixed.intercept == b.fixed.intercept &&
    a.fixed.rank == b.fixed.rank &&
    a.covariance == (b.covariance.map fun c => (c.rank,c.parameters,c.boundary))

def fmtResult (r : MixedFitResult) : String :=
  s!"status {r.status}, a {r.fixed.intercept.toList}, b {r.fixed.coefficients.toList.map Array.toList}, θ {(r.covariance.bind (·.parameters)).map Array.toList}"

/-- Python's perturbed logical statistics, timed (exact values of the float views). -/
def pyTimed : List Rat := [(65565/8192 : Rat), (40975/4096 : Rat), (16401/4096 : Rat), (98341/8192 : Rat), (7975811534902613/562949953421312 : Rat), (36875/8192 : Rat), (30723/2048 : Rat), (28685/8192 : Rat), (24593/8192 : Rat), (6943874059250347/281474976710656 : Rat), (16401/2048 : Rat), (61483/8192 : Rat), (7939/512 : Rat), (24629/8192 : Rat), (5259697123404459/1125899906842624 : Rat), (118825/8192 : Rat), (6948821861575339/1125899906842624 : Rat), (61455/4096 : Rat), (7790429293161131/562949953421312 : Rat), (4881923253294421/562949953421312 : Rat), (28685/8192 : Rat), (8199/4096 : Rat), (61455/8192 : Rat), (-1279/512 : Rat), (5259147367590571/2251799813685248 : Rat), (7508610719066795/1125899906842624 : Rat), (-7495004262673067/4503599627370496 : Rat), (6240083538258603/281474976710656 : Rat), (-8625851971840683/2251799813685248 : Rat), (5445010645669205/1125899906842624 : Rat), (65565/8192 : Rat), (40975/4096 : Rat), (16401/4096 : Rat), (98341/8192 : Rat), (106497/8192 : Rat), (22529/4096 : Rat), (122883/8192 : Rat), (5121/2048 : Rat), (49157/8192 : Rat), (73731/4096 : Rat), (65565/8192 : Rat), (40975/4096 : Rat), (16401/4096 : Rat), (98341/8192 : Rat), (163871/8192 : Rat), (769/256 : Rat), (147489/8192 : Rat), (98339/8192 : Rat), (9/2048 : Rat), (163859/4096 : Rat), (65583/8192 : Rat), (22541/2048 : Rat), (32821/8192 : Rat), (49179/4096 : Rat), (57403/4096 : Rat), (41015/8192 : Rat), (18439/1024 : Rat), (4111/1024 : Rat), (24633/8192 : Rat), (65597/4096 : Rat), (65565/8192 : Rat), (16401/2048 : Rat), (28685/8192 : Rat), (4882335570154837/1125899906842624 : Rat), (24603/8192 : Rat), (6017993642693973/2251799813685248 : Rat), (16401/2048 : Rat), (7939/256 : Rat), (61455/4096 : Rat), (8268968822658389/2251799813685248 : Rat), (12311/4096 : Rat), (6020742421763413/2251799813685248 : Rat), (28685/8192 : Rat), (61455/4096 : Rat), (6240083538258603/281474976710656 : Rat), (4694823024634539/1125899906842624 : Rat), (5445697840436565/1125899906842624 : Rat), (6031737538041173/4503599627370496 : Rat), (24583/8192 : Rat), (20519/8192 : Rat), (2561/1024 : Rat), (65565/8192 : Rat), (16393/8192 : Rat), (4147/8192 : Rat), (65565/8192 : Rat), (16401/2048 : Rat), (98339/8192 : Rat), (65565/8192 : Rat), (65565/8192 : Rat), (0 : Rat), (65583/8192 : Rat), (32821/4096 : Rat), (4111/1024 : Rat), (8217/4096 : Rat), (0 : Rat), (65583/8192 : Rat)]
/-- Python's perturbed logical statistics, plain (exact values of the float views). -/
def pyPlain : List Rat := [(65565/8192 : Rat), (40975/4096 : Rat), (16401/4096 : Rat), (98341/8192 : Rat), (7975811534902613/562949953421312 : Rat), (36875/8192 : Rat), (30723/2048 : Rat), (28685/8192 : Rat), (24593/8192 : Rat), (6943874059250347/281474976710656 : Rat), (16401/2048 : Rat), (61483/8192 : Rat), (7939/512 : Rat), (24629/8192 : Rat), (5259697123404459/1125899906842624 : Rat), (118825/8192 : Rat), (6948821861575339/1125899906842624 : Rat), (61455/4096 : Rat), (7790429293161131/562949953421312 : Rat), (4881923253294421/562949953421312 : Rat), (28685/8192 : Rat), (8199/4096 : Rat), (61455/8192 : Rat), (-1279/512 : Rat), (5259147367590571/2251799813685248 : Rat), (7508610719066795/1125899906842624 : Rat), (-7495004262673067/4503599627370496 : Rat), (6240083538258603/281474976710656 : Rat), (-8625851971840683/2251799813685248 : Rat), (5445010645669205/1125899906842624 : Rat), (65565/8192 : Rat), (40975/4096 : Rat), (16401/4096 : Rat), (98341/8192 : Rat), (106497/8192 : Rat), (22529/4096 : Rat), (122883/8192 : Rat), (5121/2048 : Rat), (49157/8192 : Rat), (73731/4096 : Rat), (65565/8192 : Rat), (40975/4096 : Rat), (16401/4096 : Rat), (98341/8192 : Rat), (163871/8192 : Rat), (769/256 : Rat), (147489/8192 : Rat), (98339/8192 : Rat), (9/2048 : Rat), (163859/4096 : Rat), (65565/8192 : Rat), (16401/2048 : Rat), (28685/8192 : Rat), (4882335570154837/1125899906842624 : Rat), (24603/8192 : Rat), (16401/2048 : Rat), (7939/256 : Rat), (61455/4096 : Rat), (8268968822658389/2251799813685248 : Rat), (12311/4096 : Rat), (28685/8192 : Rat), (61455/4096 : Rat), (6240083538258603/281474976710656 : Rat), (4694823024634539/1125899906842624 : Rat), (5445697840436565/1125899906842624 : Rat), (24583/8192 : Rat), (20519/8192 : Rat), (2561/1024 : Rat), (65565/8192 : Rat), (16393/8192 : Rat), (65565/8192 : Rat), (16401/2048 : Rat), (98339/8192 : Rat), (65565/8192 : Rat), (65565/8192 : Rat)]

def near (a b : Float) (tol : Float) : Bool := (a - b).abs ≤ tol

def partB : IO Unit := do
  IO.println ""
  IO.println "Part B: old MixedFitLayout.fit? and new fitMixedWith? on the same statistics."
  IO.println "| data | lag | identical | new |"
  IO.println "|---|---|---|---|"
  for (name,units) in sets do
    for lag in [true,false] do
      let (T,D) := newExact (equation lag) units
      let old := frozenOldFit name lag
      let new := newFit lag T D
      let same := match old, new with | some a, some b => oldEq a b | _, _ => false
      IO.println s!"| {name} (exact) | {lag} | {same} | {(new.map fmtResult).getD "none"} |"
  for (lag,z,label) in [(true,pyTimed.toArray,"timed"),(false,pyPlain.toArray,"plain")] do
    let q := if lag then 6 else 5
    let (T,D) := ofData q z
    let old := frozenOldFit label lag
    let new := newFit lag T D
    let same := match old, new with | some a, some b => oldEq a b | _, _ => false
    IO.println s!"| Python perturbed release, {label} | {lag} | {same} | {(new.map fmtResult).getD "none"} |"
  -- the Python state of the perturbed release (dumped with the same script)
  let some r := newFit true (ofData 6 pyTimed.toArray).1 (ofData 6 pyTimed.toArray).2 | throw (IO.userError "timed fit")
  let θ := (r.covariance.bind (·.parameters)).getD #[]
  let expected : Array Float := #[0.1034290419483711,0.111270174075199,0.119705755806047,0,1.72136814875228,-0.860684074376138]
  let ok := θ.size == 6 && (θ.zip expected).all (fun (a,b) => near a b 1e-8)
  let pred := r.fixed.intercept[0]! + (r.fixed.coefficients[0]!)[0]! + (r.fixed.coefficients[0]!)[1]!
  IO.println s!"  Python literals (timed): components {θ.toList} within 1e-8: {ok}; prediction at x = t = 1: {pred} vs 1.1620516427607817: {near pred 1.1620516427607817 1e-8}; rank 6: {r.covariance.any (·.rank == 6)}"

/-! ## Part C: the compiled release -/

def release? (lag : Bool) (units : List (List Row)) (scale : Rat) : Option (MomentEquation × MomentRelease) := do
  let e := equation lag
  let M : MomentModel := ⟨[("e",e)]⟩
  let p ← compileMomentTable? table (MomentBatchRowMap.identity table.schema table.row) (MomentIndicators.empty _) M.requests.toArray
  let b ← batch units
  return (e,MomentRelease.ofProgram p (p.transformation.eval b) scale)

def partC : IO Unit := do
  IO.println ""
  IO.println "Part C: fitted from the compiled release by term reads."
  IO.println "| data | lag | statistics | fit near exact | status | noise ratio, scale 1e-6 | scale 1e6: status |"
  IO.println "|---|---|---|---|---|---|---|"
  for (name,units) in sets do
    for lag in [true,false] do
      let some (e,R) := release? lag units (1/1000000) | IO.println s!"| {name} | {lag} | refused | | | | |"
      let some (_,Rbig) := release? lag units 1000000 | throw (IO.userError "release")
      let S := R.search
      let (T,D) := newExact e units
      let exact := newFit lag T D
      let fit := e.fitMixed? (R.reads S)
      let big := e.fitMixed? (Rbig.reads Rbig.search)
      let close := match exact, fit with
        | some a, some b => a.status == b.status &&
          ((a.fixed.coefficients[0]!).zip (b.fixed.coefficients[0]!)).all (fun (x,y) => near x y 1e-9) &&
          (((a.covariance.bind (·.parameters)).getD #[]).zip ((b.covariance.bind (·.parameters)).getD #[])).all (fun (x,y) => near x y 1e-9)
        | _, _ => false
      let ratio := (fit.bind (·.covariance)).bind (·.noiseRatio)
      IO.println s!"| {name} | {lag} | {R.columns.size} columns | {close} | {(fit.map (·.status))} | {ratio} | {(big.map (·.status))} |"
  -- residual diagnostics of the clean fit against a direct computation
  let some (e,R) := release? true ragged 0 | throw (IO.userError "release")
  let some fit := e.fitMixed? (R.reads R.search) | throw (IO.userError "fit")
  let rows := flat ragged
  let b0 := fit.fixed.intercept[0]!
  let b := fit.fixed.coefficients[0]!
  let res := rows.map fun (_,_,_,x,t,y) => toF y - (b0 + b[0]! * toF x + b[1]! * toF t)
  let rss := (res.map fun r => r*r).foldl (· + ·) 0
  let ys := rows.map fun (_,_,_,_,_,y) => toF y
  let mean := ys.foldl (· + ·) 0 / ys.length.toFloat
  let tss := (ys.map fun y => (y-mean)*(y-mean)).foldl (· + ·) 0
  let rc := (fit.diagnostics.residual.bind fun m => (m[0]?).bind (·[0]?)).map toF
  let r2 := (fit.diagnostics.rSquared.bind (·[0]?)).bind id |>.map toF
  IO.println s!"  clean fit (ragged, lag): residual cross product {rc} vs {rss}: {rc.any (near · rss 1e-12)}; R² {r2} vs {1 - rss/tss}: {r2.any (near · (1 - rss/tss) 1e-12)}; condition reported: {fit.diagnostics.condition.isSome}"

/-! ## Part D: absorbed blocks -/

def pfFields : MomentFieldDomain := ⟨#[⟨1,4,false⟩,⟨1,16,false⟩]⟩
abbrev PfPerson := List (List Nat × Rat × Rat)
def pfData : List PfPerson := [[([0],0,0),([1],1,1)],[([1],2,4),([0],4,16)]]
def pfInterleaved : List PfPerson := [[([0],0,0),([1],2,4)],[([1],1,1),([0],4,16)]]
def pfSchema : MomentInputSchema := ⟨[1,1],[.equality,.equality],[]⟩
def pfTable : MomentTableDomain := ⟨pfSchema,pfFields,6,[{lanes := [0], maxLength := some 2}]⟩

def pfBatch (persons : List PfPerson) : Option MomentBatch :=
  let rows := persons.zipIdx.flatMap fun (p,i) => p.map fun (ks,x,y) => (i :: ks,x,y)
  MomentBatch.decode? pfSchema rows.length ⟨(rows.flatMap fun (_,x,y) => [toF x,toF y]).toArray⟩
    (keyBytes ((List.range 2).map fun j => rows.map fun (ks,_,_) => ((ks[j]?.getD 0 : Nat) : Int)))

def partD : IO Unit := do
  IO.println ""
  IO.println "Part D: absorbed blocks (y ~ x + absorb(person)) against the old unit panel's within slope."
  IO.println "| data | slope | old within | equal |"
  IO.println "|---|---|---|---|"
  let e : MomentEquation := {responses := [1], terms := [v 0], blocks := [{keys := [0], kind := .absorbed}]}
  let eb : MomentEquation := {responses := [1], terms := [v 0], blocks := [{keys := [0], kind := .between}]}
  for (name,data,old,oldB) in [("pfData",pfData,(5 : Rat),(19/5 : Rat)),("pfInterleaved",pfInterleaved,53/13,13/3)] do
    let M : MomentModel := ⟨[("e",e),("b",eb)]⟩
    let some p := compileMomentTable? pfTable (MomentBatchRowMap.identity pfTable.schema pfTable.row) (MomentIndicators.empty _) M.requests.toArray
      | throw (IO.userError "compile")
    let some b := pfBatch data | throw (IO.userError "batch")
    let R := MomentRelease.ofProgram p (p.transformation.eval b) 1
    let slope := ((e.fitLinear? (R.reads R.search)).bind (·.head?)).map fun s => (s.coefficients[0]!)[0]!
    IO.println s!"| {name} | {slope} | {toF old} | {slope.any (near · (toF old) 1e-12)} |"
    let sb := ((eb.fitLinear? (R.reads R.search)).bind (·.head?)).map fun s => (s.coefficients[0]!)[0]!
    IO.println s!"| {name}, between(person) | {sb} | old between {toF oldB} | {sb.any (near · (toF oldB) 1e-12)} |"
  -- two absorbed blocks: person and the second key, on a balanced design
  let e2 : MomentEquation := {e with blocks := [{keys := [0], kind := .absorbed},{keys := [1], kind := .absorbed}]}
  let M : MomentModel := ⟨[("e",e2)]⟩
  let some p := compileMomentTable? pfTable (MomentBatchRowMap.identity pfTable.schema pfTable.row) (MomentIndicators.empty _) M.requests.toArray
    | throw (IO.userError "compile")
  let some b := pfBatch pfData | throw (IO.userError "batch")
  let R := MomentRelease.ofProgram p (p.transformation.eval b) 1
  -- two-way within on the balanced 2 × 2 design: x - x̄_p - x̄_k + x̄
  let xs : List (Nat × Nat × Rat × Rat) := [(0,0,0,0),(0,1,1,1),(1,1,2,4),(1,0,4,16)]
  let mean (f : Nat × Nat × Rat × Rat → Bool) (g : Nat × Nat × Rat × Rat → Rat) : Rat :=
    ((xs.filter f).map g).sum / (xs.filter f).length
  let dm (g : Nat × Nat × Rat × Rat → Rat) (r : Nat × Nat × Rat × Rat) : Rat :=
    g r - mean (·.1 == r.1) g - mean (·.2.1 == r.2.1) g + mean (fun _ => true) g
  let sxy := (xs.map fun r => dm (·.2.2.1) r * dm (·.2.2.2) r).sum
  let sxx := (xs.map fun r => dm (·.2.2.1) r * dm (·.2.2.1) r).sum
  let slope := ((e2.fitLinear? (R.reads R.search)).bind (·.head?)).map fun s => (s.coefficients[0]!)[0]!
  IO.println s!"| pfData, absorb(person) + absorb(key), balanced | {slope} | two-way within {toF (sxy/sxx)} | {slope.any (near · (toF (sxy/sxx)) 1e-12)} |"


/-! ## Part E: `check_grouped_formula_fits`, y ~ x + (1 | person) -/

def gFields : MomentFieldDomain := ⟨#[⟨1,1,false⟩,⟨1,2,false⟩]⟩
def gSchema : MomentInputSchema := ⟨[1,1],[.equality],[]⟩
/-- max_units 12, max_rows_per_unit 4. -/
def gTable : MomentTableDomain := ⟨gSchema,gFields,48,[{lanes := [0], maxLength := some 4}]⟩

/-- The test's `rows`: four units with person keys `groups`, each with rows
    x ∈ xs and y = 1/4 + x/2 + u + v·x, v alternating ±1/4. Persons are
    numbered by first appearance. -/
def gRows (shifts : List Rat) (xs : List Rat := [-1,1]) (groups : List Nat := [0,1,2,2]) : List (Nat × Rat × Rat) :=
  (groups.zip (shifts.zip [1/4,-1/4,1/4,-1/4])).flatMap fun (p,u,w) => xs.map fun x => (p,x,1/4 + x/2 + u + w*x)

def gBatch (rows : List (Nat × Rat × Rat)) : Option MomentBatch :=
  MomentBatch.decode? gSchema rows.length ⟨(rows.flatMap fun (_,x,y) => [toF x,toF y]).toArray⟩
    (keyBytes [rows.map fun r => (r.1 : Int)])

def partE : IO Unit := do
  IO.println ""
  IO.println "Part E: check_grouped_formula_fits, y ~ x + (1 | person), the test's literal values."
  let e : MomentEquation := {responses := [1], terms := [v 0], responseGram := true, blocks := [{keys := [0]}]}
  let M : MomentModel := ⟨[("e",e)]⟩
  let some p := compileMomentTable? gTable (MomentBatchRowMap.identity gTable.schema gTable.row) (MomentIndicators.empty _) M.requests.toArray
    | throw (IO.userError "compile")
  let fit (rows : List (Nat × Rat × Rat)) (scale : Rat) : Option MixedFitResult := do
    let b ← gBatch rows
    let R := MomentRelease.ofProgram p (p.transformation.eval b) scale
    e.fitMixed? (R.reads R.search)
  let records := gRows [-1/2,-1/2,1/2,1/2]
  let some r := fit records 0 | throw (IO.userError "fit")
  let θ := (r.covariance.bind (·.parameters)).getD #[]
  let some high := fit records 64 | throw (IO.userError "high")
  IO.println s!"  state: a {r.fixed.intercept.toList}, b {r.fixed.coefficients.toList.map Array.toList} = (0.25, 0.5): {r.fixed.intercept == #[0.25] && r.fixed.coefficients == #[#[0.5]]}"
  IO.println s!"  status interior (4): {r.status == 4}; person 17/80, residual 1/10 exactly: {θ == #[toF (17/80),toF (1/10)]} ({θ.toList})"
  IO.println s!"  scale 64: noise dominated (5): {high.status == 5}, same coefficients: {high.fixed.coefficients == r.fixed.coefficients}"
  let deficient := gRows [-1/2,-1/2,1/2,1/2] [0,0]
  let alone (rows : List (Nat × Rat × Rat)) := rows.zipIdx.map fun ((_,x,y),i) => (i,x,y)
  for (label,rows,status) in [("no shifts","boundary",gRows [0,0,0,0],3),("every row its own person","unavailable_counts",alone records,6),
      ("x = (0, 0)","fixed_rank",deficient,0),("x = (0, 0), every row its own person","fixed_rank",alone deficient,0)].map
      (fun (a,b,c,d) => (s!"{a} ({b})",c,d)) do
    let f := fit rows 0
    IO.println s!"  {label}: status {f.map (·.status)} = {status}: {f.any (·.status == status)}, finite intercept: {f.any fun r => r.fixed.intercept.all (·.isFinite)}"

/-! ## Part F: `check_lagged_covariance`, y ~ lag(x,1) + (1 | site) -/

def site0 : Nat := 2^54
def pyMod (a : Int) (m : Nat) : Nat := (a % m).toNat

/-- Rows (slot, site, x, y) per person, in the Python test's order
    (as in experiments/MomentTemporal.lean, K2). -/
def lagGroups : List (List (Nat × Nat × Int × Int)) := Id.run do
  let mut groups : List (List (Nat × Nat × Int × Int)) := []
  for person in List.range 12 do
    let xs : List Int := (List.range 6).map fun t => (pyMod (person*3 + t*t) 11 : Int) - 5
    let rows := (List.range 6).map fun t =>
      let site := (person + t*(1 + person % 3) + t/2) % 3
      let prev := xs[(t+5) % 6]!
      let y : Int := 1 + 2*prev + ((site : Int)-1)*6 + ((person+2*t) % 5 : Nat) - 2
      (t,site0+site,xs[t]!,y)
    groups := groups ++ [rows.reverse]
  let g0 := groups[0]!
  groups := groups.set 0 (g0.filter (·.1 != 2) ++ [g0.getLast!])
  return groups ++ [[(0,site0,0,0),(2,site0,5,20)]]

/-- Lanes person 0, site 1, slot 2; coordinates x 0, y 1. -/
def lagRows : MomentTermRows :=
  lagGroups.zipIdx.flatMap fun (g,p) => g.map fun (t,s,x,y) =>
    ([p,s,t],fun c => if c = 0 then (x : Rat) else if c = 1 then (y : Rat) else 0)

/-- The Python test's alignment: a row with a unique slot and exactly one row
    one slot earlier gives (person, site, earlier x, its y). -/
def alignedRows : MomentTermRows :=
  lagGroups.zipIdx.flatMap fun (g,p) => g.filterMap fun (t,s,_,y) =>
    let prior := g.filter (fun r => r.1 + 1 == t)
    if prior.length == 1 && (g.filter (·.1 == t)).length == 1 then
      some ([p,s,0],fun c => if c = 0 then (prior[0]!.2.2.1 : Rat) else if c = 1 then (y : Rat) else 0) else none

def exactFit (e : MomentEquation) (rows : MomentTermRows) : Option MixedFitResult :=
  let d := MomentTermData.ofRows rows
  let cs := e.components.toArray
  let E := e.endpoints.toArray
  e.fitMixedWith? (fun a b => some (MomentStatRequest.value [e.pooled (a ++ b)] d))
    (fun a i j => do some ((e.tRequest (← cs[a]?) (← E[i]?) (← E[j]?)).value d))
    (fun a b => do some ((e.dRequest (← cs[a]?) (← cs[b]?)).value d)) none

def partF : IO Unit := do
  IO.println ""
  IO.println "Part F: check_lagged_covariance: y ~ lag(x,1) + (1 | site) on complete windows equals y ~ x + (1 | site) on the aligned rows."
  let windowed : MomentEquation := {responses := [1], terms := [[⟨0,1⟩]], responseGram := true, series := some ([0],2), blocks := [{keys := [1]}]}
  let aligned : MomentEquation := {responses := [1], terms := [v 0], responseGram := true, blocks := [{keys := [1]}]}
  let some a := exactFit windowed lagRows | throw (IO.userError "windowed")
  let some b := exactFit aligned alignedRows | throw (IO.userError "aligned")
  let site := ((a.covariance.bind (·.parameters)).bind (·[0]?)).getD 0
  IO.println s!"  identical: {resultEq a b}; {fmtResult a}; site component > 0: {decide (site > 0)}; no lag component: {a.covariance.any (·.parameters.any (·.size == 2))}"

/-! ## Part G: offset with a random intercept -/

def partG : IO Unit := do
  IO.println ""
  IO.println "Part G: y ~ x + offset(o) + (1 | person) equals y - o ~ x + (1 | person), exactly."
  let base := gRows [-1/2,-1/2,1/2,1/2]
  -- coordinates x 0, o 1, y 2 (and y - o in 2 for the reference)
  let withOffset : MomentTermRows := base.zipIdx.map fun ((p,x,y),i) =>
    let o : Rat := ((i % 3 : Nat) : Rat)/4 - x/3
    ([p],fun c => if c = 0 then x else if c = 1 then o else if c = 2 then y else 0)
  let shifted : MomentTermRows := base.zipIdx.map fun ((p,x,y),i) =>
    let o : Rat := ((i % 3 : Nat) : Rat)/4 - x/3
    ([p],fun c => if c = 0 then x else if c = 2 then y - o else 0)
  let eo : MomentEquation := {responses := [2], terms := [v 0], offset := some 1, responseGram := true, blocks := [{keys := [0]}]}
  let ep : MomentEquation := {responses := [2], terms := [v 0], responseGram := true, blocks := [{keys := [0]}]}
  match exactFit eo withOffset, exactFit ep shifted with
  | some a, some b => IO.println s!"  identical: {resultEq a b}; {fmtResult a}"
  | _, _ => IO.println "  unavailable: false"

/-! ## Part H: `check_temporal_regression`, through the parser on compiled releases -/

def tFields : MomentFieldDomain := ⟨#[⟨1,9,false⟩]⟩
def tSchema : MomentInputSchema := ⟨[1],[.equality,.index],[]⟩
def tTable : MomentTableDomain := ⟨tSchema,tFields,24,[{lanes := [0], maxLength := some 6},{lanes := [1], keyRange := some [6]}]⟩
def pyGroups : List (List (Nat × Int)) :=
  [[(0,1),(1,2),(2,4),(4,8)], [(0,3),(2,5),(3,6),(3,9),(4,7),(5,0)], [(0,-1),(1,0),(2,3),(3,2)]]

def lagFields : MomentFieldDomain := ⟨#[⟨1,5,false⟩,⟨1,32,false⟩]⟩
def lagSchema : MomentInputSchema := ⟨[1,1],[.equality,.equality,.index],[]⟩
def lagTable : MomentTableDomain := ⟨lagSchema,lagFields,96,
  [{lanes := [0], maxLength := some 6},{lanes := [2], keyRange := some [6]}]⟩

def partH : IO Unit := do
  IO.println ""
  IO.println "Part H: check_temporal_regression, parsed, compiled and fitted from the release."
  let rows := pyGroups.zipIdx.flatMap fun (g,p) => g.map fun (t,y) => (p,t,y)
  let some b := MomentBatch.decode? tSchema rows.length ⟨(rows.map fun (_,_,y) => toF y).toArray⟩
    (keyBytes [rows.map (fun r => (r.1 : Int)),rows.map (fun r => (r.2.1 : Int))]) | throw (IO.userError "batch")
  let σ : MomentFormulaSchema := ⟨["y"],["id","slot"],[],[],[],[]⟩
  let o : MomentFormulaOptions := {series := some (["id"],"slot"), responseGram := true}
  let fitAll (eqs : List (String × MomentFormulaOptions × String)) : IO (List (Option (Array Float))) := do
    let .ok M := parseMomentModel? σ eqs | throw (IO.userError "parse")
    let some p := compileMomentTable? tTable (MomentBatchRowMap.identity tTable.schema tTable.row) (MomentIndicators.empty _) M.requests.toArray
      | throw (IO.userError "compile")
    let R := MomentRelease.ofProgram p (p.transformation.eval b) 1
    let S := R.search
    return M.equations.map fun (_,e) => ((e.fitLinear? (R.reads S)).bind (·.head?)).map fun s => #[s.intercept[0]!] ++ s.coefficients[0]!
  let ar ← fitAll [("ar1",o,"y ~ lag(y,1)"),("gap",o,"y ~ lag(y,2)"),("ar2",o,"y ~ lag(y,1) + lag(y,2)")]
  let expected : List (Array Float) := [#[32/15,-3/20],#[64/21,25/28],#[17/4,-3/4,5/4]]
  let ok := (ar.zip expected).all fun (a,x) => a.any fun a => a.size == x.size && (a.zip x).all fun (p,q) => near p q 1e-14
  IO.println s!"  ar1, gap, ar2 = (32/15, -3/20), (64/21, 25/28), (17/4, -3/4, 5/4) within 1e-14: {ok} ({ar})"
  let means ← fitAll [("window",o,"y ~ 1"),("lag",o,"y ~ lag(y,1)"),("raw",{o with rows := true},"y ~ 1")]
  let ok := (means.zip ([34/12,32/15,49/14] : List Float)).all fun (a,x) => a.any fun a => near a[0]! x 1e-14
  IO.println s!"  window mean, ar1 intercept, raw mean = 34/12, 32/15, 49/14: {ok} ({means})"
  -- panels on the same complete windows (y ~ lag(x,1) per person), against the aligned rows
  let flatL := lagGroups.zipIdx.flatMap fun (g,p) => g.map fun (t,st,x,y) => (p,t,st,x,y)
  let some bl := MomentBatch.decode? lagSchema flatL.length ⟨(flatL.flatMap fun (_,_,_,x,y) => [toF x,toF y]).toArray⟩
    (keyBytes [flatL.map (fun r => (r.1 : Int)),flatL.map (fun r => (r.2.2.1 : Int)),flatL.map (fun r => (r.2.1 : Int))])
    | throw (IO.userError "batch")
  let σl : MomentFormulaSchema := ⟨["x","y"],["id","site","slot"],[],[],[],[]⟩
  let ol : MomentFormulaOptions := {series := some (["id"],"slot")}
  let .ok M := parseMomentModel? σl [("within",ol,"y ~ lag(x,1) + absorb(id)"),("between",ol,"y ~ lag(x,1) + between(id)")]
    | throw (IO.userError "parse")
  let some p := compileMomentTable? lagTable (MomentBatchRowMap.identity lagTable.schema lagTable.row) (MomentIndicators.empty _) M.requests.toArray
    | throw (IO.userError "compile")
  let R := MomentRelease.ofProgram p (p.transformation.eval bl) 1
  let fits := M.equations.map fun (_,e) => (e.fitLinear? (R.reads R.search)).bind (·.head?)
  -- the aligned rows: per person, (earlier x, y) where the slot is unique and one row is one slot earlier
  let aligned : List (List (Rat × Rat)) := lagGroups.map fun g => g.filterMap fun (t,_,_,y) =>
    let prior := g.filter (fun r => r.1 + 1 == t)
    if prior.length == 1 && (g.filter (·.1 == t)).length == 1 then some ((prior[0]!.2.2.1 : Rat),(y : Rat)) else none
  let groups := aligned.filter (!·.isEmpty)
  let mean (xs : List Rat) : Rat := xs.sum / xs.length
  let centered : List (Rat × Rat) := groups.flatMap fun g =>
    let mx := mean (g.map (·.1))
    let my := mean (g.map (·.2))
    g.map fun (x,y) => (x-mx,y-my)
  let within := (centered.map fun (x,y) => x*y).sum / (centered.map fun (x,_) => x*x).sum
  let tiled : List (Rat × Rat) := groups.flatMap fun g =>
    let m := (mean (g.map (·.1)),mean (g.map (·.2)))
    g.map fun _ => m
  let mx := mean (tiled.map (·.1))
  let my := mean (tiled.map (·.2))
  let between := (tiled.map fun (x,y) => (x-mx)*(y-my)).sum / (tiled.map fun (x,_) => (x-mx)^2).sum
  let bi := my - between*mx
  let w := (fits[0]!).map fun s => (s.coefficients[0]!)[0]!
  let bt := (fits[1]!).map fun s => (s.intercept[0]!,(s.coefficients[0]!)[0]!)
  IO.println s!"  within on windows = aligned within {toF within}: {w.any (near · (toF within) 1e-13)} ({w})"
  IO.println s!"  between on windows = aligned between ({toF bi}, {toF between}): {bt.any fun (a,s) => near a (toF bi) 1e-13 && near s (toF between) 1e-13} ({bt})"

#eval do
  partA
  partB
  partC
  partD
  partE
  partF
  partG
  partH

end MomentModelBlocksExperiment
