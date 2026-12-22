import OpenDP

/-!
Stage 0 second check (MOMENT_MODEL_DESIGN.md, "Risk gate"): a windowed pair
term whose mass is counted over raw rows reproduces the existing lag-one
statistic `MomentLagAtom.value`.

The windowed term does not exist yet. `windowValue` below is an independent
reference for its intended semantics, written without the lag executor
(`momentLagPrepare`, `momentKeyBuckets`, `MomentLagAtom.reduce`):

* sample: complete windows over lags {0,1}. A window is anchored at a row
  `u` of person `p` at time `t`; it exists when `u` is the only row of `p`
  at `t` and exactly one row `v` of `p` is at `t+1`;
* field offsets: the left monomial reads `u` (offset 0), the right reads `v`
  (offset 1);
* inner group: the window counts only when `u` and `v` agree on it;
* outer group and mass: the window is divided by the number of raw rows in
  the anchor's outer group (`singleton` has mass 1). Rows at duplicated times
  form no window but still count in the mass.

`MomentLagAtom` fields map as: divisor `none/person/key/dataset` ↦ outer
`singleton/privacyUnit/key k/all`; `key` ↦ inner `key k` or `all`.

The alternative, mass counted over complete windows, is also evaluated to
show that the two estimands differ on these fixtures.

Run with `lake env lean experiments/LagWindowMass.lean`.
-/

open OpenDP

namespace LagWindowMass

structure RegressionRow where
  person : Nat
  site : Nat
  t : Rat
  x : Rat
  y : Rat
  slot : Nat := 0

-- Copied from tests/moment_pair_compiler.lean (private there).
def regressionFixture : Array RegressionRow :=
  #[⟨0,0,-1,2,1,0⟩,⟨0,1,0,1,2,1⟩,⟨0,0,1,2,4,2⟩,
    ⟨1,0,-1,0,3,0⟩,⟨1,1,2,1,1,3⟩,⟨2,1,1,1,2,2⟩,⟨2,0,2,0,-2,3⟩,⟨2,1,0,3,1,1⟩]

def twoLayout (sites : Array (Array Nat)) : Array RegressionRow :=
  (List.range 2 |>.flatMap fun p => (List.range 5).map fun slot =>
    ⟨p,(sites[p]!)[slot]!,slot, (#[1,2,0,3,1] : Array Rat)[slot]!,
      (#[1,-2,4,0,2] : Array Rat)[slot]!,slot⟩).toArray

def layoutA := twoLayout #[#[0,0,1,1,0],#[1,1,0,0,1]]
def layoutB := twoLayout #[#[0,1,0,0,1],#[1,0,1,1,0]]

def lagUnits (rows : Array RegressionRow) : List (List MomentLagRow) :=
  (List.range 3).filterMap fun p =>
    let us := (rows.filter (fun r => r.person == p)).toList.map fun r =>
      (r.slot,⟨fun _ => r.site,fun j => if j = 0 then r.x else if j = 1 then r.t else r.y⟩)
    if us.isEmpty then none else some us

inductive Outer | singleton | person | key (k : Nat) | all
  deriving Repr, BEq

structure WindowTerm where
  outer : Outer
  inner : Option Nat
  left : List Nat
  right : List Nat
  deriving Repr

structure Flat where
  person : Nat
  index : Nat
  time : Nat
  obs : MomentPairObservation

def flatten (units : List (List MomentLagRow)) : List Flat :=
  (units.zipIdx.flatMap fun (u,p) => u.zipIdx.map fun ((t,o),i) => ⟨p,i,t,o⟩)

def Outer.same (g : Outer) (a b : Flat) : Bool :=
  match g with
  | .singleton => a.person == b.person && a.index == b.index
  | .person => a.person == b.person
  | .key k => a.obs.key k == b.obs.key k
  | .all => true

def product (o : MomentPairObservation) (m : List Nat) : Rat := (m.map o.value).prod

/-- The forward partner of `u`, when `u` anchors a complete {0,1} window. -/
def partner (rows : List Flat) (u : Flat) : Option Flat :=
  let at_ (t : Nat) := rows.filter (fun r => r.person == u.person && r.time == t)
  match at_ u.time, at_ (u.time+1) with
  | [_], [v] => some v
  | _, _ => none

def windowValue (w : WindowTerm) (units : List (List MomentLagRow)) (windowMass : Bool := false) : Rat :=
  let rows := flatten units
  let windows := rows.filterMap fun u => (partner rows u).bind fun v =>
    if w.inner.all (fun k => u.obs.key k == v.obs.key k) then some (u,v) else none
  let mass (u : Flat) : Rat :=
    if windowMass then (windows.filter (fun (a,_) => w.outer.same u a)).length
    else (rows.filter (fun r => w.outer.same u r)).length
  (windows.map fun (u,v) => product u.obs w.left * product v.obs w.right / mass u).sum

def ofAtom (a : MomentLagAtom) : WindowTerm :=
  let outer := match a.divisor with
    | .none => Outer.singleton
    | .person => .person
    | .key => .key (a.key.getD 0)
    | .dataset => .all
  ⟨outer,a.key,a.left,a.right⟩

def fixtures : List (String × Array RegressionRow) :=
  let deleted := (List.range 3).map fun p =>
    (s!"delete person {p}", regressionFixture.filter (fun r => r.person != p))
  [("regression",regressionFixture),("reversed",regressionFixture.reverse),
   ("layoutA",layoutA),("layoutB",layoutB),
   ("different-site duplicate",regressionFixture.push ⟨0,1,0,0,0,1⟩),
   ("same-site duplicate time",regressionFixture.push ⟨2,1,5,2,3,2⟩),
   ("empty",#[])] ++ deleted

def atoms : List MomentLagAtom := Id.run do
  let mut out := []
  for divisor in [MomentLagDivisor.none,.person,.key,.dataset] do
    for key in [none,some 0] do
      if divisor == .key && key.isNone then continue
      for (l,r) in [([],[]),([0],[]),([],[2]),([0],[2]),([1],[1]),([2],[0]),([0,1],[2])] do
        out := out ++ [⟨key,divisor,l,r⟩]
  return out

end LagWindowMass

open LagWindowMass in
#eval show IO Unit from do
  let mut checked := 0
  let mut rawMismatch := 0
  let mut windowDiffers := 0
  let mut nonzero := 0
  for (name,rows) in fixtures do
    let units := lagUnits rows
    for a in atoms do
      let existing := a.value units
      let raw := windowValue (ofAtom a) units
      let byWindow := windowValue (ofAtom a) units (windowMass := true)
      checked := checked + 1
      if existing != 0 then nonzero := nonzero + 1
      if raw != existing then
        rawMismatch := rawMismatch + 1
        IO.println s!"MISMATCH {name} {repr a}: existing {existing}, windowed/raw-mass {raw}"
      if byWindow != existing then windowDiffers := windowDiffers + 1
  IO.println s!"atoms × fixtures checked: {checked} ({nonzero} nonzero)"
  IO.println s!"windowed term with raw-row mass ≠ MomentLagAtom.value: {rawMismatch}"
  IO.println s!"windowed term with window mass ≠ MomentLagAtom.value: {windowDiffers}"
  -- One worked value: person-normalized x_t·y_(t+1) on the regression fixture.
  let a : MomentLagAtom := ⟨none,.person,[0],[2]⟩
  let units := lagUnits regressionFixture
  IO.println s!"example person-normalized x·lag(y): lag atom {a.value units}, raw mass {windowValue (ofAtom a) units}, window mass {windowValue (ofAtom a) units true}"

/-!
Bound comparison for the one case measurable today: lag atoms with divisor
`none` (outer singleton, mass 1, so raw-row and window mass coincide). The
same statistics are compiled as raw lag requests (`MixedFitWorkload.compileRaw?`,
which uses the lag certificates including `momentLagJointEnergy?`) and as
offset-{0,1} pooled pair terms on the complete-window sample
(`PersonFitEqualityWorkload` with `.windows`). Normalized lag atoms need the
raw-mass windowed term's bound, which does not exist before stage 2/3.
-/
namespace LagWindowMass
open OpenDP.Dynamic

def wordBytes (xs : List UInt64) : ByteArray :=
  xs.foldl (fun b w => (List.range 8).foldl (fun b i => b.push (w >>> (8*i).toUInt64).toUInt8) b) ByteArray.empty

def fields : MomentFieldDomain := ⟨#[⟨1,4,false⟩,⟨1,16,false⟩]⟩
def schema : MomentInputSchema := ⟨[1,1],[.equality,.index],[]⟩

structure LagBoundRow where
  label : String
  b : Nat
  lagMap : Rat
  windowMap : Rat
  lagDecSq : Rat
  windowDecSq : Rat
  gate : Bool

def decSq (rows : List (List (Nat × Rat))) : Rat :=
  (rows.map fun r => (momentPairCompactWeights r).foldl (fun s (_,q) => s+q*q) 0).sum

/-- `pairs` are (left, right) feature lists; each becomes the symmetric lag
    contraction l_t·r_(t+1) + r_t·l_(t+1). -/
def compareLag (label : String) (b n : Nat) (pairs : List (List Nat × List Nat)) : Option LagBoundRow := do
  let row := momentDatasetDomain (⟨fields,some (.key 1 5)⟩ : MomentKeyedRowDomain (List Nat)) b false
  let d := momentDatasetDomain row n false
  let calendar ← momentPersonCalendar? d
  let w : MomentWindow := ⟨[1],by decide,by decide⟩
  -- window-local fields: 0 = x lag 1, 1 = y lag 1, 2 = x current, 3 = y current
  let refs : Array (MomentWindowField calendar.domain.row w) :=
    #[⟨⟨0,by change 0 < fields.fields.size; decide⟩,1,by decide⟩,
      ⟨⟨1,by change 1 < fields.fields.size; decide⟩,1,by decide⟩,
      ⟨⟨0,by change 0 < fields.fields.size; decide⟩,0,by decide⟩,
      ⟨⟨1,by change 1 < fields.fields.size; decide⟩,0,by decide⟩]
  let lagRequests : Array MomentCovarianceRequest :=
    (pairs.map fun (l,r) => MomentCovarianceRequest.lag (momentLagSymmetricTerm none .none 1 l r)).toArray
  -- lag 1 is the earlier row: l at lag 1 times r current, plus r at lag 1 times l current
  let lagged (m : List Nat) := m.map (· + 0)
  let current (m : List Nat) := m.map (· + 2)
  let windowRequests : Array MomentPairRequest := (pairs.map fun (l,r) =>
    [⟨.singleton,.all,lagged l ++ current r,[],1⟩,⟨.singleton,.all,lagged r ++ current l,[],1⟩]).toArray
  let lagWork : MixedFitWorkload := ⟨#[],lagRequests,none⟩
  let (lagPlan,lagRows) ← lagWork.compileRaw? d
  let windowWork : PersonFitEqualityWorkload d := ⟨.windows calendar w refs,.unkeyed,windowRequests,none⟩
  let (windowPlan,windowRows) ← windowWork.compile?
  let lagT ← packIndexedFitUnits? lagPlan schema
  let windowT ← packIndexedFitUnits? windowPlan schema
  -- Fixture from `laggedSiteMoments`: duplicate and missing times included.
  let key (site t : Nat) (x y : Float) := ([2^54+site,t],#[(⟨#[x]⟩ : FloatArray),⟨#[y]⟩])
  let people := [[key 7 2 4. 3.,key 6 0 0. 16.,key 8 1 1. 1.],
    [key 6 0 2. 16.,key 7 1 3. 5.,key 8 2 0. 7.],
    [key 6 0 1. 16.,key 7 0 1. 16.,key 8 1 2. 16.,key 7 3 3. 16.]]
  let flat := people.flatten
  let numbers : FloatArray := ⟨(flat.flatMap fun r => r.2.toList.flatMap (·.data.toList)).toArray⟩
  let lanes := wordBytes (([0,1] : List Nat).flatMap fun j => flat.map fun r => r.1[j]!.toUInt64)
  let batch ← MomentBatch.decode? schema flat.length numbers lanes (some (wordBytes [0,3,6,10]))
  let a ← momentDecodeSparseRows? (lagT.eval batch) lagRows
  let c ← momentDecodeSparseRows? (windowT.eval batch) windowRows
  return ⟨label,b,lagT.map (1 : Nat),windowT.map (1 : Nat),decSq lagRows,decSq windowRows,
    a.data == c.data && a.size == pairs.length⟩

end LagWindowMass

open LagWindowMass in
#eval show IO Unit from do
  IO.println "| lag workload (divisor none) | row cap b | lag map(1) | window-pair map(1) | map ratio window/lag | variance ratio | gate |"
  IO.println "|---|---|---|---|---|---|---|"
  let cases : List (String × List (List Nat × List Nat)) :=
    [("count", [([],[])]),
     ("x·lag(x)", [([0],[0])]),
     ("x·lag(y)", [([0],[1])]),
     ("{1,x,y} lag Gram", [([],[]),([],[0]),([],[1]),([0],[0]),([0],[1]),([1],[1])])]
  for (label,pairs) in cases do
    for b in [4,16] do
      match compareLag label b 1000 pairs with
      | none => IO.println s!"| {label} | {b} | FAILED TO BUILD |"
      | some r =>
        let mr := if r.lagMap == 0 then 0 else r.windowMap / r.lagMap
        let vr := if r.lagMap == 0 || r.lagDecSq == 0 then 0 else
          (r.windowMap^2*r.windowDecSq)/(r.lagMap^2*r.lagDecSq)
        IO.println s!"| {r.label} | {r.b} | {momentDecodeRat r.lagMap} | {momentDecodeRat r.windowMap} | {momentDecodeRat mr} | {momentDecodeRat vr} | {r.gate} |"
