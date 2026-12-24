import OpenDP

/-!
Stage 3 step 4, Part K: temporal fixtures on the moment table.

* K1, `check_temporal_regression` (tests/temporal_regression.py): AR(1), a
  lag-2 gap model and AR(2) on one response, with person-level windows over a
  six-slot time lane; then the sample fixture, where a raw-row mean, a
  zero-lag window mean and AR(1) share a release. The expected Grams and the
  raw draw are the Python test's own constants. Old maps were read from the
  Python plan (`plan.transformation.map(d)`, d = 0, 1, 2) with the current
  native library, and are pasted here.
* K2, `check_lagged_covariance`: y ~ lag(x,1) + (1 | site) against the old
  mixed layout on the Python-aligned rows and the Python maps.
* K3, the `windowFactorReaderParity` data: factor indicators read one step back.

Run with `lake env lean experiments/MomentTemporal.lean`.
-/

open OpenDP OpenDP.Dynamic
open scoped BigOperators

namespace MomentTemporalExperiment

/-! ## Frozen oracle: values computed by the old modules on 2026-12-23 before stage 7 deleted them

K2's old mixed layout (`ffiMakeMixedFitLayout` of `y ~ x + (1 | site)`, one
site key, max_rows_per_unit 5, max_units 16, shared person space): its logical
statistics (`mixedEqualityRequests` of `MixedFitLayout.workload? 2`), its
physical width (`fitPlanRows?`), its release (Lean, as printed) invoked on
the Python-aligned rows `lagAligned lagGroups`, decoded by the old decoder
rows, the first three released coordinates, and its map at d = 0, 1, 2. -/

def k2Requests : List MomentPairRequest :=
  [[⟨(.key 0),.all,[],[],(1 : Rat)⟩],
    [⟨(.key 0),.all,[],[0],(1 : Rat)⟩],
    [⟨(.key 0),.all,[],[1],(1 : Rat)⟩],
    [⟨(.key 0),.all,[0],[0],(1 : Rat)⟩],
    [⟨(.key 0),.all,[0],[1],(1 : Rat)⟩],
    [⟨(.key 0),.all,[1],[1],(1 : Rat)⟩],
    [⟨.singleton,.all,[],[],(1 : Rat)⟩],
    [⟨.singleton,.all,[],[0],(1 : Rat)⟩],
    [⟨.singleton,.all,[],[1],(1 : Rat)⟩],
    [⟨.singleton,.all,[0],[0],(1 : Rat)⟩],
    [⟨.singleton,.all,[0],[1],(1 : Rat)⟩],
    [⟨.singleton,.all,[1],[1],(1 : Rat)⟩],
    [⟨(.key 0),(.key 0),[],[],(1 : Rat)⟩],
    [⟨(.key 0),.singleton,[],[],(1 : Rat)⟩],
    [⟨.singleton,(.key 0),[],[],(1 : Rat)⟩],
    [⟨.singleton,.singleton,[],[],(1 : Rat)⟩]]

def k2OldWidth : Nat :=
  10

def k2OldDecoded : List Rat :=
  [(57 : Rat),
    (4 : Rat),
    (-2 : Rat),
    (7326322664568333/562949953421312 : Rat),
    (-6534094839801351/70368744177664 : Rat),
    (6274737575255233/8796093022208 : Rat),
    (57 : Rat),
    (4 : Rat),
    (-2 : Rat),
    (566 : Rat),
    (1036 : Rat),
    (3130 : Rat),
    (57 : Rat),
    (3 : Rat),
    (57 : Rat),
    (57 : Rat)]

def k2OldReleaseHead : List Float :=
  [Float.ofBits 0x402a07406bee760d, Float.ofBits 0xc05736b981dae607, Float.ofBits 0x40864ad7303b5cc1]

def k2OldMaps : List (Option Rat) :=
  [some (486275981311180274781926159962774966617041421445160861767854798363450685847585961447936823945018874463805315124956628545161059693933189276946261118610190818324173129474030907170467412839769093222749279053986452551129847596935123956980228475884999551171929727379401649691912710569126373195197479217541449408961079190004030853705035/1823077425147505684853565505719355547700399569971585245436292814341774517181276032977904794757305735120649472083851964668764442454428558070967603233164865544023051052435655059013062214762447905528904581431800959172490768971289208489330057268032432283309097348745905276287341195449699521008522680657205797358231134211088256337186042022985728 : Rat),
    some (29885490034203345611613842135481227322344261129990856486133729371692359741695583335460041147166811380531305512008299073185664192671767316744098365082794900560875686416861331945329640816642828624388338428039315812790847541360156738389543442949747709981331198715302551621709230999231814305436987905125907793412184661610600579197301208191865548107/1823077425147505684853565505719355547700399569971585245436292814341774517181276032977904794757305735120649472083851964668764442454428558070967603233164865544023051052435655059013062214762447905528904581431800959172490768971289208489330057268032432283309097348745905276287341195449699521008522680657205797358231134211088256337186042022985728 : Rat),
    some (59770980068406204947246373090687672718528559485015095930846013582522951628592803220234234708372174824238666005142134341056203428714989472428502796976312854860632762642904339717529807602378486781363837086985408876302641096267762346931489950775538439734186512431053931313691082596813936698163406683878620389345151781771792197315412412352877391179/1823077425147505684853565505719355547700399569971585245436292814341774517181276032977904794757305735120649472083851964668764442454428558070967603233164865544023051052435655059013062214762447905528904581431800959172490768971289208489330057268032432283309097348745905276287341195449699521008522680657205797358231134211088256337186042022985728 : Rat)]


def toF (q : Rat) : Float := momentDecodeRat q

def fmt (q : Rat) : String :=
  let x := toF q
  if x == 0 then "0" else toString ((x*1e4).round/1e4)

def keyBytes (cols : List (List Int)) : ByteArray :=
  cols.foldl (fun acc col => col.foldl (fun acc (k : Int) =>
    let w : UInt64 := if k ≥ 0 then k.toNat.toUInt64 else (0 : UInt64) - (-k).toNat.toUInt64
    (List.range 8).foldl (fun acc b => acc.push ((w >>> (8*b).toUInt64) &&& 0xff).toUInt8) acc) acc)
    ByteArray.empty

def decodeExact {d : MomentTableDomain} {logical : Array MomentStatRequest}
    (p : MomentTableProgram d logical) (b : MomentBatch) : Array Rat :=
  let z := p.layout.physical.map fun r => r.run (d.rows p.map b)
  (List.finRange (logical.map p.rewrite).size).toArray.map fun i =>
    ((p.layout.views i).weights.map fun (j,q) => q*z[j.val]!).sum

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

def compile? (t : MomentTableDomain) (logical : Array MomentStatRequest) : Option (MomentTableProgram t logical) :=
  compileMomentTable? t (MomentBatchRowMap.identity t.schema t.row) (MomentIndicators.empty _) logical

/-! ## K1: the Python temporal regression -/

/-- Rows (person, slot, y). -/
abbrev TRow := Nat × Nat × Int

def pyGroups : List (List (Nat × Int)) :=
  [[(0,1),(1,2),(2,4),(4,8)], [(0,3),(2,5),(3,6),(3,9),(4,7),(5,0)], [(0,-1),(1,0),(2,3),(3,2)]]

def pyRows (groups : List (List (Nat × Int))) : List TRow :=
  (groups.zipIdx.flatMap fun (g,p) => g.map fun (t,y) => (p,t,y))

def tSchema : MomentInputSchema := ⟨[1],[.equality,.index],[]⟩
def tFields : MomentFieldDomain := ⟨#[⟨1,9,false⟩]⟩
/-- max_units 4, max_rows_per_unit 6, slots 6: at most 6 rows per person
    and slot keys below 6. -/
def tTable : MomentTableDomain := ⟨tSchema,tFields,24,
  [{lanes := [0], maxLength := some 6},{lanes := [1], keyRange := some [6]}]⟩
/-- The same table without the slot range, as at slots = 10^7. -/
def tOpen : MomentTableDomain := ⟨tSchema,tFields,24,[{lanes := [0], maxLength := some 6}]⟩

def tBatch (rows : List TRow) : Option MomentBatch :=
  MomentBatch.decode? tSchema rows.length ⟨(rows.map fun r => toF r.2.2).toArray⟩
    (keyBytes [rows.map (fun r => (r.1 : Int)),rows.map (fun r => (r.2.1 : Int))])

def tTermRows (rows : List TRow) : MomentTermRows :=
  rows.map fun r => ([r.1,r.2.1],fun j => if j = 0 then (r.2.2 : Rat) else 0)

/-- `complete(lags)` of the Python test: the upper triangle of the Gram of
    [1, y lagged by each h, y], on complete windows of the person series. -/
def complete (lags : List Nat) : Array MomentStatRequest :=
  let cols : List (List MomentFactor) := [[]] ++ lags.map (fun h => [⟨0,h⟩]) ++ [[⟨0,0⟩]]
  let n := cols.length
  ((List.range n).flatMap fun i => (List.range (n-i)).map fun j => (cols[i]!,cols[i+j]!)).toArray.map
    fun (l,r) => [{sample := .windows [0] 1 lags, outer := .singleton, inner := .singleton, left := l, right := r}]

/-- Raw-row Gram of [1, y]. -/
def rawGram : Array MomentStatRequest :=
  #[([],[]),([],[⟨0,0⟩]),([⟨0,0⟩],[⟨0,0⟩])].map fun (l,r) => [{outer := .singleton, inner := .singleton, left := l, right := r}]

def upper (m : List (List Rat)) : Array Rat :=
  ((List.range m.length).flatMap fun i => (m[i]!).drop i).toArray

def pyGrams : List (List (List Rat)) :=
  [[[6,12,11],[12,64,16],[11,16,33]], [[6,12,29],[12,52,83],[29,83,167]],
   [[3,5,0,9],[5,13,2,14],[0,2,2,1],[9,14,1,29]]]

def personBounds (k : Nat) : List MomentBound :=
  [{lanes := [0], groups := some k, perGroup := some 6, exclusive := true}]

/-- Old maps at d = 0, 1, 2, from the Python plan. -/
def pyOld : List (String × Array MomentStatRequest × List Float) :=
  [("ar1 y ~ lag(y,1)", complete [1], [2.4999106596810937e-12, 704.3791592601272, 1408.7583185202518]),
   ("gap y ~ lag(y,2)", complete [2], [1.9999285277448748e-12, 563.5033274081017, 1127.0066548162015]),
   ("ar2 y ~ lag(y,1) + lag(y,2)", complete [1,2], [3.868838317187202e-12, 796.0904471226911, 1592.1808942453783]),
   ("ar1, gap, ar2 in one plan", complete [1] ++ complete [2] ++ complete [1,2],
     [5.021670772463169e-12, 1203.0984997081543, 2406.1969994163037]),
   ("raw y ~ 1, window y ~ 1, ar1", rawGram ++ complete [] ++ complete [1],
     [2.917774391471811e-12, 987.140314241094, 1974.280628482185])]

def k1 : IO Unit := do
  IO.println "K1: Python temporal regression (person windows, slots 6, max_units 4, max_rows_per_unit 6, |y| ≤ 9)."
  let rows := pyRows pyGroups
  let reversed := pyRows ((pyGroups.map List.reverse).reverse)
  let some b := tBatch rows | throw (IO.userError "batch")
  -- the Grams, the sample draw
  let all := complete [1] ++ complete [2] ++ complete [1,2]
  let some p := compile? tTable all | throw (IO.userError "refused")
  let expected := (pyGrams.map upper).foldl (· ++ ·) #[]
  let reference := all.map fun r => r.value (MomentTermData.ofRows (tTermRows rows))
  let released := (decodeReleased p b).getD #[]
  IO.println s!"  Grams: member {@decide _ (tTable.memberDecidable b)}, term reference = Python Grams {reference == expected}, exact decode = reference {decodeExact p b == reference}, released = reference {released == reference}"
  let sample := rawGram ++ complete [] ++ complete [1]
  let some ps := compile? tTable sample | throw (IO.userError "sample refused")
  let sref := sample.map fun r => r.value (MomentTermData.ofRows (tTermRows rows))
  let pySample : List Rat := [14,49,299,12,34,182,6,11,33,16,12,64]
  let sorted (l : List Rat) := l.mergeSort (· ≤ ·)
  IO.println s!"  sample: reference = Python draw up to coordinate order {sorted sref.toList == sorted pySample}; decode exact {decodeExact ps b == sref}"
  -- invariances of the Python test: reversed order, rows[1:], empty
  let some br := tBatch reversed | throw (IO.userError "batch")
  let drop := pyRows (pyGroups.drop 1)
  let some bd := tBatch drop | throw (IO.userError "batch")
  let some be := tBatch [] | throw (IO.userError "batch")
  IO.println s!"  reversed decode equal {decodeExact p br == decodeExact p b}; without person 0, ar1 window count {fmt ((decodeExact p bd)[0]!)} (Python 4); empty all zero {(decodeExact p be).all (· == 0)}"
  IO.println s!"  physical width new {p.layout.physical.size} (Python draw 22)"
  let value (r : MomentStatRequest) := r.value (MomentTermData.ofRows (tTermRows rows))
  let some p9 := compile? tOpen (complete [9]) | throw (IO.userError "lag 9 refused")
  let some p0 := compile? tTable (complete [0]) | throw (IO.userError "lag 0 refused")
  let c0 := (complete [0]).map value
  let cw := (complete []).map value
  IO.println s!"  lag 9 with no declared range: decode all zero {(decodeExact p9 b).all (· == 0)}; lag 0: decode exact {decodeExact p0 b == c0}, equals the zero-lag window Gram {c0 == #[cw[0]!,cw[1]!,cw[1]!,cw[2]!,cw[2]!,cw[2]!]}"
  let some bLong := tBatch (rows ++ [(0,5,1)]) | throw (IO.userError "batch")
  let some bWide := tBatch (rows ++ [(3,6,1)]) | throw (IO.userError "batch")
  IO.println s!"  membership: person 1 with 7 rows {@decide _ (tTable.memberDecidable (← (tBatch ((pyRows pyGroups) ++ [(1,1,1)])).getDM (throw (IO.userError "b"))))}, slot 6 {@decide _ (tTable.memberDecidable bWide)}, person 0 at 5 rows {@decide _ (tTable.memberDecidable bLong)}"
  IO.println s!"  lag 6 on 6 slots refused: {(compile? tTable (complete [6])).isNone}; lag 5 compiles: {(compile? tTable (complete [5])).isSome}"
  let some pOpen := compile? tOpen (complete [2]) | throw (IO.userError "open refused")
  IO.println s!"  gap model without the slot range: map k=1 {toF (pOpen.transformation.map (personBounds 1))} (old at slots 10^7: 704.3791592601272)"
  IO.println "| plan | old d=0 | new k=0 | old d=1 | new k=1 | ratio | old d=2 | new k=2 | ratio |"
  IO.println "|---|---|---|---|---|---|---|---|---|"
  for (name,logical,old) in pyOld do
    let some q := compile? tTable logical | IO.println s!"| {name} | REFUSED |"
    let m (k : Nat) : Float := toF (q.transformation.map (personBounds k))
    IO.println s!"| {name} | {old[0]!} | {m 0} | {old[1]!} | {m 1} | {m 1/old[1]!} | {old[2]!} | {m 2} | {m 2/old[2]!} |"


/-! ## K2: `check_lagged_covariance`: y ~ lag(x,1) + (1 | site)

The mixed model's statistics are those of the old mixed layout (frozen above) of the
aligned reference `y ~ x + (1 | site)` (one site key, max_rows_per_unit 5),
translated to terms, then put on person windows with lags {1}: x read one
step back, y and the site key at the current row. Python's own constants:
13 persons, x in [-5,5], y in [-32,32], person 0 with a missing slot and a
duplicated slot, sites 2^54 + {0,1,2}. -/

def site0 : Nat := 2^54

def pyMod (a : Int) (m : Nat) : Nat := (a % m).toNat

/-- Rows (person, slot, site, x, y), in the Python test's order. -/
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

def lagFields : MomentFieldDomain := ⟨#[⟨1,5,false⟩,⟨1,32,false⟩]⟩
def lagSchema : MomentInputSchema := ⟨[1,1],[.equality,.equality,.index],[]⟩
/-- max_units 16, max_rows_per_unit 6, slots 6. -/
def lagTable : MomentTableDomain := ⟨lagSchema,lagFields,96,
  [{lanes := [0], maxLength := some 6},{lanes := [2], keyRange := some [6]}]⟩

def lagFlat (groups : List (List (Nat × Nat × Int × Int))) : List (Nat × Nat × Nat × Int × Int) :=
  groups.zipIdx.flatMap fun (g,p) => g.map fun (t,s,x,y) => (p,t,s,x,y)

def lagBatch (groups : List (List (Nat × Nat × Int × Int))) : Option MomentBatch :=
  let rows := lagFlat groups
  MomentBatch.decode? lagSchema rows.length ⟨(rows.flatMap fun (_,_,_,x,y) => [toF x,toF y]).toArray⟩
    (keyBytes [rows.map (fun r => (r.1 : Int)),rows.map (fun r => (r.2.2.1 : Int)),rows.map (fun r => (r.2.1 : Int))])

def lagTermRows (groups : List (List (Nat × Nat × Int × Int))) : MomentTermRows :=
  (lagFlat groups).map fun (p,t,s,x,y) => ([p,s,t],fun j => if j = 0 then (x : Rat) else if j = 1 then (y : Rat) else 0)

/-- The Python test's alignment: a row with a unique slot and exactly one
    row one slot earlier gives ([its site], [earlier x, its y]). -/
def lagAligned (groups : List (List (Nat × Nat × Int × Int))) : List (List (List Nat × Array FloatArray)) :=
  groups.map fun g => g.filterMap fun (t,s,_,y) =>
    let prior := g.filter (fun r => r.1 + 1 == t)
    if prior.length == 1 && (g.filter (·.1 == t)).length == 1 then
      some ([s],#[⟨#[toF prior[0]!.2.2.1]⟩,⟨#[toF y]⟩]) else none

def onWindows (t : MomentStatTerm) : MomentStatTerm :=
  let sample := MomentTermSample.windows [0] 2 [1]
  let factor (f : MomentFactor) : MomentFactor := if f.field = 0 then ⟨0,1⟩ else ⟨f.field,0⟩
  {t with sample, mass := {sample}, left := t.left.map factor, right := t.right.map factor}

def k2 : IO Unit := do
  IO.println ""
  IO.println "K2: lagged covariance, y ~ lag(x,1) + (1 | site) (Python check_lagged_covariance)."
  let width := k2OldWidth
  let requests := k2Requests.toArray
  let logical := requests.map fun r => r.toTerms.map onWindows
  let some p := compile? lagTable logical | throw (IO.userError "refused")
  let some b := lagBatch lagGroups | throw (IO.userError "batch")
  let reference := logical.map fun r => r.value (MomentTermData.ofRows (lagTermRows lagGroups))
  let oldDecoded := k2OldDecoded.toArray
  let released := (decodeReleased p b).getD #[]
  IO.println s!"  {logical.size} statistics; width old {width} (Python draw 10), new {p.layout.physical.size}"
  IO.println s!"  member {@decide _ (lagTable.memberDecidable b)}, exact decode = term reference {decodeExact p b == reference}, released near reference {near released reference}, old decode on Python-aligned rows near reference {near oldDecoded reference}"
  IO.println s!"  old release (Lean) {k2OldReleaseHead} (Python 13.014163372859025, -92.85507246376811, 713.3550724637681)"
  IO.println "| bounds | old d=k (Python) | old (Lean) | new | ratio |"
  IO.println "|---|---|---|---|---|"
  let py : List Float := [2.667335871770973e-10, 16392.88031433185, 32785.76062866344]
  for k in [0,1,2] do
    let n := toF (p.transformation.map [{lanes := [0], groups := some k, perGroup := some 6, exclusive := true}])
    let o : Float := match k2OldMaps[k]! with | some q => toF q | none => 0
    IO.println s!"| person exclusive, num_groups {k}, per_group 6 | {py[k]!} | {o} | {n} | {n/py[k]!} |"

/-! ## K3: a factor read at a lagged row (`windowFactorReaderParity`)

One person, slots [3,0,1,3,2,5] (slot 3 duplicated), x = slot, factor codes
[0,99,0,1,1,0] with levels a, b and fallback b (99 is unseen). The factor's
indicators are appended by the row map (coordinates 2, 3) and read one step
back on windows with lags {1}. The old test expects two windows with rows
[x, a(t-1), b(t-1)] = [1,0,1], [2,1,0] and Σ1, Σx·a(t-1), Σx·b(t-1) = 2, 2, 1. -/

def facFields : MomentFieldDomain := ⟨#[⟨1,10,false⟩,⟨1,128,true⟩]⟩
def facSchema : MomentInputSchema := ⟨[1,1],[.equality,.index],[]⟩
def facTable : MomentTableDomain := ⟨facSchema,facFields,6,
  [{lanes := [0], maxLength := some 6},{lanes := [1], keyRange := some [6]}]⟩
def facFactor : FitFactor := ⟨1,"g",["a","b"],0,1⟩

def k3 : IO Unit := do
  IO.println ""
  IO.println "K3: factor indicators read at a lagged row (windowFactorReaderParity data)."
  let slots : List Nat := [3,0,1,3,2,5]
  let codes : List Nat := [0,99,0,1,1,0]
  let some b := MomentBatch.decode? facSchema 6
      ⟨((slots.zip codes).flatMap fun (t,c) => [toF t,toF c]).toArray⟩
      (keyBytes [slots.map (fun _ => (0 : Int)),slots.map (fun t => (t : Int))])
    | throw (IO.userError "batch")
  let ident := MomentBatchRowMap.identity facTable.schema facTable.row
  let some ⟨m,ind⟩ := facFactor.appendIndicators? ident (MomentIndicators.empty _) | throw (IO.userError "factor map")
  let w : MomentTermSample := .windows [0] 1 [1]
  let term (l r : List MomentFactor) : MomentStatRequest :=
    [{sample := w, outer := .singleton, inner := .singleton, left := l, right := r}]
  let logical := #[term [] [],term [⟨0,0⟩] [⟨2,1⟩],term [⟨0,0⟩] [⟨3,1⟩]]
  let some p := compileMomentTable? facTable m ind logical | throw (IO.userError "refused")
  let released := (decodeReleased p b).getD #[]
  IO.println s!"  member {@decide _ (facTable.memberDecidable b)}, exact decode {(decodeExact p b).toList.map fmt} (old test 2, 2, 1), released equal {released == decodeExact p b}, width {p.layout.physical.size}"
  for k in [1,2] do
    IO.println s!"  map, person exclusive, num_groups {k}, per_group 6: {fmt (p.transformation.map [{lanes := [0], groups := some k, perGroup := some 6, exclusive := true}])}"

end MomentTemporalExperiment

#eval show IO Unit from do
  MomentTemporalExperiment.k1
  MomentTemporalExperiment.k2
  MomentTemporalExperiment.k3
