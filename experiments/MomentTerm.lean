import OpenDP

/-!
Stage 2 term checks (MOMENT_MODEL_DESIGN.md, "One statistic term").

The new term (`MomentStatTerm`, `OpenDP/Transformations/MomentTerm.lean`) is
evaluated on table rows (key lanes, no person structure) and compared with the
existing reference semantics of three families:

1. pair terms: `momentPairValue` on `momentPairProtectedData` (also proved
   for all data: `MomentStatTerm.ofPair_value`);
2. grouped windows: `momentPairValue` on the reference window alignment (`RefWindow.alignGrouped`),
   which is what windowed grouped and mixed plans compile (mass counted over
   complete windows);
3. lag-one atoms: `MomentLagAtom.value` (mass counted over raw rows; a local copy,
   `RefLagAtom`, since stage 7 deleted it).

Every term is also checked against its normalized atom. Run with
`lake env lean experiments/MomentTerm.lean`.
-/

open OpenDP

namespace MomentTermExperiment

/-- Local copies of the lag helpers that stage 7 deleted with the person path
    (`MomentLagPair`): rows carry their time, each row reads at most one
    forward edge to the next time. -/
abbrev MomentLagRow := Nat × MomentPairObservation

abbrev MomentLagEdge := MomentPairObservation × MomentPairObservation

def momentLagSelect {A : Type} (rows : List A) : Option A :=
  match rows with
  | [r] => some r
  | _ => none

def momentLagForward (bucket : Nat → List MomentPairObservation) (t : Nat) : Option MomentLagEdge := do
  return (← momentLagSelect (bucket t),← momentLagSelect (bucket (t+1)))

def momentLagPrepare (rows : List MomentLagRow) : List (MomentPairObservation × Option MomentLagEdge) :=
  let byTime := momentKeyBuckets rows
  rows.map fun (t,r) => (r,momentLagForward (fun j => byTime[j]?.getD []) t)

def momentLagAverage (xs : List Rat) : Rat := xs.sum / (xs.length : Rat)

def momentLagKeyAverage (rows : List (Nat × Rat)) : Rat :=
  ((momentKeyBuckets rows).toList.map (fun r => momentLagAverage r.2)).sum

/-- Local oracle copy of the lag-one atom that stage 7 deleted
    (`MomentLagAtom` and `MomentLagAtom.value`): one forward contraction per
    source row, reduced by its divisor. -/
structure RefLagAtom where
  key : Option Nat
  divisor : MomentLagDivisor
  left : List Nat
  right : List Nat
  deriving DecidableEq, Repr

def RefLagAtom.contract (a : RefLagAtom) (x y : MomentPairObservation) : Rat :=
  if a.key.all (fun k => x.key k == y.key k) then
    (a.left.map x.value).prod * (a.right.map y.value).prod
  else 0

def RefLagAtom.samples (a : RefLagAtom) (rows : List MomentLagRow) : List (Nat × Rat) :=
  (momentLagPrepare rows).map fun (r,edge) => (a.key.elim 0 r.key,edge.elim 0 (fun (x,y) => a.contract x y))

def RefLagAtom.value (a : RefLagAtom) (units : List (List MomentLagRow)) : Rat :=
  let samples := units.map a.samples
  match a.divisor with
  | .none => (samples.flatten.map Prod.snd).sum
  | .person => (samples.map fun rows => momentLagAverage (rows.map Prod.snd)).sum
  | .key => momentLagKeyAverage samples.flatten
  | .dataset => momentLagAverage (samples.flatten.map Prod.snd)

abbrev RefLagRequest := List (Rat × RefLagAtom)

def refLagSymmetricTerm (key : Option Nat) (divisor : MomentLagDivisor) (q : Rat) (l r : List Nat) :
    RefLagRequest :=
  [(q,⟨key,divisor,l,r⟩),(q,⟨key,divisor,r,l⟩)]

def refLagRequestValue (r : RefLagRequest) (units : List (List MomentLagRow)) : Rat :=
  (r.map fun (q,a) => q*a.value units).sum

structure RegressionRow where
  person : Nat
  site : Nat
  t : Rat
  x : Rat
  y : Rat
  slot : Nat := 0
  deriving BEq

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

def fixtures : List (String × Array RegressionRow) :=
  let deleted := (List.range 3).map fun p =>
    (s!"delete person {p}", regressionFixture.filter (fun r => r.person != p))
  [("regression",regressionFixture),("reversed",regressionFixture.reverse),
   ("layoutA",layoutA),("layoutB",layoutB),
   ("duplicate time, same site",regressionFixture.push ⟨0,1,0,0,0,1⟩),
   ("duplicate time, other site",regressionFixture.push ⟨0,0,0,5,1,1⟩),
   ("same-site duplicate time",regressionFixture.push ⟨2,1,5,2,3,2⟩),
   ("empty",#[])] ++ deleted

def coordinate (r : RegressionRow) (j : Nat) : Rat :=
  if j = 0 then r.x else if j = 1 then r.t else r.y

def persons (rows : Array RegressionRow) : List (List RegressionRow) :=
  (List.range 3).filterMap fun p =>
    let us := (rows.filter (fun r => r.person == p)).toList
    if us.isEmpty then none else some us

/-- The table: lanes person, site, slot. Rows in person-major order. -/
def tableRows (rows : Array RegressionRow) : List (List Nat × (Nat → Rat)) :=
  (persons rows).flatten.map fun r => ([r.person,r.site,r.slot],coordinate r)

def table (rows : Array RegressionRow) := MomentTermData.ofRows (tableRows rows)

def observation (r : RegressionRow) : MomentPairObservation := ⟨fun _ => r.site,coordinate r⟩

def pairGroups : List MomentPairGroup := [.all,.key 0,.privacyUnit,.singleton]

/-- Pair-family group ↦ table group: person is lane 0 and site is lane 1. -/
def tableGroup : MomentPairGroup → MomentTermGroup
  | .all => .keys []
  | .key _ => .keys [1]
  | .privacyUnit => .keys [0]
  | .singleton => .singleton

def monomials : List (List Nat × List Nat) :=
  [([],[]),([0],[]),([],[2]),([0],[2]),([1],[1]),([0,0],[2]),([2],[0,1])]

structure Tally where
  checked : Nat := 0
  nonzero : Nat := 0
  mismatches : List String := []

def Tally.add (t : Tally) (label : String) (expected actual normalized : Rat) : Tally :=
  { checked := t.checked + 1, nonzero := t.nonzero + (if expected == 0 then 0 else 1),
    mismatches := if expected == actual && actual == normalized then t.mismatches
      else t.mismatches ++ [s!"{label}: expected {expected}, term {actual}, atom {normalized}"] }

/-! ### 1. Pair terms -/

def pairChecks : Tally := Id.run do
  let mut tally : Tally := {}
  for (name,rows) in fixtures do
    let d := momentPairProtectedData ((persons rows).map (·.map observation))
    let e := table rows
    for g in pairGroups do
      for h in pairGroups do
        for (l,r) in monomials do
          let expected := momentPairValue d g h l r
          let t : MomentStatTerm := { outer := tableGroup g, inner := tableGroup h, left := momentFactorsOfPair l, right := momentFactorsOfPair r }
          tally := tally.add s!"pair {name} {repr g}/{repr h} {l}·{r}" expected
            (t.value e) (t.normalize.value e)
  return tally

/-! ### 2. Grouped windows -/

def windowSpecs : List (String × List Nat × List (Nat × Nat)) :=
  [("lags {1}: x, y, lag(y,1)", [1], [(0,0),(2,0),(2,1)]),
   ("lags {1,2}: x, lag(x,2), lag(y,1)", [1,2], [(0,0),(0,2),(2,1)])]

def slots : Nat := 10

def floatRow (r : RegressionRow) : Nat × (List Nat × Array FloatArray) :=
  (r.slot,([r.site],#[⟨#[momentDecodeRat r.x]⟩,⟨#[momentDecodeRat r.t]⟩,⟨#[momentDecodeRat r.y]⟩]))

def alignedObservation (row : List Nat × Array FloatArray) : MomentPairObservation :=
  ⟨fun k => row.1[k]?.getD 0, fun c => ((row.2[c]?.bind (·[0]?)).bind decodeFloat).getD 0⟩

def rawRow : MomentFieldDomain := ⟨#[⟨1,3,false⟩,⟨1,2,false⟩,⟨1,4,false⟩]⟩

/-- Reference window alignment, copied from the deleted
    `OpenDP/Transformations/MomentTemporal.lean` (stage 7): positive horizons
    besides the current slot, a slot index that marks duplicate slots, and
    complete windows whose keys come from the current observation. -/
structure RefWindow where
  lags : List Nat
  nodup : lags.Nodup
  positive : ∀ h ∈ lags, 0 < h

abbrev RefSlotIndex (A : Type) := Std.TreeMap Nat (Option A)

def refSlotIndex {A : Type} (xs : List (Nat × A)) : RefSlotIndex A :=
  xs.foldr (fun (t,row) m => m.insert t (if (m[t]?).isNone then some row else none)) ∅

def refSlotLookup {A : Type} (m : RefSlotIndex A) (t : Nat) : Option A := (m[t]?).join

def RefWindow.accepts {A : Type} (w : RefWindow) (slots : Nat) (m : RefSlotIndex A) (t : Nat) : Bool :=
  t < slots && (refSlotLookup m t).isSome &&
    w.lags.all (fun h => h ≤ t && (refSlotLookup m (t-h)).isSome)

def RefWindow.targets {A : Type} (w : RefWindow) (slots : Nat) (m : RefSlotIndex A) : List Nat :=
  m.keys.filter (w.accepts slots m)

structure RefWindowField (d : MomentFieldDomain) (w : RefWindow) where
  field : Fin d.fields.size
  offset : Nat
  supported : offset = 0 ∨ offset ∈ w.lags

def RefWindow.alignGrouped {d : MomentFieldDomain} (w : RefWindow) (slots : Nat)
    (refs : Array (RefWindowField d w)) (xs : List (Nat × (List Nat × Array FloatArray))) :
    List (List Nat × Array FloatArray) :=
  let m := refSlotIndex xs
  (w.targets slots m).map fun t =>
    let key := ((refSlotLookup m t).map Prod.fst).getD []
    (key,refs.map fun r =>
      momentField (((refSlotLookup m (t-r.offset)).map Prod.snd).getD #[]) r.field)

/-- The window and its fields for one fixture, built from the surviving window types. -/
def windowFields? (row : MomentFieldDomain) (lags : List Nat) (refs : List (Nat × Nat)) :
    Option ((w : RefWindow) × Array (RefWindowField row w)) := do
  if hw : lags.Nodup ∧ ∀ h ∈ lags, 0 < h then
    let w : RefWindow := ⟨lags,hw.1,hw.2⟩
    let fields ← refs.toArray.mapM fun (field,offset) => do
      if h : field < row.fields.size ∧ (offset = 0 ∨ offset ∈ w.lags) then
        some (⟨⟨field,h.1⟩,offset,h.2⟩ : RefWindowField row w)
      else none
    return ⟨w,fields⟩
  else none

def windowChecks : Except String Tally := do
  let mut tally : Tally := {}
  for (spec,lags,refs) in windowSpecs do
    let some ⟨w,fields⟩ := windowFields? rawRow lags refs | throw s!"bind {spec}"
    let sample := MomentTermSample.windows [0] 2 lags
    let factor (c : Nat) : MomentFactor := let (f,o) := refs[c]!; ⟨f,o⟩
    let pairs : List (List Nat × List Nat) :=
      [([],[]),([0],[]),([],[1]),([0],[1]),([2],[2]),([0,2],[1]),([1],[0,2])]
    for (name,rows) in fixtures do
      let aligned := (persons rows).map fun p => (w.alignGrouped slots fields (p.map floatRow)).map alignedObservation
      let d := momentPairProtectedData aligned
      let e := table rows
      for g in pairGroups do
        for h in pairGroups do
          for (l,r) in pairs do
            let expected := momentPairValue d g h l r
            let t : MomentStatTerm := { sample, outer := tableGroup g, inner := tableGroup h, left := l.map factor, right := r.map factor, mass := {sample} }
            tally := tally.add s!"window {spec} {name} {repr g}/{repr h} {l}·{r}" expected
              (t.value e) (t.normalize.value e)
  return tally

/-! ### 3. Lag-one atoms -/

def lagUnits (rows : Array RegressionRow) : List (List MomentLagRow) :=
  (persons rows).map (·.map fun r => (r.slot,observation r))

def lagAtoms : List RefLagAtom := Id.run do
  let mut out := []
  for divisor in [MomentLagDivisor.none,.person,.key,.dataset] do
    for key in [none,some 0] do
      if divisor == .key && key.isNone then continue
      for (l,r) in [([],[]),([0],[]),([],[2]),([0],[2]),([1],[1]),([2],[0]),([0,1],[2])] do
        out := out ++ [⟨key,divisor,l,r⟩]
  return out

/-- The lag atom as a term: a {1} window, current row at `t+1`, the left
    monomial read one step back, mass over raw rows. The series is the person,
    plus the site when the atom requires both rows to share a site. -/
def ofLag (a : RefLagAtom) : MomentStatTerm :=
  { sample := .windows ([0] ++ a.key.toList.map (fun _ => 1)) 2 [1],
    outer := match a.divisor with
      | .none => .singleton
      | .person => .keys [0]
      | .key => .keys [1]
      | .dataset => .all,
    inner := .singleton,
    left := a.left.map (⟨·,1⟩), right := a.right.map (⟨·,0⟩),
    mass := {sample := .rows} }

/-- The one fixture where a person has two rows at one time in different
    sites. The old lag code treats that time as a duplicate for the person; the
    term, whose series is (person, site), keeps each site's window. -/
def otherSiteDuplicate : String := "duplicate time, other site"

def lagChecks : Tally × List (String × Nat) × Nat := Id.run do
  let mut tally : Tally := {}
  let mut changed : List (String × Nat) := []
  let mut windowMassDiffers := 0
  for (name,rows) in fixtures do
    let units := lagUnits rows
    let e := table rows
    let mut differ := 0
    for a in lagAtoms do
      let expected := a.value units
      let t := ofLag a
      if name == otherSiteDuplicate && a.key.isSome then
        if t.value e != expected then differ := differ + 1
        if t.normalize.value e != t.value e then
          tally := tally.add s!"lag {name} {repr a} (atom)" 0 0 1
      else
        tally := tally.add s!"lag {name} {repr a}" expected (t.value e) (t.normalize.value e)
      if ({t with mass := {sample := t.sample}} : MomentStatTerm).value e != expected then
        windowMassDiffers := windowMassDiffers + 1
    if differ > 0 then changed := changed ++ [(name,differ)]
  return (tally,changed,windowMassDiffers)

/-! ### Atom identity: samples and masses never alias -/

def aliasChecks : List (String × Bool) :=
  let rows : MomentStatTerm := { outer := .singleton, inner := .all, left := [], right := [] }
  let windows : MomentStatTerm := { rows with sample := .windows [0] 2 [], mass := {sample := .windows [0] 2 []} }
  let lagged : MomentStatTerm := { rows with sample := .windows [0] 2 [1], mass := {sample := .windows [0] 2 [1]} }
  let twoLags (ls : List Nat) : MomentStatTerm := { rows with outer := .keys [1,0], sample := .windows [0,1] 2 ls, mass := {sample := .windows [1,0,0] 2 ls} }
  let weighted : MomentStatTerm := { outer := .keys [0], inner := .all, left := [⟨0,0⟩], right := [], mass := {sample := .rows, weight := some 1} }
  let unweighted : MomentStatTerm := { weighted with mass := {sample := .rows} }
  let lagMass : MomentStatTerm := { outer := .keys [0], inner := .all, left := [⟨0,0⟩], right := [], sample := .windows [0] 2 [1], mass := {sample := .rows} }
  [("raw count ≠ current-slot window count", rows.normalize != windows.normalize),
   ("lags {} ≠ lags {1}", windows.normalize != lagged.normalize),
   ("unweighted pooled intercept reduces to a row moment", unweighted.normalize == .row .rows [⟨0,0⟩]),
   ("weighted intercept does not cancel", weighted.normalize != .row .rows [⟨0,0⟩]),
   ("window sample with raw-row mass does not cancel", lagMass.normalize != .row lagMass.sample [⟨0,0⟩]),
   ("outer singleton with weight stays normalized",
     ({ rows with mass := {sample := .rows, weight := some 1} } : MomentStatTerm).normalize matches .diagonal ..),
   ("outer singleton: the inner group does not change the atom",
     ({ rows with inner := .keys [0], mass := {sample := .rows, weight := some 1} } : MomentStatTerm).normalize ==
       ({ rows with mass := {sample := .rows, weight := some 1} } : MomentStatTerm).normalize),
   ("lags [2,1,1] and [1,2] give the same atom", (twoLags [2,1,1]).normalize == (twoLags [1,2]).normalize),
   ("columns [1,0] and [0,1] give the same atom",
     ({ twoLags [1] with outer := .keys [0,1], sample := .windows [1,0] 2 [1] } : MomentStatTerm).normalize ==
       (twoLags [1]).normalize),
   ("valid: window offsets in the lag set", (ofLag ⟨none,.none,[0],[2]⟩).valid),
   ("invalid: offset on raw rows", !({ rows with left := [⟨0,1⟩] } : MomentStatTerm).valid),
   ("invalid: offset outside the lag set", !({ lagged with left := [⟨0,2⟩] } : MomentStatTerm).valid)]

end MomentTermExperiment

open MomentTermExperiment in
#eval show IO Unit from do
  let report (label : String) (t : Tally) : IO Nat := do
    IO.println s!"- {label}: {t.checked} checks, {t.nonzero} nonzero, {t.mismatches.length} mismatches"
    for m in t.mismatches.take 5 do IO.println s!"    {m}"
    return t.mismatches.length
  let mut failures := 0
  failures := failures + (← report "pair terms" pairChecks)
  match windowChecks with
  | .error e => IO.println s!"- grouped windows: FAILED {e}"; failures := failures + 1
  | .ok t => failures := failures + (← report "grouped windows" t)
  let (lag,changed,windowMass) := lagChecks
  failures := failures + (← report "lag-one atoms" lag)
  IO.println s!"  keyed atoms on '{otherSiteDuplicate}' are left out above; fixtures where the term differs from the old lag code: {changed}"
  unless changed.all (·.1 == otherSiteDuplicate) do failures := failures + 1
  IO.println s!"  counting mass over windows instead of raw rows differs on {windowMass} checks"
  for (name,ok) in aliasChecks do
    IO.println s!"- {name}: {ok}"
    unless ok do failures := failures + 1
  IO.println s!"failures: {failures}"

#print axioms OpenDP.MomentStatTerm.ofPair_value
#print axioms OpenDP.MomentStatTerm.normalize_sound
#print axioms OpenDP.MomentStatRequest.terms_sound
#print axioms OpenDP.MomentPairRequest.toTerms_value
