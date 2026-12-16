import OpenDP.Transformations.MomentPairProgram

open OpenDP
open scoped BigOperators

set_option warningAsError true

structure RegressionRow where
  person : Nat
  site : Nat
  t : Rat
  x : Rat
  y : Rat

private def regressionFixture : Array RegressionRow :=
  #[⟨0,0,-1,2,1⟩,⟨0,1,0,1,2⟩,⟨0,0,1,2,4⟩,
    ⟨1,0,-1,0,3⟩,⟨1,1,2,1,1⟩,⟨2,1,1,1,2⟩,⟨2,0,2,0,-2⟩,⟨2,1,0,3,1⟩]

-- The privacy partition is the outer list. The supplied person labels
-- belong to the independent reference, not to the compiler's key fields.
private def regressionUnits (rows : Array RegressionRow) : List (List MomentPairObservation) :=
  (List.range 3).filterMap fun p =>
    let us := (rows.filter (fun r => r.person == p)).toList.map fun r =>
      ⟨fun _ => r.site,fun j => if j = 0 then r.x else if j = 1 then r.t else r.y⟩
    if us.isEmpty then none else some us

private def regressionNative (rows : Array RegressionRow) :
    List (List (Vector Nat 1 × Array FloatArray)) :=
  (List.range 3).filterMap fun p =>
    let us := (rows.filter (fun r => r.person == p)).toList.map fun r =>
      (Vector.ofFn (fun _ => r.site),
       #[⟨#[momentDecodeRat r.x]⟩,⟨#[momentDecodeRat r.t]⟩,⟨#[momentDecodeRat r.y]⟩])
    if us.isEmpty then none else some us

private def regressionFieldDomain : MomentFieldDomain := ⟨#[⟨1,3,false⟩,⟨1,2,false⟩,⟨1,4,false⟩]⟩

private def regressionFeatures : Array (MomentFieldIndex regressionFieldDomain) :=
  #[⟨⟨0,by decide⟩,⟨0,by decide⟩⟩,⟨⟨1,by decide⟩,⟨0,by decide⟩⟩,⟨⟨2,by decide⟩,⟨0,by decide⟩⟩]

private def regressionDomain : MomentGroupedDomain (Vector Nat 1) :=
  momentDatasetDomain (momentDatasetDomain {row := regressionFieldDomain} 3 false) 3 false

-- An independent dense definition of K, Q, T and D. No symbolic products,
-- grouping executor, normalized atoms or compiler decisions are reused.
private def denseRegression (rows : Array RegressionRow) : Array Rat := Id.run do
  let same (a : Fin 5) (i j : Fin rows.size) : Bool :=
    if a.val < 3 then rows[i.val].person == rows[j.val].person
    else if a.val = 3 then rows[i.val].site == rows[j.val].site else i == j
  let K (a : Fin 5) (i j : Fin rows.size) : Rat :=
    if same a i j then
      if a.val = 1 then rows[i.val].t+rows[j.val].t
      else if a.val = 2 then rows[i.val].t*rows[j.val].t else 1
    else 0
  let Q (a : Fin 5) (i j : Fin rows.size) : Rat :=
    K a i j / ((Finset.univ.filter (fun k => same a i k)).card : Rat)
  let W (i : Fin rows.size) (j : Fin 4) : Rat :=
    if j.val = 0 then 1 else if j.val = 1 then rows[i.val].x
    else if j.val = 2 then rows[i.val].t else rows[i.val].y
  let mut out := #[]
  for a in List.ofFn (fun i : Fin 5 => i) do
    for l in List.ofFn (fun i : Fin 4 => i) do
      for r in List.ofFn (fun i : Fin 4 => i) do
        out := out.push (∑ i, ∑ j, W i l * Q a i j * W j r)
  for a in List.ofFn (fun i : Fin 5 => i) do
    for b in List.ofFn (fun i : Fin 5 => i) do
      out := out.push (∑ i, ∑ j, Q a i j * K b j i)
  return out

-- Public grouping expressions and covariance basis terms generate every
-- logical coordinate in the specified order. The compiler is not told
-- any identities or which coordinates may be dropped.
#eval show IO Unit from do
  let w : List (List Nat) := [[],[0],[1],[2]]
  let cs : List MomentPairComponent :=
    [⟨.privacyUnit,[(1,[],[])]⟩,
     ⟨.privacyUnit,[(1,[],[1]),(1,[1],[])]⟩,
     ⟨.privacyUnit,[(1,[1],[1])]⟩,
     ⟨.key 0,[(1,[],[])]⟩,
     ⟨.singleton,[(1,[],[])]⟩]
  let requests := momentPairRegressionRequests w cs
  let some layout := compileMomentPairViews? requests
    | throw (IO.userError "symbolic compiler rejected its proposal")
  unless requests.size == 105 && layout.physical.size == 46 do
    throw (IO.userError s!"Unexpected dimensions: {requests.size}, {layout.physical.size}")
  unless (certifyMomentPairView? layout.physical requests[0]! [(0,2)]).isNone do
    throw (IO.userError "incorrect decoder was accepted")
  let some program := compileMomentReduction? regressionDomain (some 1) (fun k j => k[j]?.getD 0) regressionFeatures layout
    | throw (IO.userError "joint program rejected the bounded fixture")
  let some tx := program.toTransformation?
    | throw (IO.userError "joint transformation rejected the bounded fixture")
  let some invalidLayout := compileMomentPairViews? #[[⟨.key 1,.all,[],[],1⟩]]
    | throw (IO.userError "invalid-layout diagnostic did not compile")
  unless (compileMomentReduction? regressionDomain (some 1) (fun k j => k[j]?.getD 0) regressionFeatures invalidLayout).isNone do
    throw (IO.userError "out-of-range private key index was accepted")
  -- Under ideal unit-variance coordinate noise, the two count views
  -- have equal, perfectly correlated noise and a zero-variance difference.
  let loading (i : Nat) (j : Fin layout.physical.size) : Rat :=
    if h : i < requests.size then
      ((layout.views ⟨i,h⟩).weights.map (fun w => if w.1 = j then w.2 else 0)).sum
    else 0
  let varCount := ∑ j, (loading 64 j)^2
  let covCount := ∑ j, loading 64 j * loading 104 j
  unless decide (0 < varCount) && covCount == varCount &&
      (∑ j, (loading 64 j-loading 104 j)^2) == 0 do
    throw (IO.userError "shared-count ideal covariance is incorrect")
  let radius (d : Nat) : Rat := tx.map d
  let original := (tx.eval (regressionNative regressionFixture)).data.toList
  unless original.length == layout.physical.size &&
      decide (radius 1 > radius 0) && radius 2 == 2*radius 1-radius 0 do
    throw (IO.userError "incorrect joint transformation map")
  for rows in #[] :: regressionFixture :: (List.range 3).map
      (fun p => regressionFixture.filter (fun r => r.person != p)) do
    let us := regressionUnits rows
    let d := momentPairProtectedData us
    let reference := denseRegression rows
    let physical := layout.protectedEncoding us
    let native := (tx.eval (regressionNative rows)).data.toList
    unless (tx.eval (regressionNative rows).reverse).data.toList == native do
      throw (IO.userError "joint encoding depends on protected record order")
    let some nativeRat := native.mapM decodeFloat
      | throw (IO.userError "nonfinite joint encoding")
    unless native.length == layout.physical.size &&
        decide ((List.zipWith (fun q v => (q-v)^2) nativeRat physical.toArray.toList).sum ≤ (radius 0 / 2)^2) do
      throw (IO.userError "joint numerical certificate failed")
    unless rows.isEmpty || rows.size == regressionFixture.size ||
        decide (floatVectorCost 2 original native ≤ (radius 1)^2) do
      throw (IO.userError "joint edit bound failed")
    for i in List.ofFn (fun j : Fin requests.size => j) do
      let r := requests[i.val]
      let view := layout.views i
      let decoded := (view.weights.map (fun (j,q) => q*physical[j.val])).sum
      unless r.value d == reference[i.val]! && r.protectedValue us == reference[i.val]! &&
          decoded == reference[i.val]! do
        throw (IO.userError s!"Incorrect logical coordinate {i.val}")
    let u (i : Fin requests.size) := ((i.val % 7 : Nat) : Rat)-3
    let contrast := ∑ i, u i*reference[i.val]!
    let adjoint (j : Fin layout.physical.size) : Rat :=
      ∑ i : Fin requests.size, u i*((layout.views i).weights.map
        (fun w => if w.1 = j then w.2 else 0)).sum
    unless contrast == ∑ j, adjoint j*physical[j.val] do
      throw (IO.userError "incorrect decoded contrast")
  let dense := denseRegression regressionFixture
  unless dense.toList.drop 80 == [8,8,7/2,13/3,3,8,31,15,11/3,3,
      7/2,15,133/6,25/6,29/6,3,5/2,5/2,8,2,8,8,12,8,8] do
    throw (IO.userError "dense fixture does not match the handoff D matrix")
  let yy (v : Array Rat) := (List.range 5).map fun a => v[16*a+15]!
  unless yy dense == [74/3,26/3,29/6,18,40] &&
      yy (denseRegression (regressionFixture.filter (fun r => r.person != 0))) ==
        [25/3,-16/3,11/6,35/6,19] do
    throw (IO.userError "dense fixture does not match the handoff T[y,y] entries")
