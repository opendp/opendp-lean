import OpenDP
import OpenDP.Transformations.MomentLagPair
import OpenDP.Transformations.MomentJoint
import OpenDP.Measurements.MixedCovariance
import OpenDP.Measurements.MomentFitPlan

open OpenDP OpenDP.Dynamic
open scoped BigOperators

set_option warningAsError true

-- An unweighted product can supply a weighted sum, but not its distinct mass.
private def weightedSum : FitSummaryLayout := ⟨[[(0,0)]],[],some (1,0),none,[.featureSums]⟩
private def productSummary : FitSummaryLayout := ⟨[[(1,0),(0,0)]],[],none,some 4,[.mass,.featureSums]⟩

example : ((productSummary.selection? weightedSum).map (·.indices.map Fin.val)) = some [0] := by native_decide
example : (productSummary.selection? { weightedSum with blocks := [.mass,.featureSums] }).isNone := by native_decide
example : (productSummary.selection? { weightedSum with blocks := [.featureSquares] }).isNone := by native_decide

private def modelSpecRoles : Option Bool := do
  let y : LinearFieldRef := (0,0)
  let x : LinearFieldRef := (1,0)
  let g : LinearFieldRef := (2,0)
  let e : LinearFieldRef := (3,0)
  let z : LinearFieldRef := (4,0)
  let w : LinearFieldRef := (5,0)
  let scalar : L2FloatRowDomain := ⟨1,4,false⟩
  let fields : MomentFieldDomain := ⟨#[scalar,scalar,⟨1,2,false⟩,scalar,scalar,⟨1,4,true⟩]⟩
  let d := momentDatasetDomain fields 8 true
  let factor := some (⟨[⟨2,"g",["a","b","other"],0,2⟩]⟩ : FitFactorSet)
  let raw : LinearFitDesign := ⟨[y],[[g],[x,x],[g,x],[x,g]],true,none,true⟩
  let model : LinearModelSpec := ⟨raw,factor⟩
  let .leastSquares ls false ← model.bind? d .response | none
  let .leastSquares shifted true ← model.bind? d (.offset z) | none
  let .instrumental reduced structural ← model.bind? d (.instrumental [e] [z] false) | none
  let weightedSpec := {model with design := {raw with weight := some w}}
  let weighted ← weightedSpec.bindDesign? d
  let .leastSquares weightedShift true ← weightedSpec.bind? d (.offset z) | none
  return ls.val.design.terms == [[(6,1)],[(6,2)],[x,x],[x,(6,0)],[x,(6,1)],[x,(6,2)]] &&
    shifted.val.design.responses == [y,z] && shifted.val.design.terms == ls.val.design.terms &&
    reduced.val.design.responses == [e,y] && !reduced.val.design.responseGram &&
    reduced.val.design.terms == ls.val.design.terms ++ [[z]] &&
    structural.val.design.terms == ls.val.design.terms ++ [[e]] &&
    weighted.val.publicMass.isNone && ls.val.publicMass == some 8 &&
    weightedShift.val.design.weight == some w &&
    (weightedSpec.bind? d (.instrumental [e] [z] false)).isNone &&
    (model.bind? d (.offset y)).isNone && (model.bind? d (.offset g)).isNone &&
    (model.bind? d (.instrumental [e] [z,z] false)).isNone &&
    (model.bind? d (.instrumental [e] [x] false)).isNone &&
    (model.bind? d (.instrumental [e] [g] false)).isNone

#guard modelSpecRoles == some true

private def ivHeaderChecks : Bool := Id.run do
  let config (header : List Nat) := Value.product (.mk .natList header) (.mk .natList [3,0,4,0])
  let some (.instrumental [(3,0)] [(4,0)] true, none) := linearModelConfig? (config [8,1]) true
    | return false
  return (linearModelConfig? (config [8]) true).isNone && (linearModelConfig? (config [8,0]) true).isNone

#guard ivHeaderChecks

private def personInterceptSolverChecks : Option Bool := do
  let counts ← PersonInterceptCounts.bind? 8 3
  let coefficients (rp ri : Rat) :=
    let fit := counts.solve rp ri
    (fit.person,fit.residual,fit.boundary)
  return (PersonInterceptCounts.bind? 8 0).isNone &&
    (PersonInterceptCounts.bind? 8 8).isNone &&
    coefficients 2 (5/2) == (17/80,1/10,false) &&
    coefficients 2 1 == (3/16,0,true) &&
    coefficients 0 8 == (0,64/73,true) &&
    coefficients (-1) (-1) == (0,0,true)

#guard personInterceptSolverChecks == some true

private def centeringMassChecks : Option Bool := do
  let fields : MomentFieldDomain := ⟨#[⟨1,4,false⟩,⟨1,4,false⟩,⟨1,4,true⟩]⟩
  let d := momentDatasetDomain fields 8 true
  let ordinary : LinearFitLayout := ⟨d,⟨[(0,0)],[[(1,0)]],true,none,false⟩⟩
  let weighted := {ordinary with design := {ordinary.design with weight := some (2,0)}}
  let origin := {weighted with design := {weighted.design with intercept := false}}
  let multivariate := {ordinary.design with responses := [(0,0),(2,0)]}
  let summary : FitSummary := {
    mass := some (1/2)
    featureSums := some #[1/2]
    responseSums := some #[1]
    featureGram := some #[#[2]]
    featureResponse := some #[#[3]] }
  let [row] ← ordinary.fitSummary? summary [0] | none
  let [grouped] ← ordinary.fitSummary? summary [0] (exactMass := true) | none
  let [weight] ← weighted.fitSummary? summary [0] | none
  let absent := {summary with mass := none}
  let [throughOrigin] ← origin.fitSummary? absent [0] | none
  let slope := fun (f : LinearFitState) => (f.coefficients[0]!)[0]!
  return ordinary.valid && weighted.valid && ordinary.publicMass == some 8 && weighted.publicMass.isNone &&
    weighted.design.eligible .leastSquares && weighted.design.eligible .offset &&
    !weighted.design.eligible .instrumental && !weighted.design.eligible .panel &&
    !weighted.design.eligible .covariance && !multivariate.eligible .offset && !multivariate.eligible .panel &&
    (slope row - 10/7).abs < 1e-12 && (slope grouped - 4/3).abs < 1e-12 &&
    slope weight == slope grouped && slope throughOrigin == 1.5 && !absent.hasNonpositiveMass &&
    (weighted.fitSummary? absent [0]).isNone &&
    ([0,-1] : List Rat).all (fun mass =>
      let bad := {summary with mass := some mass}
      bad.hasNonpositiveMass && (weighted.fitSummary? bad [0]).isNone &&
      (weighted.condition? bad none true).isNone && (ordinary.fitSummary? bad [0] (exactMass := true)).isSome)

#guard centeringMassChecks == some true

private def translatedTermReadChecks : Bool := Id.run do
  let x : LinearFieldRef := (0,0)
  let y : LinearFieldRef := (1,0)
  let target : LinearTerm := [x,y,x]
  let translated := normalizeLinearTerm [y,x,y]
  let index := FitTermIndex.build [normalizeLinearTerm [y,x],translated,translated]
  let swap : LinearFieldRef → Option LinearFieldRef := fun r =>
    if r == x then some y else if r == y then some x else none
  return ((index.translate? swap target).map (·.slot.val)) == some 1 &&
    (index.translate? swap [x,(2,0)]).isNone &&
    (index.translate? swap [x,y,y]).isNone

#guard translatedTermReadChecks

structure RegressionRow where
  person : Nat
  site : Nat
  t : Rat
  x : Rat
  y : Rat
  slot : Nat := 0

private def regressionFixture : Array RegressionRow :=
  #[⟨0,0,-1,2,1,0⟩,⟨0,1,0,1,2,1⟩,⟨0,0,1,2,4,2⟩,
    ⟨1,0,-1,0,3,0⟩,⟨1,1,2,1,1,3⟩,⟨2,1,1,1,2,2⟩,⟨2,0,2,0,-2,3⟩,⟨2,1,0,3,1,1⟩]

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
private def denseRegression (rows : Array RegressionRow) (components : Nat := 5) : Array Rat := Id.run do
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

private def twoLayout (sites : Array (Array Nat)) : Array RegressionRow :=
  (List.range 2 |>.flatMap fun p => (List.range 5).map fun slot =>
    ⟨p,(sites[p]!)[slot]!,slot, (#[1,2,0,3,1] : Array Rat)[slot]!,
      (#[1,-2,4,0,2] : Array Rat)[slot]!,slot⟩).toArray

private def layoutA := twoLayout #[#[0,0,1,1,0],#[1,1,0,0,1]]
private def layoutB := twoLayout #[#[0,1,0,0,1],#[1,0,1,1,0]]

#eval show IO Unit from do
  let a := denseRegression layoutA 6
  let b := denseRegression layoutB 6
  let d (i j : Nat) := 96 + 6*i+j
  let different := (List.range a.size).filter fun i => a[i]! != b[i]!
  unless a.size == 132 && denseRegression layoutA == denseRegression layoutB &&
      different == [d 3 5,d 5 3] &&
      (a[d 3 5]!,b[d 3 5]!,a[d 5 3]!,b[d 5 3]!) == (8/5,4/5,8,4) do
    throw (IO.userError "two-layout covariance reference is incorrect")

private def design : List (List Nat) := [[],[0],[1],[2]]

private def components : List MomentPairComponent :=
  [⟨.equality .privacyUnit,[(1,[],[])]⟩,
   ⟨.equality .privacyUnit,[(1,[],[1]),(1,[1],[])]⟩,
   ⟨.equality .privacyUnit,[(1,[1],[1])]⟩,
   ⟨.equality (.key 0),[(1,[],[])]⟩,
   ⟨.equality .singleton,[(1,[],[])]⟩]

-- Public grouping expressions and covariance basis terms generate every
-- logical coordinate in the specified order. The compiler is not told
-- any identities or which coordinates may be dropped.
#eval show IO Unit from do
  let some requests := (momentPairRegressionRequests design components).mapM fun
      | .equality r => some r
      | .lag _ => none
    | throw (IO.userError "unexpected lag request")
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


private def lagUnits (rows : Array RegressionRow) : List (List MomentLagRow) :=
  (List.range 3).filterMap fun p =>
    let us := (rows.filter (fun r => r.person == p)).toList.map fun r =>
      (r.slot,⟨fun _ => r.site,fun j => if j = 0 then r.x else if j = 1 then r.t else r.y⟩)
    if us.isEmpty then none else some us

#eval show IO Unit from do
  let requests := momentPairRegressionRequests design (components ++ [⟨.lagOne,[(1,[],[])]⟩])
  let ordinary := requests.filterMap fun | .equality r => some r | _ => none
  let lag := requests.filterMap fun | .lag r => some r | _ => none
  let some ordinaryLayout := compileMomentPairViews? ordinary | throw (IO.userError "equality layout")
  let some lagLayout := compileMomentLagViews? lag | throw (IO.userError "lag layout")
  let invalid : MomentLagRequest := [(1,⟨some 0,.none,[],[]⟩)]
  unless (certifyMomentLagView? #[invalid] [(1,⟨some 0,.key,[],[]⟩)] [(0,1)]).isNone &&
      (certifyMomentLagView? #[invalid] [(1,⟨none,.none,[],[]⟩)] [(0,1)]).isNone &&
      (certifyMomentLagView? #[[(1,⟨none,.none,[0],[1]⟩)]]
        [(1,⟨none,.none,[1],[0]⟩)] [(0,1)]).isNone do
    throw (IO.userError "invalid temporal alias")
  let d (i j : Nat) := 96 + 6*i+j
  let dense := denseRegression regressionFixture 6
  unless (dense.toList.drop 80).take 16 == [8,11,4,12,11,14,5,18,4,5,4,3,12,18,3,16] &&
      (dense.toList.drop (d 5 0)) == [8,8,4,2,0,8] &&
      ((List.range 6).map fun i => dense[d i 5]!) == [8/3,8/3,4/3,1/2,0,8] do
    throw (IO.userError "lag reference across the ragged fixture is incorrect")
  let deleted := (List.range 3).map fun p => regressionFixture.filter (fun r => r.person != p)
  let check (rows : Array RegressionRow) :=
    let ref := denseRegression rows 6
    (ref[95]!,ref[d 5 3]!,ref[d 3 5]!)
  unless deleted.map check == [(-4,2,2/3),(16,2,2/3),(20,0,0)] do
    throw (IO.userError "ragged fixture deletion reference is incorrect")
  let duplicate := regressionFixture.push ⟨0,1,0,0,0,1⟩
  unless check duplicate == (-4,2,2/5) do
    throw (IO.userError "different-site duplicate reference is incorrect")
  for rows in [layoutA,layoutB,regressionFixture,regressionFixture.reverse,duplicate,#[]] ++ deleted do
    let us := lagUnits rows
    let ordinaryUnits := us.map (List.map Prod.snd)
    let reference := denseRegression rows 6
    let mut a := 0
    let mut b := 0
    for i in [:requests.size] do
      let exact := match requests[i]?.getD (.equality []) with
        | .equality r => r.protectedValue ordinaryUnits
        | .lag r => momentLagRequestValue r us
      let decoded :=
        match requests[i]?.getD (.equality []) with
        | .equality _ =>
          if h : a < ordinary.size then
            ((ordinaryLayout.views ⟨a,h⟩).weights.map (fun (j,q) =>
              q*ordinaryLayout.physical[j.val].protectedValue ordinaryUnits)).sum
          else 0
        | .lag _ =>
          if h : b < lag.size then
            ((lagLayout.views ⟨b,h⟩).weights.map (fun (j,q) =>
              q*momentLagRequestValue lagLayout.physical[j.val] us)).sum
          else 0
      unless exact == reference[i]! && decoded == exact do
        throw (IO.userError s!"incorrect covariance coordinate {i}")
      match requests[i]?.getD (.equality []) with
      | .equality _ => a := a+1
      | .lag _ => b := b+1

private def unitBox : MomentFieldDomain := ⟨#[⟨1,1,false⟩,⟨1,1,false⟩,⟨1,1,false⟩]⟩

private def unitBoxIndices : List (MomentFieldIndex unitBox) :=
  [⟨⟨0,by decide⟩,⟨0,by decide⟩⟩,⟨⟨1,by decide⟩,⟨0,by decide⟩⟩,⟨⟨2,by decide⟩,⟨0,by decide⟩⟩]

#eval show IO Unit from do
  let some b := certifyJointDeficit? unitBox unitBoxIndices (by decide) (by decide) (1/8) (1/4)
    | throw (IO.userError "exact dyadic fixture was rejected")
  let terms := b.terms.toArray
  let logical := (jointLogicalTerms unitBoxIndices true).toArray
  let row : Array FloatArray := #[⟨#[1]⟩,⟨#[0]⟩,⟨#[0]⟩]
  let some t := makeCertifiedFieldBlocks? unitBox 1 [b] false
    | throw (IO.userError "deficit program failed to lower")
  let z ← match (t.eval [row]).data.mapM decodeFloat with
    | some zs => pure zs
    | none => throw (IO.userError "nonfinite deficit result")
  unless b.sqBound == 10 && b.replacementSqBound == 40 &&
    z == #[1,0,0,0,0,0,7/4,5/4,-1/2,-1/2] do
    throw (IO.userError "incorrect mass/square encoding")
  let inverse : Array (List (Nat × Rat)) := #[
    [(6,11/20),(7,3/20),(8,3/20),(9,3/20)],
    [(6,3/20),(7,93/140),(8,13/140),(9,13/140)],
    [(6,3/20),(7,13/140),(8,93/140),(9,13/140)],
    [(6,3/20),(7,13/140),(8,13/140),(9,93/140)]]
  for k in [:4] do
    let some term := logical[6+k]? | throw (IO.userError "missing logical coordinate")
    let some weights := inverse[k]? | throw (IO.userError "missing inverse")
    unless (certifyMomentLinearView? terms term weights).isSome &&
      momentDecodeSparse? z weights == some (if k < 2 then 1 else 0) do
      throw (IO.userError "incorrect rational inverse")
    unless (certifyMomentLinearView? terms term ((6,1/1024) :: weights)).isNone do
      throw (IO.userError "incorrect inverse coefficient was accepted")

private def precisionFields (x : Rat) : MomentFieldDomain := ⟨#[⟨1,x,false⟩,⟨1,3,false⟩]⟩

private def precisionIndices (x : Rat) : Array (MomentFieldIndex (precisionFields x)) :=
  #[⟨⟨0,by simp [precisionFields]⟩,⟨0,by change (0 : Nat) < 1; decide⟩⟩,
    ⟨⟨1,by simp [precisionFields]⟩,⟨0,by change (0 : Nat) < 1; decide⟩⟩]

#eval show IO Unit from do
  let domain (x : Rat) : MomentGroupedDomain Nat :=
    momentDatasetDomain (momentDatasetDomain {row := precisionFields x} 8 false) 16 false
  let row (l r : List Nat) : MomentPairRequest := [⟨.singleton,.all,l,r,1⟩]
  let pooled := [row [] [],row [0] [],row [1] [],row [0] [0],row [0] [1]].toArray
  let personXX : MomentPairRequest := [⟨.privacyUnit,.all,[0],[0],1⟩]
  -- The same operands do not make a row product interchangeable with
  -- a product of person sums divided by that person's occupied mass.
  unless (certifyMomentPairView? pooled personXX [(3,1)]).isNone &&
      (certifyMomentPairView? #[personXX] pooled[3]! [(0,1)]).isNone do
    throw (IO.userError "incompatible person and row normalization aliased")
  let requests ← (momentPairRegressionRequests [[],[0],[1]]
    [⟨.equality .privacyUnit,[(1,[],[])]⟩,⟨.equality .singleton,[(1,[],[])]⟩]).mapM fun
      | .equality r => pure r
      | .lag _ => throw (IO.userError "unexpected lag")
  let key (k _ : Nat) := k
  let full : List (Nat × Array FloatArray) := List.replicate 8 (0,#[⟨#[1]⟩,⟨#[3]⟩])
  for (logical,width,energy) in [(pooled,5,21*8^2),(requests,10,193*8^2+1)] do
    let some layout := compileMomentPairViews? logical | throw (IO.userError "precision layout")
    let some bound := momentPairEnergy? (domain 1) (some 1) key (precisionIndices 1) layout.physical.toList
      | throw (IO.userError "precision energy")
    let exact := (layout.protectedEncoding [(full.map (momentPairLift key (precisionIndices 1)))]).toArray
    let some t := (compileMomentReduction? (domain 1) (some 1) key (precisionIndices 1) layout).bind
        MomentDatasetProgram.toTransformation? | throw (IO.userError "precision transformation")
    let eval (u : List (List (Nat × Array FloatArray))) : FloatArray := t.eval u
    let radius (d : Nat) : Rat := t.map d
    unless layout.physical.size == width && bound.sqBound == energy &&
        (exact.map (·^2)).toList.sum == energy &&
        (eval [[],full.take 3]).data == (eval [full.take 3]).data &&
        (floatVectorCost 2 (eval []).data.toList (eval [full.take 3]).data.toList) ≤ (radius 1)^2 do
      throw (IO.userError "incorrect grouped radius or empty/ragged release")
  let terms : List MomentPairRequest := [row [0] [1],[⟨.privacyUnit,.key 0,[0],[1],-2⟩]]
  let some zero := momentPairEnergy? (domain 0) (some 1) key (precisionIndices 0) terms
    | throw (IO.userError "zero-bound precision energy")
  unless zero.sqBound == 0 do
    throw (IO.userError "zero endpoint bound incorrect")
  for (g,h) in [(MomentPairGroup.key 0,.all),(.all,.key 0),(.key 0,.key 0),(.all,.all)] do
    let requests : List MomentPairRequest := [[⟨g,h,[0],[1],1⟩]]
    let some shared := momentPairEnergy? (domain 1) (some 1) key (precisionIndices 1) requests
      | throw (IO.userError "shared-key energy")
    let some sharedZero := momentPairEnergy? (domain 0) (some 1) key (precisionIndices 0) requests
      | throw (IO.userError "zero shared-key energy")
    unless shared.sqBound == (3*8*1*3)^2 && shared.rangeSqBound > shared.sqBound &&
        sharedZero.sqBound == 0 do
      throw (IO.userError "incorrect shared-key product bound")

namespace MixedCovarianceTests

private def close (a b : Array Float) : Bool :=
  a.size == b.size && (a.zipWith (fun x y => decide ((x-y).abs < 1e-8)) b).all id

-- Weighted loss: on the PSD boundary the block minimizes
-- 2(t-1)^2 + 4(t-2)^2. A one-shot Frobenius projection gives 3/2 instead.
private def constrainedCheck : Option Bool := do
  let d : Array (Array Rat) := #[#[1,0,0,0,0],#[0,2,0,0,0],#[0,0,1,0,0],
    #[0,0,0,1,0],#[0,0,0,0,2]]
  let feasible ← fitMixedCovariance? [2] true d #[2,2,2,3,-1]
  let constrained ← fitMixedCovariance? [2] true d #[1,4,1,3,-1]
  let singular ← fitMixedCovariance? [] true #[#[1,1],#[2,2]] #[1,2]
  let stopped ← fitMixedCovariance? [2] true d #[2,2,2,3,-1] 0
  return feasible.parameters.any (close #[2,1,2,3,-0.5]) && !feasible.boundary &&
    constrained.parameters.any (close #[5.0/3,5.0/3,5.0/3,3,-0.5]) && constrained.boundary &&
    singular.rank == 1 && singular.parameters.isNone && stopped.rank == 5 && stopped.parameters.isNone

#guard constrainedCheck == some true

-- Independent projection onto v ≥ 2|h| under the original loss.
#guard (fitMixedCovariance? [] true #[#[1,0],#[0,1]] #[0,5]).any
  (fun result => result.boundary && result.parameters.any (close #[2,1]))

end MixedCovarianceTests

-- An out-of-range sparse view must not saturate or invalidate another view
-- on the same finite physical draw. Exact accumulation also allows cancellation
-- of terms that would overflow if rounded individually.
private def sparseOverflowIsolation : Bool := Id.run do
  let m := Float.ofBits 0x7fefffffffffffff
  let z : FloatArray := ⟨#[m,1]⟩
  let bits := fun (rows : List (List (Nat × Rat))) =>
    (momentDecodeSparseRows? z rows).map (fun v => v.data.map Float.toBits)
  let slots := momentDecodeSparseSlots? z [[(0,2)],[(1,1)],[(0,2),(1,1),(0,-2)]]
  return (slots.map (fun v => v.data.map Float.toBits) ==
      some #[momentUnavailableSlot.toBits,Float.toBits 1,Float.toBits 1]) &&
    momentSlotValid momentUnavailableSlot && (decodeFloat momentUnavailableSlot).isNone &&
    (momentDecodeSparseSlots? ⟨#[momentUnavailableSlot,1]⟩ [[(1,1)]]).isNone &&
    (bits [[(1,1)]] == some #[Float.toBits 1]) &&
    (bits [[(0,2)]]).isNone &&
    (bits [[(0,2),(1,1),(0,-2)]] == some #[Float.toBits 1]) &&
    (bits [[(1,1)],[(0,1)]] == some #[Float.toBits 1,m.toBits])

#guard sparseOverflowIsolation

-- Only a valid decoded draw may survive an unavailable reconstruction.
open OpenDP.Dynamic in
private def retainedStrictFailure : Bool := Id.run do
  let solve := fun _ => none
  let finish := fitAfterNoise (.mk .nat 7) ⟨2,#[[(0,1),(1,1)],[(0,1)]]⟩ solve
  let small : Float := 1.0 / 18014398509481984.0
  let good := Value.mk .f64Array ⟨#[1.,small]⟩
  let bad := Value.mk .f64Array ⟨#[1.,momentUnavailableSlot]⟩
  match finish true good, finish false good, finish true bad with
  | .optional (some (.product (.optional none) (.product (.optional (some (.product tag stats))) draw))),
      .optional none, .optional none =>
    tag.as .nat == some 7 && (stats.as .f64Array).any (fun v => v.data == #[1.,1.]) &&
      (draw.as .f64Array).any (fun v => v.data.map Float.toBits == #[Float.toBits 1.,small.toBits]) &&
      -- The exact difference of the two decoder rows is lost in the rounded cache.
      ((draw.as .f64Array).bind (MomentReleaseLayout.rounded? ⟨2,#[[(1,1)]]⟩)).any
        (fun v => v.data.map Float.toBits == #[small.toBits])
  | _,_,_ => false

#guard retainedStrictFailure

open OpenDP.Dynamic in
private def rowReleaseSlotChecks : Option Bool := do
  let d := momentDatasetDomain (⟨#[⟨1,4,false⟩,⟨1,4,false⟩,⟨1,4,false⟩]⟩ : MomentFieldDomain) 4 false
  let layout (ys : List LinearFieldRef) : LinearFitLayout := ⟨d,⟨ys,[[(0,0)]],false,none,false⟩⟩
  let tag (ys : List LinearFieldRef) : FitPlanLayout := ⟨.linear (layout ys),none,none⟩
  let both := tag [(1,0),(2,0)]
  let wanted := tag [(2,0)]
  let other := tag [(1,0)]
  let c : FitConsumers := ⟨none,[⟨layout [(1,0),(2,0)],.leastSquares 0,none,none,false⟩],false⟩
  let joint ← c.jointLayout?
  let jointReader ← joint.summaryReader?
  let penalties := Value.mk .f64Array ⟨#[0.]⟩
  let space ← makeSpace .momentRows d 7
  let extra := linearTermsValue []
  let narrow ← ffiMakeFitLayout space (fitPlanLayoutValue wanted) extra
  let specs (y : LinearFieldRef) := Value.product (.mk .natList [0,0,0])
    (.product (.list #[]) (.list #[.product (linearDesignValue (layout [y]).design) (.mk .float 0)]))
  let wantedSpecs := specs (2,0)
  let otherSpecs := specs (1,0)
  let checks ← [(fitPlanLayoutValue both,both.summaryReader),(jointFitLayoutValue joint,jointReader)].mapM
    fun (schema,reader) => do
      let keep ← reader.select wanted
      let slots := (Array.range reader.width).map fun i =>
        if keep.any (fun j => j.val == i) then (2 : Float) else momentUnavailableSlot
      let release (v : Array Float) := Value.product schema (.mk .f64Array ⟨v⟩)
      let source := release slots
      let projected ← ffiProjectRetainedFit none none source (fitPlanLayoutValue wanted) 0
      let plan ← ffiMakeFitLayout space schema extra
      let _ ← fitPostprocess? plan wantedSpecs
      let scale := Float.toBits 1.
      let _ ← ffiMakeCheckedFit plan wantedSpecs scale 1 0
      let _ ← ffiMakeFitMomentRelease narrow scale
      let .rounded root ← bindFitRoot? plan | none
      let draw := Value.mk .f64Array ⟨Array.replicate root.release.physicalWidth 2.⟩
      let decoded ← ffiDecodeFitMomentRelease plan draw
      let .optional (some fitted) := (← checkedFitPostprocess? plan wantedSpecs scale 0) true draw | none
      let sameCache (v : Value) := do
        let .optional (some cache) ← v.first | none
        let tag ← cache.first
        return ((← tag.first).as .natList, (← (← cache.second).as .f64Array).data.map Float.toBits,
          (← (← v.second).as .f64Array).data.map Float.toBits)
      let cached ← sameCache decoded
      let fittedCache ← sameCache (← fitted.second)
      let checkedRefit p v specs := ffiRefitRetainedFit (some p) none v specs none 0 1 0
      let explicit ← checkedRefit plan source wantedSpecs
      let logical ← ffiRefitRetainedFit none (some space) source wantedSpecs none 0 1 0
      let good ← ffiRefitRetainedFit none none source (fitPlanLayoutValue wanted) (some penalties) 0 0 0
      let visible ← projected.first
      let projectedFit ← ffiRefitRetainedFit none none visible (fitPlanLayoutValue wanted) (some penalties) 0 0 0
      let bound ← bindRoundedFitRelease? source
      let (indices,values) ← bound.read? (.inl wanted) some
      let slope v := do
        let .list #[fit] := v | none
        let state ← linearState? (← fit.second)
        return state.coefficients
      return cached == fittedCache && keep.map Fin.val == indices && values == #[2.,2.] &&
        (ffiMakeCheckedFit narrow otherSpecs scale 1 0).isNone &&
        (ffiMakeCheckedFit plan (.mk .nat 0) scale 1 2).isNone &&
        (ffiMakeCheckedFit plan (.mk .nat 0) scale 1 3).isNone &&
        slope good == some #[#[1.]] && slope good == slope projectedFit &&
        (explicit.second.bind slope) == some #[#[1.]] && (logical.second.bind slope) == some #[#[1.]] &&
        (ffiRefitRetainedFit none (some space) visible otherSpecs none 0 1 0).isNone &&
        (fitPostprocess? narrow otherSpecs).isNone &&
        (checkedRefit narrow (release (slots.map fun _ => 2.)) otherSpecs).isNone &&
        (checkedRefit plan visible otherSpecs).isNone &&
        (projectRoundedFit? (fitPlanLayoutValue other) source).isNone &&
        (refitRoundedLinear? (fitPlanLayoutValue other) source penalties).isNone &&
        (ffiRefitRetainedFit none none source (fitPlanLayoutValue wanted) none 0 0 0).isNone &&
        (bindRoundedFitRelease? (release (slots.push 0))).isNone &&
        (bindRoundedFitRelease? (release (slots.map fun _ => Float.ofBits 0x7ff0000000000000))).isNone
  return checks.all id

#guard rowReleaseSlotChecks == some true

open OpenDP.Dynamic in
private def fitRowBlockIsolation : Option Bool := do
  let d := momentDatasetDomain (⟨#[⟨1,4,false⟩,⟨1,4,false⟩]⟩ : MomentFieldDomain) 4 false
  let l : LinearFitLayout := ⟨d,⟨[(1,0)],[[(0,0)]],true,none,false⟩⟩
  let clipped : FitPlanLayout := ⟨.linear l,some ⟨1,#[0],#[1]⟩,none⟩
  let plain : FitPlanLayout := ⟨.linear l,none,none⟩
  let blocks := [FitRowBlock.single clipped, .single plain]
  let schema := fitRowBlocksValue blocks
  let space ← makeSpace .momentRows d 7
  let p ← ffiMakeFitLayout space schema (linearTermsValue [])
  let (_,reader,_,width,decoder) ← checkedFitRowBlocks? p
  let [a,b] ← blocks.mapM compileFitRowBlock? | none
  let wire : MomentInputSchema := ⟨[1,1],[],[]⟩
  let batch ← MomentBatch.decode? wire 3 ⟨#[1.,2.,-0.,1.,2.,4.]⟩ ByteArray.empty none
  let spaceBatch ← makeSpace .momentBatch (.rows d wire) 7
  let indexed ← ffiMakeFitLayout spaceBatch schema (linearTermsValue [])
  let (_,wb,db) ← fitPlanRows? indexed
  let legacy ← (p.invoke (.mk .momentRows batch.rows)).toOption.bind (·.as .f64Array)
  let packed ← (indexed.invoke (.mk .momentBatch batch)).toOption.bind (·.as .f64Array)
  let sameMap := ([0,1,2] : List Nat).all fun k =>
    let left : Rat := a.program.map k
    let right : Rat := b.program.map k
    let expected := momentSqrtUpper (left^2 + right^2)
    let distance := Value.mk .nat k
    ((p.map distance).toOption.bind (·.as .radius)) == some expected &&
      ((indexed.map distance).toOption.bind (·.as .radius)) == some expected
  let bad ← reader.select clipped
  let good ← reader.select plain
  let slots := (Array.range reader.width).map fun i =>
    if good.any (fun j => j.val == i) then (2 : Float) else momentUnavailableSlot
  let release := Value.product schema (.mk .f64Array ⟨slots⟩)
  let selected ← projectRoundedFit? (fitPlanLayoutValue plain) release
  let selected ← selected.first
  let kept ← (← selected.second).as .f64Array
  let otherDomain := momentDatasetDomain d.vector.elementDomain 5 false
  let incompatible : FitPlanLayout := { plain with source := .linear { l with domain := otherDomain } }
  let mixed := fitRowBlocksValue [.single clipped,.single incompatible]
  return !(bad.any (fun i => good.contains i)) && kept.data.all (· == 2.) &&
    sameMap && wb == width && db == decoder && packed.data.map Float.toBits == legacy.data.map Float.toBits &&
    width == a.decoder.physicalWidth + b.decoder.physicalWidth && decoder.length == slots.size &&
    (projectRoundedFit? (fitPlanLayoutValue clipped) release).isNone &&
    (projectRoundedFit? (fitPlanLayoutValue clipped) selected).isNone &&
    (ffiMakeFitLayout space mixed (linearTermsValue [])).isNone

#guard fitRowBlockIsolation == some true

open OpenDP.Dynamic in
private def groupedReleaseSlotChecks : Option Bool := do
  let d := momentDatasetDomain (⟨#[⟨1,4,false⟩,⟨1,4,false⟩]⟩ : MomentFieldDomain) 4 false
  let fixed : LinearFitLayout := ⟨d,⟨[(1,0)],[[(0,0)]],false,none,false⟩⟩
  let panel : GroupedLinearLayout := ⟨⟨.linear fixed,none,none⟩,[1],[],2,1,7,none⟩
  let pooled := {panel with panel := 0}
  let l := groupedLinearTag panel
  let p := groupedLinearTag pooled
  let penalties := Value.mk .f64Array ⟨#[0.]⟩
  let slots := #[2.,4.,momentUnavailableSlot,1.]
  let release := Value.product l (.mk .f64Array ⟨slots⟩)
  let projected ← ffiProjectRetainedFit none none release p 0
  let direct ← ffiRefitRetainedFit none none release p (some penalties) 0 0 0
  let indirect ← refitRoundedLinear? p (← projected.first) penalties
  let panelResults ← refitRoundedLinear? l release penalties
  let slope (v : Value) := do
    let state ← linearState? (← v.second)
    return state.coefficients
  let .list #[first] := direct | none
  let .list #[second] := indirect | none
  let .list #[.optional (some pool),.optional none,.optional none] := panelResults | none
  return slope first == some #[#[2.]] && slope first == slope second && slope pool == slope first &&
    (projectRoundedFit? l release).isNone &&
    (refitRoundedLinear? l (← projected.first) penalties).isNone &&
    (projectRoundedFit? (fitPlanLayoutValue panel.base) release).isNone &&
    (bindRoundedFitRelease? (.product l (.mk .f64Array ⟨slots.push 0⟩))).isNone &&
    (bindRoundedFitRelease? (.product l (.mk .f64Array ⟨slots.set! 2 (Float.ofBits 0x7ff0000000000000)⟩))).isNone

#guard groupedReleaseSlotChecks == some true

-- The optional-row reader isolates missing coordinates; the adjoint combines
-- aliased weights before taking a norm (here one physical coordinate cancels).
#guard groupedPanelRead? [[(1,1)], []] (fun i => if i == 1 then some 7 else none) == some #[7,0]
#guard (groupedPanelRead? [[(0,1)], [(1,1)]] (fun i => if i == 1 then some 7 else none)).isNone
#guard momentSparseAdjointEnergy #[[(0,99)],[(0,2),(1,3)],[(0,-1),(1,1)],[(1,99)]] #[1,2] 1 == 25

namespace PackedMomentTests
open OpenDP.Dynamic

private def wordBytes (xs : List UInt64) : ByteArray :=
  xs.foldl (fun b w => (List.range 8).foldl (fun b i => b.push (w >>> (8*i).toUInt64).toUInt8) b) ByteArray.empty

private def fields : MomentFieldDomain := ⟨#[⟨1,4,false⟩,⟨1,16,false⟩]⟩
private def schema : MomentInputSchema := ⟨[1,1],[.equality,.index],[]⟩
private def numbers : FloatArray := ⟨#[0,0,1,1,2,4,4,16]⟩
private def fixtureSites : Array UInt64 := #[2^53,2^53+1,2^53+1,2^53]
private def fixtureAux : Array UInt64 := #[257,2,19,9]
private def keys := wordBytes (fixtureSites.toList ++ fixtureAux.toList)

private def fixtureBatch? (order : Array Nat) (offsets : Option ByteArray) : Option MomentBatch :=
  MomentBatch.decode? schema 4 ⟨order.flatMap fun i => #[numbers[2*i]!,numbers[2*i+1]!]⟩
    (wordBytes ((order.map (fixtureSites[·]!)).toList ++ (order.map (fixtureAux[·]!)).toList)) offsets
private def offsets := wordBytes [0,2,4]
private def design : LinearFitDesign := ⟨[(1,0)],[[(0,0)]],true,none,true⟩

private def unpack (p : Packed) (v : Value) := (p.invoke v).toOption.bind (·.as .f64Array)
private def mapAt (p : Packed) (k : Nat) := (p.map (.mk .nat k)).toOption.bind (·.as .radius)

-- Test oracle: dense rational elimination on the normalized atom coefficient
-- matrix. This does not use the planner's pivot proposals or decoder weights.
private def equalitySymbolicRank (requests : Array MomentPairRequest) : Nat := Id.run do
  let terms := requests.map (·.terms 1)
  let atoms := (terms.toList.flatten.map Prod.snd).eraseDups
  let mut matrix := terms.toList.map fun r => atoms.map fun a =>
    ((r.filter (·.2 == a)).map Prod.fst).sum
  let mut rank := 0
  for _ in atoms do
    if let some pivot := matrix.find? (fun row => row.head! != 0) then
      let lead := pivot.head!
      matrix := (matrix.erase pivot).map fun row =>
        row.tail.zipWith (fun x y => x - (row.head! / lead) * y) pivot.tail
      rank := rank + 1
    else
      matrix := matrix.map List.tail
  return rank

private def mixedBasisStructure : Option Bool := do
  let row := momentDatasetDomain ({row := fields} : MomentKeyedRowDomain (List Nat)) 2 false
  let d := momentDatasetDomain row 3 false
  let s ← makeSpace .momentBatch (.units d schema) 7
  let b ← fixtureBatch? #[0,1,2,3] (some offsets)
  let run (group mask : Nat) (slopes : List (List (Nat × Nat))) := do
    let spec := Value.list #[.list #[.product (.mk .nat group) (linearTermsValue slopes)], .list #[.mk .natList [0]]]
    let p ← ffiMakeMixedFitLayout s (linearDesignValue design) spec (.mk .float 1.) (2*mask).toUInt8
    let (tag,width,rows) ← fitPlanRows? p
    let layout ← readMixedFitLayout? tag
    let logical := mixedEqualityRequests (← layout.workload? 2)
    let z ← unpack p (.mk .momentBatch b)
    if equalitySymbolicRank logical != width || rows.length != logical.size || z.size != width then none
    else return (p,width,z.data.map Float.toBits,rows,logical)
  let (person,w,z,r,logical) ← run 0 0 [[],[(0,0)]]
  let (full,fw,fz,fr,fullLogical) ← run 0 7 [[],[(0,0)]]
  let (site,sw,_,sr,_) ← run 1 0 [[]]
  let (joint,jw,_,jr,_) ← run 1 7 [[]]
  return logical == fullLogical && w == fw && z == fz && r == fr &&
    [0,1,2].all (fun k => mapAt person k == mapAt full k) &&
    sw == 10 && jw == 13 && jr.length == sr.length + 3 &&
    (mixedPanelSelection? site 2).isNone && (mixedPanelSelection? joint 7).isSome

#guard mixedBasisStructure == some true

-- A domain-specific identity, not an identity over unrestricted pair atoms.
private theorem pairValue_oneRowPerUnit {n : Nat} (d : MomentPairData n)
    (one : Function.Injective d.unit) (l r : List Nat) :
    momentPairValue d .privacyUnit .all l r = momentPairRow d (l++r) := by
  unfold momentPairValue momentPairRow
  apply Finset.sum_congr rfl
  intro i _
  have mass : momentPairMass d .privacyUnit i = 1 := by
    have e : Finset.univ.filter (fun j : Fin n => d.unit j = d.unit i) = {i} := by
      ext j
      simp [one.eq_iff]
    unfold momentPairMass
    change (((Finset.univ.filter (fun j : Fin n => d.unit j = d.unit i)).card : Nat) : Rat) = 1
    simp [e]
  rw [Finset.sum_eq_single i]
  · simp [MomentPairGroup.at,mass,momentPairProduct_append]
  · intro j _ hj
    simp [MomentPairGroup.at,show d.unit i ≠ d.unit j from fun he => hj (one he).symm]
  · simp

private def capOnePairCost : Option Bool := do
  let row : MomentKeyedRowDomain (List Nat) := {row := fields}
  let d cap := momentDatasetDomain (momentDatasetDomain row cap false) 4 false
  let pooled : MomentPairRequest := [⟨.singleton,.all,[0],[0],1⟩]
  let person : MomentPairRequest := [⟨.privacyUnit,.all,[0],[0],1⟩]
  let run cap (requests : Array MomentPairRequest) := do
    let work : PersonFitEqualityWorkload (d cap) := ⟨.rows,.unkeyed,requests,none⟩
    let (program,rows) ← work.compile?
    return (← packIndexedFitUnits? program schema, rows)
  let (one,_) ← run 1 #[pooled]
  let (both,rows) ← run 1 #[pooled,person]
  let (two,twoRows) ← run 2 #[pooled,person]
  let singletons ← fixtureBatch? #[0,1,2,3] (some (wordBytes [0,1,2,3,4]))
  let pairs ← fixtureBatch? #[0,1,2,3] (some offsets)
  let read1 ← momentDecodeSparseRows? (both.eval singletons) rows
  let read2 ← momentDecodeSparseRows? (two.eval pairs) twoRows
  let distance : Nat := 1
  let r1 : Rat := one.map distance
  let r2 : Rat := both.map distance
  return equalitySymbolicRank #[pooled,person] == 2 &&
    (one.eval singletons).size == 1 && (both.eval singletons).size == 2 &&
    read1.data == #[21.,21.] && read2.data == #[21.,18.5] && decide (r1 < r2)

#guard capOnePairCost == some true

private def repeatedPriorityAlias : Option Bool := do
  let row := momentDatasetDomain ({row := fields} : MomentKeyedRowDomain (List Nat)) 2 false
  let d := momentDatasetDomain row 3 false
  let make (requests : Array MomentPairRequest) (ids : List Nat) := do
    let work : PersonFitEqualityWorkload d := ⟨.rows,.unkeyed,requests,some (.priority ids 2)⟩
    let (program,rows) ← work.compile?
    return (← packIndexedFitUnits? program schema,rows)
  let pool : MomentPairRequest := [⟨.singleton,.all,[0],[0],1⟩]
  let person : MomentPairRequest := [⟨.privacyUnit,.all,[0],[0],1⟩]
  let (t, rows) ← make #[pool,person] [0]
  -- Two named consumers request the very same priority coordinate. Reorder
  -- their reads and require both aliases to undo the same single gain.
  let (u, repeated) ← make #[person,pool,pool] [1,2]
  let b ← fixtureBatch? #[0,1,2,3] (some offsets)
  let a := t.eval b
  let z := u.eval b
  let values ← momentDecodeSparseRows? z repeated
  let sameMap (k : Nat) : Bool :=
    let a : Rat := t.map k
    let b : Rat := u.map k
    a == b
  return a.size == 2 && a.data.map Float.toBits == z.data.map Float.toBits &&
    repeated == [rows[1]!,rows[0]!,rows[0]!] &&
    rows[0]!.map Prod.snd == [1/2] && values.data == #[18.5,21.,21.] && [0,1,2].all sameMap

#guard repeatedPriorityAlias == some true

-- One covariance model uses lagged fixed features and current-row site
-- membership. Duplicate predecessor slots remove the window, not the person.
private def laggedSiteMoments : Option Bool := do
  let row := momentDatasetDomain (⟨fields,some (.key 1 5)⟩ : MomentKeyedRowDomain (List Nat)) 4 false
  let d := momentDatasetDomain row 3 false
  let calendar ← momentPersonCalendar? d
  let w : MomentWindow := ⟨[1],by decide,by decide⟩
  let refs : Array (MomentWindowField calendar.domain.row w) :=
    #[⟨⟨0,by change 0 < fields.fields.size; decide⟩,1,by decide⟩,
      ⟨⟨1,by change 1 < fields.fields.size; decide⟩,0,by decide⟩]
  let align := calendar.groupedWindowMap w refs false
  let key (site t : Nat) (x y : Float) := ([2^54+site,t],#[⟨#[x]⟩,⟨#[y]⟩])
  let people := [[key 7 2 4. 3.,key 6 0 0. 16.,key 8 1 1. 1.],
    [key 6 0 2. 16.,key 7 1 3. 5.,key 8 2 0. 7.],
    [key 6 0 1. 16.,key 7 0 1. 16.,key 8 1 2. 16.,key 7 3 3. 16.]]
  let expected := [[key 8 1 0. 1.,key 7 2 1. 3.], [key 7 1 2. 5.,key 8 2 3. 7.], []]
  let space ← makeSpace .momentShared align.outputDomain 7
  let blocks := Value.list #[.product (.mk .nat 1) (linearTermsValue [[]])]
  let slots := Value.list #[.mk .natList [0]]
  let model ← ffiMakeMixedFitLayout space (linearDesignValue design) (.list #[blocks,slots]) (.mk .float 1.) 0
  let tx := packTransformation ⟨.momentShared,.symmetric⟩ ⟨.momentShared,.symmetric⟩ align
  let joined ← (tx.chain model).toOption
  let released ← unpack joined (.mk .momentSharedGroups people)
  let manual ← unpack model (.mk .momentSharedGroups expected)
  let (_,_,rows) ← fitPlanRows? model
  let header := Value.product (.mk .natList [1]) (.mk .natList [0,1,1,0])
  let root := Value.mk .nat 0
  let request := Value.list #[blocks,slots,header]
  let packedSpace ← makeSpace .momentBatch (.units d schema) 7
  let logicalSpace ← makeSpace .momentShared d 7
  let build s request := ffiMakeMixedFitLayout s (linearDesignValue design) request (.mk .float 1.) 0
  let p ← build packedSpace request
  let pLogical ← build logicalSpace request
  let (_,_,indexedRows) ← fitPlanRows? p
  let _ ← ffiMakeCheckedFit p root (Float.toBits 1000.) 1 2
  let wrong := Value.list #[blocks,slots,.product (.mk .natList [2]) (.mk .natList [0,1,1,0])]
  let laggedResponse := Value.list #[blocks,slots,.product (.mk .natList [1]) (.mk .natList [0,1,1,1])]
  let laggedAxes := Value.list #[.product (.mk .nat 1) (linearTermsValue [[],[(0,0)]])]
  let target h := Value.list #[linearDesignValue design,blocks,.mk .bool false,h]
  let wrongSupport := Value.product (.mk .natList [2]) (.mk .natList [0,2,1,0])
  let bare := Value.list #[linearDesignValue design,blocks,.mk .bool false]
  let flat := people.flatten
  let numbers : FloatArray := ⟨(flat.flatMap fun r => r.2.toList.flatMap (·.data.toList)).toArray⟩
  let lanes := wordBytes (([0,1] : List Nat).flatMap fun j => flat.map fun r => r.1[j]!.toUInt64)
  let batch ← MomentBatch.decode? schema flat.length numbers lanes (some (wordBytes [0,3,6,10]))
  -- Both sample blocks measure row count, but raw rows must not alias
  -- complete windows (even when the requested monomial is identical).
  let count : MomentPairRequest := [⟨.singleton,.all,[],[],1⟩]
  let rawWork : PersonFitEqualityWorkload d := ⟨.rows,.unkeyed,#[count],none⟩
  let windowWork : PersonFitEqualityWorkload d := { rawWork with support := .windows calendar w refs }
  let (rawProgram,rawRows) ← rawWork.compile?
  let (windowProgram,windowRows) ← windowWork.compile?
  let width (p : IndexedPersonMoments d) := some p.program.width
  let rawBlock ← MomentWorkloadBlock.bind? width rawProgram rawRows.toArray
  let windowBlock ← MomentWorkloadBlock.bind? width windowProgram windowRows.toArray
  let joinedBlocks ← rawBlock.append? width (fun a b => some (a.append b)) windowBlock
  let both := joinedBlocks.program
  let joinedCounts ← both.program.toTransformationWithEval?
  let packedCounts ← packIndexedFitUnits? both schema
  let counts := packedCounts.eval batch
  let decoded ← momentDecodeSparseRows? counts joinedBlocks.decoder.rows.toList
  let residualLag := momentPairT ⟨.lagOne,[(1,[],[])]⟩ [] []
  let sameRaw : MixedFitWorkload := ⟨#[],#[.equality count,residualLag,.equality count],none⟩
  let (lagPlan,lagRows) ← sameRaw.compileRaw? d
  let [firstLagRead,lagRead,lastLagRead] := lagRows | none
  let lagPacked ← packIndexedFitUnits? lagPlan schema
  let lagDraw := lagPacked.eval batch
  let indexed ← unpack p (.mk .momentBatch batch)
  let logical ← unpack pLogical (.mk .momentSharedGroups people)
  let .optional (some fit) ← ffiRefitRetainedFit (some p) none root root (some (.mk .f64Array indexed)) 0 2 0 | none
  let linear ← linearState? (← (← fit.first).second)
  let panel ← ffiMakeMixedFitLayout packedSpace (linearDesignValue design) request (.mk .float 1.) 14
  let z ← unpack panel (.mk .momentBatch batch)
  let .product (.optional (some _)) (.optional (some (.list #[_,_,_]))) ←
    ffiRefitRetainedFit (some panel) none root root (some (.mk .f64Array z)) 0 2 7 | none
  let projected ← ffiMixedPanelProjection panel (.mk .f64Array z) 2
  let tagged ← projected.first
  let tag ← tagged.first
  let l ← readGroupedLinearTag? tag
  let plain := groupedLinearTag { l with window := none }
  let changed := groupedLinearTag { l with window := some ⟨5,[2],[(0,2),(1,0)]⟩ }
  let penalties := Value.mk .f64Array ⟨#[0.]⟩
  let panelSpec := Value.product (.mk .nat 7) (.product (.mk .natList [1])
    (.list #[.mk .natList [2],.mk .natList [3]]))
  let split := Value.list #[blocks,slots,header,.product (linearDesignValue design) panelSpec]
  let composed ← build packedSpace split
  let composedLogical ← build logicalSpace split
  let combined ← unpack composed (.mk .momentBatch batch)
  let combinedLogical ← unpack composedLogical (.mk .momentSharedGroups people)
  let combinedRoot ← bindMixedRelease? composed
  let rawPanel ← combinedRoot.rawPanel
  let _ ← ffiMakeCheckedFit composed root (Float.toBits 1000.) 1 2
  let projectedRaw ← ffiMixedPanelProjection composed (.mk .f64Array combined) 2
  let rawPanelView ← readGroupedLinearTag? (← (← projectedRaw.first).first)
  let actual := align.eval people
  return actual.map (List.map Prod.fst) == expected.map (List.map Prod.fst) &&
    decoded.data == #[10.,4.] && firstLagRead == lastLagRead && !lagRead.isEmpty &&
    -- An out-of-range raw read would land in the window block after append.
    (MomentWorkloadBlock.bind? width rawProgram #[[(rawProgram.program.width,1)]]).isNone &&
    (rawBlock.append? width (fun a _ => some a) windowBlock).isNone &&
    lagDraw.data.map Float.toBits == (lagPlan.program.compute people).val.map Float.toBits &&
    (sameRaw.compileWindow? calendar w refs).isNone &&
    (temporalEqualityWorkload? calendar w refs .rows [[]]).isNone &&
    (temporalEqualityWorkload? calendar w refs (.windows []) [[]]).isNone &&
    counts.data.map Float.toBits ==
      (joinedCounts.val.eval people).data.map Float.toBits &&
    both.program.radiusSq == rawProgram.program.radiusSq + windowProgram.program.radiusSq &&
    both.program.errorSq == rawProgram.program.errorSq + windowProgram.program.errorSq &&
    rows == indexedRows && released.data.map Float.toBits == manual.data.map Float.toBits &&
    indexed.data.map Float.toBits == manual.data.map Float.toBits && logical.data.map Float.toBits == indexed.data.map Float.toBits &&
    (build packedSpace wrong).isNone && (build packedSpace laggedResponse).isNone &&
    (build packedSpace (.list #[laggedAxes,root,header])).isNone &&
    (ffiProjectRetainedFit (some p) none root (target header) 2).isSome &&
    (ffiProjectRetainedFit (some p) none root (target wrongSupport) 2).isNone &&
    (ffiProjectRetainedFit (some p) none root bare 2).isNone &&
    (ffiProjectRetainedFit (some p) (some packedSpace) root (target header) 3).isNone &&
    (ffiProjectRetainedFit none none root (target header) 2).isNone &&
    (ffiProjectRetainedFit (some p) none tagged tag 0).isNone &&
    linear.coefficients == #[#[2.]] && linear.intercept == #[1.] &&
    l.window == some ⟨5,[1],[(0,1),(1,0)]⟩ && rawPanel.window.isNone && rawPanelView.rowCap == 4 &&
    combined.data.map Float.toBits == combinedLogical.data.map Float.toBits &&
    (combined.data.extract 0 indexed.size).map Float.toBits == indexed.data.map Float.toBits &&
    (ffiRefitRetainedFit (some composed) none (target header) (target header)
      (some (.mk .f64Array combined)) 0 2 2).isNone &&
    (refitRoundedLinear? tag tagged penalties).isSome &&
    (refitRoundedLinear? plain tagged penalties).isNone &&
    (projectRoundedFit? changed tagged).isNone &&
    (ffiRefitRetainedFit (some panel) none (target header) (target header) (some (.mk .f64Array z)) 0 2 2).isNone &&
    [0,1,2].all (fun i => mapAt joined i == mapAt model i && mapAt p i == mapAt model i)

#guard laggedSiteMoments == some true

private def windowFactorIdentity : Bool :=
  let current : FitFactor := ⟨0,"g",["a","b","other"],0,2⟩
  let lagged := {current with column := 1, name := "lag(g, 1)"}
  let pairs := [(2,0),(2,1)]
  mixedWindowFactors? pairs (some ⟨[current,lagged]⟩) == some (some ⟨[{current with column := 2,name := "2"}]⟩) &&
    (mixedWindowFactors? pairs (some ⟨[current,{lagged with other := 1}]⟩)).isNone &&
    (mixedWindowFactors? [(2,0)] (some ⟨[current,lagged]⟩)).isNone

#guard windowFactorIdentity

private def unitParity (gain : Float) (emptyUnit interleaved : Bool) : Option Bool := do
  let row := momentDatasetDomain ({row := fields} : MomentKeyedRowDomain (List Nat)) 2 false
  let d := momentDatasetDomain row 3 false
  let sp ← makeSpace .momentShared d 7
  let sb ← makeSpace .momentBatch (.units d schema) 7
  let bs := Value.list #[.product (.mk .nat 1) (linearTermsValue [[]])]
  let build s := ffiMakeMixedFitLayout s (linearDesignValue design) (.list #[bs,.list #[.mk .natList [0]]]) (.mk .float gain) 14
  let old ← build sp
  let packed ← build sb
  let order := if interleaved then #[0,2,1,3] else #[0,1,2,3]
  let source := #[([0],#[⟨#[0.]⟩,⟨#[0.]⟩]), ([1],#[⟨#[1.]⟩,⟨#[1.]⟩]),
                  ([1],#[⟨#[2.]⟩,⟨#[4.]⟩]), ([0],#[⟨#[4.]⟩,⟨#[16.]⟩])]
  let b ← fixtureBatch? order (some (if emptyUnit then wordBytes [0,2,2,4] else offsets))
  let logical := [[source[order[0]!]!,source[order[1]!]!],[source[order[2]!]!,source[order[3]!]!]]
  let z ← unpack packed (.mk .momentBatch b)
  let legacy ← unpack old (.mk .momentSharedGroups
    (if emptyUnit then logical.take 1 ++ [[]] ++ logical.drop 1 else logical))
  let (tag,_,rows) ← fitPlanRows? packed
  let layout ← readMixedFitLayout? tag
  let slotParity ← if gain == 1 && !emptyUnit && !interleaved then do
    let oldTag := Value.product (.mk .natList [11,0]) (← tag.second)
    let implicitKeys := Value.product (.mk .natList [13,0,7]) (← tag.second)
    let index := layout.slotIndex
    let covariance := rows.toArray.extract 0 index.width
    let draw ← z.data.mapM decodeFloat
    let slots ← covariance.mapM (momentDecodeSparse? draw)
    let noisy := draw.mapIdx fun i v => v + (i+1 : Nat)/(2^60 : Rat)
    let perturbed ← covariance.mapM (momentDecodeSparse? noisy)
    let fit ← layout.fit? perturbed covariance (some (1/8))
    let report ← fit.covariance
    let reorder := {layout with blocks := [], fixed := { layout.fixed with
      design := { layout.fixed.design with intercept := false } }}
    let narrow ← layout.select? reorder
    return (readMixedFitLayout? oldTag).isNone && (readMixedFitLayout? implicitKeys).isNone && index.width == 16 &&
      index.tSlot 0 0 1 == index.tSlot 0 1 0 &&
      slots[index.dSlot 0 1]? == some 2 && slots[index.dSlot 1 0]? == some 4 &&
      narrow == [9,10,11,15] && report.parameters.isSome
    else pure true
  let workload ← layout.workload? 2
  let (planned,_,selected) ← mixedPanelSelection? packed 7
  let expected ← (← planned.requests?).mapM fun r => do
    let i ← mixedPairIndex? (mixedEqualityRequests workload) r
    rows[i]?
  let between ← ffiMixedPanelProjection packed (.mk .f64Array z) 4
  let stats ← (← (← between.first).second).as .f64Array
  let projectAndRefit (draw : FloatArray) (mask : UInt8) := do
    let tagged ← (← ffiMixedPanelProjection packed (.mk .f64Array draw) mask).first
    refitRoundedLinear? (← tagged.first) tagged (.mk .f64Array ⟨#[0.]⟩)
  let .list panel ← projectAndRefit z 6 | none
  let slope (states : Array Value) (i : Nat) : Option Float := do
    let .optional (some state) ← states[i]? | none
    let fit ← linearState? (← state.second)
    (← fit.coefficients[0]?)[0]?
  let overflowOK ← if gain == 0.5 then do
    let (_,betweenRows) ← planned.panelView? 2
    let preserved ← betweenRows.flatten.mapM fun (i,_) => selected[i]?
    let preserve := preserved.flatten.map Prod.fst
    let (i,_) ← (selected.take planned.pooled.width).flatten.find? fun (i,q) => 1 < |q| && !preserve.contains i
    let large := Float.ofBits 0x7fefffffffffffff
    let draw : FloatArray := ⟨z.data.set! i large⟩
    let .list states ← projectAndRefit draw 5 | none
    let .optional none ← states[0]? | none
    let root := Value.mk .nat 0
    let joint ← ffiRefitMixedRelease packed (.mk .f64Array draw) 0 root root 5
    let .optional (some (.list combined)) ← joint.second | none
    let .list panelOnly ← ffiRefitRetainedFit (some packed) none root root
      (some (.mk .f64Array draw)) 0 4 5 | none
    let .optional none ← combined[0]? | none
    let .optional none ← panelOnly[0]? | none
    let bad := Value.mk .f64Array ⟨draw.data.set! i momentUnavailableSlot⟩
    let .product (.optional none) (.optional none) ← ffiRefitMixedRelease packed bad 0 root root 5 | none
    return slope states 1 == slope panel 1 && (slope states 1).isSome &&
      slope combined 1 == slope states 1 && slope panelOnly 1 == slope states 1 &&
      (ffiMixedPanelProjection packed bad 5).isNone
    else pure true
  return slotParity && overflowOK && z.data.map Float.toBits == legacy.data.map Float.toBits && z.size == 13 &&
    selected == expected.toList && stats.data.toList.drop 3 == (if interleaved then [14.5,46.5,152.5] else [18.5,60.5,200.5]) &&
    slope panel 0 == some (if interleaved then 53/13 else 5) &&
    slope panel 1 == some (if interleaved then 13/3 else 19/5) &&
    [0,1,2].all (fun k => mapAt packed k == mapAt old k) &&
    [0,1,2,3].all (fun i => b.discreteAt? i 1 == some (fixtureAux[order[i]!]!).toNat) &&
    b.discreteAt? 0 0 == some (2^54) && b.discreteAt? 1 0 == some (2^54+2)

-- Equality lanes and factor positions are independently decoded, even
-- when unrelated IDs and invalid factor positions share one fallback level.
private def packedTupleParity (offsets : List UInt64) : Option Bool := do
  let row := momentDatasetDomain ({row := fields} : MomentKeyedRowDomain (List Nat)) 4 false
  let d := momentDatasetDomain row 4 false
  let s ← MomentInputSchema.ofCodes? [1,1] [0,0,2,1,2]
  let b ← MomentBatch.decode? s 4 numbers (wordBytes (
    [2^53,2^53+1,2^53,0x8000000000000000] ++
    [0x7fffffffffffffff,0x7fffffffffffffff,0x7fffffffffffffff,0xffffffffffffffff] ++
    [99,0xffffffffffffffff,0,1] ++ [100,2,31,0] ++ [2,1,0,9])) (some (wordBytes offsets))
  let f : FitFactor := ⟨0,"site",["a","other"],0,1⟩
  let g : FitFactor := ⟨1,"arm",["base","other","active"],0,1⟩
  let slots := [[0,1],[1]]
  let ps ← s.keyProjections? slots
  let keys := (List.range 4).map fun i => (MomentKeyProjection.read? ps.val (fun j => b.keyAt i j 0) 0)
  let request : Array MomentPairRequest := #[[⟨.all,.key 0,[0],[1],1⟩],
    [⟨.privacyUnit,.key 1,[0],[0],1⟩], [⟨.all,.key 0,[0],[1],1⟩]]
  let workload (slots : List (List Nat)) : Option (PersonFitEqualityWorkload d) := do
    let keys ← s.keyProjections? slots
    return ⟨.rows,.grouped keys.val,request,none⟩
  let (program,pv) ← (← workload slots).compile?
  let packed ← packIndexedFitUnits? program s
  let (legacy,lv) ← compileEqualityMoments? d (some 2) (fun k j => k[j]?.getD 0) request true
  let t ← legacy.toTransformation?
  -- Common legacy labeling across all segmentations, deliberately not sorted
  -- in projected-key order. It must not affect final binary64 rounding.
  let coded := b.mapUnitRows fun i => ([[8,4],[2,4],[8,4],[1,0]][i]!,b.fieldsAt i)
  let p := packed.eval b
  let z := t.eval coded
  return p.size == 2 && p.data.map Float.toBits == z.data.map Float.toBits && pv == lv &&
    ([0,1,2] : List Nat).all (fun k => (show Rat from packed.map k) == (show Rat from t.map k)) && keys[0]? == keys[2]? &&
    keys[0]? != keys[1]? && keys[1]? != keys[3]? && keys[0]? != keys[3]? &&
    (List.range 4).map (fun i => b.factorLevel? i 2 f) == [some 1,some 1,some 0,some 1] &&
    (List.range 4).map (fun i => b.factorLevel? i 4 g) == [some 2,some 1,some 0,some 1] &&
    (List.range 4).map (fun i => b.discreteAt? i 3) == [some 100,some 2,some 31,some 0] &&
    (b.factorLevel? 0 0 f).isNone && (b.factorLevel? 0 3 f).isNone && (b.factorLevel? 4 2 f).isNone &&
    ([[[]],[[0,2]],[[3]],[[5]]].all (fun spec => (s.keyProjections? spec).isNone)) &&
    ((workload [[0,1]]).bind PersonFitEqualityWorkload.compile?).isNone

#guard packedTupleParity [0,2,4] == some true && packedTupleParity [0,3,3,4] == some true &&
  packedTupleParity [0,1,1,4] == some true

private def packedLagTupleParity (times offsets : List UInt64) (expected : Float) : Option Bool := do
  let row : MomentKeyedRowDomain (List Nat) := {row := fields, time := some (.key 2 8)}
  let d := momentDatasetDomain (momentDatasetDomain row 4 false) 4 false
  let s ← MomentInputSchema.ofCodes? [1,1] [0,0,1,2]
  let b ← MomentBatch.decode? s 4 ⟨#[3,9,1,1,2,4,4,16]⟩ (wordBytes (
    [2^53,2^53,2^53,0x7fffffffffffffff] ++
    [0xffffffffffffffff,0xffffffffffffffff,0x8000000000000000,0x8000000000000000] ++
    times ++ [0,0,99,0xffffffffffffffff])) (some (wordBytes offsets))
  let pooled := momentLagSymmetricTerm none .none 1 [0] [1]
  let keyed := momentLagSymmetricTerm (some 0) .none 1 [0] [1]
  let byKey := momentLagSymmetricTerm (some 0) .key 1 [0] [1]
  let request := #[keyed,byKey,pooled,keyed]
  let (packed,rows) ← compilePackedLagViews? d s [[0,1]] request
  let p ← momentPersonCalendar? d
  let features := momentReductionFeatures fields
  let l ← compileMomentLagViews? request #[] (momentLagScalarRepresentative (d := p.domain) features)
  let legacy ← compileMomentLagReduction? d features l.physical
  let t ← legacy.toTransformation?
  let common := b.mapUnitRows fun i => ([[7,0],[7,0],[3,0],[4,0]][i]! ++
    [(times[i]!).toNat], b.fieldsAt i)
  let (unkeyed,_) ← compilePackedLagViews? d s [] #[pooled]
  let u := unkeyed.eval b
  let z := packed.eval b
  let projected ← momentDecodeSparseRows? z rows
  return z.data.map Float.toBits == (t.eval common).data.map Float.toBits &&
    rows == (List.ofFn fun i : Fin request.size => (l.views i).weights.map fun (j,q) => (j.val,q)) &&
    ([0,1,2] : List Nat).all (fun k => (show Rat from packed.map k) == (show Rat from t.map k)) &&
    projected.data[0]! == expected && projected.data[3]! == expected && u.size == 1 &&
    u.data[0]!.toBits == projected.data[2]!.toBits &&
    (compilePackedLagViews? d s [] request).isNone &&
    (compilePackedLagViews? d s [[0,2]] request).isNone &&
    (compilePackedLagViews? d {s with discrete := [.equality,.equality,.factor,.index]} [[0,1]] request).isNone &&
    (compilePackedLagViews? d {s with fields := [2,0]} [[0,1]] request).isNone &&
    (compilePackedLagViews? d s [[0,1]] #[[(0,⟨some 1,.none,[0],[1]⟩)]]).isNone

#guard packedLagTupleParity [3,2,4,5] [0,4] 12 == some true &&
  packedLagTupleParity [3,2,2,5] [0,4,4] 0 == some true

private def packedGroupingNeighbors : Option Bool := do
  let s ← MomentInputSchema.ofCodes? [1,1] [0,0,1]
  let before ← MomentBatch.decode? s 4 numbers
    (wordBytes (fixtureSites.toList ++ [7,7,7,7] ++ [1,2,3,4])) (some offsets)
  let after ← MomentBatch.decode? s 5 ⟨#[1.,1.] ++ numbers.data⟩
    (wordBytes ([19] ++ fixtureSites.toList ++ [7,7,7,7,7] ++ [0,1,2,3,4]))
    (some (wordBytes [0,1,3,5]))
  let signature (b : MomentBatch) := b.mapUnitRows fun i =>
    ((List.range 3).map (fun j => b.discreteAt? i j), (b.fieldsAt i).map (·.data.map Float.toBits))
  let row := momentDatasetDomain ({row := fields} : MomentKeyedRowDomain (List Nat)) 2 false
  let d := momentDatasetDomain row 3 false
  let timedRow : MomentKeyedRowDomain (List Nat) := {row := fields, time := some (.key 2 8)}
  let timed := momentDatasetDomain (momentDatasetDomain timedRow 2 false) 3 false
  let zeros ← MomentBatch.decode? s 1 ⟨#[1.,1.]⟩ (wordBytes [0,0,0]) (some (wordBytes [0,1]))
  let lag := #[momentLagSymmetricTerm (some 0) .none 1 [0] [1]]
  -- The swapped rows in the statistical fixture share a site. Distinct site
  -- markers make either a missed row permutation or a missed lane permutation observable.
  let swapped ← MomentBatch.decode? s 4 ⟨#[0,0,2,4,1,1,4,16]⟩
    (wordBytes [257,19,2,9,7,7,7,7,1,3,2,4]) (some offsets)
  let swappedCells := (List.range 4).map fun i =>
    (swapped.numericAt? i 0, swapped.numericAt? i 1, swapped.discreteAt? i 0)
  let compareKeys (slots : List Nat) := do
    let keys ← s.keyProjections? [slots]
    let request : Array MomentPairRequest := #[[⟨.key 0,.key 0,[0],[0],1⟩]]
    let workload : PersonFitEqualityWorkload d := ⟨.rows,.grouped keys.val,request,none⟩
    let (program,rows) ← workload.compile?
    let t ← packIndexedFitUnits? program s
    return fun b => (momentDecodeSparseRows? (t.eval b) rows).map (·.data)
  let parentChild ← compareKeys [0,1]
  let child ← compareKeys [1]
  let member (ds : MomentBatchDomain) (b : MomentBatch) :=
    letI := MomentBatchDomain.memberDecidable ds b
    decide (Domain.member ds b)
  return member (.units d s) before && member (.units d s) after &&
    member (.units d s) zeros && member (.units timed s) zeros &&
    swappedCells == [(some 0.,some 0.,some 514), (some 2.,some 4.,some 38),
      (some 1.,some 1.,some 4), (some 4.,some 16.,some 18)] &&
    (compilePackedLagViews? timed s [[0]] lag).isSome &&
    (compilePackedLagViews? timed s [[3]] lag).isNone &&
    (compilePackedLagViews? timed s [] lag).isNone &&
    (signature after).drop 1 == signature before &&
    -- Each bucket contributes its squared sum divided by its own row count.
    parentChild before == some #[12.5] && child before == some #[12.25] &&
    parentChild after == some #[13.5] && child after == some #[12.8] &&
    (compareKeys [3]).isNone

#guard packedGroupingNeighbors == some true

private def mixedStateBits (state : Value) :
    Option (Array UInt64 × Array (Array UInt64) × Nat × Option (Array UInt64)) := do
  let fit ← linearState? (← (← state.first).second)
  let .list covariance ← state.second | none
  let status ← (← covariance[0]?).as .nat
  let .optional parameters ← covariance[4]? | none
  let bits ← parameters.mapM (fun v => do return (← v.as .f64Array).data.map Float.toBits)
  return (fit.intercept.map Float.toBits,fit.coefficients.map (·.map Float.toBits),status,bits)

private def mixedRead (p : Packed) (physical spec : Value) (scale : UInt64) := do
  let .optional (some state) ← ffiRefitMixedRelease p physical scale (.mk .nat 0) spec 0 | none
  mixedStateBits state

private def mixedRho (p : Packed) (bits : UInt64) : Option Rat := do
  let m ← ffiMakeCheckedFit p (.mk .nat 0) bits 1 2
  let g ← (← (m.map (.mk .nat 1)).toOption).as .guarantee
  return (← g.forward.zcdp).rho

private def packedMixedTupleParity (timed sparse factored : Bool) : Option Bool := do
  let time : Option (MomentTimeAxis (List Nat)) := if timed then some (.key 0 (if sparse then 128 else 3)) else none
  let numericFields (marker : L2FloatRowDomain) : MomentFieldDomain :=
    if factored then ⟨fields.fields.push marker⟩ else fields
  let domain (marker : L2FloatRowDomain) :=
    let row : MomentKeyedRowDomain (List Nat) := {row := numericFields marker,time := time}
    momentDatasetDomain (momentDatasetDomain row 2 false) 4 false
  let raw := domain ⟨0,0,true⟩
  let d := domain ⟨1,1,true⟩
  let s ← MomentInputSchema.ofCodes? (if factored then [1,1,0] else [1,1]) [1,0,0,2]
  let sb ← makeSpace .momentBatch (.units raw s) 7
  let sp ← makeSpace .momentShared d 7
  let factor : FitFactor := ⟨2,"site class",["base","other"],0,1⟩
  let factorDesign (f : FitFactor) := Value.product
    (linearDesignValue {design with terms := [[(0,0)],[(2,0)],[(0,0),(2,0)]]}) (fitFactorValue f)
  let coded := if factored then factorDesign factor else linearDesignValue design
  let block (g : Nat) := Value.product (.mk .nat g) (linearTermsValue [[]])
  -- Logical group 1 would refer to the time lane under physical numbering.
  let blocks g := Value.list #[block g,block 0]
  let mode : UInt8 := if timed then 15 else 14
  let gain := Value.mk .float 8
  let projected g (keys : List (List Nat)) := Value.list #[blocks g,.list (keys.map (.mk .natList ·)).toArray]
  let build s spec := ffiMakeMixedFitLayout s coded spec gain mode
  let packed ← build sb (projected 1 [[1,2]])
  let legacy ← build sp (projected 1 [[1]])
  let personOnly ← build sb (.list #[.list #[block 0],.list #[]])
  let bound ← bindMixedRelease? personOnly
  let b ← MomentBatch.decode? s 4 numbers (wordBytes (
    [1,0,1,0] ++ [2^53,2^53,2^53+1,2^53] ++
    [0x8000000000000000,0x7fffffffffffffff,0x8000000000000000,0x8000000000000000] ++
    [0,9,0xffffffffffffffff,0])) (some (wordBytes [0,2,2,4]))
  let other := b.mapUnitRows fun i =>
    let row := b.fieldsAt i
    let row := if factored then row.set! 2 ⟨#[if i == 1 || i == 2 then 1 else 0]⟩ else row
    ([b.keyAt i 0 0,([9,2,1,9] : List Nat)[i]!],row)
  let z ← unpack packed (.mk .momentBatch b)
  let old ← unpack legacy (.mk .momentSharedGroups other)
  let root := Value.mk .nat 0
  let imported ← ffiDecodeFitMomentRelease packed (.mk .f64Array z)
  let .optional none ← imported.first | none
  let importedDraw ← (← imported.second).as .f64Array
  let spec g := Value.list #[coded,.list #[block g],.mk .bool false]
  let (_,decoder) ← mixedFitSelection? packed root root
  let (_,decoder') ← mixedFitSelection? legacy root root
  let (_,restricted) ← mixedFitSelection? packed root (spec 1)
  let (_,restricted') ← mixedFitSelection? legacy root (spec 1)
  let (_,nested) ← mixedFitSelection? packed (spec 1) (spec 1)
  let (_,_,panel) ← mixedPanelSelection? packed 2
  let (_,_,panel') ← mixedPanelSelection? legacy 2
  -- Take the exact privacy loss at this scale as the fixture budget and
  -- check that the preceding representable scale exceeds it on both paths.
  let bits := (1024 : Float).toBits
  let rho ← mixedRho packed bits
  let rho' ← mixedRho legacy bits
  let prev ← mixedRho packed (bits-1)
  let prev' ← mixedRho legacy (bits-1)
  let exact ← mixedRead packed (.mk .f64Array z) root 0
  let exact' ← mixedRead legacy (.mk .f64Array old) root 0
  let draw := Value.mk .f64Array ⟨z.data.mapIdx (fun i x => if i % 3 == 0 then x + 0.0001 else x)⟩
  let a ← mixedRead packed draw root (0.0001 : Float).toBits
  let a' ← mixedRead legacy draw root (0.0001 : Float).toBits
  let r ← mixedRead packed draw (spec 1) (0.0001 : Float).toBits
  let r' ← mixedRead legacy draw (spec 1) (0.0001 : Float).toBits
  let combined ← ffiRefitMixedRelease packed draw (0.0001 : Float).toBits root (spec 1) 7
  let .optional (some covariance) ← combined.first | none
  let combinedBits ← mixedStateBits covariance
  let .optional (some (.list panelStates)) ← combined.second | none
  let noFactor g := Value.list #[linearDesignValue design,.list #[block g],.mk .bool false]
  let q ← mixedRead packed draw (noFactor 1) (0.0001 : Float).toBits
  let q' ← mixedRead legacy draw (noFactor 1) (0.0001 : Float).toBits
  let changed := Value.list #[factorDesign {factor with other := 0},.list #[block 1],.mk .bool false]
  let physicalOK ← if factored then do
    let direct ← build sb (projected 1 [[1]])
    let sameKeys ← MomentBatch.decode? s 4 numbers
      (wordBytes ([1,0,1,0] ++ [9,2,1,9] ++ [0,0,0,0] ++ [0,9,0xffffffffffffffff,0]))
      (some (wordBytes [0,2,2,4]))
    let sameDraw ← unpack direct (.mk .momentBatch sameKeys)
    let (_,rd) ← mixedFitSelection? direct root root
    let (_,_,panelDirect) ← mixedPanelSelection? direct 2
    let directExact ← mixedRead direct (.mk .f64Array sameDraw) root 0
    let directFit ← mixedRead direct draw root (0.0001 : Float).toBits
    let directRestricted ← mixedRead direct draw (spec 1) (0.0001 : Float).toBits
    let directRho ← mixedRho direct bits
    let directPrev ← mixedRho direct (bits-1)
    pure (sameDraw.data.map Float.toBits == old.data.map Float.toBits && rd == decoder' &&
      panelDirect == panel' && directExact == exact' && directFit == a' && directRestricted == r' &&
      directRho == rho' && directPrev == prev' &&
      [0,1,2].all (fun k => mapAt direct k == mapAt legacy k) &&
      (build sb (projected 1 [[3]])).isNone)
    else pure true
  let groupedOK ← if factored && !timed then do
    let names := Value.product (.mk .natList [105,100]) (.list #[])
    let cases ← [Value.mk .nat 7,Value.mk .nat 0].mapM fun mode => do
      let spec := Value.product mode names
      let request := Value.product (.mk .nat 1) spec
      let p ← ffiMakeGroupedLinearLayout sb coded request
      let q ← ffiMakeGroupedLinearLayout sp coded request
      let (pt,wp,rp) ← fitPlanRows? p
      let (qt,wq,rq) ← fitPlanRows? q
      let target ← ffiGroupedProjectionTarget sp coded spec
      let layout ← readGroupedLinearTag? target
      let malformed := Value.product (← coded.first) (.mk .nat 0)
      let a ← unpack p (.mk .momentBatch b)
      let c ← unpack q (.mk .momentSharedGroups other)
      let retired := Value.product (.mk .bool true) names
      pure ((ffiMakeGroupedLinearLayout sp coded (.product (.mk .nat 1) retired)).isNone &&
        (ffiMakeGroupedLinearLayout sp coded spec).isNone &&
        a.data.map Float.toBits == c.data.map Float.toBits && wp == wq && rp == rq &&
        readGroupedLinearTag? pt == some layout && readGroupedLinearTag? qt == some layout &&
        (ffiMakeGroupedLinearLayout sb malformed request).isNone &&
        (ffiMakeGroupedLinearLayout sp malformed request).isNone &&
        (ffiGroupedProjectionTarget sp malformed spec).isNone &&
        [0,1,2].all (fun k => mapAt p k == mapAt q k))
    pure (cases.all id)
    else pure true
  return groupedOK && physicalOK && importedDraw.data.map Float.toBits == z.data.map Float.toBits &&
    (ffiDecodeFitMomentRelease packed (.mk .f64Array ⟨z.data.push 0⟩)).isNone &&
    (ffiDecodeFitMomentRelease packed (.mk .f64Array ⟨z.data.set! 0 momentUnavailableSlot⟩)).isNone &&
    z.data.map Float.toBits == old.data.map Float.toBits && decoder == decoder' &&
    restricted == restricted' && restricted == nested && panel == panel' &&
    exact == exact' && a == a' && r == r' && q == q' &&
    (!factored || (mixedFitSelection? packed root changed).isNone) &&
    rho == rho' && prev == prev' && prev > rho &&
    [0,1,2].all (fun k => mapAt packed k == mapAt legacy k) &&
    (mixedFitSelection? packed root (spec 2)).isNone &&
    (mixedFitSelection? packed (spec 1) (spec 0)).isNone &&
    combinedBits == r && panelStates.size == 3 &&
    (ffiRefitMixedRelease packed draw 0 (spec 1) (spec 1) 7).isNone &&
    (ffiRefitRetainedFit (some packed) none (spec 1) root (some draw) 0 4 7).isNone &&
    (ffiRefitMixedRelease packed draw 0 root root 8).isNone &&
    (!factored || (ffiRefitMixedRelease packed draw 0 root (noFactor 1) 7).isNone) &&
    bound.root.keySlots == [] && (build sb (.list #[blocks 1])).isNone && (build sb (projected 1 [])).isNone &&
    (build sb (.list #[.list #[block 0],.mk .nat 0])).isNone &&
    (build sb (projected 1 [[0,2]])).isNone &&
    (build sb (projected 1 [[1,3]])).isNone &&
    (!timed || (build sp (projected 1 [[0]])).isNone)

#guard [false,true].all fun f => packedMixedTupleParity false false f == some true &&
  packedMixedTupleParity true false f == some true && packedMixedTupleParity true true f == some true

private def mixedFactorLayoutChecks : Option Bool := do
  let g : FitFactor := ⟨0,"g",["a","b"],0,1⟩
  let h : FitFactor := ⟨1,"h",["a","b"],0,1⟩
  let fields : MomentFieldDomain := ⟨#[⟨1,1,true⟩,⟨1,1,true⟩,⟨1,2,false⟩]⟩
  let row : MomentKeyedRowDomain (List Nat) := {row := fields,time := none}
  let d := momentDatasetDomain (momentDatasetDomain row 4 false) 4 false
  let s ← makeSpace .momentShared d 7
  let design : LinearFitDesign := ⟨[(2,0)],[[(0,0)],[(1,0)],[(0,0),(1,0)]],true,none,false⟩
  let coded (fs : List FitFactor) := Value.product (linearDesignValue design) (fitFactorSetValue ⟨fs⟩)
  let blocks (terms : List LinearTerm) := Value.list #[.product (.mk .nat 0) (linearTermsValue terms)]
  let build (terms : List LinearTerm) := ffiMakeMixedFitLayout s (coded [g,h]) (.list #[blocks terms,.list #[]]) (.mk .float 1) 0
  let packed ← build [[]]
  let bound ← bindMixedRelease? packed
  let root := Value.mk .nat 0
  let target fs := Value.list #[coded fs,blocks [[]],.mk .bool false]
  let malformed := Value.product (linearDesignValue design) (.mk .nat 0)
  let malformedTarget := Value.list #[malformed,blocks [[]],.mk .bool false]
  return bound.root.factor == some ⟨[g,h]⟩ && bound.root.fixed.design.responseGram &&
    (build [[(1,0)]]).isNone &&
    (ffiMakeMixedFitLayout s malformed (.list #[blocks [[]],.list #[]]) (.mk .float 1) 0).isNone &&
    (mixedFitSelection? packed root malformedTarget).isNone &&
    (mixedFitSelection? packed root (target [g,h])).isSome &&
    (mixedFitSelection? packed root (target [h,g])).isNone &&
    (mixedFitSelection? packed root (target [g,{h with other := 0}])).isNone

#guard mixedFactorLayoutChecks == some true

private def packedFactorParity (fixed reverse : Bool) : Option Bool := do
  let a : FitFactor := ⟨1,"a",["base","other"],0,1⟩
  let b : FitFactor := ⟨3,"b",["other","base"],1,0⟩
  let fs : FitFactorSet := ⟨[a,b]⟩
  let x : LinearFieldRef := (0,0)
  let t : LinearFieldRef := (1,0)
  let u : LinearFieldRef := (3,0)
  let logical : MomentFieldDomain := ⟨#[⟨2,2,false⟩,⟨1,1,false⟩,⟨1,32,false⟩,⟨1,1,true⟩]⟩
  let raw : MomentFieldDomain := ⟨#[⟨2,2,false⟩,⟨0,0,false⟩,⟨1,32,false⟩,⟨0,0,false⟩]⟩
  let d := momentDatasetDomain logical 12 fixed
  let dr := momentDatasetDomain raw 12 fixed
  let terms := [[x],[t],[u],[x,t],[x,u],[t,u],[x,t,u]]
  let l ← fs.expand? d ⟨[(2,0)],terms,true,none,true⟩
  let tag := fitPlanLayoutValue ⟨.linear l,none,some fs⟩
  let extra := linearTermsValue []
  let cols ← MomentInputSchema.ofCodes? [2,0,1,0] [0,2,1,2]
  let legacySpace ← makeSpace .momentRows d 7
  let packedSpace ← makeSpace .momentBatch (.rows dr cols) 7
  let p ← ffiMakeFitLayout packedSpace tag extra
  let old ← ffiMakeFitLayout legacySpace tag extra
  let rows := ([0,1] : List Nat).flatMap fun j => ([0,1] : List Nat).flatMap fun k =>
    ([-1,0,1] : List Float).map fun v =>
      let (a,b) := (j.toUInt64.toFloat,k.toUInt64.toFloat)
      let y := 1 + 2*a + 4*b + 8*a*b + v*(1+a+b+a*b)
      (v,j,k,y)
  let rows := if reverse then rows.reverse else rows
  let numeric : FloatArray := ⟨(rows.flatMap fun (x,_,_,y) => [x,-0.,y]).toArray⟩
  let invalid : UInt64 := 0xffffffffffffffff
  let wires := wordBytes ((rows.map fun (_,j,_,_) => (2^53+j).toUInt64) ++
    (rows.map fun (_,j,_,_) => if j == 1 then invalid else 0) ++
    (rows.map fun (_,_,k,_) => k.toUInt64) ++
    (rows.map fun (_,_,k,_) => if k == 0 then invalid else 1))
  let batch ← MomentBatch.decode? cols 12 numeric wires none
  let legacyRows := rows.map fun (x,j,k,y) =>
    #[⟨#[x,-0.]⟩,⟨#[j.toUInt64.toFloat]⟩,⟨#[y]⟩,⟨#[k.toUInt64.toFloat]⟩]
  let packed ← unpack p (.mk .momentBatch batch)
  let ordinary ← unpack old (.mk .momentRows legacyRows)
  let (_,w,decoder) ← fitPlanRows? p
  let (_,w',decoder') ← fitPlanRows? old
  let perturb : FloatArray := ⟨packed.data.mapIdx (fun i q => if i % 5 == 0 then q + 0.0001 else q)⟩
  let .optional (some release) ← (← ffiDecodeFitMomentRelease p (.mk .f64Array perturb)).first | none
  let .optional (some released) ← (← ffiDecodeFitMomentRelease old (.mk .f64Array perturb)).first | none
  let penalties := Value.mk .f64Array ⟨#[0]⟩
  let fit := fun p r => do
    let (schema,_,_) ← fitPlanRows? p
    let [state] ← fitTuple? (← refitRoundedLinear? schema r penalties) | none
    state.second
  let model ← fit p release
  let model' ← fit old released
  let bits (v : Value) : Option (Nat × Array UInt64 × Array (Array UInt64)) := do
    let state ← linearState? v
    return (state.rank,state.intercept.map Float.toBits,state.coefficients.map (·.map Float.toBits))
  let predictionRow (invalidCodes : Bool) (entry : Float × Nat × Nat × Float) : Value :=
    let (x,j,k,y) := entry
    let fields : Array FloatArray := #[⟨#[x,-0.]⟩,⟨#[if invalidCodes && j == 1 then -1 else j.toUInt64.toFloat]⟩,
      ⟨#[y]⟩,⟨#[if invalidCodes && k == 0 then 7 else k.toUInt64.toFloat]⟩]
    Value.list (fields.map (.mk .f64Array))
  let predictRows (codes : Bool) := Value.list (rows.map (predictionRow codes)).toArray
  let predict (codes : Bool) : Option (List (Array UInt64)) := do
    let desc := Value.product (linearTermsValue l.design.terms) (fitFactorSetValue fs)
    let predictions ← fitTuple? (← ffiApplyLinearFit model desc (predictRows codes))
    predictions.mapM (fun v => (v.as .f64Array).map (fun a => a.data.map Float.toBits))
  let smaller ← fs.expand? d ⟨[(2,0)],[[x],[t],[u]],true,none,true⟩
  let smallerTag : FitPlanLayout := ⟨.linear smaller,none,some fs⟩
  let target := fitPlanLayoutValue smallerTag
  let changed := fitPlanLayoutValue { smallerTag with factor := some ⟨[{a with other := 0},b]⟩ }
  let jointTag := jointFitLayoutValue ⟨[l,smaller],some ⟨d,none,some fs⟩,none⟩
  let joint ← ffiMakeFitLayout packedSpace jointTag extra
  let jointOld ← ffiMakeFitLayout legacySpace jointTag extra
  let j ← unpack joint (.mk .momentBatch batch)
  let j' ← unpack jointOld (.mk .momentRows legacyRows)
  let (_,_,jw,jrows) ← jointFitPlan? joint
  let (_,_,jw',jrows') ← jointFitPlan? jointOld
  let .optional (some jointRelease) ← (← ffiDecodeFitMomentRelease joint (.mk .f64Array j)).first | none
  let proj ← projectRoundedFit? target jointRelease
  let marker : FitPlanLayout := ⟨.linear ⟨d,⟨[(2,0)],[[t],[u]],true,none,false⟩⟩,none,none⟩
  let n := smaller.design.terms.length
  let clipped : FitPlanLayout := { smallerTag with clip := some ⟨1,Array.replicate n 0,Array.replicate n 1⟩ }
  let mapped ← ffiMakeDesignRows packedSpace (fitPlanLayoutValue clipped)
  let mappedLegacy ← ffiMakeDesignRows legacySpace (fitPlanLayoutValue clipped)
  let rowsAt (p : Packed) (v : Value) := do
    let rows ← (p.invoke v).toOption.bind (·.as .momentRows)
    return rows.map (·.map fun field => field.data.map Float.toBits)
  let mappedBits ← rowsAt mapped (.mk .momentBatch batch)
  let legacyBits ← rowsAt mappedLegacy (.mk .momentRows legacyRows)
  let (mappedDomain,_) ← momentRowSpace? mapped.outputSpace
  let (legacyDomain,_) ← momentRowSpace? mappedLegacy.outputSpace
  let workload ← (FitRowBlock.single clipped).workload?
  let custom ← packPlannedRowMoments? mappedDomain
    (workload.requests ++ [fitPolynomialRequest [[(0,0),(0,0),(0,0)]]]) true
  let schema := fitPlanLayoutValue clipped
  let fused ← ffiBindMappedFitLayout mapped custom schema
  let chained ← (mapped.chain custom).toOption
  let opaqueReducer ← ((ffiSpaceIdentity mapped.outputSpace).chain custom).toOption
  let opaqueReducer := opaqueReducer.withRowMomentTerms custom
  let fallback ← ffiBindMappedFitLayout mapped opaqueReducer schema
  let fx ← unpack fused (.mk .momentBatch batch)
  let cx ← unpack chained (.mk .momentBatch batch)
  let ox ← unpack fallback (.mk .momentBatch batch)
  let (_,fw,fr) ← fitPlanRows? fused
  let views ← mappedFitViews? custom mappedDomain schema
  let (_,cw,cr) ← fitPlanRows? ((chained.withRowMomentTerms custom).withMomentViews views)
  let usedIndexed := do
    let ⟨_,a,_⟩ ← mapped.rowExecution
    let ⟨_,b,_⟩ ← custom.rowExecution
    fuseMappedRowExecution? a b
  let blocks := fitRowBlocksValue [.single clipped, .single marker]
  let conflict := fitRowBlocksValue [.single clipped, .single { smallerTag with factor := some ⟨[{a with other := 0},b]⟩ }]
  let indexed ← ffiMakeFitLayout packedSpace blocks extra
  let logicalBlocks ← ffiMakeFitLayout legacySpace blocks extra
  let idx ← unpack indexed (.mk .momentBatch batch)
  let ref ← unpack logicalBlocks (.mk .momentRows legacyRows)
  let (_,iw,ir) ← fitPlanRows? indexed
  let (_,rw,rr) ← fitPlanRows? logicalBlocks
  let bad (s : MomentInputSchema) := do
    let space ← makeSpace .momentBatch (.rows dr s) 7
    ffiMakeFitLayout space tag extra
  return l.design.terms.length == 7 && (← linearState? model).rank == 7 &&
    packed.data.map Float.toBits == ordinary.data.map Float.toBits && w == w' && decoder == decoder' &&
    bits model == bits model' && (predict true).isSome && predict true == predict false &&
    (projectRoundedFit? tag released).isSome && (refitRoundedLinear? target (← proj.first) penalties).isSome &&
    (projectRoundedFit? changed jointRelease).isNone &&
    j.data.map Float.toBits == j'.data.map Float.toBits && jw == jw' && jrows == jrows' &&
    idx.data.map Float.toBits == ref.data.map Float.toBits && iw == rw && ir == rr &&
    (ffiMakeFitLayout packedSpace conflict extra).isNone &&
    mappedBits == legacyBits && mappedDomain == legacyDomain && usedIndexed.isSome &&
    opaqueReducer.rowExecution.isNone && fx.data.map Float.toBits == cx.data.map Float.toBits &&
    ox.data.map Float.toBits == cx.data.map Float.toBits &&
    fw == cw && fr == cr &&
    [0,1,2].all (fun k => mapAt fused k == mapAt chained k) &&
    [0,1,2].all (fun k =>
      let map (p : Packed) := (p.map (.mk .nat k)).toOption.bind (·.as .nat)
      map mapped == some k && map mappedLegacy == some k) &&
    [0,1,2].all (fun k => mapAt p k == mapAt old k && mapAt joint k == mapAt jointOld k &&
      mapAt indexed k == mapAt logicalBlocks k) &&
    (bad {cols with fields := [1,1,1,0]}).isNone &&
    (bad {cols with discrete := [.equality,.factor,.index,.equality]}).isNone &&
    (bad {cols with discrete := [.factor,.factor,.index,.factor]}).isNone &&
    (MomentBatch.decode? cols 12 numeric ByteArray.empty none).isNone &&
    (MomentBatch.decode? cols 12 numeric wires (some (wordBytes [0,13,12]))).isNone

#guard packedFactorParity false false == some true && packedFactorParity true true == some true

private def structuredFactorSetParity (count : Nat) (reverse : Bool) : Option (Bool × List (Nat × Nat × Rat × Rat)) := do
  let fs : FitFactorSet := ⟨(List.range count).map fun i => ⟨4+i,s!"g{i}",["a","b"],0,1⟩⟩
  let fs := if reverse then ⟨fs.factors.reverse⟩ else fs
  let d := momentDatasetDomain (⟨#[⟨1,2,false⟩,⟨1,4,false⟩,⟨1,3,true⟩,⟨1,2,false⟩] ++
    (Array.range count).map (fun _ => ⟨1,1,true⟩)⟩ : MomentFieldDomain) 64 false
  let terms := (List.range count).foldl (fun ts i => ts ++ ts.map (fun t => t ++ [(4+i,0)]))
    ([[],[(0,0)]] : List LinearTerm)
  let design : LinearFitDesign := ⟨[(1,0)],terms.filter (!·.isEmpty) ++ [[(3,0)],[(3,0),(4,0)]],true,some (2,0),true⟩
  let l ← fs.expand? d design
  let base : FitPlanLayout := ⟨.linear l,none,some fs⟩
  let simpler ← fs.expand? d { design with terms := terms.filter (!·.isEmpty),responseGram := false }
  let joint : JointFitLayout := ⟨[l,simpler],some base.rowMap,none⟩
  let oldTag := Value.product (.mk .natList [6,1]) (.product (fitPlanLayoutValue base)
    (.list #[linearLayoutValue l,linearLayoutValue simpler]))
  if (readJointFitLayout? oldTag).isSome || readJointFitLayout? (jointFitLayoutValue joint) != some joint then none else
  let swapped : FitFactorSet := ⟨fs.factors.reverse⟩
  let swappedLayout ← swapped.expand? d design
  let swappedTag := fitPlanLayoutValue ⟨.linear swappedLayout,none,some swapped⟩
  let values := (List.range (2^count)).flatMap fun i => ([-1.,0.,1.] : List Float).map fun x =>
    #[⟨#[x]⟩,⟨#[2*x+1]⟩,⟨#[1+x*x]⟩,⟨#[x*x]⟩] ++
      (Array.range count).map (fun j => ⟨#[if i.testBit j then 1. else 0.]⟩)
  let input := Value.mk .momentRows values
  let space ← makeSpace .momentRows d 7
  let checks ← [(fitPlanLayoutValue base,l.summaryLayout.monomials),(jointFitLayoutValue joint,joint.monomials)].mapM
    fun (schema,monomials) => do
      let strategy ← fs.fitRequests? l.fields d.vector.elementDomain.fields.size monomials
      let plan ← ffiMakeFitLayout space schema (linearTermsValue [])
      let polynomial ← packPlannedRowMoments? l.domain [fitPolynomialRequest monomials] false
      let rowMap ← ffiMakeDesignRows space schema
      let fallback ← ffiBindMappedFitLayout rowMap polynomial schema
      let z ← unpack plan input
      let old ← unpack fallback input
      let (_,width,rows) ← fitPlanRows? plan
      let (_,oldWidth,oldRows) ← fitPlanRows? fallback
      let actual ← fitDecode? width rows (.mk .f64Array z)
      let reference ← fitDecode? oldWidth oldRows (.mk .f64Array old)
      let req ← mapAt plan 1
      let ref ← mapAt fallback 1
      let partition := FactorSetPlan.build (factorAxes d.vector.elementDomain.fields.size fs.factors) monomials
      let ySquare := [(1,0),(1,0),(2,0)]
      let zSquare := [(2,0),(3,0),(3,0)]
      let expectedZ := d.vector.elementDomain.fields.size + (if reverse then count-1 else 0)
      let changed : FitPlanLayout := { base with factor := some ⟨fs.factors.map (fun f => { f with other := 0 })⟩ }
      let .optional (some release) ← (← ffiDecodeFitMomentRelease plan (.mk .f64Array z)).first | none
      let .optional (some referenceRelease) ← (← ffiDecodeFitMomentRelease fallback (.mk .f64Array old)).first | none
      let swappedMoments ← projectRoundedFit? swappedTag release
      let swappedReference ← projectRoundedFit? swappedTag referenceRelease
      let swappedStats (r : Value) := do
        return (← ((← r.first).second.bind (·.as .f64Array))).data.map Float.toBits
      let one ← refitRoundedLinear? (fitPlanLayoutValue base) release (.mk .f64Array ⟨#[0.]⟩)
      let .list #[fit] := one | none
      let state ← linearState? (← fit.second)
      let ok := actual.data.map Float.toBits == reference.data.map Float.toBits && !strategy.isEmpty &&
        (swappedStats swappedMoments).isSome && swappedStats swappedMoments == swappedStats swappedReference &&
        partition.partition ySquare == [] && partition.partition zSquare == [expectedZ] &&
        (projectRoundedFit? (fitPlanLayoutValue changed) release).isNone && state.rank == l.design.terms.length
      return (ok,(width,oldWidth,req,ref))
  return (checks.all Prod.fst,checks.map Prod.snd)

#guard (structuredFactorSetParity 2 false).any (fun (ok,rows) => ok && rows.length == 2 &&
  rows.all (fun (w,old,r,s) => w == 33 && old == 53 && decide (r < s)))
#guard (structuredFactorSetParity 3 true).any (fun (ok,rows) => ok && rows.length == 2 &&
  rows.all (fun (w,old,r,s) => w == 61 && old == 127 && decide (r < s)))

private def packedFactorZeroWidth : Option Bool := do
  let f : FitFactor := ⟨0,"category",["a","b"],0,1⟩
  let raw := momentDatasetDomain (⟨#[⟨0,0,true⟩]⟩ : MomentFieldDomain) 2 false
  let logical := momentDatasetDomain (⟨#[⟨1,1,true⟩]⟩ : MomentFieldDomain) 2 false
  let s ← MomentInputSchema.ofCodes? [0] [2]
  let bridge ← makePackedFactorRows? raw logical s ⟨[f]⟩ [0]
  let da ← MomentBatch.decode? s 2 ⟨#[]⟩ (wordBytes [0,0]) none
  let db ← MomentBatch.decode? s 2 ⟨#[]⟩ (wordBytes [0,0xffffffffffffffff]) none
  let empty ← MomentBatch.decode? s 0 ⟨#[]⟩ ByteArray.empty none
  let tooMany ← MomentBatch.decode? s 3 ⟨#[]⟩ (wordBytes [0,0,0]) none
  let nested ← MomentBatch.decode? s 2 ⟨#[]⟩ (wordBytes [0,0]) (some (wordBytes [0,2]))
  let codes (b : MomentBatch) := (bridge.eval b).map fun row => momentRowCoordinate (momentField row 0) 0
  let input := bridge.inputDomain
  return codes da == [0,0] && codes db == [0,1] && codes empty == [] &&
    @decide _ (input.memberDecidable db) && @decide _ (input.memberDecidable empty) &&
    !@decide _ (input.memberDecidable tooMany) && !@decide _ (input.memberDecidable nested)

#guard packedFactorZeroWidth == some true

private def rowParity (fixed : Bool) : Option Bool := do
  let d := momentDatasetDomain fields 4 fixed
  let sp ← makeSpace .momentRows d 7
  let sb ← makeSpace .momentBatch (.rows d schema) 7
  let l : LinearFitLayout := ⟨d,design⟩
  let b ← MomentBatch.decode? schema 4 numbers keys none
  let cube := linearTermsValue [[(0,0),(0,0),(0,0)]]
  let args : List Value := [.mk .natList [1], .mk .f64Array ⟨#[1.]⟩, .mk .natList [3],
    .mk .natList [0,0,0,0,0,0]]
  let request := Value.product (.mk .nat 1) (args.foldr Value.product (.mk .nat 0))
  let checks ← [linearLayoutValue l,jointFitLayoutValue ⟨[l],none,none⟩].mapM fun tag => do
    let p ← ffiMakeFitLayout sp tag cube
    let q ← ffiMakeFitLayout sb tag cube
    let z ← unpack q (.mk .momentBatch b)
    let legacy ← unpack p (.mk .momentRows b.rows)
    let (_,w,rows) ← fitPlanRows? p
    let (_,w',rows') ← fitPlanRows? q
    let decoded ← (← ffiDecodeRowMomentRequest q request (.mk .f64Array z)).as .f64Array
    return decoded.data == #[73.] && w == w' && rows == rows' &&
      z.data.map Float.toBits == legacy.data.map Float.toBits &&
      [0,1,2].all (fun k => mapAt p k == mapAt q k) &&
      (ffiMakeFitLayout sb tag (linearTermsValue [[(2,0)]])).isNone
  return checks.all id

private def crossParity : Option Bool := do
  let f : MomentFieldDomain := ⟨#[⟨2,2^54,false⟩,⟨3,2,false⟩]⟩
  let s : MomentInputSchema := ⟨[2,3],[],[]⟩
  let d := momentDatasetDomain f 3 false
  let cross : List RowMomentRequest := [.fields [⟨1,[0,1],.product⟩]]
  let p ← packPlannedRowMoments? d cross true
  let q ← packPlannedRowMoments? d cross true (input := .batch s)
  let b ← MomentBatch.decode? s 3 ⟨#[9007199254740992,1,1,-1,0.5,
    1,-1,1,1,0.5, -9007199254740992,0,1,-1,-0.5]⟩ ByteArray.empty none
  let z ← unpack q (.mk .momentBatch b)
  let legacy ← unpack p (.mk .momentRows b.rows)
  return z.size == 6 && z.data.map Float.toBits == legacy.data.map Float.toBits &&
    [0,1,2].all (fun k => mapAt p k == mapAt q k)

#guard unitParity 1 false false == some true && unitParity 8 true true == some true &&
  unitParity 0.5 false false == some true
#guard rowParity true == some true && rowParity false == some true
#guard crossParity == some true

/-- Both packed carriers enter the registered member check and real measurement
    runner, then perform two solver-free reads without another invocation. -/
private def fixtureRetainedReads : IO Unit := do
  let require {α : Type} (label : String) (o : Option α) : IO α :=
    o.elim (throw (IO.userError label)) pure
  let run (p : Packed) (b : MomentBatch) : IO (Value × Value) := do
    let input := Value.mk .momentBatch b
    unless ffiSpaceMember p.inputSpace input == some 1 do throw (IO.userError "fixture membership")
    let expected ← require "fixture transform" (unpack p input)
    let m ← require "fixture measurement" (ffiMakeFitMomentRelease p 0)
    let emitted ← (ffiMeasureInvoke m input).toIO (fun _ => IO.userError "fixture invoke")
    let .optional (some retained) := emitted | throw (IO.userError "fixture retained draw")
    let physical ← require "fixture physical" retained.second
    let draw ← require "fixture physical values" (physical.as .f64Array)
    unless draw.data.map Float.toBits == expected.data.map Float.toBits do
      throw (IO.userError "fixture zero-scale parity")
    pure (retained,physical)
  for interleaved in [false,true] do
    let order := if interleaved then #[0,2,1,3] else #[0,1,2,3]
    let rowDomain := momentDatasetDomain fields 4 false
    let rowSpace ← require "fixture row space" (makeSpace .momentBatch (.rows rowDomain schema) 7)
    let spec := linearLayoutValue ⟨rowDomain,design⟩
    let intercept := linearLayoutValue ⟨rowDomain,{design with terms := []}⟩
    let row ← require "fixture row plan" (ffiMakeFitLayout rowSpace spec (linearTermsValue []))
    let batch ← require "fixture row transport" (fixtureBatch? order none)
    let (retained,_) ← run row batch
    let .optional (some visible) ← require "fixture row cache" retained.first |
      throw (IO.userError "fixture rounded cache")
    let project (target : Value) := do
      let projection ← ffiProjectRetainedFit none none visible target 0
      (← (← projection.first).second).as .f64Array
    let full ← require "fixture full projection" (project spec)
    let narrow ← require "fixture intercept projection" (project intercept)
    unless full.data == #[4.,7.,21.,21.,73.,273.] && narrow.data == #[4.,21.,273.] do
      throw (IO.userError "fixture ordinary oracle")
    let inner := momentDatasetDomain ({row := fields} : MomentKeyedRowDomain (List Nat)) 2 false
    let groupedSpace ← require "fixture person space"
      (makeSpace .momentBatch (.units (momentDatasetDomain inner 3 false) schema) 7)
    let block := Value.list #[.product (.mk .nat 1) (linearTermsValue [[]])]
    let grouped ← require "fixture mixed plan"
      (ffiMakeMixedFitLayout groupedSpace (linearDesignValue design) (.list #[block,.list #[.mk .natList [0]]]) (.mk .float 1) 14)
    let batch ← require "fixture person transport" (fixtureBatch? order (some offsets))
    let (_,draw) ← run grouped batch
    let read (mask : UInt8) (effect : Nat) := do
      let projection ← (← ffiMixedPanelProjection grouped draw mask).first
      let layout ← readGroupedLinearTag? (← projection.first)
      let data ← (← projection.second).as .f64Array
      let (_,rows) ← layout.panelView? effect
      groupedPanelRead? rows (fun i => data.data[i]? >>= decodeFloat)
    let within ← require "fixture within projection" (read 2 1)
    let between ← require "fixture between projection" (read 4 2)
    unless within.toList == (if interleaved then [13/2,53/2,241/2] else [5/2,25/2,145/2]) &&
        between.toList.drop 3 == (if interleaved then [29/2,93/2,305/2] else [37/2,121/2,401/2]) do
      throw (IO.userError "fixture person oracle")

#eval fixtureRetainedReads

/-- End-to-end non-sharing comparator over untimed person records. This uses
    existing checked assembly, not a new public constructor or a fused fit tag. -/
private def directSumPersonInvocation : IO Unit := do
  let require {α : Type} (label : String) (o : Option α) : IO α :=
    o.elim (throw (IO.userError label)) pure
  let inner := momentDatasetDomain ({row := fields} : MomentKeyedRowDomain (List Nat)) 2 false
  let d := momentDatasetDomain inner 3 false
  let model : LinearModelSpec := ⟨design,none⟩
  let blocks := Value.list #[.product (.mk .nat 1) (linearTermsValue [[]])]
  let space ← require "direct-sum space" (makeSpace .momentBatch (.units d schema) 7)
  let standalone ← require "standalone mixed layout"
    (ffiMakeMixedFitLayout space (linearDesignValue design) (.list #[blocks,.list #[.mk .natList [0]]]) (.mk .float 1) 0)
  let bound ← require "standalone mixed binding" (bindMixedRelease? standalone)
  let work ← require "standalone mixed workload" (mixedFitWorkload? bound.root d (some schema) (fun _ => some none))
  let (p,mixedRows) ← require "standalone mixed program" (work.compileRaw? d)
  let mixed ← require "standalone packed mixed program" (packIndexedFitUnits? p schema)
  let (panel,layout,panelRows) ← require "standalone packed panel program"
    (compilePackedGroupedLinear? d schema model [0] [] 7 1)
  let a ← require "direct-sum mixed block" (TransformMomentWorkload.bind? mixed mixedRows)
  let b ← require "direct-sum panel block" (TransformMomentWorkload.bind? panel panelRows)
  let sum ← require "direct-sum checked assembly" (a.append? b)
  let packed := packTransformation ⟨.momentBatch,.symmetric⟩ ⟨.f64Array,.l2Rat⟩ sum.program
  unless a.decoder.physicalWidth == 10 && b.decoder.physicalWidth == 9 && sum.decoder.physicalWidth == 19 &&
      sum.decoder.rows.take mixedRows.length == a.decoder.rows &&
      sum.decoder.rows.extract mixedRows.length sum.decoder.rows.size ==
        b.decoder.rows.map (List.map (fun (i,q) => (i+a.decoder.physicalWidth,q))) do
    throw (IO.userError "direct-sum widths and decoder rebase")
  for k in ([0,1,2] : List Nat) do
    let l : Rat := mixed.map k
    let r : Rat := panel.map k
    let observed : Rat := sum.program.map k
    unless mapAt standalone k == some l && observed == momentSqrtUpper (l^2+r^2) do
      throw (IO.userError "direct-sum certified maps")
  let measure (bits : UInt64) := fitGaussian? packed bits
  let passes (bits : UInt64) : Bool := (do
    let m ← measure bits
    let g ← (← (m.map (.mk .nat 1)).toOption).as .guarantee
    let f ← g.forward.zcdp
    let r ← g.reverse.zcdp
    return decide (f.rho ≤ 1 ∧ r.rho ≤ 1 ∧ f.delta = 0 ∧ r.delta = 0) : Option Bool).getD false
  let mut lo : Nat := 0
  let mut hi := (4294967296 : Float).toBits.toNat
  unless !passes 0 && passes hi.toUInt64 do throw (IO.userError "direct-sum scale bracket")
  for _ in [:64] do
    if hi > lo + 1 then
      let mid := (hi + lo) / 2
      if passes mid.toUInt64 then hi := mid else lo := mid
  unless hi == lo + 1 && passes hi.toUInt64 && !passes lo.toUInt64 do
    throw (IO.userError "direct-sum preceding scale")
  let records ← require "direct-sum carrier" (fixtureBatch? #[0,1,2,3] (some offsets))
  let input := Value.mk .momentBatch records
  let read (values : FloatArray) := do
    let mid := a.decoder.physicalWidth
    let left ← momentDecodeSparseRows? ⟨values.data.take mid⟩ mixedRows
    let right ← momentDecodeSparseRows? ⟨values.data.extract mid values.size⟩ panelRows
    let joined ← momentDecodeSparseRows? values sum.decoder.rows.toList
    return (left,right,joined)
  let run (bits : UInt64) : IO FloatArray := do
    let m ← require "direct-sum native Gaussian" (measure bits)
    let v ← (ffiMeasureInvoke m input).toIO (fun _ => IO.userError "direct-sum measurement invocation")
    require "direct-sum physical draw" (v.as .f64Array)
  let clean ← run 0
  let standaloneDraw ← require "standalone mixed transform" (unpack standalone input)
  let panelDraw := panel.eval records
  let (l,r,z) ← require "direct-sum clean decoder" (read clean)
  let (_,within) ← require "direct-sum within oracle rows" (layout.panelView? 1)
  let stats ← require "direct-sum within oracle"
    (groupedPanelRead? within (fun i => r.data[i]? >>= decodeFloat))
  unless clean.data.map Float.toBits == (standaloneDraw.data ++ panelDraw.data).map Float.toBits &&
      z.data == l.data ++ r.data && stats == #[5/2,25/2,145/2] do
    throw (IO.userError "direct-sum clean output and within oracle")
  let noisy ← run hi.toUInt64
  let (l,r,z) ← require "direct-sum finite noisy decoder" (read noisy)
  unless noisy.size == 19 && noisy.data.all Float.isFinite && z.data == l.data ++ r.data do
    throw (IO.userError "direct-sum noisy output")

#eval directSumPersonInvocation

private def coordinateBinding : Bool := Id.run do
  let d : MomentFieldDomain := ⟨#[⟨2,16,false⟩,⟨0,0,true⟩,⟨3,16,false⟩,⟨0,0,true⟩]⟩
  let bind := d.bindCoordinates
  let refs := (momentReductionFeatures d).map fun i => (i.1.val,i.2.val)
  -- The field-major reducer and the packed spans use the same coordinates.
  return refs.map bind == #[some 0,some 1,some 2,some 3,some 4] &&
    [(0,2),(1,0),(2,3),(3,0),(4,0)].all (fun ref => (bind ref).isNone) &&
    momentFieldSlices [2,0,3,0] == #[(0,2),(2,0),(2,3),(5,0)] &&
    (momentFieldSlices []).isEmpty

#guard coordinateBinding

private def cachedTermBinding : Option Bool := do
  let x := [(0,0)]
  let z := [(1,0)]
  let base : FitSummaryLayout := ⟨[x,z],[],some (2,0),none,[.featureSquares]⟩
  let terms := base.monomials ++ base.monomials.take 1
  let index := FitTermIndex.build terms
  let select := index.check? terms.length
  let a ← select { base with features := [z,x] }
  let b ← select { base with features := [x,x] }
  let xs : Array Rat := #[3,5,11]
  let forged := { index with positions := index.positions.insert (← terms.head?) 1 }
  -- Respect target order and keep the first exact alias; a candidate
  -- index that points at a different term cannot mint a checked read.
  return a.read? xs == some #[5,3] && b.read? xs == some #[3,3] &&
    (a.read? (xs.push 0)).isNone && (select { base with weight := none }).isNone &&
    (forged.check? terms.length base).isNone

#guard cachedTermBinding == some true

private def packedEstimatorClipParity (fixed : Bool) (empty : Bool := false) : Option Bool := do
  let f : MomentFieldDomain := ⟨#[⟨2,16,false⟩,⟨0,0,true⟩,⟨1,16,false⟩]⟩
  let clipped : MomentFieldDomain := ⟨#[⟨2,5,false⟩,⟨0,0,true⟩,⟨1,2,false⟩]⟩
  let s ← MomentInputSchema.ofCodes? [2,0,1] [0]
  let d := momentDatasetDomain f 2 fixed
  let target := momentDatasetDomain clipped 2 fixed
  let sp ← makeSpace .momentRows d 7
  let sb ← makeSpace .momentBatch (.rows d s) 7
  let dst ← makeSpace .momentRows target 7
  let specs := Value.list #[.mk .nat 1,.mk .nat 0,
    .list #[.mk .float 0,.mk .float 4,.mk .float 2]]
  let p ← ffiMakeEstimatorClip sb dst specs
  let q ← ffiMakeEstimatorClip sp dst specs
  let b ← MomentBatch.decode? s (if empty then 0 else 2) (if empty then ⟨#[]⟩ else ⟨#[6,8,16,-0.,0.5,0]⟩)
    (if empty then ByteArray.empty else wordBytes [2^53,2^53+1]) none
  let input := Value.mk .momentBatch b
  let processed ← (p.invoke input).toOption >>= (·.as .momentBatch)
  let logical ← (q.invoke (.mk .momentRows b.rows)).toOption >>= (·.as .momentRows)
  let bits (rows : List (Array FloatArray)) := rows.map (·.map (fun xs => xs.data.map Float.toBits))
  let req : List RowMomentRequest := [.fields [⟨1,[0,2],.product⟩]]
  let pm ← packPlannedRowMoments? target req true (input := .batch s)
  let qm ← packPlannedRowMoments? target req true
  let composed ← (p.chain pm).toOption
  let reference ← (q.chain qm).toOption
  let z ← unpack composed input
  let w ← unpack reference (.mk .momentRows b.rows)
  return processed.schema == s && processed.offsets == b.offsets && processed.discrete == b.discrete &&
    bits processed.rows == bits logical && z.data.map Float.toBits == w.data.map Float.toBits &&
    [0,1,2].all (fun k => (p.map (.mk .nat k)).toOption.bind (·.as .nat) == some k &&
      mapAt composed k == mapAt reference k)

#guard packedEstimatorClipParity true == some true && packedEstimatorClipParity false true == some true

private def nativeCalendarLagParity (reverse : Bool) : Option Bool := do
  let f : MomentFieldDomain := ⟨#[⟨2,2^54,false⟩,⟨3,4,false⟩]⟩
  let s : MomentInputSchema := ⟨[2,3],[.index],[]⟩
  let d := momentDatasetDomain (momentDatasetDomain
    ({row := f, time := some (.key 0 10)} : MomentKeyedRowDomain (List Nat)) 9 false) 2 false
  let p : MomentPersonCalendar d := ⟨0,10,rfl⟩
  let rows : List (Nat × List Float) := [
    (3,[1,1,1,0,1]), (0,[9007199254740992,-0.0,1,1,1]),
    (1,[1,-1,1,-1,1]), (2,[-9007199254740992,0,1,1,1]),
    (4,[1,1,1,-1,1]), (6,[8,1,1,1,1]), (6,[9,1,1,1,1]), (7,[2,1,1,-1,1])]
  let rows := if reverse then rows.reverse else rows
  let b ← MomentBatch.decode? s rows.length ⟨(rows.flatMap Prod.snd).toArray⟩
    (wordBytes (rows.map fun r => r.1.toUInt64))
    (some (wordBytes [0,rows.length.toUInt64,rows.length.toUInt64]))
  let zero := momentCalendarZero p.domain
  letI := f.memberDecidable zero
  if hz : Domain.member f zero then
    return [0,1,2,9].all fun lag =>
      (certifyCalendarLag? p.domain ⟨0,by decide⟩ ⟨1,by decide⟩ lag hz).any fun block =>
        let packed := b.calendarLagGrams p ⟨0,by decide⟩ ⟨1,by decide⟩ lag
        let actual := packed.map fun t => (List.finRange 2).flatMap fun i =>
          (List.finRange 3).map fun j => (TorchLean.Tensor.get2 t i j).toBits
        let expected := (b.units.map p.project).map fun xs =>
          block.unit.coordinates.map fun c => (c.eval xs).toBits
        -- The runtime witness is emitted by the very block used in planning.
        let logicalOnly := CertifiedCalendarBlock.ofUnit block.unit
        block.nativeLag.isSome && actual == expected && actual.length == 2 &&
          (actual.head!.any (· != 0)) == (lag != 9) &&
          (p.program? [block,logicalOnly]).isSome && (p.programWithBatch? [block,logicalOnly]).isNone &&
          (p.programWithBatch? [block]).any fun ⟨program,run⟩ =>
            (run.val b).map Float.toBits == (program.compute b.units).val.map Float.toBits
  else none

#guard nativeCalendarLagParity false == some true && nativeCalendarLagParity true == some true

private def personSampleChecks : Option Bool := do
  let fields : MomentFieldDomain := ⟨#[⟨1,10,false⟩,⟨1,10,false⟩]⟩
  let d := momentDatasetDomain (momentDatasetDomain
    ({row := fields, time := some (.key 0 3)} : MomentKeyedRowDomain (List Nat)) 8 false) 2 false
  let p : MomentPersonCalendar d := ⟨0,3,rfl⟩
  let header (sample : Value) (refs : List Nat) := Value.product sample (.mk .natList refs)
  let rows ← personSampleSpec? (header (.mk .nat 0) [0,0])
  let current ← personSampleSpec? (ffiPair (.mk .natList []) (.mk .natList [0,0]))
  let lag ← personSampleSpec? (header (.mk .natList [1]) [0,0,1,1])
  let boundRows ← rows.bind? p .fixedEffects
  let boundCurrent ← current.bind? p .fixedEffects
  let covariance ← lag.bind? p .covariance
  let explicit := {lag with refs := [(0,0)]}
  return boundRows.rowCap == 8 && boundCurrent.rowCap == 3 && covariance.rowCap == 2 &&
    (p.groupedWindowMap covariance.window covariance.refs false).outputDomain.vector.elementDomain.maxRows == covariance.rowCap &&
    rows.sample != current.sample && (rows.bind? p .moments).isNone && (rows.bind? p .covariance).isNone &&
    (current.bind? p .covariance).isNone && (explicit.bind? p .fixedEffects).isNone &&
    (explicit.bind? p .moments).isSome && ({rows with refs := [(0,1)]}.bind? p .fixedEffects).isNone &&
    ({lag with refs := [(1,1),(0,0)]}.bind? p .covariance).isNone &&
    ({lag with sample := .windows [3], refs := [(0,0),(1,3)]}.bind? p .covariance).isNone

#guard personSampleChecks == some true

-- Reuse the ordinary packed factor reader at a lagged row. The mode at slot
-- zero is invalid and must use the public fallback; slot three is duplicated.
private def windowFactorReaderParity : Option Bool := do
  let raw : MomentFieldDomain := ⟨#[⟨1,10,false⟩,⟨0,0,false⟩]⟩
  let logical : MomentFieldDomain := ⟨#[⟨1,10,false⟩,⟨1,1,true⟩]⟩
  let fs : FitFactorSet := ⟨[⟨1,"g",["a","b"],0,1⟩]⟩
  let mapped := fs.fields logical
  let s : MomentInputSchema := ⟨[1,0],[.index,.factor],[1]⟩
  let design ← packedFactorDesign? raw logical mapped s fs [1]
  let b ← MomentBatch.decode? s 6 ⟨#[3.,0.,1.,3.,2.,5.]⟩
    (wordBytes [3,0,1,3,2,5, 0,99,0,1,1,0]) (some (wordBytes [0,6,6]))
  if h : b.schema = s then
    let d := momentDatasetDomain (momentDatasetDomain
      ({row := mapped, time := some (.key 0 6)} : MomentKeyedRowDomain (List Nat)) 6 false) 2 false
    let p : MomentPersonCalendar d := ⟨0,6,rfl⟩
    let sample : PersonSampleSpec := ⟨.windows [1],[(0,0),(2,1)]⟩
    let bound ← sample.bind? p .fixedEffects
    let w := bound.window
    let refs := bound.refs
    let reader := design.unitReader b h
    let features := momentReductionFeatures (w.fields refs)
    let values := List.map (List.map fun (r : MomentPairObservation) =>
      (List.range features.size).map r.value)
    let packed := values (MomentBatchUnitReader.windowPairRowsWithKey b p reader w refs features (fun _ _ => 0))
    let reference := values (((reader.units b).map (w.align p.slots refs ∘ p.project)).map
      (List.map (momentPairLift (fun _ _ => 0) features)))
    let partitions := Value.list #[.product
      (.product (.mk .natList [1]) (.mk .natList [0,0,2,1]))
      (linearTermsValue [[],[(0,0),(1,0)],[(0,0),(1,1)]])]
    let rawDomain := groupedWithFields d raw
    let logicalDomain := groupedWithFields d logical
    let sb ← makeSpace .momentBatch (.units rawDomain s) 7
    let sl ← makeSpace .momentShared logicalDomain 7
    let request := Value.product (fitFactorSetValue fs) partitions
    let fitted ← ffiMakeTemporalMomentViews sb request
    let legacy ← ffiMakeTemporalMomentViews sl request
    let release ← unpack fitted (.mk .momentBatch b)
    let rowsLogical := [[( [3], #[⟨#[3.]⟩,⟨#[0.]⟩]), ([0], #[⟨#[0.]⟩,⟨#[1.]⟩]),
      ([1], #[⟨#[1.]⟩,⟨#[0.]⟩]), ([3], #[⟨#[3.]⟩,⟨#[1.]⟩]),
      ([2], #[⟨#[2.]⟩,⟨#[1.]⟩]), ([5], #[⟨#[5.]⟩,⟨#[0.]⟩])], []]
    let other ← unpack legacy (.mk .momentSharedGroups rowsLogical)
    let (_,width,rows) ← fitPlanRows? fitted
    let stats ← fitDecode? width rows (.mk .f64Array release)
    let equation : LinearFitDesign := ⟨[(0,0)],[[(1,1)]],true,none,false⟩
    let specs := Value.product (.mk .natList [0,0,0,1])
      (.product (.list #[]) (.list #[.product (linearDesignValue equation) (.mk .float 0)]))
    let partitions := Value.list #[.product (.product (.mk .natList [1]) (.mk .natList [0,0,2,1])) specs]
    let fitRequest := Value.product (fitFactorSetValue fs) partitions
    let fit ← ffiMakeTemporalFitLayout sb fitRequest
    let _ ← ffiMakeCheckedFit fit (.mk .nat 0) (1.0 : Float).toBits 1 3
    let draw ← unpack fit (.mk .momentBatch b)
    let imported ← ffiDecodeFitMomentRelease fit (.mk .f64Array draw)
    let .optional none ← imported.first | none
    let importedDraw ← (← imported.second).as .f64Array
    let physical := Value.mk .f64Array draw
    let _ ← ffiRefitRetainedFit (some fit) (some sl) fitRequest fitRequest (some physical) 0 3 0
    let penalties := Value.mk .f64Array ⟨#[0.,1.]⟩
    let (spans,layout) ← temporalReleaseSelection? fit sl fitRequest fitRequest
    let .list directPath ← temporalFitRead? spans layout physical false (some [0,1]) | none
    let .list packedPath ← ffiRefitRetainedFit (some fit) (some sl) fitRequest fitRequest
      (some (ffiPair physical penalties)) 0 3 0 | none
    let .list materializedPath ← ffiRefitRetainedFit (some fit) (some sl) fitRequest fitRequest
      (some (.product physical penalties)) 0 3 0 | none
    let swapped : FitFactorSet := ⟨[⟨1,"g",["b","a"],0,1⟩]⟩
    let swappedRequest := Value.product (fitFactorSetValue swapped) partitions
    let _ ← ffiTemporalFitSelection fit sl fitRequest fitRequest
    let partition (lag : Nat) (refs : List Nat) := Value.product (.product (.mk .natList [lag]) (.mk .natList refs)) specs
    let part := partition 1 [0,0,2,1]
    let request (parts : Array Value) := Value.product (fitFactorSetValue fs) (.list parts)
    let second := partition 2 [0,0,2,2]
    let rootSpec := request #[second,part]
    let rootPlan ← ffiMakeTemporalFitLayout sb rootSpec
    let root ← bindTemporalFit? rootPlan
    let nested ← boundTemporalSelection? root sl fitRequest fitRequest
    let direct ← boundTemporalSelection? root sl rootSpec fitRequest
    let nestedRows := (← root.release.select? nested.toMomentReleaseSelection).rows
    let directRows := (← root.release.select? direct.toMomentReleaseSelection).rows
    let visible := nested.targetToVisible
    let .list projected ← ffiProjectRetainedFit (some rootPlan) (some sl) fitRequest fitRequest 3 | none
    let rootDraw ← unpack rootPlan (.mk .momentBatch b)
    let hidden := request #[second]
    let badRequests := [#[partition 6 [0,0,2,6]], #[partition 1 [2,1,0,0]], #[part,part]]
    let rejected := badRequests.all fun v =>
      let bad := request v
      (ffiMakeTemporalFitLayout sb bad).isNone && (ffiTemporalFitSelection fit sl fitRequest bad).isNone
    let projectedRows ← projected.toList.mapM fun row => do
      let .list entries := row | none
      entries.toList.mapM fun w => do
        return (← (← w.first).as .nat, ← momentViewRatio? (← w.second))
    return rejected && importedDraw.data.map Float.toBits == draw.data.map Float.toBits &&
      directPath.size == 2 && packedPath.size == directPath.size && materializedPath.size == directPath.size &&
      nestedRows == directRows && visible == List.range directRows.size &&
      projectedRows.toArray == directRows &&
      (ffiProjectRetainedFit (some rootPlan) (some sl) fitRequest hidden 3).isNone &&
      (ffiProjectRetainedFit (some rootPlan) none fitRequest fitRequest 2).isNone &&
      (ffiRefitRetainedFit (some rootPlan) (some sl) fitRequest hidden (some (.mk .f64Array rootDraw)) 0 3 0).isNone &&
      direct.targetToVisible.head? == some visible.length &&
      (ffiTemporalFitSelection rootPlan sl fitRequest hidden).isNone &&
      (ffiRefitRetainedFit (some rootPlan) (some sl) fitRequest fitRequest (some (.mk .f64Array rootDraw)) 0 3 0).isSome &&
      packed == reference && packed == [[[1,0,1],[2,1,0]],[]] && stats.data == #[2.,2.,1.] &&
      release.data.map Float.toBits == other.data.map Float.toBits &&
      [0,1,2].all (fun k => mapAt fitted k == mapAt legacy k) &&
      (ffiTemporalFitSelection fit sl fitRequest swappedRequest).isNone &&
      (ffiTemporalFitSelection fit sl swappedRequest swappedRequest).isNone
  else none

#guard windowFactorReaderParity == some true

private def releaseChainChecks {kind : MomentReleaseKind} (root : BoundMomentRelease σ kind)
    (visible target hidden : σ)
    (select : BoundMomentRelease σ kind → Option σ → σ → Option (BoundMomentRelease σ kind))
    (eq : kind.Backing → kind.Backing → Bool) : Option Bool := do
  let view ← select root none visible
  let direct ← select root none target
  let materialized ← select view none target
  let rootBacked ← select root (some visible) target
  let _ ← select root none hidden
  return eq direct.backing materialized.backing && eq direct.backing rootBacked.backing &&
    (select view none hidden).isNone && (select root (some visible) hidden).isNone

private def selectTestView {kind : MomentReleaseKind} (slots : σ → σ → Option (List Nat))
    (root : BoundMomentRelease σ kind) (visible : Option σ) (target : σ) :
    Option (BoundMomentRelease σ kind) := do
  root.select? target (← MomentReleaseSelection.bindView? root.schema visible target slots)

private def fourFamilyReleaseSelection : Option Bool := do
  let fs : MomentFieldDomain := ⟨#[⟨1,4,false⟩,⟨1,4,false⟩,⟨1,4,false⟩]⟩
  let d := momentDatasetDomain fs 4 false
  let fixed (terms : List LinearTerm) (responseGram : Bool) : LinearFitLayout :=
    ⟨d,⟨[(2,0)],terms,true,none,responseGram⟩⟩
  let wide := fixed [[(0,0)],[(1,0)]] true
  let narrow := fixed [[(0,0)]] true
  let noResponseGram := fixed [[(0,0)]] false
  let rowTag (l : LinearFitLayout) : FitPlanLayout := ⟨.linear l,none,none⟩
  let slots (n : Nat) : FloatArray := ⟨(Array.range n).map fun i => (i+1).toFloat⟩
  let physical (n : Nat) : MomentReleaseLayout := ⟨n,(Array.range n).map fun i => [(i,1)]⟩
  let roundedEq (a b : FloatArray) := a.data.map Float.toBits == b.data.map Float.toBits
  let decoderEq (a b : MomentReleaseLayout) := a == b
  let rowSlots (source target : FitPlanLayout) := (source.summaryReader.select target).map (List.map Fin.val)
  let row ← releaseChainChecks (kind := .rounded) ⟨rowTag wide,slots (rowTag wide).summaryReader.width⟩
    (rowTag narrow) (rowTag noResponseGram) (rowTag wide) (selectTestView rowSlots) roundedEq
  let window : GroupedWindowSupport := ⟨8,[1],[(0,0),(1,0),(2,1)]⟩
  let grouped (l : LinearFitLayout) (panel : Nat) : GroupedLinearLayout :=
    ⟨rowTag l,[0],[],4,1,panel,some window⟩
  let pooled := grouped noResponseGram 1
  let groupedRoot := grouped wide 7
  let groupRoot : BoundMomentRelease GroupedLinearLayout .rounded := ⟨groupedRoot,slots groupedRoot.width⟩
  let group ← releaseChainChecks groupRoot
    (grouped narrow 7) pooled groupedRoot (selectTestView GroupedLinearLayout.select?) roundedEq
  let unwindowed := {pooled with window := none}
  let otherWindow := {pooled with window := some {window with lags := [1,2]}}
  let groupSelect := selectTestView (kind := .rounded) GroupedLinearLayout.select?
  let differentWindow := (groupSelect groupRoot none otherWindow).isNone &&
    (groupSelect groupRoot none unwindowed).isNone &&
    (groupSelect ⟨unwindowed,slots unwindowed.width⟩ none pooled).isNone
  let mixed (l : LinearFitLayout) (keys : List Nat) : MixedFitLayout :=
    ⟨l,keys.map (fun k => (k,[[]])),false,none,0,[[0]]⟩
  let m := mixed wide [0,1]
  let limit := m.covarianceRows
  let mixedRoot : BoundMomentRelease MixedFitLayout .physical := ⟨m,physical (limit+1)⟩
  let covariance ← mixedRoot.selectCovariance? none none
  let mixedSelect source visible target := BoundMomentRelease.selectCovariance? source visible (some target)
  let cov ← releaseChainChecks mixedRoot (mixed wide [0]) (mixed narrow []) (mixed wide [1]) mixedSelect decoderEq
  let reversed := mixed {wide with design := {wide.design with terms := wide.design.terms.reverse}} [1,0]
  let reselected ← mixedRoot.selectCovariance? (some reversed) (some (mixed narrow [0]))
  let selected ← mixedRoot.selectCovariance? none (some (mixed narrow [0]))
  let reordered := decoderEq reselected.backing selected.backing
  let panelHidden := covariance.backing.rows.size == limit &&
    (mixedRoot.select? m ⟨none,[limit]⟩ (some limit)).isNone
  let factor (column : Nat) : FitFactorSet := ⟨[⟨column,"g",["a","b"],0,1⟩]⟩
  let randomTerm := {mixed narrow [0] with blocks := [(0,[[(1,0)]])]}
  let aliasRejected := ({m with factor := some (factor 0)}.select? m).isNone &&
    ({randomTerm with factor := some (factor 1)}.select? randomTerm).isNone
  let temporalPart (lag : Nat) (l : LinearFitLayout) : Option TemporalFitPart := do
    let consumers : FitConsumers := ⟨none,[⟨l,.leastSquares 0,none,none,false⟩],false⟩
    return ⟨⟨.windows [lag],[(0,0),(1,0),(2,lag)]⟩,← consumers.jointLayout?,consumers⟩
  let part1 ← temporalPart 1 wide
  let part2 ← temporalPart 2 wide
  let partTarget ← temporalPart 1 noResponseGram
  let (width,parts) ← bindTemporalParts? [part2,part1]
  let (_,viewParts) ← bindTemporalParts? [part1]
  let (_,targetParts) ← bindTemporalParts? [partTarget]
  let (_,hiddenParts) ← bindTemporalParts? [part2]
  let timeRoot : BoundMomentRelease (List BoundTemporalPart) .physical := ⟨parts,physical width⟩
  let timeSelect := selectTestView (kind := .physical) temporalPartSelection?
  let time ← releaseChainChecks timeRoot viewParts targetParts hiddenParts timeSelect decoderEq
  -- Offset 2 can restrict which rows are counted even when no operand uses it.
  -- Keep the field axes and every term unchanged to isolate the support check.
  let (_,extraOffset) ← bindTemporalParts? [{ part1 with sample := .windows [1,2] }]
  let requiresAllOffsets := (temporalPartSelection? viewParts extraOffset).isNone &&
    (temporalPartSelection? extraOffset viewParts).isNone
  let unique := (bindTemporalParts? [part1,part1]).isNone &&
    (temporalPartSelection? (viewParts ++ viewParts) targetParts).isNone &&
    (temporalPartSelection? viewParts (targetParts ++ targetParts)).isNone
  let root : MomentReleaseLayout := ⟨2,#[[(0,2)],[(1,1)],[(0,1)],[]]⟩
  let draw : FloatArray := ⟨#[Float.ofBits 0x7fefffffffffffff,5.]⟩
  let selection : MomentReleaseSelection := ⟨some #[1,0,2],[0,1,2,0]⟩
  let view ← root.select? selection (some 3)
  let rounded ← view.rounded? draw
  let cache ← root.rounded? draw
  let chosen ← selection.readArray? cache.data (some 3)
  let rounding := roundedEq rounded ⟨chosen⟩ && rounded.data.map Float.toBits ==
    #[Float.toBits 5.,momentUnavailableSlot.toBits,0x7fefffffffffffff,Float.toBits 5.]
  return row && group && differentWindow && cov && reordered && panelHidden && aliasRejected &&
    time && requiresAllOffsets && unique && rounding &&
    (root.select? ⟨selection.visibleToRoot,[3]⟩).isNone &&
    (view.rounded? ⟨#[3.,momentUnavailableSlot]⟩).isNone && (view.rounded? ⟨#[3.]⟩).isNone

#guard fourFamilyReleaseSelection == some true

-- Include cancellation in the occupied mean, duplicate suppression, gaps,
-- the empty person, multi-lane compact scales, coupled scalar encoding, and
-- slot-major products and polynomials in the same physical block sequence.
private def nativeCalendarCenteredParity (reverse : Bool) : Option Bool := do
  let f : MomentFieldDomain := ⟨#[⟨2,2^54,false⟩,⟨1,4,false⟩]⟩
  let s : MomentInputSchema := ⟨[2,1],[.index],[]⟩
  let d := momentDatasetDomain (momentDatasetDomain
    ({row := f, time := some (.key 0 10)} : MomentKeyedRowDomain (List Nat)) 9 false) 3 false
  let p : MomentPersonCalendar d := ⟨0,10,rfl⟩
  let rows : List (Nat × List Float) := [
    (3,[1,1,1]), (0,[9007199254740992,-0.0,1]), (1,[1,-1,-1]),
    (2,[-9007199254740992,0,1]), (4,[1,1,-1]), (6,[8,1,1]), (6,[9,1,2]), (7,[2,1,1])]
  let rows := if reverse then rows.reverse else rows
  let n := rows.length.toUInt64
  let b ← MomentBatch.decode? s (rows.length+2) ⟨((rows.flatMap Prod.snd) ++ [2,0,1,3,-1,2]).toArray⟩
    (wordBytes ((rows.map fun r => r.1.toUInt64) ++ [4,2])) (some (wordBytes [0,n,n,n+2]))
  let full ← certifyCalendarCentered? p.domain [⟨0,by decide⟩,⟨1,by decide⟩]
  let off ← certifyCalendarCentered? p.domain [⟨0,by decide⟩] (offScale := some 0.5)
  let compact ← certifyCalendarCentered? p.domain [⟨0,by decide⟩,⟨1,by decide⟩]
    (scales := some (0.5,0.25,0,0))
  let coupled ← certifyCalendarCentered? p.domain [⟨1,by decide⟩] (coupled := some (0.5,0.25))
  let centered := [full,off,compact,coupled]
  let args := fun (xs : List Value) => xs.foldr Value.product (.mk .nat 0)
  -- Slot 0's two-lane field crossed with slot 4's scalar, followed by
  -- a constant and a polynomial that reads two distinct public slots.
  let ordinary := [Value.product (.mk .nat 0) (args [ .mk .f64Array ⟨#[1]⟩, .mk .natList [2],
      .mk .natList [0,9], .mk .natList [0], .mk .f64Array ⟨#[0]⟩,
      .mk .f64Array ⟨#[0]⟩, .mk .f64Array ⟨#[0]⟩]),
    Value.product (.mk .nat 1) (args [.mk .natList [1,2], .mk .f64Array ⟨#[1,1,-0.5]⟩,
      .mk .natList [0,2,1], .mk .natList [0,0,8,0,12,0]])]
  let slot ← compileCalendarMomentList? p.domain ordinary
  let lanes := slot.flatten
  let all := full :: lanes ++ (off :: centered)
  let ⟨program,run⟩ ← p.programWithBatch? all
  let expected := all.flatMap fun block => block.unit.run (b.units.map p.project)
  let actual := run.val b
  let request (kind : Nat) (fields : List Nat) (scales : List Float) := Value.product
    (.mk .nat kind) (.product (.mk .natList fields)
      (.product (.mk .f64Array ⟨scales.toArray⟩) (.mk .nat 0)))
  let forward := Value.product (.mk .nat 5) (.product (.mk .natList [0,1,1]) (.mk .nat 0))
  let groups := [[PersonMomentRequest.calendar (request 7 [0,1] [0.5,0.25,0,0]),
    .calendar forward], [.calendar (request 10 [1] [0.5,0.25]),.calendar forward]]
  -- Supply the one physical lag block; both logical lag requests must reuse it.
  let (logical,logicalViews,_) ← compilePersonMomentProgram? d groups (some [forward])
  let (checked,views,_) ← compilePersonMomentProgram? d groups (some [forward]) (keys := some #[])
  let indexed ← checked.batch
  let #[v0,v1] ← views | none
  let rows0 ← v0.toList.mapM fun | [w] => some w | _ => none
  let rows1 ← v1.toList.mapM fun | [w] => some w | _ => none
  let zeros := momentCalendarZero p.domain
  letI := f.memberDecidable zeros
  if hz : Domain.member f zeros then do
    let lag ← certifyCalendarLag? p.domain ⟨0,by decide⟩ ⟨1,by decide⟩ 1 hz
    let expectedChecked := [lag,compact,coupled].flatMap fun block => block.unit.run (b.units.map p.project)
    let rz := (indexed.val b (b.unitReader _)).data.map Float.toBits
    return logical.batch.isNone && logicalViews == views &&
      rz == (logical.program.compute b.units).val.map Float.toBits &&
      centered.all (fun block => block.nativeOccupied.isSome) &&
      lanes.all (fun block => block.nativeSlot.isSome) && actual.size == 60 &&
      (actual.toList.drop 18 |>.take 4) == [-9007199254740992,0,3,9007199254740992] &&
      actual.map Float.toBits == expected.toArray.map Float.toBits &&
      actual.map Float.toBits == (program.compute b.units).val.map Float.toBits &&
      rows0 == ([2,3,4,5,6,7,0,1].map fun i => (i,1)) &&
      rows1 == ([8,9,0,1].map fun i => (i,1)) && rz == expectedChecked.toArray.map Float.toBits &&
      rz == (checked.program.compute b.units).val.map Float.toBits
  else none

#guard nativeCalendarCenteredParity false == some true && nativeCalendarCenteredParity true == some true

private def indexedMemberCheck : Bool :=
  let d : MomentFieldDomain := ⟨#[⟨2,5,false⟩,⟨1,1,true⟩,⟨0,0,false⟩]⟩
  let s : MomentInputSchema := ⟨[2,1,0],[],[]⟩
  let domain := momentDatasetDomain d 1 true
  ([(#[3,4,-0.0],true), (#[4,4,0],false), (#[3,4,-0.5],false),
    (#[Float.ofBits 0x7ff8000000000000,0,0],false),
    (#[0,Float.ofBits 0x7ff0000000000000,0],false)] : List (Array Float × Bool)).all
    (fun (words, expected) => (MomentBatch.decode? s 1 ⟨words⟩ ByteArray.empty none).any fun b =>
      letI := MomentBatchDomain.memberDecidable (.rows domain s) b
      letI := domain.memberDecidable d.memberDecidable b.rows
      decide (Domain.member (.rows domain s : MomentBatchDomain) b) == expected &&
      decide (Domain.member domain b.rows) == expected)

#guard indexedMemberCheck
#guard (MomentBatch.decode? ⟨[2],[.equality],[]⟩ 2 ⟨#[1,2,3,4]⟩
  (wordBytes [0x8000000000000000,0x7fffffffffffffff]) none).any (fun b =>
    b.numericAt? 1 0 == some 3 && b.numericAt? 0 1 == some 2 &&
    b.discreteAt? 0 0 == some (2^64-1) && b.discreteAt? 1 0 == some (2^64-2))
#guard momentWordLE (wordBytes [0xffeeddccbb998877,0x0123456789abcdef]) 1 == 0x0123456789abcdef
#guard (MomentBatch.decode? schema 4 numbers keys (some (wordBytes [0,3,2,4]))).isNone
#guard (MomentBatch.decode? schema 4 numbers keys (some (wordBytes [0,0,2,4]))).isSome

end PackedMomentTests
