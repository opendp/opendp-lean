import OpenDP.Transformations.MomentLagPair
import OpenDP.Transformations.MomentJoint
import OpenDP.Measurements.MixedCovariance

open OpenDP
open scoped BigOperators

set_option warningAsError true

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
