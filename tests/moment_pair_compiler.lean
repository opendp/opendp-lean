import OpenDP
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

/-- Equality-only covariance requests (T, then D), a local copy of the
    `momentPairRegressionRequests` that stage 7 deleted, restricted to
    equality supports (a lag-one component gives `none`, as it did). -/
private def equalityRegressionRequests? (design : List (List Nat)) (components : List MomentPairComponent) :
    Option (Array MomentPairRequest) := do
  let gs ← components.mapM fun a => match a.support with
    | .equality g => some (g,a.kernel)
    | .lagOne => none
  let t := gs.flatMap fun (g,k) => design.flatMap fun l => design.map fun r =>
    k.map fun (q,u,v) => (⟨g,.all,u++l,v++r,q⟩ : MomentPairTerm)
  let d := gs.flatMap fun (g,k) => gs.map fun (h,k') =>
    (k.flatMap fun (q,u,v) => k'.map fun (s,x,y) => (q*s,u++y,v++x)).map fun (q,l,r) =>
      (⟨g,h,l,r,q⟩ : MomentPairTerm)
  return (t ++ d).toArray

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
  let some requests := equalityRegressionRequests? design components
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
  let some requests := equalityRegressionRequests? [[],[0],[1]]
      [⟨.equality .privacyUnit,[(1,[],[])]⟩,⟨.equality .singleton,[(1,[],[])]⟩]
    | throw (IO.userError "unexpected lag")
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

-- Rounding a physical draw through a decoder row keeps a coordinate that a
-- rounded cache of the decoded statistics could not recover.
#guard (MomentReleaseLayout.rounded? ⟨2,#[[(1,1)]]⟩ ⟨#[1.,1.0 / 18014398509481984.0]⟩).any
  (fun v => v.data.map Float.toBits == #[(1.0 / 18014398509481984.0 : Float).toBits])

-- The adjoint combines aliased weights before taking a norm (here one
-- physical coordinate cancels).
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

private def fixtureBatch? (order : Array Nat) : Option MomentBatch :=
  MomentBatch.decode? schema 4 ⟨order.flatMap fun i => #[numbers[2*i]!,numbers[2*i+1]!]⟩
    (wordBytes ((order.map (fixtureSites[·]!)).toList ++ (order.map (fixtureAux[·]!)).toList))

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


-- Equality lanes are decoded per row in either record order.
#guard [#[0,1,2,3],#[0,2,1,3]].all fun order => (fixtureBatch? order).any fun b =>
  [0,1,2,3].all (fun i => b.discreteAt? i 1 == some (fixtureAux[order[i]!]!).toNat) &&
    b.discreteAt? 0 0 == some (2^54) && b.discreteAt? 1 0 == some (2^54+2)

/-- Every coordinate of every field, field-major (as the deleted
    `momentReductionFeatures` listed them). -/
private def fieldMajorFeatures (d : MomentFieldDomain) : Array (MomentFieldIndex d) :=
  ((List.ofFn (fun i : Fin d.fields.size =>
    List.ofFn (fun j : Fin (d.fields[i.val]'i.isLt).width => (⟨i,j⟩ : MomentFieldIndex d)))).flatten).toArray

private def coordinateBinding : Bool := Id.run do
  let d : MomentFieldDomain := ⟨#[⟨2,16,false⟩,⟨0,0,true⟩,⟨3,16,false⟩,⟨0,0,true⟩]⟩
  let bind := d.bindCoordinates
  let refs := (fieldMajorFeatures d).map fun i => (i.1.val,i.2.val)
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

-- A selected view of a release layout rounds the draw exactly as the root
-- cache read through the same selection.
private def releaseViewRounding : Option Bool := do
  let roundedEq (a b : FloatArray) := a.data.map Float.toBits == b.data.map Float.toBits
  let root : MomentReleaseLayout := ⟨2,#[[(0,2)],[(1,1)],[(0,1)],[]]⟩
  let draw : FloatArray := ⟨#[Float.ofBits 0x7fefffffffffffff,5.]⟩
  let selection : MomentReleaseSelection := ⟨some #[1,0,2],[0,1,2,0]⟩
  let view ← root.select? selection (some 3)
  let rounded ← view.rounded? draw
  let cache ← root.rounded? draw
  let chosen ← selection.readArray? cache.data (some 3)
  return roundedEq rounded ⟨chosen⟩ && rounded.data.map Float.toBits ==
      #[Float.toBits 5.,momentUnavailableSlot.toBits,0x7fefffffffffffff,Float.toBits 5.] &&
    (root.select? ⟨selection.visibleToRoot,[3]⟩).isNone &&
    (view.rounded? ⟨#[3.,momentUnavailableSlot]⟩).isNone && (view.rounded? ⟨#[3.]⟩).isNone

#guard releaseViewRounding == some true

private def indexedMemberCheck : Bool :=
  let d : MomentFieldDomain := ⟨#[⟨2,5,false⟩,⟨1,1,true⟩,⟨0,0,false⟩]⟩
  let s : MomentInputSchema := ⟨[2,1,0],[],[]⟩
  let domain := momentDatasetDomain d 1 true
  ([(#[3,4,-0.0],true), (#[4,4,0],false), (#[3,4,-0.5],false),
    (#[Float.ofBits 0x7ff8000000000000,0,0],false),
    (#[0,Float.ofBits 0x7ff0000000000000,0],false)] : List (Array Float × Bool)).all
    (fun (words, expected) => (MomentBatch.decode? s 1 ⟨words⟩ ByteArray.empty).any fun b =>
      letI := MomentBatchDomain.memberDecidable (.rows domain s) b
      letI := domain.memberDecidable d.memberDecidable b.rows
      decide (Domain.member (.rows domain s : MomentBatchDomain) b) == expected &&
      decide (Domain.member domain b.rows) == expected)

#guard indexedMemberCheck
#guard (MomentBatch.decode? ⟨[2],[.equality],[]⟩ 2 ⟨#[1,2,3,4]⟩
  (wordBytes [0x8000000000000000,0x7fffffffffffffff])).any (fun b =>
    b.numericAt? 1 0 == some 3 && b.numericAt? 0 1 == some 2 &&
    b.discreteAt? 0 0 == some (2^64-1) && b.discreteAt? 1 0 == some (2^64-2))
#guard momentWordLE (wordBytes [0xffeeddccbb998877,0x0123456789abcdef]) 1 == 0x0123456789abcdef

end PackedMomentTests
