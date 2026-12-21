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
  let finish := fitAfterNoise (.mk .nat 7) 2 [[(0,1),(1,1)],[(0,1)]] solve
  let small : Float := 1.0 / 18014398509481984.0
  let good := Value.mk .f64Array ⟨#[1.,small]⟩
  let bad := Value.mk .f64Array ⟨#[1.,momentUnavailableSlot]⟩
  match finish true good, finish false good, finish true bad with
  | .optional (some (.product (.optional none) (.product (.product tag stats) draw))),
      .optional none, .optional none =>
    tag.as .nat == some 7 && (stats.as .f64Array).any (fun v => v.data == #[1.,1.]) &&
      (draw.as .f64Array).any (fun v => v.data.map Float.toBits == #[Float.toBits 1.,small.toBits]) &&
      -- The exact difference of the two decoder rows is lost in the rounded cache.
      (fitDecodeSlots? 2 [[(1,1)]] draw).any (fun v => v.data.map Float.toBits == #[small.toBits])
  | _,_,_ => false

#guard retainedStrictFailure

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
private def keys := wordBytes [2^53,2^53+1,2^53+1,2^53,257,2,257,2]
private def offsets := wordBytes [0,2,4]
private def design : LinearFitDesign := ⟨[(1,0)],[[(0,0)]],true,none,true⟩

private def unpack (p : Packed) (v : Value) := (p.invoke v).toOption.bind (·.as .f64Array)
private def mapAt (p : Packed) (k : Nat) := (p.map (.mk .nat k)).toOption.bind (·.as .radius)

private def unitParity (gain : Float) (emptyUnit interleaved : Bool) : Option Bool := do
  let row := momentDatasetDomain ({row := fields} : MomentKeyedRowDomain (List Nat)) 2 false
  let d := momentDatasetDomain row 3 false
  let sp ← makeSpace .momentShared d 7
  let sb ← makeSpace .momentBatch (.units d schema) 7
  let bs := Value.list #[.product (.mk .nat 1) (linearTermsValue [[]])]
  let build s := ffiMakeMixedFitLayout s (linearDesignValue design) bs (.mk .float gain) 14
  let old ← build sp
  let packed ← build sb
  let order := if interleaved then #[0,2,1,3] else #[0,1,2,3]
  let source := #[([0],#[⟨#[0.]⟩,⟨#[0.]⟩]), ([1],#[⟨#[1.]⟩,⟨#[1.]⟩]),
                  ([1],#[⟨#[2.]⟩,⟨#[4.]⟩]), ([0],#[⟨#[4.]⟩,⟨#[16.]⟩])]
  let site : Array UInt64 := #[2^53,2^53+1,2^53+1,2^53]
  let time : Array UInt64 := #[257,2,19,9]
  let wireKeys := wordBytes ((order.map (site[·]!)).toList ++ (order.map (time[·]!)).toList)
  let wireNumbers : FloatArray := ⟨(order.flatMap fun i => #[numbers[2*i]!,numbers[2*i+1]!])⟩
  let b ← MomentBatch.decode? schema 4 wireNumbers wireKeys
    (some (if emptyUnit then wordBytes [0,2,2,4] else offsets))
  let logical := [[source[order[0]!]!,source[order[1]!]!],[source[order[2]!]!,source[order[3]!]!]]
  let z ← unpack packed (.mk .momentBatch b)
  let legacy ← unpack old (.mk .momentSharedGroups
    (if emptyUnit then logical.take 1 ++ [[]] ++ logical.drop 1 else logical))
  let (tag,_,rows) ← fitPlanRows? packed
  let layout ← readMixedFitLayout? tag
  let workload ← layout.workload? 2
  let (planned,_,selected) ← mixedPanelSelection? packed 7
  let expected ← (← planned.requests?).mapM fun r => do
    let i ← mixedPairIndex? (mixedEqualityRequests workload) r
    rows[i]?
  let between ← ffiMixedPanelProjection packed (.mk .f64Array z) 4
  let stats ← (← (← between.first).second).as .f64Array
  let .list panel ← ffiRefitMixedPanel packed (.mk .f64Array z) 6 | none
  let slope (i : Nat) : Option Float := do
    let .optional (some state) ← panel[i]? | none
    let fit ← linearState? (← state.second)
    (← fit.coefficients[0]?)[0]?
  return z.data.map Float.toBits == legacy.data.map Float.toBits && z.size == 13 &&
    selected == expected.toList && stats.data.toList.drop 3 == (if interleaved then [14.5,46.5,152.5] else [18.5,60.5,200.5]) &&
    slope 0 == some (if interleaved then 53/13 else 5) &&
    slope 1 == some (if interleaved then 13/3 else 19/5) &&
    [0,1,2].all (fun k => mapAt packed k == mapAt old k) &&
    [0,1,2,3].all (fun i => b.discreteAt? i 1 == some (time[order[i]!]!).toNat) &&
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
  let (packed,pv) ← compilePackedEqualityViews? d s slots request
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
    (compilePackedEqualityViews? d s [[0,1]] request).isNone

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
  let packed ← makeMixedFitWithKeys? sb coded (blocks 1) gain mode (some [[1,2]])
  let legacy ← ffiMakeMixedFitLayout sp coded (blocks 2) gain mode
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
  let spec g := Value.list #[coded,.list #[block g],.mk .bool false]
  let (_,w,decoder) ← mixedFitSelection? packed root root
  let (_,w',decoder') ← mixedFitSelection? legacy root root
  let (_,_,restricted) ← mixedFitSelection? packed root (spec 1)
  let (_,_,restricted') ← mixedFitSelection? legacy root (spec 2)
  let (_,_,nested) ← mixedFitSelection? packed (spec 1) (spec 1)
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
  let r' ← mixedRead legacy draw (spec 2) (0.0001 : Float).toBits
  let combined ← ffiRefitMixedRelease packed draw (0.0001 : Float).toBits root (spec 1) 7
  let .optional (some covariance) ← combined.first | none
  let combinedBits ← mixedStateBits covariance
  let .optional (some (.list panelStates)) ← combined.second | none
  let noFactor g := Value.list #[linearDesignValue design,.list #[block g],.mk .bool false]
  let q ← mixedRead packed draw (noFactor 1) (0.0001 : Float).toBits
  let q' ← mixedRead legacy draw (noFactor 2) (0.0001 : Float).toBits
  let changed := Value.list #[factorDesign {factor with other := 0},.list #[block 1],.mk .bool false]
  let physicalOK ← if factored then do
    let direct ← ffiMakeMixedFitLayout sb coded (blocks 2) gain mode
    let sameKeys ← MomentBatch.decode? s 4 numbers
      (wordBytes ([1,0,1,0] ++ [9,2,1,9] ++ [0,0,0,0] ++ [0,9,0xffffffffffffffff,0]))
      (some (wordBytes [0,2,2,4]))
    let sameDraw ← unpack direct (.mk .momentBatch sameKeys)
    let (_,wd,rd) ← mixedFitSelection? direct root root
    let (_,_,panelDirect) ← mixedPanelSelection? direct 2
    let directExact ← mixedRead direct (.mk .f64Array sameDraw) root 0
    let directFit ← mixedRead direct draw root (0.0001 : Float).toBits
    let directRestricted ← mixedRead direct draw (spec 2) (0.0001 : Float).toBits
    let directRho ← mixedRho direct bits
    let directPrev ← mixedRho direct (bits-1)
    pure (sameDraw.data.map Float.toBits == old.data.map Float.toBits && wd == w' && rd == decoder' &&
      panelDirect == panel' && directExact == exact' && directFit == a' && directRestricted == r' &&
      directRho == rho' && directPrev == prev' &&
      [0,1,2].all (fun k => mapAt direct k == mapAt legacy k) &&
      (ffiMakeMixedFitLayout sb coded (blocks 4) gain mode).isNone)
    else pure true
  let groupedOK ← if factored && !timed then do
    let names := Value.product (.mk .natList [105,100]) (.list #[])
    let cases ← [Value.mk .nat 7,Value.mk .bool true].mapM fun mode => do
      let spec := Value.product mode names
      let p ← ffiMakeGroupedLinearLayout sb coded spec
      let q ← ffiMakeGroupedLinearLayout sp coded spec
      let (_,wp,rp) ← fitPlanRows? p
      let (_,wq,rq) ← fitPlanRows? q
      let a ← unpack p (.mk .momentBatch b)
      let c ← unpack q (.mk .momentSharedGroups other)
      pure (a.data.map Float.toBits == c.data.map Float.toBits && wp == wq && rp == rq &&
        [0,1,2].all (fun k => mapAt p k == mapAt q k))
    pure (cases.all id)
    else pure true
  return groupedOK && physicalOK && z.data.map Float.toBits == old.data.map Float.toBits && w == w' && decoder == decoder' &&
    restricted == restricted' && restricted == nested && panel == panel' &&
    exact == exact' && a == a' && r == r' && q == q' &&
    (!factored || (mixedFitSelection? packed root changed).isNone) &&
    rho == rho' && prev == prev' && prev > rho &&
    [0,1,2].all (fun k => mapAt packed k == mapAt legacy k) &&
    (mixedFitSelection? packed root (spec 2)).isNone &&
    (mixedFitSelection? packed (spec 1) (spec 0)).isNone &&
    combinedBits == r && panelStates.size == 3 &&
    (ffiRefitMixedRelease packed draw 0 (spec 1) (spec 1) 7).isNone &&
    (ffiRefitMixedRelease packed draw 0 root root 8).isNone &&
    (!factored || (ffiRefitMixedRelease packed draw 0 root (noFactor 1) 7).isNone) &&
    (makeMixedFitWithKeys? sb coded (blocks 1) gain mode (some [[0,2]])).isNone &&
    (makeMixedFitWithKeys? sb coded (blocks 1) gain mode (some [[1,3]])).isNone &&
    (makeMixedFitWithKeys? sp coded (blocks 1) gain mode (some [[1,2]])).isNone

#guard [false,true].all fun f => packedMixedTupleParity false false f == some true &&
  packedMixedTupleParity true false f == some true && packedMixedTupleParity true true f == some true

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
  let release ← ffiDecodeFitMomentRelease p (.mk .f64Array perturb)
  let released ← ffiDecodeFitMomentRelease old (.mk .f64Array perturb)
  let penalties := Value.mk .f64Array ⟨#[0]⟩
  let fit := fun p r => do
    let [state] ← fitTuple? (← ffiRefitLinear p r penalties) | none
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
  let jointTag := jointFitLayoutValue ⟨[l,smaller],some ⟨.linear l,none,some fs⟩,none⟩
  let joint ← ffiMakeFitLayout packedSpace jointTag extra
  let jointOld ← ffiMakeFitLayout legacySpace jointTag extra
  let j ← unpack joint (.mk .momentBatch batch)
  let j' ← unpack jointOld (.mk .momentRows legacyRows)
  let (_,_,jw,jrows) ← jointFitPlan? joint
  let (_,_,jw',jrows') ← jointFitPlan? jointOld
  let jointRelease ← ffiDecodeFitMomentRelease joint (.mk .f64Array j)
  let proj ← ffiProjectFitMoments target jointRelease
  let bad (s : MomentInputSchema) := do
    let space ← makeSpace .momentBatch (.rows dr s) 7
    ffiMakeFitLayout space tag extra
  return l.design.terms.length == 7 && (← linearState? model).rank == 7 &&
    packed.data.map Float.toBits == ordinary.data.map Float.toBits && w == w' && decoder == decoder' &&
    bits model == bits model' && (predict true).isSome && predict true == predict false &&
    (ffiProjectFitMoments tag released).isSome && (ffiRefitLinearTarget target (← proj.first) penalties).isSome &&
    (ffiProjectFitMoments changed jointRelease).isNone &&
    j.data.map Float.toBits == j'.data.map Float.toBits && jw == jw' && jrows == jrows' &&
    [0,1,2].all (fun k => mapAt p k == mapAt old k && mapAt joint k == mapAt jointOld k) &&
    (bad {cols with fields := [1,1,1,0]}).isNone &&
    (bad {cols with discrete := [.equality,.factor,.index,.equality]}).isNone &&
    (bad {cols with discrete := [.factor,.factor,.index,.factor]}).isNone &&
    (MomentBatch.decode? cols 12 numeric ByteArray.empty none).isNone &&
    (MomentBatch.decode? cols 12 numeric wires (some (wordBytes [0,13,12]))).isNone

#guard packedFactorParity false false == some true && packedFactorParity true true == some true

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
  let tag := linearLayoutValue ⟨d,design⟩
  let p ← ffiMakeFitLayout sp tag (linearTermsValue [])
  let q ← ffiMakeFitLayout sb tag (linearTermsValue [])
  let b ← MomentBatch.decode? schema 4 numbers keys none
  let z ← unpack q (.mk .momentBatch b)
  let legacy ← unpack p (.mk .momentRows b.rows)
  return z.data == legacy.data && [0,1,2].all (fun k => mapAt p k == mapAt q k)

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

#guard unitParity 1 false false == some true && unitParity 8 true true == some true
#guard rowParity true == some true && rowParity false == some true
#guard crossParity == some true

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
  let physical := Value.product (.mk .nat 1) (.product forward (.mk .nat 0))
  let empty := Value.product (.mk .nat 0) (.mk .nat 0)
  let (checked,views,_) ← ffiCompilePersonMomentsWithEval? d physical (some empty) (some groups)
  let indexed ← checked.batch
  let .list viewGroups ← views | none
  let .list v0 ← viewGroups[0]? | none
  let .list v1 ← viewGroups[1]? | none
  let readRow (v : Value) := do
    let .list ws := v | none
    let #[.product i q] := ws | none
    return (← i.as .nat, ← momentViewRatio? q)
  let rows0 ← v0.toList.mapM readRow
  let rows1 ← v1.toList.mapM readRow
  let zeros := momentCalendarZero p.domain
  letI := f.memberDecidable zeros
  if hz : Domain.member f zeros then do
    let lag ← certifyCalendarLag? p.domain ⟨0,by decide⟩ ⟨1,by decide⟩ 1 hz
    let expectedChecked := [lag,compact,coupled].flatMap fun block => block.unit.run (b.units.map p.project)
    let rz := (indexed.val b (b.unitReader _)).data.map Float.toBits
    return centered.all (fun block => block.nativeOccupied.isSome) &&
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
