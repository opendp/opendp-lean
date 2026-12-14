import OpenDP

open OpenDP

-- Same metric descriptor type can have instances for different domains.
example : MetricSpace (VectorDomain (IntDomain Nat)) SymmetricDistance := inferInstance
example : MetricSpace (VectorDomain (FloatDomain Float)) SymmetricDistance := inferInstance
example : Domain (IntDomain UInt32) := inferInstance
example : Domain (FloatDomain Float32) := inferInstance

-- Reordering duplicate rows costs zero; replacing one costs two.
example : SymmetricClose ([1,2,1] : List Nat) [2,1,1] 0 := by
  refine ⟨[2,1,1], [], [], ?_, ?_, by decide⟩
  · simpa using List.Perm.swap 2 1 [1]
  · simp

example : SymmetricClose ([1,2,1] : List Nat) [1,3,1] 2 := by
  refine ⟨[1,1], [2], [3], ?_, ?_, by decide⟩
  · exact List.Perm.cons 1 (List.Perm.swap 1 2 [])
  · exact List.Perm.cons 1 (List.Perm.swap 1 3 [])



-- Checked composition compares actual descriptors, not just their types.
def narrow : IntDomain Int := {carrierBounds := signedCarrierBounds 8}
def wide : IntDomain Int := {carrierBounds := signedCarrierBounds 16}
def f := identity narrow (AbsoluteDistance.unit : AbsoluteDistance Nat) True.intro
example : (chain f f).isSome = true := by decide
example : (chain f (identity wide (AbsoluteDistance.unit : AbsoluteDistance Nat) True.intro)).isSome = false := by decide

-- Independent keys recover existing generic instances without a space registration.
open OpenDP.Dynamic in
example : (SpaceKey.spaceInst ⟨.natList,.symmetric⟩) =
    (inferInstance : MetricSpace (VectorDomain (IntDomain Nat)) SymmetricDistance) := rfl

open OpenDP.Dynamic in
example : (SpaceKey.spaceInst ⟨.f64Array,.l2 .f64⟩) =
    (inferInstance : MetricSpace FloatArrayDomain (L2Distance Float)) := rfl

-- New unsigned-vector metrics require no changes to either key registry.
open OpenDP.Dynamic in
example : (SpaceKey.spaceInst ⟨.natList,.l1 .f64⟩) =
    (inferInstance : MetricSpace (VectorDomain (IntDomain Nat)) (L1Distance Float)) := rfl

-- An unsupported pair cannot furnish the required compatibility proof.
open OpenDP.Dynamic in
example (s : PackedSpace) (h : s.kind = ⟨.bool,.l2 .f64⟩) : False := by
  cases s with
  | mk k d m hc =>
    change k = ⟨.bool,.l2 .f64⟩ at h
    subst k
    exact hc

-- Reporting a single ordered bound must not silently use the other direction.
open OpenDP.Dynamic in
#eval show IO Unit from do
  let g : Value := .mk .guarantee ⟨DirectionalGuarantee.pureDP (Numerics.ofFloat 1),
    DirectionalGuarantee.pureDP (Numerics.ofFloat 2)⟩
  let eps : Value := .mk .f64Array ⟨#[1.0]⟩
  let deltas : Value := .mk .f64Array ⟨#[0.0]⟩
  let alphas : Value := .mk .f64Array ⟨#[0.01]⟩
  let read (v : Option Value) : IO Float := do
    let some a := v.bind (·.as .f64Array)
      | throw (IO.userError "directional report failed")
    return a.data[0]!
  let f ← read (ffiGuaranteeDeltaBatch g eps 1)
  let r ← read (ffiGuaranteeDeltaBatch g eps 2)
  let s ← read (ffiGuaranteeDeltaBatch g eps 0)
  unless f == 0 && r > 0 && s == r do
    throw (IO.userError "directional delta")
  let f ← read (ffiGuaranteeEpsilonProbabilityBatch g deltas 1)
  let r ← read (ffiGuaranteeEpsilonProbabilityBatch g deltas 2)
  let s ← read (ffiGuaranteeEpsilonProbabilityBatch g deltas 0)
  unless f == 1 && r == 2 && s == 2 do
    throw (IO.userError "directional pure epsilon")
  let f ← read (ffiGuaranteeTradeoffBatch g alphas 1)
  let r ← read (ffiGuaranteeTradeoffBatch g alphas 2)
  let s ← read (ffiGuaranteeTradeoffBatch g alphas 0)
  unless f < r && s == f do
    throw (IO.userError "directional testing")

-- Representability failures are not type errors, even for a partially
-- convertible vector. Test mathematical values beyond the foreign carrier.
open OpenDP.Dynamic in
#eval show IO Unit from do
  let check {A : Type} (r : Except UInt64 A) (expected : UInt64) : IO Unit := do
    match r with
    | .error code => unless code == expected do
        throw (IO.userError "wrong integer interchange error")
    | .ok _ => throw (IO.userError "unexpected integer interchange success")
  check (ffiAsNat (.mk .nat 18446744073709551616)) 8
  check (ffiAsNat (.mk .int 1)) 6
  check (ffiAsInt64Array (.mk .intList [1, -9223372036854775809])) 8

-- Packed computations are constructed only through the native boundary.
#check_failure (fun (p : OpenDP.Dynamic.Packed) => {p with value := p.value})
#check_failure (fun (p : OpenDP.Dynamic.PackedMeasurement) => {p with value := p.value})

-- Finite maps have unique keys, regardless of input order.
def counts : MapDomain (IntDomain Nat) (IntDomain Int) := ⟨{}, {}⟩
def partitionMetric : L01InfDistance (AbsoluteDistance Nat) := ⟨.unit⟩
example : Domain (MapDomain (IntDomain Nat) (IntDomain Int)) := inferInstance
example : Domain.member counts ([(1, 0), (2, 3)] : List (Nat × Int)) := by
  change ([(1, 0), (2, 3)] : List (Nat × Int)).Pairwise (fun a b => a.1 ≠ b.1) ∧ _
  simp [counts, Domain.member, Bounds.member]
example : ¬ Domain.member counts ([(1, 0), (1, 3)] : List (Nat × Int)) := by
  intro h
  have h' : [(1, (0 : Int)), (1, 3)].Pairwise (fun a b => a.1 ≠ b.1) := h.1
  simp at h'
example : MetricSpace.compatible counts partitionMetric := by
  change 0 < (1 : Nat)
  decide
example : OpenDP.MetricSpace (MapDomain (IntDomain Nat) (IntDomain Int))
    (L02InfDistance (AbsoluteDistance Float32)) := inferInstance


-- Filter, project, and clip a duplicated bag before a certified sum.
open OpenDP.Relational in
#eval show IO Unit from do
  let d : RelationDomain 1 := {elementDomain := ⟨fun _ => {}⟩}
  let p : Plan 1 1 := .seq (.filter (.literal 0) (.column 0))
    (.project #v[.clip (.column 0) (-3) 5 (by decide)])
  let t := p.certify d
  let some s := (Aggregate.sum (.column 0)).certify t.outputDomain
    | throw (IO.userError "bounded sum rejected")
  let f := chainCompatible t s rfl rfl
  let xs : List (Fin 1 → Int) := [fun _ => -4, fun _ => 8, fun _ => 8, fun _ => 2]
  unless f.eval xs == 12 && f.eval [] == 0 && f.map 3 == 15 do
    throw (IO.userError "relational aggregate or sensitivity mismatch")
  unless ((Aggregate.sum (.column 0)).certify d).isNone do
    throw (IO.userError "unbounded sum accepted")
  let some c := (Aggregate.count : Aggregate 1).certify t.outputDomain
    | throw (IO.userError "count rejected")
  unless c.eval (t.eval xs) == 3 && c.map 3 == 3 do
    throw (IO.userError "count or sensitivity mismatch")
  let m := thenMeasurementCompatible f
    (makeDiscreteLaplace f.outputDomain f.outputMetric 2 1 (by decide) (by decide)) rfl rfl
  unless (m.map 1).forward.approxDP.isSome do
    throw (IO.userError "composed measurement missing privacy guarantee")
