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
example : (SpaceKey.spaceInst ⟨.f64Array,.l2Float⟩) =
    (inferInstance : MetricSpace FloatArrayDomain (L2Distance Float)) := rfl

-- An unsupported pair cannot furnish the required compatibility proof.
open OpenDP.Dynamic in
example (s : PackedSpace) (h : s.kind = ⟨.bool,.l2Float⟩) : False := by
  cases s with
  | mk k d m hc =>
    change k = ⟨.bool,.l2Float⟩ at h
    subst k
    exact hc

-- A different descriptor over the same carrier inherits its unrestricted metric.
structure NonnegativeInt where
  deriving DecidableEq
instance : Domain NonnegativeInt where
  Carrier := Int
  member _ x := 0 ≤ x

example : MetricSpace NonnegativeInt (AbsoluteDistance Nat) := inferInstance
example : MetricSpace (VectorDomain NonnegativeInt) SymmetricDistance := inferInstance
example : MetricSpace (VectorDomain NonnegativeInt) (L2Distance Float) := inferInstance
