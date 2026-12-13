import OpenDP.Transformations

open OpenDP

-- Typed chaining and metadata access without importing Dynamic or FFI.
def f := makeClamp {} .unit 7
def g := nonzero f.outputDomain

example : f.outputDomain = g.inputDomain := rfl
example : f.outputDomain.bounds.upper = some 7 := rfl
example : (chain f g).isSome = true := by decide
example : (chain f (makeClamp {} .unit 7)).isSome = false := by decide

-- Same metric descriptor type can have instances for different domains.
example : MetricSpace (VectorDomain (IntDomain Nat)) SymmetricDistance := inferInstance
example : MetricSpace (VectorDomain (FloatDomain Float)) SymmetricDistance := inferInstance
example : Domain (IntDomain UInt32) := inferInstance
example : Domain (FloatDomain Float32) := inferInstance

-- A constructor's input descriptors survive checked composition.
def clipped := makeClamp f.outputDomain f.outputMetric 3
example : (chain f clipped).isSome = true := by decide

-- Count uses the same unordered relation for arbitrary element domains.
def boolRows : VectorDomain BoolDomain := ⟨.all, some 2⟩
def rowCount := makeCount boolRows .unit
example : rowCount.inputDomain = boolRows := rfl
example : rowCount.eval [true, false] = (2 : Int) := rfl

-- Bounds and size are input metadata, not the fused clipping parameter.
def boundedRows : VectorDomain (IntDomain Nat) :=
  ⟨{bounds := {lower := some 2, upper := some 10}}, some 2⟩
def rowSum := makeBoundedSum boundedRows .unit 4
example : rowSum.inputDomain = boundedRows := rfl
example : rowSum.eval ([3, 9] : List Nat) = (7 : Nat) := rfl

-- Reordering duplicate rows costs zero; replacing one costs two.
example : SymmetricClose ([1,2,1] : List Nat) [2,1,1] 0 := by
  refine ⟨[2,1,1], [], [], ?_, ?_, by decide⟩
  · simpa using List.Perm.swap 2 1 [1]
  · simp

example : SymmetricClose ([1,2,1] : List Nat) [1,3,1] 2 := by
  refine ⟨[1,1], [2], [3], ?_, ?_, by decide⟩
  · exact List.Perm.cons 1 (List.Perm.swap 1 2 [])
  · exact List.Perm.cons 1 (List.Perm.swap 1 3 [])

-- Carrier restrictions are independent of analyst bounds. Saturation
-- is stable across both endpoints and the resulting descriptor is exact.
def narrow := makeSaturateInt {} .unit (signedCarrierBounds 8) (signedCarrierBounds_consistent 8)
example : narrow.eval (-129 : Int) = (-128 : Int) := by
  change (signedCarrierBounds 8).saturate (-129) = -128
  decide
example : narrow.eval (128 : Int) = (127 : Int) := by
  change (signedCarrierBounds 8).saturate 128 = 127
  decide
example : ¬ Domain.member narrow.outputDomain (128 : Int) := by
  intro h
  have hu : (128 : Int) ≤ 127 := h.2.2
  omega
example : narrow.outputDomain.bounds = {} := rfl
