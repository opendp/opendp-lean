import OpenDP.Transformations

open OpenDP

-- Typed chaining and metadata access without importing Dynamic or FFI.
def f := clamp 7
def g := nonzero f.outputDomain

example : f.outputDomain = g.inputDomain := rfl
example : f.outputDomain.bounds.upper = some 7 := rfl
example : (chain f g).isSome = true := by decide
example : (chain f (clamp 7)).isSome = false := by decide

-- Same metric descriptor type can have instances for different domains.
example : MetricSpace (VectorDomain (IntDomain Nat)) InsertDeleteDistance := inferInstance
example : MetricSpace (VectorDomain (FloatDomain Float)) InsertDeleteDistance := inferInstance
example : Domain (IntDomain UInt32) := inferInstance
example : Domain (FloatDomain Float32) := inferInstance
