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
example : MetricSpace (VectorDomain (IntDomain Nat)) InsertDeleteDistance := inferInstance
example : MetricSpace (VectorDomain (FloatDomain Float)) InsertDeleteDistance := inferInstance
example : Domain (IntDomain UInt32) := inferInstance
example : Domain (FloatDomain Float32) := inferInstance

-- A constructor's input descriptors survive checked composition.
def clipped := makeClamp f.outputDomain f.outputMetric 3
example : (chain f clipped).isSome = true := by decide

-- Count uses the same edit relation for arbitrary element domains.
def boolRows : VectorDomain BoolDomain := ⟨.all, some 2⟩
def rowCount := makeCount boolRows .unit
example : rowCount.inputDomain = boolRows := rfl
example : rowCount.eval [true, false] = (2 : Nat) := rfl

-- Bounds and size are input metadata, not the fused clipping parameter.
def boundedRows : VectorDomain (IntDomain Nat) :=
  ⟨{bounds := {lower := some 2, upper := some 10}}, some 2⟩
def rowSum := makeBoundedSum boundedRows .unit 4
example : rowSum.inputDomain = boundedRows := rfl
example : rowSum.eval ([3, 9] : List Nat) = (7 : Nat) := rfl
