module

public import TorchLean.Tensor.Reduce

@[expose] public section

namespace OpenDP
open TorchLean

/-- Shape the existing packed carrier without copying its data. -/
def tensorView (xs : FloatArray) : Tensor Float [xs.size] :=
  ⟨xs, by simp [Storage.size, Shape.size]⟩

end OpenDP
